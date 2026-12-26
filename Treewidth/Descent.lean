module

public import Treewidth.Selection

/-!
# Descent along a path

A full path serves as a temporary extension of a prefix. At step i we change
letter i only. This preserves the first i tests and fixes the next one.
-/

@[expose] public section

namespace TW.Witness
open Finset
open scoped Classical

variable {h q d : ℕ} {L : Type}

/-- Labels outside a block are arbitrary and never queried. -/
def blockLab (z : L) (lab : Vertex h q d → L) (u : Node h q) (a : Block h d) : L :=
  if ha : a ∈ active h d (depth u).val then lab (.inr ⟨(u,a),ha⟩) else z

def history (z : L) (B : Table h q d) (lab : Vertex h q d → L)
    (p : Path h q) : State L h d :=
  fun i => (blockLab z lab (atDepth p i), B i (p i))

theorem atDepth_update (p : Path h q) (i j : Fin h) (r : Fin q) (hle : j ≤ i) :
    atDepth (Function.update p i r) j = atDepth p j := by
  apply Subtype.ext
  change (List.ofFn _).take j.val = (List.ofFn _).take j.val
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.length_take, List.length_ofFn] at hk
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn,
    Function.update_of_ne]
  intro he
  have en := congrArg Fin.val he
  simp at en
  omega

/-- Product of the numbers of choices down to depth n. -/
def weight (h d n : ℕ) := ∏ j ∈ range n, choices h d j

theorem weight_succ (h d n : ℕ) : weight h d (n+1) = weight h d n * choices h d n :=
  prod_range_succ _ _

theorem telescope (n : ℕ) (hn : n ≤ h) :
    weight h d n * d.factorial^n * ((h-n)*d).factorial = (h*d).factorial := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have hc : choices h d n * d.factorial * ((h-(n+1))*d).factorial =
        ((h-n)*d).factorial := by
      have hnd : d ≤ (h-n)*d := Nat.le_mul_of_pos_left _ (by omega)
      have e : (h-(n+1))*d = (h-n)*d-d := by
        rw [show h-(n+1) = (h-n)-1 by omega, Nat.sub_mul,one_mul]
      rw [e]
      exact Nat.choose_mul_factorial_mul_factorial hnd
    rw [weight_succ, pow_succ, ← ih (by omega), ← hc]
    ring

/-- The factor d! occurs once per depth. -/
theorem factorial_identity (h d : ℕ) :
    weight h d h * d.factorial^h = (h*d).factorial := by
  simpa using (telescope (h:=h) (d:=d) h le_rfl)

variable [Fintype L] (D : L → L → Bool) (z : L) (B : Table h q d)
  (lab : Vertex h q d → L)

theorem shrink (p : Path h q) (i : Fin h) (r : Fin q) :
    pool D (i.val+1) (history z B lab (Function.update p i r)) ⊆
      part D i (history z B lab p) (B i r) := by
  intro s hs
  have hfit := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < i := hj
    simpa only [history, atDepth_update p i j r hj'.le,
      Function.update_of_ne hj'.ne] using hfit j (by omega)
  · simpa only [history, atDepth_update p i i r le_rfl,
      Function.update_self] using hfit i (Nat.lt_succ_self _)

theorem survive (ok : ∀ x y, D (lab x) (lab y) = true ↔ (graph B).Adj x y)
    (p : Path h q) : lab (.inl p) ∈ pool D h (history z B lab p) := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j _ a ha
  have h : a ∈ active h d (depth (atDepth p j)).val := by rwa [depth_atDepth]
  simp only [history,blockLab,dite_eq_left h]
  exact (ok _ _).trans (adj_iff B p j a ha)

/-- Descent is valid even when labels of different vertices coincide. -/
theorem descent (hq : 0 < q)
    (good : ∀ i e, ∃ r, (part D i e (B i r)).card * choices h d i.val ≤
      2 * (pool D i.val e).card)
    (ok : ∀ x y, D (lab x) (lab y) = true ↔ (graph B).Adj x y) :
    weight h d h ≤ Fintype.card L * 2^h := by
  let z := lab (.inl (fun _ => ⟨0,hq⟩))
  have aux (n : ℕ) (hn : n ≤ h) :
      ∃ p : Path h q, (pool D n (history z B lab p)).card * weight h d n ≤
        Fintype.card L * 2^n := by
    induction n with
    | zero =>
      refine ⟨fun _ => ⟨0,hq⟩, ?_⟩
      simp only [weight,range_zero,prod_empty,pow_zero,mul_one]
      exact card_le_univ _
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      let i : Fin h := ⟨n, hn⟩
      obtain ⟨r, hr⟩ := good i (history z B lab p)
      refine ⟨Function.update p i r, ?_⟩
      rw [weight_succ, mul_comm (weight h d n), ← mul_assoc]
      have hh := (Nat.mul_le_mul_right _ (card_le_card (shrink D z B lab p i r))).trans hr
      apply (Nat.mul_le_mul_right (weight h d n) hh).trans
      rw [mul_assoc, pow_succ, ← mul_assoc (Fintype.card L), mul_comm 2]
      exact Nat.mul_le_mul_right _ hp
  obtain ⟨p,hp⟩ := aux h le_rfl
  have hne := card_pos.mpr (show (pool D h (history z B lab p)).Nonempty from
    ⟨_, survive D z B lab ok p⟩)
  exact (Nat.le_mul_of_pos_left _ hne).trans hp

/-- Finite form of the lower bound. The graph is fixed before the labelling. -/
theorem obstruction (hq : 0 < q) (he : Fintype.card (State L h d) < 2^q) :
    ∃ B : Table h q d, Legal B ∧ ∀ lab : Vertex h q d → L,
      (∀ x y, D (lab x) (lab y) = true ↔ (graph B).Adj x y) →
      weight h d h ≤ Fintype.card L * 2^h := by
  obtain ⟨B,hB,good⟩ := selection D he
  exact ⟨B, hB, fun lab => descent D B lab hq good⟩

end TW.Witness
