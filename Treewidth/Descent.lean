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

variable {h q d t : ℕ} {L : Type}

def history (B : Table h q d t) (lab : Vertex h q d t → L)
    (p : Path h q) : State L h d t :=
  fun i => (fun x => lab (.inr (atDepth p i, x)), B i (p i))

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

variable [Fintype L] (D : L → L → Bool) (B : Table h q d t)
  (lab : Vertex h q d t → L)

theorem shrink (p : Path h q) (i : Fin h) (r : Fin q) :
    pool D (i.val+1) (history B lab (Function.update p i r)) ⊆
      part D i (history B lab p) (B i r) := by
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
    (p : Path h q) : lab (.inl p) ∈ pool D h (history B lab p) := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j _ a
  exact (ok _ _).trans (adj_iff B p j a)

/-- Descent is valid even when labels of different vertices coincide. -/
theorem descent {a : ℕ} (hq : 0 < q)
    (good : ∀ i e, ∃ r, (part D i e (B i r)).card * a ≤ (pool D i.val e).card)
    (ok : ∀ x y, D (lab x) (lab y) = true ↔ (graph B).Adj x y) :
    a^h ≤ Fintype.card L := by
  have aux (n : ℕ) (hn : n ≤ h) :
      ∃ p : Path h q, (pool D n (history B lab p)).card * a^n ≤ Fintype.card L := by
    induction n with
    | zero =>
      refine ⟨fun _ => ⟨0,hq⟩, ?_⟩
      rw [pow_zero, mul_one]
      exact card_le_univ _
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      let i : Fin h := ⟨n, hn⟩
      obtain ⟨r, hr⟩ := good i (history B lab p)
      refine ⟨Function.update p i r, ?_⟩
      rw [pow_succ', ← mul_assoc]
      exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right a
        (card_le_card (shrink D B lab p i r))).trans hr)).trans hp
  obtain ⟨p,hp⟩ := aux h le_rfl
  have hne := card_pos.mpr (show (pool D h (history B lab p)).Nonempty from
    ⟨_, survive D B lab ok p⟩)
  exact (Nat.le_mul_of_pos_left _ hne).trans hp

/-- Finite form of the lower bound. The graph is fixed before the labelling. -/
theorem obstruction {a : ℕ} (hq : 0 < q) (ha : 0 < a) (hm : 2*a ≤ t^d)
    (he : Fintype.card (State L h d t) < 2^q) :
    ∃ B : Table h q d t, ∀ lab : Vertex h q d t → L,
      (∀ x y, D (lab x) (lab y) = true ↔ (graph B).Adj x y) →
      a^h ≤ Fintype.card L := by
  obtain ⟨B,hB⟩ := selection D ha hm he
  exact ⟨B, fun lab => descent D B lab hq hB⟩

end TW.Witness
