module

public import Treewidth.Witness

/-!
# Simultaneous selection by finite counting

A deterministic union bound on all q-tuples is enough. In particular,
strictly oversized fibres define the bad set, which is empty if the pool
of candidate labels is empty.
-/

@[expose] public section

namespace TW.Witness
open Finset
open scoped Classical

variable {X Y L : Type} [Fintype X] [Fintype Y]

/-- Every state forbids at most half of the patterns. A single list of q
patterns has a permissible entry for each state. -/
theorem hit_all {q a : ℕ} (ha : 0 < a) (hm : 2*a ≤ Fintype.card Y)
    (hx : Fintype.card X < 2^q) (bad : X → Finset Y)
    (hs : ∀ x, (bad x).card ≤ a) :
    ∃ B : Fin q → Y, ∀ x, ∃ r, B r ∉ bad x := by
  let fail := fun x => Fintype.piFinset (fun _ : Fin q => bad x)
  have hfail (x) : (fail x).card ≤ a^q := by
    simpa [fail, Fintype.card_piFinset] using Nat.pow_le_pow_left (hs x) q
  have hc : (univ.biUnion fail).card < (univ : Finset (Fin q → Y)).card := by
    calc
      _ ≤ ∑ x, (fail x).card := card_biUnion_le
      _ ≤ ∑ _ : X, a^q := sum_le_sum (fun x _ => hfail x)
      _ = Fintype.card X * a^q := by simp
      _ < 2^q * a^q := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = (2 * a)^q := (mul_pow ..).symm
      _ ≤ (Fintype.card Y)^q := Nat.pow_le_pow_left hm _
      _ = _ := by simp
  obtain ⟨B, _, hB⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨B, fun x => ?_⟩
  by_contra! h
  exact hB (mem_biUnion.mpr ⟨x, mem_univ _, Fintype.mem_piFinset.mpr h⟩)

/-- The disjoint alternatives with more than a 1/a share number at most a. -/
theorem few_large (s : Finset L) (f : Y → Finset L)
    (hsub : ∀ y, f y ⊆ s)
    (hd : ∀ y z u, u ∈ f y → u ∈ f z → y = z) (a : ℕ) :
    (univ.filter (fun y => s.card < (f y).card * a)).card ≤ a := by
  let b := univ.filter (fun y => s.card < (f y).card * a)
  change b.card ≤ a
  by_contra! h
  have hb : b.Nonempty := card_pos.mp (by omega)
  have hu : (b.biUnion f) ⊆ s := by
    intro u hu
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hu
    exact hsub y hy
  have hp : (b : Set Y).PairwiseDisjoint f := by
    intro y _ z _ hn
    exact disjoint_left.mpr (fun {u} hy hz => hn (hd y z u hy hz))
  have hl : s.card * a < s.card * a := calc
    _ ≤ b.card * s.card := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h.le
    _ = ∑ _ ∈ b, s.card := by simp
    _ < ∑ y ∈ b, (f y).card * a :=
      sum_lt_sum_of_nonempty hb (fun _ hy => (mem_filter.mp hy).2)
    _ = (b.biUnion f).card * a := by rw [card_biUnion hp, sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hu)
  exact lt_irrefl _ hl

variable {h q d t : ℕ} [Fintype L]

/-- A state records block labels and requested neighbourhoods along a path. -/
abbrev State (L : Type) (h d t : ℕ) :=
  Fin h → (Block d t → L) × Pattern d t

variable (D : L → L → Bool)

/-- Matching the entire neighbourhood (including the nonedges) is essential. -/
def fits (s : L) (l : Block d t → L) (b : Pattern d t) : Prop :=
  ∀ x, D s (l x) = true ↔ b x.1 = x.2

omit [Fintype L] in
theorem unique_fit {s : L} {l : Block d t → L} {b b' : Pattern d t}
    (hb : fits D s l b) (hb' : fits D s l b') : b = b' := by
  funext j
  exact (hb (j,b' j)).mp ((hb' (j,b' j)).mpr rfl)

noncomputable def pool (i : ℕ) (e : State L h d t) : Finset L :=
  univ.filter fun s => ∀ j : Fin h, j.val < i → fits D s (e j).1 (e j).2

noncomputable def part (i : Fin h) (e : State L h d t) (b : Pattern d t) : Finset L :=
  (pool D i.val e).filter fun s => fits D s (e i).1 b

/-- Claim 3, simultaneously at every node at a given depth. -/
theorem selection {a : ℕ} (ha : 0 < a) (hm : 2*a ≤ t^d)
    (he : Fintype.card (State L h d t) < 2^q) :
    ∃ B : Table h q d t, ∀ i e, ∃ r,
      (part D i e (B i r)).card * a ≤ (pool D i.val e).card := by
  suffices hh : ∀ i : Fin h, ∃ b : Fin q → Pattern d t, ∀ e, ∃ r,
      (part D i e (b r)).card * a ≤ (pool D i.val e).card by
    exact ⟨fun i => (hh i).choose, fun i => (hh i).choose_spec⟩
  intro i
  have hm' : 2*a ≤ Fintype.card (Pattern d t) := by simpa [Pattern] using hm
  let bad (e : State L h d t) := univ.filter fun b =>
    (pool D i.val e).card < (part D i e b).card * a
  have hs (e) : (bad e).card ≤ a :=
    few_large (pool D i.val e) (part D i e) (fun b => filter_subset (fun s => fits D s (e i).1 b) (pool D i.val e))
      (fun y z u hy hz => unique_fit D (l := (e i).1) (s := u) (b := y) (b' := z) (mem_filter.mp hy).2 (mem_filter.mp hz).2) a
  obtain ⟨B, hB⟩ := hit_all (X := State L h d t) (Y := Pattern d t) ha hm' he bad hs
  refine ⟨B, ?_⟩
  intro e
  obtain ⟨r, hr⟩ := hB e
  exact ⟨r, le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

end TW.Witness
