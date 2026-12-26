module

public import Treewidth.Witness

/-!
# Claim 3 by finite counting

Count q-tuples of choices in place of using a probability space. A bad
fibre has size strictly greater than 2/m of the pool, so the bad family
is empty when the pool is empty. This also handles m = 1.
-/

@[expose] public section

namespace TW.Witness
open Finset
open scoped Classical

variable {X Y L : Type} [Fintype X] [Fintype Y]

/-- Every state forbids at most half the patterns. One tuple of q patterns
has a permissible entry for each state. -/
theorem hit_all {q : ℕ} (hm : 0 < Fintype.card Y)
    (hx : Fintype.card X < 2^q) (bad : X → Finset Y)
    (hs : ∀ x, 2 * (bad x).card ≤ Fintype.card Y) :
    ∃ B : Fin q → Y, ∀ x, ∃ r, B r ∉ bad x := by
  let fail := fun x => Fintype.piFinset (fun _ : Fin q => bad x)
  have hfail (x) : 2^q * (fail x).card ≤ (Fintype.card Y)^q := by
    simpa [fail, Fintype.card_piFinset, mul_pow] using Nat.pow_le_pow_left (hs x) q
  have hc : (univ.biUnion fail).card < (univ : Finset (Fin q → Y)).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^q)
    calc
      _ ≤ 2^q * ∑ x, (fail x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x, 2^q * (fail x).card := mul_sum ..
      _ ≤ ∑ _ : X, (Fintype.card Y)^q := sum_le_sum (fun x _ => hfail x)
      _ = Fintype.card X * (Fintype.card Y)^q := by simp
      _ < 2^q * (Fintype.card Y)^q := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = _ := by simp
  obtain ⟨B, _, hB⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨B, fun x => ?_⟩
  by_contra! h
  exact hB (mem_biUnion.mpr ⟨x, mem_univ _, Fintype.mem_piFinset.mpr h⟩)

/-- At most half the alternatives have more than twice the average size. -/
theorem few_large (s : Finset L) (f : Y → Finset L)
    (hsub : ∀ y, f y ⊆ s)
    (hd : ∀ y z u, u ∈ f y → u ∈ f z → y = z) :
    2 * (univ.filter (fun y => 2 * s.card < (f y).card * Fintype.card Y)).card ≤
      Fintype.card Y := by
  let b := univ.filter (fun y => 2 * s.card < (f y).card * Fintype.card Y)
  change 2 * b.card ≤ _
  by_contra! h
  have hb : b.Nonempty := card_pos.mp (by omega)
  have hu : (b.biUnion f) ⊆ s := by
    intro u hu
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hu
    exact hsub y hy
  have hp : (b : Set Y).PairwiseDisjoint f := by
    intro y _ z _ hn
    exact disjoint_left.mpr (fun {u} hy hz => hn (hd y z u hy hz))
  have hl : s.card * Fintype.card Y < s.card * Fintype.card Y := calc
    _ ≤ s.card * (2 * b.card) := Nat.mul_le_mul_left _ h.le
    _ = ∑ _ ∈ b, 2 * s.card := by simp; ring
    _ < ∑ y ∈ b, (f y).card * Fintype.card Y :=
      sum_lt_sum_of_nonempty hb (fun _ hy => (mem_filter.mp hy).2)
    _ = (b.biUnion f).card * Fintype.card Y := by rw [card_biUnion hp, sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hu)
  exact lt_irrefl _ hl

variable {h q d : ℕ} [Fintype L]

abbrev Pattern (h d : ℕ) (i : Fin h) := ↥((active h d i.val).powersetCard d)

def choices (h d j : ℕ) := ((h-j)*d).choose d

theorem choices_pos (d : ℕ) (i : Fin h) : 0 < choices h d i.val :=
  Nat.choose_pos (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt i.isLt))

@[simp] theorem pattern_count (d : ℕ) (i : Fin h) :
    Fintype.card (Pattern h d i) = choices h d i.val := by
  simp only [Pattern,Fintype.card_coe,card_powersetCard,active_card,choices]

/-- A state records block labels and requested neighbourhoods along a path.
Entries outside a block and entries later than the current step are ignored. -/
abbrev State (L : Type) (h d : ℕ) :=
  Fin h → (Block h d → L) × Finset (Block h d)

variable (D : L → L → Bool)

/-- Matching the entire neighbourhood (including the nonedges) is essential. -/
def fits (i : Fin h) (s : L) (l : Block h d → L) (b : Finset (Block h d)) : Prop :=
  ∀ x ∈ active h d i.val, D s (l x) = true ↔ x ∈ b

omit [Fintype L] in
theorem unique_fit {i : Fin h} {s : L} {l : Block h d → L} {b b' : Pattern h d i}
    (hb : fits D i s l b.val) (hb' : fits D i s l b'.val) : b = b' := by
  apply Subtype.ext
  exact Subset.antisymm
    (fun x hx => let h := (mem_powersetCard.mp b.property).1 hx
                 (hb' _ h).mp ((hb _ h).mpr hx))
    (fun x hx => let h := (mem_powersetCard.mp b'.property).1 hx
                 (hb _ h).mp ((hb' _ h).mpr hx))

noncomputable def pool (i : ℕ) (e : State L h d) : Finset L :=
  univ.filter fun s => ∀ j : Fin h, j.val < i → fits D j s (e j).1 (e j).2

noncomputable def part (i : Fin h) (e : State L h d) (b : Finset (Block h d)) : Finset L :=
  (pool D i.val e).filter fun s => fits D i s (e i).1 b

/-- Claim 3, simultaneously at every node at a given depth. -/
theorem selection (he : Fintype.card (State L h d) < 2^q) :
    ∃ B : Table h q d, Legal B ∧ ∀ i e, ∃ r,
      (part D i e (B i r)).card * choices h d i.val ≤ 2 * (pool D i.val e).card := by
  suffices hh : ∀ i : Fin h, ∃ b : Fin q → Pattern h d i, ∀ e, ∃ r,
      (part D i e (b r).val).card * choices h d i.val ≤ 2 * (pool D i.val e).card by
    exact ⟨fun i r => ((hh i).choose r).val,
      fun i r => mem_powersetCard.mp ((hh i).choose r).property,
      fun i => (hh i).choose_spec⟩
  intro i
  let f (e : State L h d) (b : Pattern h d i) := part D i e b.val
  let bad (e : State L h d) := univ.filter fun b =>
    2 * (pool D i.val e).card < (f e b).card * Fintype.card (Pattern h d i)
  have hs (e) : 2 * (bad e).card ≤ Fintype.card (Pattern h d i) :=
    few_large (pool D i.val e) (f e) (fun b => filter_subset _ _)
      (fun y z u hy hz => unique_fit D (l := (e i).1) (s := u) (b := y) (b' := z)
        (mem_filter.mp hy).2 (mem_filter.mp hz).2)
  have hm : 0 < Fintype.card (Pattern h d i) := by rw [pattern_count]; exact choices_pos _ _
  obtain ⟨B,hB⟩ := hit_all hm he bad hs
  refine ⟨B,fun e => ?_⟩
  obtain ⟨r, hr⟩ := hB e
  refine ⟨r,le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
  rw [pattern_count]
  exact h

end TW.Witness
