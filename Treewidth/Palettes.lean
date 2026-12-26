module

public import Treewidth.Packing

/-!
# Finite palettes

A palette is just a finite set of possible values. The encoder can use
the index in a palette fixed before seeing the input graph.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {A B C : Type} {s : Finset A} {m n : ℕ}

theorem union_bound [DecidableEq B] {f : A → Finset B}
    (hs : s.card ≤ m) (hf : ∀ a ∈ s, (f a).card ≤ n) :
    (s.biUnion f).card ≤ m*n :=
  card_biUnion_le.trans ((sum_le_card_nsmul s _ _ hf).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hs))

noncomputable def tables (s : Finset A) (f : A → Finset B) (d : B) : Finset (A → B) :=
  (Fintype.piFinset (fun i : ↥s => f i.val)).image fun g a =>
    if h : a ∈ s then g ⟨a,h⟩ else d

theorem mem_tables {d : B} {f : A → Finset B} {g : A → B}
    (h : ∀ x ∈ s, g x ∈ f x) (h' : ∀ x ∉ s, g x = d) : g ∈ tables s f d := by
  refine mem_image.mpr ⟨fun i => g i.val,Fintype.mem_piFinset.mpr
    (fun i => h _ i.property),?_⟩
  funext x
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx,h' x hx]

theorem card_tables {d : B} {f : A → Finset B} (h : ∀ x ∈ s, (f x).card ≤ n) :
    (tables s f d).card ≤ n^s.card := by
  unfold tables
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  simpa using prod_le_prod (s:=univ) (f:=fun i : ↥s => (f i.val).card)
    (g:=fun _ => n) (fun i _ => h _ i.property)

noncomputable def smallSets (s : Finset A) (n : ℕ) : Finset (Finset A) :=
  s.powerset.filter fun t => t.card ≤ n

theorem mem_smallSets {t : Finset A} :
    t ∈ smallSets s n ↔ t ⊆ s ∧ t.card ≤ n := by simp [smallSets]

/-- Pad an injection on the small set with fresh elements and erase the padding. -/
theorem card_smallSets [DecidableEq A] (s : Finset A) (n : ℕ) :
    (smallSets s n).card ≤ (s.card+n)^n := by
  let T := ((s.disjSum (range n)).powersetCard n)
  have hc : T.card ≤ (s.card+n)^n := by
    unfold T
    rw [card_powersetCard,card_disjSum,card_range]
    exact Nat.choose_le_pow ..
  let left := fun r : Finset (A ⊕ ℕ) => s.filter fun x => Sum.inl x ∈ r
  refine le_trans (card_le_card ?_) (card_image_le.trans hc : (T.image left).card ≤ _)
  intro x hx
  obtain ⟨hs,hx⟩ := mem_smallSets.mp hx
  refine mem_image.mpr ⟨x.disjSum (range (n-x.card)), mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · rintro (a | i) ha
    · simpa using hs (by simpa using ha)
    · simp at ha ⊢
      omega
  · rw [card_disjSum,card_range]; omega
  · ext a
    simp [left]; exact fun h => hs h

/-- A fixed decoder for arbitrary finite palettes. -/
noncomputable def unpack (s : Finset A) (d : A) (i : ℕ) : A :=
  if h : ∃ x ∈ s, number s x = i then h.choose else d

theorem unpack_number {x : A} (h : x ∈ s) (d : A) :
    unpack s d (number s x) = x := by
  have he : ∃ y ∈ s, number s y = number s x := ⟨x,h,rfl⟩
  rw [unpack,dite_eq_left he]
  exact number_inj he.choose_spec.1 h he.choose_spec.2

end TW
