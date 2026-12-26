module

public import Treewidth.Separator

/-!
# Regions and binary cuts

The two sets of a region are its internal vertices and its active external
vertices. We balance the former unless there are more than 8(k+1) of the
latter. In that case balancing the latter brings their number back down.
A weighted size decreases by a factor at most 7/8 in both cases.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type}

/-- An internal set and an external boundary. -/
structure Region (V : Type) where
  inside : Finset V
  bd : Finset V

namespace Region

variable (D : Region V) (a : ℕ)

def Good := Disjoint D.inside D.bd ∧ D.bd.card ≤ 9*a

def mass := D.inside.card * (if D.bd.card ≤ 8*a then 7 else 8)

theorem mass_bounds : 7*D.inside.card ≤ D.mass a ∧ D.mass a ≤ 8*D.inside.card := by
  unfold mass
  split <;> omega

end Region

/-- Conditions inherited by one son of a split. -/
structure Son (G : SimpleGraph V) (a : ℕ) (D : Region V) (C : Finset V)
    (L : Region V) : Prop where
  good : L.Good a
  back : L.bd ⊆ D.bd ∪ C
  cover : ∀ x ∈ L.inside, ∀ y ∈ D.inside ∪ D.bd,
    G.Adj x y → y ∈ L.inside ∪ L.bd
  small : 8 * L.mass a ≤ 7 * D.mass a

/-- Disjoint decomposition into a separator C and two regions. -/
structure Split (G : SimpleGraph V) (a : ℕ) (D : Region V)
    (C : Finset V) (L R : Region V) : Prop where
  size : C.card ≤ a
  eq : D.inside = C ∪ (L.inside ∪ R.inside)
  dis : Disjoint C (L.inside ∪ R.inside)
  lr : Disjoint L.inside R.inside
  left : Son G a D C L
  right : Son G a D C R
  total : L.mass a + R.mass a ≤ 8 * D.inside.card

variable {G : SimpleGraph V} {k a : ℕ} {D L R : Region V} {C : Finset V}

/-- Build the two sons. The parent's marked boundary vertices can be inherited
by both. Every internal vertex in the separator also belongs to both boundaries. -/
theorem split_exists (hg : Width G k) (D : Region V) (hd : D.Good (k+1)) :
    ∃ C L R, Split G (k+1) D C L R ∧
      (L.inside.card + R.inside.card ≤ D.inside.card) := by
  let a := k+1
  let W := if D.bd.card ≤ 8*a then D.inside else D.bd
  obtain ⟨Z,red,hz,hsep,hred,hblue⟩ := separate hg W
  let C := D.inside ∩ Z
  let son (p : V → Prop) [DecidablePred p] : Region V :=
    ⟨(D.inside \ Z).filter p, ((D.bd \ Z).filter p) ∪ ((D.bd ∪ D.inside) ∩ Z)⟩
  have one (p : V → Prop) [DecidablePred p]
      (hs : ∀ x y, G.Adj x y → x ∉ Z → y ∉ Z → (p x ↔ p y))
      (hsz : 4*((W \ Z).filter p).card ≤ 3*W.card) :
      Son G a D C (son p) := by
    have hc : (son p).bd.card ≤ ((D.bd \ Z).filter p).card + a :=
      (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_le_card inter_subset_right).trans hz) _)
    have h1 : (son p).inside.card ≤ D.inside.card :=
      (card_filter_le _ _).trans (card_le_card sdiff_subset)
    have h2 : ((D.bd \ Z).filter p).card ≤ D.bd.card :=
      (card_filter_le _ _).trans (card_le_card sdiff_subset)
    have hb : (son p).bd.card ≤ 9*a ∧ 8*(son p).mass a ≤ 7*D.mass a := by
      unfold W at hsz
      unfold Region.mass
      have hh : D.bd.card ≤ 9*a := hd.2
      by_cases hw : D.bd.card ≤ 8*a
      · rw [ite_eq_left hw] at hsz ⊢
        have hi : 4*(son p).inside.card ≤ 3*D.inside.card := hsz
        split <;> omega
      · rw [ite_eq_right hw] at hsz ⊢
        rw [ite_eq_left (show (son p).bd.card ≤ 8*a by omega)]
        omega
    refine ⟨⟨?_,hb.1⟩,?_,?_,hb.2⟩
    · apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨⟨hi,hz⟩,_⟩ := (show (x ∈ D.inside ∧ x ∉ Z) ∧ p x by
        simpa [son] using hx)
      rcases mem_union.mp hy with h | h
      · exact disjoint_left.mp hd.1 hi (mem_sdiff.mp (mem_filter.mp h).1).1
      · exact hz (mem_inter.mp h).2
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ (mem_sdiff.mp (mem_filter.mp h).1).1
      · obtain ⟨h,hz⟩ := mem_inter.mp h
        rcases mem_union.mp h with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_inter.mpr ⟨h,hz⟩)
    · intro x hx y hy he
      obtain ⟨hx',hp⟩ := mem_filter.mp hx
      by_cases hyz : y ∈ Z
      · exact mem_union_right _ (mem_union_right _
          (mem_inter.mpr ⟨by rwa [union_comm],hyz⟩))
      have py := (hs x y he (mem_sdiff.mp hx').2 hyz).mp hp
      rcases mem_union.mp hy with hi | hb
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hyz⟩,py⟩)
      · exact mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hyz⟩,py⟩))
  let L := son red
  let R := son (fun x => ¬ red x)
  have he : L.inside ∪ R.inside = D.inside \ Z := by
    ext x
    simp only [L,R,son,mem_union,mem_filter]
    tauto
  have hlr : Disjoint L.inside R.inside := disjoint_left.mpr fun _ hl hr =>
    (mem_filter.mp hr).2 (mem_filter.mp hl).2
  have hsum : L.inside.card + R.inside.card ≤ D.inside.card := by
    rw [← card_union_of_disjoint hlr,he]
    exact card_le_card sdiff_subset
  refine ⟨C,L,R,⟨(card_le_card inter_subset_right).trans hz,?_,?_,hlr,
    one red hsep hred,one (fun x => ¬ red x) (fun x y h hx hy => not_congr (hsep x y h hx hy)) hblue,
    ?_⟩,hsum⟩
  · rw [he]
    ext x
    simp only [C,mem_union,mem_inter,mem_sdiff]
    tauto
  · rw [he]
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  · have hL := (L.mass_bounds a).2
    have hR := (R.mass_bounds a).2
    change L.mass a + R.mass a ≤ _
    omega

end TW
