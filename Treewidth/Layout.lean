module

public import Treewidth.Frontier

/-!
# Intervals for the separator vertices

A node receives as many positions as there are separator vertices in its
subtree. Each vertex introduced there gets the node's interval, its height,
and a local index. The earlier neighbours of x and all earlier vertices in
a common frontier bag with x belong to one set of size at most 10(k+1).
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a B m n o : ℕ} {D L R : Region V}
  {C X Y : Finset V} {F J : Finset (Region V)}

/-- Adjacency after completing each frontier boundary to a clique. -/
def Touch (G : SimpleGraph V) (F : Finset (Region V)) (x y : V) :=
  G.Adj x y ∨ ∃ Q ∈ F, x ∈ Q.bd ∧ y ∈ Q.bd

structure Mark (V : Type) where
  start : ℕ
  len : ℕ
  lev : ℕ
  num : ℕ
  near : Finset V

def ValidMark (G : SimpleGraph V) (a : ℕ) (D : Region V) (X : Finset V)
    (F : Finset (Region V)) (o : ℕ) (f : V → Mark V) (x : V) : Prop :=
  o ≤ (f x).start ∧ 0 < (f x).len ∧ (f x).start + (f x).len ≤ o + X.card ∧
  (f x).lev ≤ height (D.mass a) ∧ (f x).num < a ∧ (f x).near.card ≤ 10*a ∧
  (∀ y ∈ X, (f x).lev = (f y).lev → (f x).num = (f y).num →
    (f x).start < (f y).start + (f y).len →
    (f y).start < (f x).start + (f x).len → x = y) ∧
  (∀ y ∈ D.bd, Touch G F x y → y ∈ (f x).near) ∧
  (∀ y ∈ X, Touch G F x y → (f x).lev ≤ (f y).lev →
    y ∈ (f x).near ∧ (f y).start ≤ (f x).start ∧
    (f x).start < (f y).start + (f y).len)

def Layout (G : SimpleGraph V) (a : ℕ) (D : Region V) (X : Finset V)
    (F : Finset (Region V)) (o : ℕ) (f : V → Mark V) :=
  ∀ x ∈ X, ValidMark G a D X F o f x

variable {f g : V → Mark V}

theorem Layout.congr (h : Layout G a D X F o f) (he : ∀ x ∈ X, f x = g x) :
    Layout G a D X F o g := by
  intro x hx
  obtain ⟨h1,h2,h3,h4,h5,h6,hi,hb,ht⟩ := h x hx
  unfold ValidMark
  rw [← he x hx]
  refine ⟨h1,h2,h3,h4,h5,h6,?_,hb,?_⟩
  · intro y hy; rw [← he y hy]; exact hi y hy
  · intro y hy; rw [← he y hy]; exact ht y hy

theorem child_touch (s : Split G a D C L R) (hd : D.Good a)
    (l : Cut G a B L X F) (r : Cut G a B R Y J) {x y : V}
    (hx : x ∈ X) (hy : y ∈ D.inside ∪ D.bd) (ht : Touch G (F ∪ J) x y) :
    Touch G F x y ∧ y ∈ L.inside ∪ L.bd := by
  rcases ht with he | ⟨Q,hQ,hxq,hyq⟩
  · exact ⟨Or.inl he,s.left.cover x (l.sub hx) y hy he⟩
  rcases mem_union.mp hQ with hQ|hQ
  · exact ⟨Or.inr ⟨Q,hQ,hxq,hyq⟩,union_subset_union l.sub (Subset.refl _) ((l.below Q hQ).back hyq)⟩
  exfalso
  rcases mem_union.mp ((r.below Q hQ).back hxq) with h|h
  · exact disjoint_left.mp s.lr (l.sub hx) (r.sub h)
  rcases mem_union.mp (s.right.back h) with h|h
  · exact disjoint_left.mp hd.1 (s.lsub (l.sub hx)) h
  · exact disjoint_left.mp s.dis h (mem_union_left _ (l.sub hx))

theorem Split.swap (s : Split G a D C L R) : Split G a D C R L := by
  exact ⟨s.size,by rw [union_comm R.inside]; exact s.eq,by rw [union_comm]; exact s.dis,
    s.lr.symm,s.right,s.left,by rw [add_comm]; exact s.total⟩

/-- All marks of a son remain valid when the rows are concatenated. -/
theorem valid_son {u v : ℕ} (s : Split G a D C L R) (hd : D.Good a)
    (l : Cut G a B L X F) (r : Cut G a B R Y J)
    (hl : Layout G a L X F u f) (hr : Layout G a R Y J v f)
    (hpos : o ≤ u) (hend : u + X.card ≤ o + (C ∪ (X ∪ Y)).card)
    (hsep : u + X.card ≤ v ∨ v + Y.card ≤ u)
    (hs : height (L.mass a) < height (D.mass a))
    (hroot : ∀ y ∈ C, (f y).lev = height (D.mass a) ∧ (f y).start = o ∧
      (f y).len = (C ∪ (X ∪ Y)).card)
    {x : V} (hx : x ∈ X) :
    ValidMark G a D (C ∪ (X ∪ Y)) (F ∪ J) o f x := by
  obtain ⟨h1,h2,h3,h4,h5,h6,hi,hb,ht⟩ := hl x hx
  refine ⟨by omega,h2,by omega,by omega,h5,h6,?_,?_,?_⟩
  · intro y hy he hn hx' hy'
    rcases mem_union.mp hy with hy|hy
    · have := (hroot y hy).1; omega
    rcases mem_union.mp hy with hy|hy
    · exact hi y hy he hn hx' hy'
    have h := hr y hy
    obtain ⟨hy1,_,hy3,_⟩ := h
    omega
  · intro y hy he
    obtain ⟨he',h⟩ := child_touch s hd l r hx (mem_union_right _ hy) he
    exact hb y ((mem_union.mp h).resolve_left fun h' => disjoint_left.mp hd.1 (s.lsub h') hy) he'
  · intro y hy he hlev
    have hc := (Cut.join hd s l r).sub hy
    obtain ⟨he',h⟩ := child_touch s hd l r hx (mem_union_left _ hc) he
    rcases mem_union.mp hy with hy|hy
    · have hnot : y ∉ L.inside := fun hh =>
        disjoint_left.mp s.dis hy (mem_union_left _ hh)
      obtain ⟨_,hstart,hlen⟩ := hroot y hy
      exact ⟨hb y ((mem_union.mp h).resolve_left hnot) he',by omega,by omega⟩
    rcases mem_union.mp hy with hy|hy
    · exact ht y hy he' hlev
    exfalso
    rcases mem_union.mp h with hh|hh
    · exact disjoint_left.mp s.lr hh (r.sub hy)
    rcases mem_union.mp (s.left.back hh) with hh|hh
    · exact disjoint_left.mp hd.1 hc hh
    · exact disjoint_left.mp s.dis hh (mem_union_right _ (r.sub hy))

/-- Index the elements of a finite set starting at zero. -/
noncomputable def number (S : Finset V) (x : V) : ℕ :=
  if h : x ∈ S then (Fintype.equivFin ↥S ⟨x,h⟩).val else 0

theorem number_lt {x : V} (hx : x ∈ X) : number X x < X.card := by
  rw [number, dite_eq_left hx, ← Fintype.card_coe]
  exact Fin.isLt _

theorem number_inj {x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (h : number X x = number X y) : x = y := by
  rw [number,number,dite_eq_left hx,dite_eq_left hy] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥X).injective (Fin.ext h))

theorem History.layout (H : History G a B D X F m) (hB : 0 < B) (o : ℕ) :
    ∃ f, Layout G a D X F o f := by
  induction H generalizing o with
  | tip hd hs => exact ⟨fun _ => ⟨0,0,0,0,∅⟩,by simp [Layout]⟩
  | @join D L R C X Y F J m n hd big s l r ihl ihr =>
    let T := C ∪ (X ∪ Y)
    have hxy := s.lr.mono l.cut.sub r.cut.sub
    have hc := s.dis.mono_right (union_subset_union l.cut.sub r.cut.sub)
    have ht : T.card = C.card + (X.card + Y.card) := by
      unfold T; rw [card_union_of_disjoint hc,card_union_of_disjoint hxy]
    have hp : 0 < D.mass a := by have := (D.mass_bounds a).1; omega
    have hL := height_drop hp s.left.small
    have hR := height_drop hp s.right.small
    obtain ⟨fl,hfl⟩ := ihl o
    obtain ⟨fr,hfr⟩ := ihr (o+X.card)
    let f : V → Mark V := fun x => if x ∈ C then
        ⟨o,T.card,height (D.mass a),number C x,D.bd ∪ C⟩
      else if x ∈ X then fl x else fr x
    have hl : Layout G a L X F o f := hfl.congr (by
      intro x hx
      have hn := disjoint_right.mp hc (mem_union_left Y hx)
      simp [f,hn,hx])
    have hr : Layout G a R Y J (o+X.card) f := hfr.congr (by
      intro x hx
      have hn := disjoint_right.mp hc (mem_union_right X hx)
      have hh := disjoint_right.mp hxy hx
      simp [f,hn,hh])
    have root (x) (hx : x ∈ C) : (f x).lev = height (D.mass a) ∧
        (f x).start = o ∧ (f x).len = T.card := by simp [f,hx]
    have root_of {y} (hy : y ∈ T) (he : height (D.mass a) ≤ (f y).lev) : y ∈ C := by
      rcases mem_union.mp hy with hy|hy
      · exact hy
      rcases mem_union.mp hy with hy|hy
      · have := (hl y hy).2.2.2.1; omega
      · have := (hr y hy).2.2.2.1; omega
    refine ⟨f,?_⟩
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have hpos := card_pos.mpr (show T.Nonempty from ⟨x,mem_union_left _ hx⟩)
      have hbd : (D.bd ∪ C).card ≤ 10*a := by
        have := card_union_le D.bd C
        have := hd.2
        have := s.size
        omega
      have he : f x = ⟨o,T.card,height (D.mass a),number C x,D.bd ∪ C⟩ := by simp [f,hx]
      unfold ValidMark
      rw [he]
      refine ⟨le_rfl,hpos,le_rfl,le_rfl,(number_lt hx).trans_le s.size,hbd,?_,?_,?_⟩
      · intro y hy hlv hnum _ _
        have hy' := root_of hy hlv.le
        exact number_inj hx hy' (by simpa [f,hy'] using hnum)
      · exact fun _ hy _ => mem_union_left _ hy
      · intro y hy _ hlv
        have hy' := root_of hy hlv
        exact ⟨mem_union_right _ hy',by simp [f,hy'],by simpa [f,hy'] using hpos⟩
    rcases mem_union.mp hx with hx|hx
    · refine valid_son s hd l.cut r.cut hl hr le_rfl ?_ (Or.inl le_rfl) hL root hx
      change o + X.card ≤ o + T.card
      omega
    · rw [union_comm X Y, union_comm F J]
      refine valid_son s.swap hd r.cut l.cut hr hl (by omega) ?_ (Or.inr le_rfl) hR ?_ hx
      · rw [union_comm Y X]
        change o + X.card + Y.card ≤ o + T.card
        omega
      · rw [union_comm Y X]
        exact root

end TW
