module

public import Treewidth.Names

/-!
# Ordering the boundary of each child

Inherited vertices precede the new ones. In the word we replace inherited
vertices by blanks, just like unused positions. The index of a new letter
is thus its actual boundary position.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b e B m : ℕ} {D : Region V}
  {X : Finset V} {F : Finset (Region V)} {f : V → Mark V}

noncomputable def dictionary (G : SimpleGraph V) (X : Finset V)
    (F : Finset (Region V)) (f : V → Mark V) (k : Key) :=
  if h : ∃ x ∈ X, Name.make (f x) = k then localKeys G X F f h.choose else {none}

theorem dict_at (h : Layout G a D X F 0 f) {x : V} (hx : x ∈ X) :
    dictionary G X F f (Name.make (f x)) = localKeys G X F f x := by
  have he : ∃ y ∈ X, Name.make (f y) = Name.make (f x) := ⟨x,hx,rfl⟩
  rw [dictionary,dite_eq_left he,name_inj h he.choose_spec.1 hx he.choose_spec.2]

theorem blank_mem (G : SimpleGraph V) (X : Finset V) (F : Finset (Region V))
    (f : V → Mark V) (k) : none ∈ dictionary G X F f k := by
  unfold dictionary; split <;> simp [localKeys]

theorem make_words (H : Cut G a B D X F) (L : Layout G a D X F 0 f)
    (hb : 10*a+2 ≤ b) (hs : D.inside.card ≤ 2^e) :
    ∃ (p : Region V → V → Fin b) (w : Region V → Word b),
      (∀ Q ∈ F, Ports Q.bd (p Q)) ∧
      Word.Family F w (allKeys a e) (dictionary G X F f) ∧
      ∀ Q ∈ F, ∀ x ∈ X, ∀ j, w Q j = Name.make (f x) ↔ x ∈ Q.bd ∧ p Q x = j := by
  let score := fun x => if x ∈ X then (f x).lev else height (D.mass a)+1
  have order (Q : Region V) : ∃ p : V → Fin b, Q ∈ F →
      Ports Q.bd p ∧ (∀ x ∈ Q.bd, ∀ y ∈ Q.bd, p x ≤ p y → score y ≤ score x) ∧
      (∀ x ∈ Q.bd, ∀ i ≥ p x, ∃ y ∈ Q.bd, p y = i) := by
    by_cases h : Q ∈ F
    · have hq := (H.below Q h).good.2
      obtain ⟨p,hp⟩ := sorted_ports Q.bd score (b:=b) (by omega) (by omega)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => ⟨0,by omega⟩,fun hh => False.elim (h hh)⟩
  let p := fun Q => (order Q).choose
  let w := fun Q j => if h : ∃ x ∈ X, x ∈ Q.bd ∧ p Q x = j then
    Name.make (f h.choose) else none
  have hp Q hq : Ports Q.bd (p Q) := ((order Q).choose_spec hq).1
  have iff' (Q) (hq : Q ∈ F) (x) (hx : x ∈ X) (j) :
      w Q j = Name.make (f x) ↔ x ∈ Q.bd ∧ p Q x = j := by
    unfold w
    split
    · rename_i h
      obtain ⟨hy,hb',he⟩ := h.choose_spec
      constructor
      · intro hh
        rw [← name_inj L hy hx hh]; exact ⟨hb',he⟩
      · rintro ⟨hx',he'⟩
        have : h.choose = x := hp Q hq hb' hx' (he.trans he'.symm)
        rw [this]
    · rename_i h
      exact iff_of_false (by simp [Name.make]) (fun he => h ⟨x,hx,he⟩)
  have pick (Q) (i) (hi : w Q i ≠ none) :
      ∃ x ∈ X, x ∈ Q.bd ∧ p Q x = i ∧ w Q i = Name.make (f x) := by
    unfold w at *
    split
    · rename_i h
      exact ⟨_,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2,rfl⟩
    · rename_i h; exact False.elim (hi (dite_eq_right h))
  refine ⟨p,w,hp,⟨?_,?_,?_⟩,iff'⟩
  · intro Q hQ i
    by_cases hw : w Q i = none
    · rw [hw]
      exact mem_biUnion.mpr ⟨0,mem_range.mpr (by positivity),mem_insert_self _ _⟩
    obtain ⟨x,hx,_,_,he⟩ := pick _ _ hw
    have hc := (card_le_card H.sub).trans hs
    have h1 := (L x hx).2.1
    have h2 := (L x hx).2.2.1
    rw [he]
    exact mem_biUnion.mpr ⟨(f x).start,mem_range.mpr (by omega),
      local_sub L hs H.sub hx (mem_insert_of_mem (mem_insert_self _ _))⟩
  · intro Q hQ j i hij
    by_cases hi : w Q i = none
    · rw [hi]; exact blank_mem .. 
    obtain ⟨x,hx,hb',he,hw⟩ := pick _ _ hi
    have hpi : p Q x ≤ j := he.trans_le hij
    obtain ⟨y,hy,hy'⟩ := ((order Q).choose_spec hQ).2.2 x hb' j hpi
    have hscore : score y ≤ score x :=
      ((order Q).choose_spec hQ).2.1 x hb' y hy (hpi.trans hy'.ge)
    have hlev := (L x hx).2.2.2.1
    have hyx : y ∈ X := by
      by_contra hn
      simp only [score,ite_eq_right hn,ite_eq_left hx] at hscore
      omega
    simp only [score,ite_eq_left hyx,ite_eq_left hx] at hscore
    rw [hw,(iff' Q hQ y hyx j).mpr ⟨hy,hy'⟩,dict_at L hyx]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,Or.inr ⟨Q,hQ,hy,hb'⟩,hscore⟩,rfl⟩))
  · intro k
    unfold dictionary
    split
    · rename_i he; exact (local_card L he.choose_spec.1).trans hb
    · rw [card_singleton]; omega

noncomputable def friends (G : SimpleGraph V) (X : Finset V) (f : V → Mark V) (x : V) :=
  (X.filter fun y => G.Adj x y ∧ (f x).lev ≤ (f y).lev).image fun y => Name.make (f y)

theorem friends_sub (G : SimpleGraph V) (X : Finset V) (F : Finset (Region V))
    (f : V → Mark V) (x : V) : friends G X f x ⊆ localKeys G X F f x := by
  intro k hk
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
  obtain ⟨h,he,hl⟩ := mem_filter.mp hy
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
    ⟨y,mem_filter.mpr ⟨h,Or.inl he,hl⟩,rfl⟩))

theorem friends_test (L : Layout G a D X F 0 f) {x y : V} (_hx : x ∈ X) (hy : y ∈ X) :
    Name.make (f y) ∈ friends G X f x ↔ G.Adj x y ∧ (f x).lev ≤ (f y).lev := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    rwa [← name_inj L hz hy he]
  · exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨hy,h⟩,rfl⟩

end TW
