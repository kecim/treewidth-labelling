module

public import Treewidth.Bags

/-!
# The two bag-numbering bounds

A row is the name of the vertex, the names of its earlier neighbours,
and a separate local transition record for each type. Its dictionary
is charged once. Zero types give the elementary adjacency labelling.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

abbrev Row (b t : ℕ) := Key × Finset Key × (Fin t → Record b)

noncomputable def rows (a b e Z t : ℕ) (flat : Bool) (P : Key → Finset Interval) :=
  (range Z).biUnion fun p => (smallSets (names a e p) b).biUnion fun A =>
    names a e p ×ˢ ((smallSets (names a e p) b) ×ˢ
      Fintype.piFinset (fun _ : Fin t => Word.book b flat P A))

def rowCost (a b e Z t r E : ℕ) (flat : Bool) :=
  Z * ((poolSize a e + b)^(2*b+1) * (Grid.records r E+1)^(Word.entries flat b*t))

variable {a b e Z t r E B N : ℕ} {flat : Bool} {P : Key → Finset Interval}

theorem rows_card (hP : ∀ k, (P k).card ≤ Grid.records r E) :
    (rows a b e Z t flat P).card ≤ rowCost a b e Z t r E flat := by
  let M := poolSize a e + b
  let H := (Grid.records r E + 1)^Word.entries flat b
  unfold rows rowCost
  apply union_bound (card_range _).le
  intro p _
  have hn := names_card a e p
  have hc : (smallSets (names a e p) b).card ≤ M^b :=
    (card_smallSets _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn _) _)
  have he : M^(2*b+1) * (Grid.records r E+1)^(Word.entries flat b*t) =
      M^b * (M * (M^b * H^t)) := by
    unfold H
    rw [two_mul,pow_succ,pow_add,pow_mul _ (Word.entries flat b)]
    ring
  rw [he]
  apply union_bound hc
  intro A hA
  rw [card_product,card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul (hn.trans (Nat.le_add_right _ _)) (Nat.mul_le_mul hc
    (Nat.pow_le_pow_left (Word.book_card (mem_smallSets.mp hA).2 flat hP) _))

structure RowDecoder (b t : ℕ) where
  adj : ℕ → ℕ → Prop
  test : ℕ → Fin t → ℕ → Fin b → Prop

noncomputable def rowDec (S : Finset (Row b t)) (flat : Bool) : RowDecoder b t :=
  let get := unpack S (none,∅,fun _ _ => (0,0))
  { adj := fun x y => (get y).1 ∈ (get x).2.1 ∨ (get x).1 ∈ (get y).2.1
    test := fun x u z j => Word.Reads flat ((get x).2.2 u) z j (get x).1 }

variable {V : Type} {G : SimpleGraph V} {D : Region V} {X : Finset V}
    {F : Finset (Region V)} {f : V → Mark V}

def Realizes (G : SimpleGraph V) (S : Finset V) (l : V → ℕ) (n : ℕ)
    (dec : ℕ → ℕ → Prop) :=
  (∀ x ∈ S, l x < n) ∧ Set.InjOn l ↑S ∧
  ∀ x ∈ S, ∀ y ∈ S, dec (l x) (l y) ↔ G.Adj x y

theorem row_encode (H : Cut G a B D X F) (L : Layout G a D X F 0 f)
    (hb : 10*a+2 ≤ b) (hs : D.inside.card ≤ 2^e) (hz : X.card ≤ Z)
    (hP : ∀ k, (P k).card ≤ Grid.records r E)
    (g : V → Fin t → Record b)
    (hg : ∀ x ∈ X, ∀ i, g x i ∈ Word.book b flat P (localKeys G X F f x)) :
    let S := rows a b e Z t flat P
    ∃ l, Realizes G X l (rowCost a b e Z t r E flat) (rowDec S flat).adj ∧
      ∀ x ∈ X, ∀ i z j, (rowDec S flat).test (l x) i z j ↔
        Word.Reads flat (g x i) z j (Name.make (f x)) := by
  intro S
  let R : V → Row b t := fun x => (Name.make (f x),friends G X f x,g x)
  have hR (x) (hx : x ∈ X) : R x ∈ S := by
    have hc := (local_card L hx).trans hb
    have hp : (f x).start < Z := by
      have := (L x hx).2.1; have := (L x hx).2.2.1; omega
    have hm := local_sub L hs H.sub hx
    have hf := friends_sub G X F f x
    exact mem_biUnion.mpr ⟨_,mem_range.mpr hp,mem_biUnion.mpr
      ⟨_,mem_smallSets.mpr ⟨hm,hc⟩,mem_product.mpr
      ⟨hm (mem_insert_of_mem (mem_insert_self _ _)),mem_product.mpr
      ⟨mem_smallSets.mpr ⟨hf.trans hm,(card_le_card hf).trans hc⟩,
       Fintype.mem_piFinset.mpr (hg x hx)⟩⟩⟩⟩
  refine ⟨fun x => number S (R x),⟨fun x hx =>
    (number_lt (hR x hx)).trans_le (rows_card hP),?_,?_⟩,?_⟩
  · intro x hx y hy he
    exact name_inj L hx hy (congrArg Prod.fst (number_inj (hR x hx) (hR y hy) he))
  · intro x hx y hy
    simp only [rowDec,unpack_number (hR x hx),unpack_number (hR y hy),R]
    rw [friends_test L hx hy,friends_test L hy hx,G.adj_comm (v:=y)]
    exact ⟨fun h => h.elim And.left And.left,fun h => (le_total _ _).imp
      (fun hh => ⟨h,hh⟩) (fun hh => ⟨h,hh⟩)⟩
  · intro x hx i z j
    simp only [rowDec,unpack_number (hR x hx),R]

def group {I : Type} (F : Finset I) (τ : I → Fin t) (u : Fin t) :=
  F.filter fun i => τ i = u

/-- All information required by one recursive cut. The port numbering can
be chosen before the children are encoded. -/
structure Placed (G : SimpleGraph V) (X : Finset V) (F : Finset (Region V))
    (p : Region V → V → Fin b) (τ : Region V → Fin t)
    (dec : RowDecoder b t) (N r : ℕ) (flat : Bool) where
  lab : V → ℕ
  z : Region V → ℕ
  quota : Fin t → ℕ
  row : Realizes G X lab N dec.adj
  fits : ∀ Q ∈ F, z Q < quota (τ Q)
  inj : ∀ Q ∈ F, ∀ Q' ∈ F, τ Q = τ Q' → z Q = z Q' → Q = Q'
  test : ∀ x ∈ X, ∀ Q ∈ F, ∀ j, dec.test (lab x) (τ Q) (z Q) j ↔ x ∈ Q.bd ∧ p Q x = j
  loose : ∀ u, quota u ≤ (16*b)^b * (group F τ u).card
  tight : ∀ u, (r^4)^b * quota u ≤ ((r+1)^4*Word.mult flat b)^b * (group F τ u).card

/-- Lemma 6 with explicit sizes. -/
theorem row_scheme (a b e Z t r E : ℕ) (flat : Bool)
    (hb : 10*a+2 ≤ b) (hr : 0 < r) (he : 0 < E)
    (hu : 2^e * poolSize a e ≤ 2^E)
    (hN : 4*((16*b)^b*N) ≤ 2^E) :
    ∃ dec : RowDecoder b t, ∀ {V : Type} {G : SimpleGraph V} {D : Region V}
      {X : Finset V} {F : Finset (Region V)} {B : ℕ},
      Cut G a B D X F → (∃ f, Layout G a D X F 0 f) →
      D.inside.card ≤ 2^e → X.card ≤ Z → F.card ≤ N →
      ∃ p : Region V → V → Fin b, (∀ Q ∈ F, Ports Q.bd (p Q)) ∧
        ∀ τ, Nonempty (Placed G X F p τ dec (rowCost a b e Z t r E flat) r flat) := by
  obtain ⟨P,hP,hpack⟩ := Grid.pack (allKeys a e) hr he ((allKeys_card a e).trans hu)
  let S := rows a b e Z t flat P
  refine ⟨rowDec S flat,?_⟩
  intro V G D X F B H L hs hz hf
  obtain ⟨f,L⟩ := L
  obtain ⟨p,w,hp,hw,hw'⟩ := make_words H L hb hs
  refine ⟨p,hp,fun τ => ?_⟩
  have fam (u) : Word.Family (group F τ u) w (allKeys a e) (dictionary G X F f) :=
    ⟨fun _ h => hw.univ _ (mem_filter.mp h).1,
     fun _ h => hw.prev _ (mem_filter.mp h).1, hw.small⟩
  have build (u) := Word.build (fam u) flat hr (show Word.CanPack _ P E r from hpack)
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((card_filter_le _ _).trans hf))) hN) 0 (Nat.zero_le _)
  let plan := fun u => (build u).choose
  let g := fun x u => Word.record flat (plan u).gate (localKeys G X F f x)
  obtain ⟨l,hl,ht⟩ := row_encode H L hb hs hz hP g
    (fun x _ i => Word.record_mem (plan i) _)
  have mem (Q) (hQ : Q ∈ F) : Q ∈ group F τ (τ Q) := mem_filter.mpr ⟨hQ,rfl⟩
  refine ⟨⟨l,fun Q => (plan (τ Q)).z Q 0,fun u => (plan u).total,hl,
    fun Q hQ => Word.slot_lt _ (mem Q hQ),?_,?_,?_,?_⟩⟩
  · intro Q hQ R hR he heq
    rw [he] at heq
    exact Word.slot_inj (plan (τ R)) (mem_filter.mpr ⟨hQ,he⟩) (mem R hR) heq
  · intro x hx Q hQ j
    rw [ht x hx]
    unfold g
    rw [← dict_at L hx,Word.read_iff (fam _) _ _ (blank_mem ..) (mem Q hQ),hw' Q hQ x hx]
  · exact fun u => (build u).choose_spec.1
  · exact fun u => (build u).choose_spec.2

end TW
