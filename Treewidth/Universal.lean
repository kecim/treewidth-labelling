module

public import Treewidth.Top

/-!
# Universal decoders at a fixed scale

The same decoder must work for all inputs of the given width and order
bound. We use natural numbers below a capacity, then convert to strings
only once at the end.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b k e s E N M H : ℕ} {D : Region V}
  {X : Finset V} {F : Finset (Region V)}

def Universal (k M N : ℕ) :=
  ∃ d : ℕ → ℕ → Prop, ∀ {V : Type} {G : SimpleGraph V}, Width G k →
    ∀ S : Finset V, S.card ≤ M → ∃ l, Realizes G S l N d

theorem Realizes.weaken {l : V → ℕ} {d : ℕ → ℕ → Prop} (h : Realizes G X l N d)
    (hn : N ≤ M) : Realizes G X l M d :=
  ⟨fun x hx => (h.1 x hx).trans_le hn,h.2⟩

theorem Universal.weaken {P : ℕ} (h : Universal k M N) (hn : N ≤ P) :
    Universal k M P := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,fun hg X hx => ?_⟩
  obtain ⟨l,hl⟩ := h hg X hx
  exact ⟨l,hl.weaken hn⟩

theorem empty_good (X : Finset V) (a : ℕ) : (Region.mk X ∅).Good a := by
  simp [Region.Good]

theorem elementary (k b e : ℕ) (hb : 10*(k+1)+2 ≤ b) :
    Universal k (2^e) (2^e * (poolSize (k+1) e + b)^(2*b+1)) := by
  let P := fun _ : Key => (∅ : Finset Interval)
  let A := rows (k+1) b e (2^e) 0 true P
  refine ⟨(rowDec A true).adj,?_⟩
  intro V G hg S hs
  obtain ⟨X,F,m,H⟩ := make_history hg 1 (by decide) ⟨S,∅⟩ (empty_good _ _)
  have he : S = X := by
    apply Subset.antisymm _ H.cut.sub
    intro x hx
    rcases H.cut.union x hx with h|⟨Q,hQ,hx⟩
    · exact h
    · have h := (H.cut.below Q hQ).size
      have := card_pos.mpr (show Q.inside.Nonempty from ⟨x,hx⟩)
      omega
  obtain ⟨f,hf⟩ := H.layout (by decide) 0
  obtain ⟨l,hl,_⟩ := row_encode (r:=1) (E:=1) (t:=0) (flat:=true) H.cut hf hb hs
    (he ▸ hs : X.card ≤ 2^e) (P:=P) (by simp [P])
    (fun _ i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
  rw [he]
  refine ⟨l,?_⟩
  simpa only [rowCost,mul_zero,pow_zero,mul_one] using hl

/-- A boundary bit is indexed by the port of the external vertex. -/
noncomputable def bits (G : SimpleGraph V) (D : Region V) (p : V → Fin b)
    (x : V) (j : Fin b) : Bool :=
  decide (∃ y ∈ D.bd, p y = j ∧ G.Adj y x)

theorem bits_test {p : V → Fin b} (hp : Ports D.bd p) {y : V} (hy : y ∈ D.bd) (x : V) :
    bits G D p x (p y) = true ↔ G.Adj y x := by
  rw [bits, decide_eq_true_iff]
  constructor
  · rintro ⟨z,hz,he,h⟩
    rwa [← hp hz hy he]
  · exact fun h => ⟨_,hy,rfl,h⟩

theorem Cut.cross {B : ℕ} (H : Cut G a B D X F)
    {Q : Region V} (hq : Q ∈ F) {x y : V} (hx : x ∈ X) (hy : y ∈ Q.inside)
    (he : G.Adj x y) : x ∈ Q.bd := by
  have h := (H.below Q hq).cover y hy x (mem_union_left _ (H.sub hx)) he.symm
  exact (mem_union.mp h).resolve_left (disjoint_right.mp (H.below Q hq).free hx)

theorem Cut.apart {B : ℕ} (H : Cut G a B D X F)
    {Q R : Region V} (hq : Q ∈ F) (hr : R ∈ F) (hn : Q ≠ R)
    {x y : V} (hx : x ∈ Q.inside) (hy : y ∈ R.inside) : ¬ G.Adj x y := by
  intro he
  have h := (H.below Q hq).cover x hx y
    (mem_union_left _ ((H.below R hr).sub hy)) he
  rcases mem_union.mp h with h | h
  · exact disjoint_left.mp (H.sep _ hq _ hr hn) h hy
  rcases mem_union.mp ((H.below Q hq).back h) with h|h
  · exact disjoint_left.mp (H.below R hr).free hy h
  · exact disjoint_left.mp H.good.1 ((H.below R hr).sub hy) h

/-- Assemble a function given values on the disjoint pieces. -/
theorem Cut.paste {A : Type} {B : ℕ} (H : Cut G a B D X F) (top : V → A)
    (child : Region V → V → A) :
    ∃ l : V → A, (∀ x ∈ X, l x = top x) ∧
      ∀ Q ∈ F, ∀ x ∈ Q.inside, l x = child Q x := by
  let l := fun x => if h : ∃ Q ∈ F, x ∈ Q.inside then child h.choose x else top x
  refine ⟨l,?_,?_⟩
  · intro x hx
    exact dite_eq_right fun h => disjoint_left.mp (H.below _ h.choose_spec.1).free
      h.choose_spec.2 hx
  · intro Q hQ x hx
    have hh : ∃ T ∈ F, x ∈ T.inside := ⟨Q,hQ,hx⟩
    have he : hh.choose = Q := by
      by_contra hn
      exact disjoint_left.mp (H.sep _ hh.choose_spec.1 _ hQ hn) hh.choose_spec.2 hx
    rw [show l x = child hh.choose x from dite_eq_left hh,he]

/-- Test vertices from distinct parts by a single symmetric test. -/
theorem Cut.pairwise {B : ℕ} (H : Cut G a B D X F) (R : V → V → Prop)
    (same : ∀ x ∈ X, ∀ y ∈ X, R x y)
    (cross : ∀ Q ∈ F, ∀ x ∈ X, ∀ y ∈ Q.inside, R x y ∧ R y x)
    (below : ∀ Q ∈ F, ∀ T ∈ F, ∀ x ∈ Q.inside, ∀ y ∈ T.inside, R x y) :
    ∀ x ∈ D.inside, ∀ y ∈ D.inside, R x y := by
  intro x hx y hy
  rcases H.union _ hx with h|⟨Q,hQ,h⟩ <;> rcases H.union _ hy with g|⟨T,hT,g⟩
  · exact same x h y g
  · exact (cross _ hT x h y g).1
  · exact (cross _ hQ y g x h).2
  · exact below _ hQ _ hT _ h _ g

end TW
