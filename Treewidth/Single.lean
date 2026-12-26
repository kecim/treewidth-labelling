module

public import Treewidth.Universal

/-!
# One cut with short records

A child label carries its slot, one bit per boundary position, and a
recursive label. A separator label carries just a row.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b k e s E N M H B : ℕ} {D : Region V}
  {X : Finset V} {F : Finset (Region V)}

abbrev Combined (b : ℕ) := ℕ ⊕ ℕ × ℕ × (Fin b → Bool)

noncomputable def combined (b N M H : ℕ) : Finset (Combined b) :=
  (range N).disjSum (range M ×ˢ (range H ×ˢ univ))

theorem combined_card (b N M H : ℕ) :
    (combined b N M H).card = N + M*(H*2^b) := by simp [combined]

def combineTest (dec : RowDecoder b 1) (d : ℕ → ℕ → Prop) :
    Combined b → Combined b → Prop
  | .inl x, .inl y => dec.adj x y
  | .inl x, .inr (z,_,v) | .inr (z,_,v), .inl x =>
    ∃ j, dec.test x 0 z j ∧ v j = true
  | .inr (z,x,_), .inr (w,y,_) => z = w ∧ d x y

theorem single {p : Region V → V → Fin b} {dec : RowDecoder b 1} {d : ℕ → ℕ → Prop}
    (cut : Cut G a B D X F) (hp : ∀ Q ∈ F, Ports Q.bd (p Q))
    (A : Placed G X F p (fun _ => 0) dec N 1 true) (hM : (16*b)^b * F.card ≤ M)
    (sub : ∀ Q ∈ F, ∃ l, Realizes G Q.inside l H d) :
    let get := unpack (combined b N M H) (.inl 0)
    ∃ l, Realizes G D.inside l (N+M*(H*2^b)) (fun x y => combineTest dec d (get x) (get y)) := by
  intro get
  have pick (Q) : ∃ l, Q ∈ F → Realizes G Q.inside l H d := by
    by_cases h : Q ∈ F
    · obtain ⟨l,hl⟩ := sub Q h
      exact ⟨l,fun _ => hl⟩
    · exact ⟨fun _ => 0,fun h' => False.elim (h h')⟩
  let L := fun Q => (pick Q).choose
  have hL Q hQ : Realizes G Q.inside (L Q) H d := (pick Q).choose_spec hQ
  let child := fun Q x => (Sum.inr (A.z Q,L Q x,bits G Q (p Q) x) : Combined b)
  obtain ⟨u,ux,uq⟩ := cut.paste (fun x => Sum.inl (A.lab x)) child
  let S := combined b N M H
  have mem (x) (hx : x ∈ D.inside) : u x ∈ S := by
    rcases cut.union _ hx with h|⟨Q,hQ,h⟩
    · rw [ux x h]
      simpa [S,combined] using A.row.1 _ h
    · have hq : A.z Q < M := (A.fits Q hQ).trans_le ((A.loose _).trans
        ((Nat.mul_le_mul_left _ (card_filter_le _ _)).trans hM))
      rw [uq Q hQ x h]
      simp [S,combined,child,hq,(hL Q hQ).1 x h]
  have test : ∀ x ∈ D.inside, ∀ y ∈ D.inside,
      (u x = u y → x = y) ∧ (combineTest dec d (u x) (u y) ↔ G.Adj x y) := by
    apply cut.pairwise
    · intro x hx y hy
      rw [ux x hx,ux y hy]
      exact ⟨fun h => A.row.2.1 hx hy (Sum.inl.inj h),A.row.2.2 _ hx _ hy⟩
    · intro Q hQ x hx y hy
      rw [ux x hx,uq _ hQ _ hy]
      have htest : (∃ j, dec.test (A.lab x) 0 (A.z Q) j ∧ bits G Q (p Q) y j = true) ↔
          G.Adj x y := by
        constructor
        · rintro ⟨j,hj,hb⟩
          obtain ⟨h,rfl⟩ := (A.test _ hx _ hQ j).mp hj
          exact (bits_test (hp Q hQ) h y).mp hb
        · intro he
          have h := cut.cross hQ hx hy he
          exact ⟨p Q x,(A.test _ hx _ hQ _).mpr ⟨h,rfl⟩,(bits_test (hp Q hQ) h y).mpr he⟩
      exact ⟨⟨by simp [child],htest⟩,⟨by simp [child],htest.trans (G.adj_comm x y)⟩⟩
    · intro Q hQ R hR x hx y hy
      rw [uq _ hQ _ hx,uq _ hR _ hy]
      by_cases he : Q = R
      · subst R
        refine ⟨fun h => (hL Q hQ).2.1 hx hy ?_,?_⟩
        · exact congrArg (fun z => z.2.1) (Sum.inr.inj h)
        · exact (and_iff_right rfl).trans ((hL Q hQ).2.2 x hx y hy)
      · have hz : A.z Q ≠ A.z R := fun h => he (A.inj _ hQ _ hR rfl h)
        simp [child,combineTest,hz,cut.apart hQ hR he hx hy]
  refine ⟨fun x => number S (u x),?_,?_,?_⟩
  · intro x hx
    rw [← combined_card]
    exact number_lt (mem x hx)
  · intro x hx y hy he
    exact (test x hx y hy).1 (number_inj (mem x hx) (mem y hy) he)
  · intro x hx y hy
    simp only [get,show combined b N M H = S from rfl,unpack_number (mem x hx),
      unpack_number (mem y hy)]
    exact (test x hx y hy).2

/-- One step in the terminal regime. -/
theorem one_cut (hb : 10*(k+1)+2 ≤ b) (hs : s ≤ e) (he : 0 < E)
    (hu : 2^e * poolSize (k+1) e ≤ 2^E)
    (hN : 4*((16*b)^b*(32*2^(e-s))) ≤ 2^E)
    (sub : Universal k (2^s) H) :
    Universal k (2^e)
      (rowCost (k+1) b e (32*2^(e-s)*(k+1)) 1 1 E true +
        ((16*b)^b*(32*2^(e-s)))*(H*2^b)) := by
  obtain ⟨dec,hd⟩ := row_scheme (k+1) b e (32*2^(e-s)*(k+1)) 1 1 E true hb (by decide) he hu hN
  obtain ⟨d,h⟩ := sub
  let N := rowCost (k+1) b e (32*2^(e-s)*(k+1)) 1 1 E true
  let M := (16*b)^b*(32*2^(e-s))
  let get := unpack (combined b N M H) (.inl 0)
  refine ⟨fun x y => combineTest dec d (get x) (get y),?_⟩
  intro V G hg S hS
  have hB : 0 < 2^s := by positivity
  obtain ⟨X,F,m,H⟩ := make_history hg _ hB ⟨S,∅⟩ (empty_good _ _)
  obtain ⟨hF,hX⟩ := H.budget hB (N:=2^(e-s)) (by
    rw [← pow_add,Nat.add_sub_of_le hs]; exact hS) (by positivity)
  obtain ⟨p,hp,hA⟩ := hd H.cut (H.layout hB 0) hS hX hF
  obtain ⟨A⟩ := hA (fun _ => 0)
  exact single H.cut hp A (Nat.mul_le_mul_left _ hF)
    (fun Q hQ => h hg Q.inside (H.cut.below _ hQ).size.le)

end TW
