module

public import Treewidth.Assembly

/-!
# Correctness of the recursive decoder

The first block is disjoint from all child arrays. Positions of distinct
children cannot overlap. In particular a successful within-child test
cannot create an edge across two different regions.
-/

@[expose] public section

namespace TW.Assembly
open Finset Dir Machine
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D T S : Region V}
  {a b k e j K Q M u v d c o N t B r q : ℕ} {p : V → Fin b}
  {A : Machine b} {R : RowDecoder b (types b c)}
  {H : Assembly G D p A R a B K q v N r} {l : V → ℕ} {x y : V}

theorem Placement.different (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (ht : T ∈ H.F) (hs : S ∈ H.F) (hne : T ≠ S) (hx : x ∈ T.inside)
    (hy : y ∈ S.inside) : l x ≠ l y ∧ ¬ A.adj (l x) (l y) := by
  have bx := P.find hQ ht hx
  have by' := P.find hQ hs hy
  have hn : l x ≠ l y := by
    intro he
    rw [he] at bx
    obtain ⟨h1,h2⟩ := bx.unique by'
    exact hne (H.row.inj _ ht _ hs h1 h2)
  refine ⟨hn,?_⟩
  rcases H.base_sep hQ ht hs hne o with h|h
  · exact ((P.sub _ ht).right _ hx _ (h.trans by'.left)).1
  · exact ((P.sub _ hs).right _ hy _ (h.trans bx.left)).2

theorem Placement.pairs (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (hs : H.total Q ≤ M) (hv : v < u) :
    ∀ x ∈ D.inside, ∀ y ∈ D.inside, (l x = l y → x = y) ∧
      ((A.join c R K Q M u N).adj (l x) (l y) ↔ G.Adj x y) := by
  apply H.cut.pairwise
  · intro x hx y hy
    obtain ⟨_,_,tx,_,ox,hx'⟩ := P.top x hx
    obtain ⟨_,_,ty,_,oy,hy'⟩ := P.top y hy
    constructor
    · intro he
      rw [he,hy'] at hx'
      exact H.row.row.2.1 hx hy (congrArg (fun z : Payload b => z.2.1) hx'.symm)
    · simp only [Machine.join,ite_eq_left tx,ite_eq_left ty,ox,oy,hx',hy',true_and]
      exact H.row.row.2.2 x hx y hy
  · intro T ht x hx y hy
    obtain ⟨_,_,tx,_,ox,hx'⟩ := P.top x hx
    have ty := P.tag hv ht hy
    have hne : l x ≠ l y := fun he => ty (he ▸ tx)
    have ht' := P.between hQ hs ht hx hy
    simp only [Machine.join,ite_eq_left tx,ite_eq_right ty,ox,hx']
    exact ⟨⟨fun he => False.elim (hne he),ht'⟩,
      ⟨fun he => False.elim (hne he.symm),ht'.trans (G.adj_comm x y)⟩⟩
  · intro T ht S hS x hx y hy
    have tx := P.tag hv ht hx
    have ty := P.tag hv hS hy
    simp only [Machine.join,ite_eq_right tx,ite_eq_right ty]
    by_cases h : T = S
    · subst S
      exact ⟨(P.sub T ht).distinct hx hy,(P.sub T ht).correct x hx y hy⟩
    obtain ⟨hne,hno⟩ := P.different hQ ht hS h hx hy
    exact ⟨fun he => False.elim (hne he),iff_of_false hno (H.cut.apart ht hS h hx hy)⟩

theorem Placement.outside (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (hs : H.total Q ≤ M) (hv : v < u) (hK : 0 < K)
    (hx : x ∈ D.inside) {z : ℕ} (hz : o + K * H.total Q ≤ z) :
    ¬ (A.join c R K Q M u N).adj (l x) z ∧ ¬ (A.join c R K Q M u N).adj z (l x) := by
  have hL : 0 < K*Q := by positivity
  have hlim : o+K*Q ≤ z :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _).trans hz
  have ht := lt_next z hL
  rcases H.cut.union x hx with hx|⟨T,hT,hx⟩
  · obtain ⟨_,_,tx,_,ox,hx'⟩ := P.top x hx
    by_cases tz : 2^u ∣ z
    · simp only [Machine.join,ite_eq_left tx,ite_eq_left tz,ox]
      exact ⟨fun h => by have := h.1; omega,fun h => by have := h.1; omega⟩
    · have hnot : ¬ A.fromTop c R K Q M o (H.info Q M x) z := by
        intro h
        have h' := (A.top_bounds h).2
        rw [show (H.info Q M x).1 = H.code Q M from rfl,(H.code_ok hQ hs).2] at h'
        exact Nat.not_lt.mpr hz h'
      simp only [Machine.join,ite_eq_left tx,ite_eq_right tz,ox,hx']
      exact ⟨hnot,hnot⟩
  · have tx := P.tag hv hT hx
    have hbound := (P.find hQ hT hx).bounds.2
    have hlt : l x < z := hbound.trans_le hz
    by_cases tz : 2^u ∣ z
    · have hnot : ¬ A.fromTop c R K Q M (origin (K*Q) z)
          (header b (dirs (types b c) Q M).card N u (K*Q) z) (l x) :=
        fun h => (Nat.not_le.mpr (hlt.trans ht)) (A.top_bounds h).1
      simp only [Machine.join,ite_eq_right tx,ite_eq_left tz]
      exact ⟨hnot,hnot⟩
    · simp only [Machine.join,ite_eq_right tx,ite_eq_right tz]
      exact (P.sub _ hT).right x hx z ((H.base_bounds hQ hT o).2.trans hz)

theorem Placement.correct (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (hs : H.total Q ≤ M) (hv : v < u) (hK : 0 < K) (hp : Ports D.bd p) :
    Encodes G D p (A.join c R K Q M u N) K u (H.code Q M) o l := by
  have he : (A.join c R K Q M u N).span (H.code Q M) = H.total Q := by
    simp only [Machine.join,(H.code_ok hQ hs).2,total]
  have hpair := P.pairs hQ hs hv
  refine ⟨?_,?_,fun x hx y hy => (hpair x hx y hy).1,fun x hx y hy =>
    (hpair x hx y hy).2,?_,?_⟩
  · rw [he]
    intro x hx
    rcases H.cut.union x hx with hx|⟨T,hT,hx⟩
    · obtain ⟨h1,h2,_⟩ := P.top x hx
      exact ⟨h1,h2.trans_le (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)⟩
    · have hh := (P.find hQ hT hx).bounds
      exact ⟨(Nat.le_add_right _ _).trans hh.1,hh.2⟩
  · intro x hx
    rcases H.cut.union _ hx with hx|⟨T,hT,hx⟩
    · exact (P.top x hx).2.2.2.1
    · exact fun h => P.tag hv hT hx (dvd_trans (pow_dvd_pow _ (Nat.le_succ u)) h)
  · rw [he]
    exact fun _ hx _ hz => P.outside hQ hs hv hK hx hz
  · intro x hx y hy
    rcases H.cut.union _ hx with hx|⟨T,hT,hx⟩
    · obtain ⟨_,_,tx,_,_,hx'⟩ := P.top x hx
      simp only [Machine.join,ite_eq_left tx,hx']
      exact bits_test hp hy x
    · simp only [Machine.join,ite_eq_right (P.tag hv hT hx)]
      exact P.inherit hQ hs hp hT hx hy

end TW.Assembly
