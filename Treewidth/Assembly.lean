module

public import Treewidth.Decoder

/-!
# Assembling a region

First fix the child descriptions. Then assign their slots and reserve
whole arrays. Once the parent origin is fixed, each child can be embedded
at the computed origin, and the separator labels occupy the first block.
-/

@[expose] public section

namespace TW
open Finset Dir Machine
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Region V}
  {a b k e j K Q M u v d c o N t B r q : ℕ} {p : V → Fin b}
  {A : Machine b} {R : RowDecoder b (types b c)}

/-- Data chosen before the address of the parent is known. -/
structure Assembly (G : SimpleGraph V) (D : Region V) (p : V → Fin b)
    (A : Machine b) (R : RowDecoder b (types b c)) (a B K q v N r : ℕ) where
  X : Finset V
  F : Finset (Region V)
  cut : Cut G a B D X F
  ports : Region V → V → Fin b
  inj : ∀ T ∈ F, Ports T.bd (ports T)
  tau : Region V → Fin (types b c)
  row : Placed G X F ports tau R N r false
  track : ∀ T ∈ F, move c (tau T) = transfer D T p (ports T)
  ready : ∀ T ∈ F, Ready G T (ports T) A K B q v c (description c (tau T))

namespace Assembly

variable (H : Assembly G D p A R a B K q v N r)

noncomputable def directory (Q : ℕ) := Dir.make Q (A.width c) H.row.quota

noncomputable def total (Q : ℕ) := length Q (H.directory Q)

noncomputable def code (Q M : ℕ) := number (dirs (types b c) Q M) (H.directory Q)

theorem code_ok (hq : 0 < Q) (h : H.total Q ≤ M) :
    H.code Q M < (dirs (types b c) Q M).card ∧
    read (types b c) Q M (H.code Q M) = H.directory Q :=
  ⟨number_lt (dirs_mem hq h),unpack_number (dirs_mem hq h) _⟩

noncomputable def base (Q o : ℕ) (T : Region V) :=
  addr K Q o (H.directory Q) (A.width c) (H.tau T) (H.row.z T)

theorem fits (hq : 0 < Q) {T} (ht : T ∈ H.F) :
    (H.row.z T+1)*A.width c (H.tau T) ≤ (H.directory Q) (H.tau T)*Q :=
  make_fits hq _ _ (H.row.fits T ht)

theorem base_bounds (hq : 0 < Q) {T} (ht : T ∈ H.F) (o) :
    o+K*Q ≤ H.base Q o T ∧
    H.base Q o T + K*A.width c (H.tau T) ≤ o+K*H.total Q :=
  ⟨address_lower .., address_upper (H.fits hq ht) _ _⟩

theorem base_sep (hq : 0 < Q) {T S} (ht : T ∈ H.F) (hs : S ∈ H.F) (hne : T ≠ S) (o) :
    H.base Q o T + K*A.width c (H.tau T) ≤ H.base Q o S ∨
    H.base Q o S + K*A.width c (H.tau S) ≤ H.base Q o T :=
  Dir.disjoint (H.fits hq ht) (H.fits hq hs)
    (fun h => hne (H.row.inj T ht S hs h.1 h.2)) K o

theorem children (hdiv : q ∣ Q) (ho : K*Q ∣ o) :
    ∃ L : Region V → V → ℕ, ∀ T ∈ H.F,
      Encodes G T (H.ports T) A K v (description c (H.tau T)) (H.base Q o T) (L T) := by
  have ex (T) : ∃ l, T ∈ H.F →
      Encodes G T (H.ports T) A K v (description c (H.tau T)) (H.base Q o T) l := by
    by_cases ht : T ∈ H.F
    · have hgrid : q ∣ A.width c (H.tau T) := (H.ready T ht).grid
      obtain ⟨l,hl⟩ := (H.ready T ht).place _ (address_grid hdiv hgrid ho (H.directory Q) (H.row.z T))
      exact ⟨l,fun _ => hl⟩
    · exact ⟨fun _ => 0,fun h => False.elim (ht h)⟩
  exact ⟨fun T => (ex T).choose,fun T => (ex T).choose_spec⟩

noncomputable def info (Q M : ℕ) (x : V) : Payload b :=
  (H.code Q M,H.row.lab x,bits G D p x)

/-- A placement includes the local facts needed by the two global tests. -/
structure Placement (Q M u o : ℕ) (l : V → ℕ) : Prop where
  top : ∀ x ∈ H.X, o ≤ l x ∧ l x < o+K*Q ∧ 2^u ∣ l x ∧ ¬ 2^(u+1) ∣ l x ∧
    origin (K*Q) (l x) = o ∧
    header b (dirs (types b c) Q M).card N u (K*Q) (l x) = H.info Q M x
  sub : ∀ T ∈ H.F, Encodes G T (H.ports T) A K v
    (description c (H.tau T)) (H.base Q o T) l

theorem place (hQ : 0 < Q) (hsize : H.total Q ≤ M) (hdiv : q ∣ Q)
    (hcap : 2^(u+1)*((dirs (types b c) Q M).card*(N*2^b)) ≤ K*Q)
    (halign : 2^(u+1) ∣ K*Q) (ho : K*Q ∣ o) :
    ∃ l, H.Placement Q M u o l := by
  let S := headers b (dirs (types b c) Q M).card N
  let n := fun x => number S (H.info Q M x)
  let top := fun x => stamp u o (n x)
  obtain ⟨L,hL⟩ := H.children hdiv ho
  obtain ⟨l,hx,ht⟩ := H.cut.paste top L
  have hc : 2^(u+1)*S.card ≤ K*Q := by unfold S; rwa [headers_card]
  refine ⟨l,?_,?_⟩
  · intro x h
    have hm : H.info Q M x ∈ S := by
      simp [S,headers,info,(H.code_ok hQ hsize).1,H.row.row.1 _ h]
    have hn : n x < S.card := number_lt hm
    rw [hx x h]
    obtain ⟨h1,h2⟩ := stamp_bounds hn hc o
    obtain ⟨h3,h4⟩ := stamp_tag (dvd_trans halign ho) (n x)
    obtain ⟨h5,h6⟩ := stamp_read hn hc ho
    exact ⟨h1,h2,h3,h4,h5,by unfold header top; rw [h6]; exact unpack_number hm _⟩
  · intro T h
    have E := hL T h
    have eq := ht T h
    refine ⟨fun x h => by rw [eq x h]; exact E.bounds x h,
      fun x h => by rw [eq x h]; exact E.tag x h,?_,?_,?_,?_⟩
    · intro x hx y hy he
      rw [eq x hx,eq y hy] at he
      exact E.distinct hx hy he
    · intro x hx y hy; rw [eq x hx,eq y hy]; exact E.correct x hx y hy
    · intro x hx; rw [eq x hx]; exact E.right x hx
    · intro x hx; rw [eq x hx]; exact E.boundary x hx

variable {H} {l : V → ℕ} {T S : Region V} {x y : V}

theorem Placement.find (P : H.Placement Q M u o l)
    (hQ : 0 < Q) (ht : T ∈ H.F) (hx : x ∈ T.inside) :
    Find K Q o (H.directory Q) (A.width c) (l x) (H.tau T) (H.row.z T) :=
  ⟨H.fits hQ ht, (P.sub _ ht).bounds x hx |>.1, (P.sub _ ht).bounds x hx |>.2⟩

theorem Placement.tag (P : H.Placement Q M u o l)
    (hv : v < u) (ht : T ∈ H.F) (hx : x ∈ T.inside) : ¬ 2^u ∣ l x :=
  fun h => (P.sub _ ht).tag x hx (dvd_trans (pow_dvd_pow _ hv) h)

theorem Placement.between (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (hs : H.total Q ≤ M) (ht : T ∈ H.F) (hx : x ∈ H.X) (hy : y ∈ T.inside) :
    A.fromTop c R K Q M o (H.info Q M x) (l y) ↔ G.Adj x y := by
  rw [A.top_iff R (show read (types b c) Q M (H.info Q M x).1 = H.directory Q
    from (H.code_ok hQ hs).2) (P.find hQ ht hy)]
  constructor
  · rintro ⟨j,hj,hask⟩
    obtain ⟨hx',rfl⟩ := (H.row.test x hx T ht j).mp hj
    exact ((P.sub T ht).boundary y hy x hx').mp hask
  · intro he
    have h := H.cut.cross ht hx hy he
    exact ⟨H.ports T x,(H.row.test x hx T ht _).mpr ⟨h,rfl⟩,
      ((P.sub T ht).boundary y hy x h).mpr he⟩

theorem Placement.inherit (P : H.Placement Q M u o l) (hQ : 0 < Q)
    (hs : H.total Q ≤ M) (hp : Ports D.bd p) (ht : T ∈ H.F)
    (hx : x ∈ T.inside) (hy : y ∈ D.bd) :
    A.pass c K Q M o (H.code Q M) (l x) (p y) ↔ G.Adj y x := by
  rw [A.pass_iff (H.code_ok hQ hs).2 (P.find hQ ht hx),H.track _ ht]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨hy',rfl⟩ := (transfer_iff hp hy T i).mp hi
    exact ((P.sub T ht).boundary x hx y hy').mp h
  · intro he
    have hc := (H.cut.below T ht).cover x hx y (mem_union_right _ hy) he.symm
    have hy' := (mem_union.mp hc).resolve_left (fun h =>
      disjoint_left.mp H.cut.good.1 ((H.cut.below T ht).sub h) hy)
    exact ⟨H.ports T y,(transfer_iff hp hy T _).mpr ⟨hy',rfl⟩,
      ((P.sub T ht).boundary x hx y hy').mpr he⟩

end Assembly
end TW
