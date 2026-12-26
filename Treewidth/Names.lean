module

public import Treewidth.Read

/-!
# Local descriptions of names

For an interval of length l, use grid step 2^floor(log l). The cell
containing its left endpoint, its height, and its local index identify
the vertex. From a point in the interval there are only three possible
cells at each scale.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b e B m : ℕ} {D : Region V}
  {X : Finset V} {F : Finset (Region V)} {f : V → Mark V}

def Name.make (x : Mark V) : Key :=
  let j := Nat.log 2 x.len
  some (j,x.start/2^j,x.lev,x.num)

def names (a e p : ℕ) : Finset Key :=
  insert none ((range (e+1) ×ˢ (range 3 ×ˢ (range (8*e+26) ×ˢ range a))).image fun z =>
    some (z.1,p/2^z.1-z.2.1,z.2.2))

def poolSize (a e : ℕ) := (e+1)*(3*((8*e+26)*a))+1

theorem names_card (a e p : ℕ) : (names a e p).card ≤ poolSize a e := by
  unfold names poolSize
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp)) _)

def allKeys (a e : ℕ) := (range (2^e)).biUnion (names a e)

theorem allKeys_card (a e : ℕ) : (allKeys a e).card ≤ 2^e * poolSize a e :=
  union_bound (card_range _).le (fun p _ => names_card a e p)

theorem name_in {x : Mark V} {p : ℕ}
    (h : x.len ≤ 2^e) (hl : x.lev ≤ 8*e+25) (hn : x.num < a)
    (h1 : x.start ≤ p) (h2 : p < x.start+x.len) :
    Name.make x ∈ names a e p := by
  let j := Nat.log 2 x.len
  let g := 2^j
  have hg : 0 < g := by unfold g; positivity
  have hj : j ≤ e := by
    have hh := Nat.log_mono_right (b:=2) h
    rwa [Nat.log_pow (by decide)] at hh
  have hdiv : x.start/g ≤ p/g := Nat.div_le_div_right h1
  have hdist : p/g < x.start/g+3 := by
    have hh : x.len < 2*g := by
      unfold g j; rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _
    have ht := Nat.lt_mul_div_succ x.start hg
    rw [mul_add,mul_one,mul_comm g] at ht
    rw [Nat.div_lt_iff_lt_mul hg,add_mul]; omega
  refine mem_insert_of_mem (mem_image.mpr
    ⟨(j,p/g-x.start/g,x.lev,x.num),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr hn⟩⟩⟩,?_⟩)
  dsimp only [Name.make]
  have he : p/g - (p/g-x.start/g) = x.start/g := Nat.sub_sub_self hdiv
  change some (j,p/g-(p/g-x.start/g),x.lev,x.num) = some (j,x.start/g,x.lev,x.num)
  rw [he]

theorem name_inj (h : Layout G a D X F 0 f) :
    Set.InjOn (fun x => Name.make (f x)) ↑X := by
  intro x hx y hy he
  simp only [Name.make,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨hj,hh,hl,hn⟩ := he
  obtain ⟨_,hxlen,_,_,_,_,hi,_⟩ := h x hx
  have hylen := (h y hy).2.1
  rw [hj] at hh
  let g := 2^Nat.log 2 (f y).len
  have hg : 0 < g := by unfold g; positivity
  have hxg : g ≤ (f x).len := by
    unfold g; rw [← hj]; exact Nat.pow_log_le_self _ hxlen.ne'
  have hyg : g ≤ (f y).len := Nat.pow_log_le_self _ hylen.ne'
  have lt (p q : ℕ) (he : p/g = q/g) : p < q+g := by
    have ht := Nat.lt_mul_div_succ p hg
    rw [he,mul_add,mul_one] at ht
    have := Nat.mul_div_le q g
    omega
  exact hi y hy hl hn ((lt _ _ hh).trans_le (Nat.add_le_add_left hyg _))
    ((lt _ _ hh.symm).trans_le (Nat.add_le_add_left hxg _))

/-- The palette available at x contains all earlier names needed at x. -/
noncomputable def localKeys (G : SimpleGraph V) (X : Finset V)
    (F : Finset (Region V)) (f : V → Mark V) (x : V) :=
  insert none (insert (Name.make (f x))
    ((X.filter fun y => Touch G F x y ∧ (f x).lev ≤ (f y).lev).image
      fun y => Name.make (f y)))

theorem local_card (h : Layout G a D X F 0 f) {x : V} (hx : x ∈ X) :
    (localKeys G X F f x).card ≤ 10*a+2 := by
  have ht := (h x hx).2.2.2.2.2
  have hs : (X.filter fun y => Touch G F x y ∧ (f x).lev ≤ (f y).lev) ⊆ (f x).near := by
    intro y hy
    obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
    exact (ht.2.2.2 y hy h1 h2).1
  unfold localKeys
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans ((card_le_card hs).trans ht.1)) _)) _)

theorem local_sub (h : Layout G a D X F 0 f) (hn : D.inside.card ≤ 2^e)
    (hs : X ⊆ D.inside) {x : V} (hx : x ∈ X) :
    localKeys G X F f x ⊆ names a e (f x).start := by
  have H (y) (hy : y ∈ X) (h1 : (f y).start ≤ (f x).start)
      (h2 : (f x).start < (f y).start+(f y).len) :
      Name.make (f y) ∈ names a e (f x).start := by
    obtain ⟨_,_,hl,hv,hm,_⟩ := h y hy
    have hc := (card_le_card hs).trans hn
    exact name_in (by omega) (hv.trans (height_le hn)) hm h1 h2
  intro k hk
  rcases mem_insert.mp hk with rfl|hk
  · exact mem_insert_self _ _
  rcases mem_insert.mp hk with rfl|hk
  · exact H _ hx le_rfl (Nat.lt_add_of_pos_right (h x hx).2.1)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
  obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
  have hh := (h x hx).2.2.2.2.2.2.2.2 y hy h1 h2
  exact H y hy hh.2.1 hh.2.2

/-- Injective boundary numbering. -/
def Ports (S : Finset V) (p : V → Fin b) := Set.InjOn p ↑S

theorem sorted_ports (S : Finset V) (s : V → ℕ) (hb : 0 < b) (hs : S.card ≤ b) :
    ∃ p : V → Fin b, Ports S p ∧ (∀ x ∈ S, ∀ y ∈ S, p x ≤ p y → s y ≤ s x) ∧
      (∀ x ∈ S, ∀ i ≥ p x, ∃ y ∈ S, p y = i) := by
  let v := fun x => s x*S.card + number S x
  have mono {x y} (_hx : x ∈ S) (hy : y ∈ S) (h : v x ≤ v y) : s x ≤ s y := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right S.card (show s y + 1 ≤ s x from h')
    rw [add_mul,one_mul] at hh
    have := number_lt hy
    unfold v at h
    omega
  have inj : Set.InjOn v ↑S := by
    intro x hx y hy he
    have h := le_antisymm (mono hx hy he.le) (mono hy hx he.ge)
    unfold v at he
    rw [h] at he
    exact number_inj hx hy (Nat.add_left_cancel he)
  let e := (S.image v).orderIsoOfFin (card_image_iff.mpr inj)
  let r (x) (hx : x ∈ S) := e.symm ⟨v x,mem_image_of_mem v hx⟩
  let p := fun x => if h : x ∈ S then
      (⟨b-1-(r x h).val,by omega⟩ : Fin b) else ⟨0,hb⟩
  have hp (x) (hx : x ∈ S) : (p x).val = b-1-(r x hx).val := by simp [p,hx]
  have hv (x) (hx : x ∈ S) : (e (r x hx)).val = v x := by simp [r]
  have hle (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : p x ≤ p y) :
      v y ≤ v x := by
    rw [← hv x hx,← hv y hy]
    exact e.monotone (show r y hy ≤ r x hx by
      have := hp x hx; have := hp y hy; omega)
  refine ⟨p,fun x hx y hy he => inj hx hy (le_antisymm (hle y hy x hx he.ge)
    (hle x hx y hy he.le)),fun x hx y hy he => mono hy hx (hle x hx y hy he),?_⟩
  intro x hx i hi
  have h' := hp x hx
  let j : Fin S.card := ⟨b-1-i.val,by omega⟩
  obtain ⟨y,hy,he⟩ := mem_image.mp (e j).property
  have hr : r y hy = j := e.injective (Subtype.ext ((hv y hy).trans he))
  refine ⟨y,hy,Fin.ext ?_⟩
  rw [hp y hy,hr]
  change b-1-(b-1-i.val) = i.val
  omega

end TW
