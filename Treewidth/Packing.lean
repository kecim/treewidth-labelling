module

public import Treewidth.Grid

/-!
# Packing keyed intervals with small overhead

Round positive weights to dyadic mantissas and group equal rounded weights.
Each group reserves equally long slots. Process the groups in nondecreasing
order of total slot length. A small allowance for alignment ensures that
the offset of a group can be specified by a small integer.
-/

@[expose] public section

namespace TW
open Finset Grid
open scoped Classical

abbrev Interval := ℕ × ℕ

/-- A position in an interval, using a half-open convention. -/
def InSlot (z : ℕ) (p : Interval) := p.1 ≤ z ∧ z < p.1 + p.2

structure Packed {K : Type} (S : Finset K) (w : K → ℕ)
    (I : K → Interval) (R : ℕ) : Prop where
  fits : ∀ x ∈ S, w x ≤ (I x).2 ∧ (I x).1 + (I x).2 ≤ R
  uniq : ∀ x ∈ S, ∀ y ∈ S, ∀ z, InSlot z (I x) → InSlot z (I y) → x = y

namespace Grid

variable {K : Type} [DecidableEq K] {r e : ℕ}

/-- The padded block containing a group of slots. -/
def offset (r t j : ℕ) := j * (t/r+1)

theorem align (hr : 0 < r) (C : Finset ℕ) (t : ℕ → ℕ) :
    ∃ b : ℕ → ℕ,
      (∀ c ∈ C, (∃ j ∈ range (2*r*C.card+2), b c = offset r (t c) j) ∧
        b c + t c ≤ ∑ y ∈ C, expand r (t y)) ∧
      ∀ c ∈ C, ∀ c' ∈ C, ∀ z, b c ≤ z → z < b c + t c →
        b c' ≤ z → z < b c' + t c' → c = c' := by
  let id := fun c => t c * C.card + number C c
  let w := fun c => expand r (t c)
  let a := before C id w
  let b := fun c => up (t c / r + 1) (a c)
  have imp (x y) (hx : x ∈ C) (h : id x ≤ id y) (hy : y ∈ C) : t x ≤ t y := by
    by_contra! hh
    have := Nat.mul_le_mul_right C.card (show t y+1 ≤ t x from hh)
    rw [add_mul,one_mul] at this
    have := number_lt hy
    unfold id at h
    omega
  have inj : Set.InjOn id ↑C := by
    intro x hx y hy he
    have ht := Nat.le_antisymm (imp x y hx he.le hy) (imp y x hy he.ge hx)
    apply number_inj hx hy
    unfold id at he
    rwa [ht, Nat.add_left_cancel_iff] at he
  have pad (c) : a c ≤ b c ∧ b c + t c ≤ a c + w c := by
    have hh := up_bounds (a c) (Nat.succ_pos (t c / r))
    change a c ≤ b c ∧ b c ≤ a c + _ at hh
    unfold w expand
    have := Nat.zero_le (t c / r)
    omega
  refine ⟨b,?_,?_⟩
  · intro c hc
    refine ⟨?_,(pad c).2.trans (before_le hc)⟩
    have ha : a c ≤ C.card * (2*t c) := by
      have hh := sum_le_card_nsmul (C.filter fun x => id x < id c) w (2*t c)
        (fun x hx => (expand_spec hr (t x)).2.1.trans (Nat.mul_le_mul_left _
          (imp x c (mem_filter.mp hx).1 (mem_filter.mp hx).2.le hc)))
      rw [smul_eq_mul] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
    let g := t c / r + 1
    have hg : 0 < g := Nat.succ_pos _
    have hl : a c ≤ 2*r*C.card*g := by
      calc
        _ ≤ C.card*(2*t c) := ha
        _ ≤ C.card*(2*(r*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.lt_mul_div_succ _ hr).le)
        _ = _ := by ring
    refine ⟨(a c + (g-1))/g,mem_range.mpr ?_,rfl⟩
    rw [Nat.div_lt_iff_lt_mul hg,add_mul]
    omega
  · intro c hc c' hc' z h1 h2 h3 h4
    have := pad c
    have := pad c'
    exact before_unique (id:=id) (w:=w) hc hc' inj
      (show a c < a c' + w c' by omega) (show a c' < a c + w c by omega)

omit [DecidableEq K] in
theorem grid_space {S : Finset K} {w c : K → ℕ} (C : Finset ℕ) (d : ℕ → ℕ)
    (hC : ∀ x ∈ S, c x ∈ C)
    (hc : ∀ x ∈ S, r*c x ≤ (r+1)*w x)
    (hd : ∀ j ∈ C, r^2*d j ≤ (r+1)^2 * (S.filter fun x => c x = j).card)
    (hr : 0 < r) :
    r^4 * (∑ j ∈ C, expand r (d j*j)) ≤ (r+1)^4 * (∑ x ∈ S, w x) := by
  rw [← sum_fiberwise_of_maps_to (t:=C) (g:=c) hC w,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  let T := S.filter fun x => c x = j
  have h : r*(T.card*j) ≤ (r+1)*∑ x ∈ T, w x := by
    have he : T.card*j = ∑ x ∈ T, c x :=
      (sum_const_nat fun x hx => (mem_filter.mp hx).2).symm
    rw [he,mul_sum,mul_sum]
    exact sum_le_sum (fun x hx => hc x (mem_filter.mp hx).1)
  calc
    _ = r*r^2*(r*expand r (d j*j)) := by ring
    _ ≤ r*r^2*((r+1)*(d j*j)) := Nat.mul_le_mul_left _ (expand_spec hr _).2.2.2
    _ = (r+1)*j*r*(r^2*d j) := by ring
    _ ≤ (r+1)*j*r*((r+1)^2*T.card) := Nat.mul_le_mul_left _ (hd j hj)
    _ = (r+1)^3*(r*(T.card*j)) := by ring
    _ ≤ (r+1)^3*((r+1)*∑ x ∈ T, w x) := Nat.mul_le_mul_left _ h
    _ = (r+1)^4*(∑ x ∈ T, w x) := by ring

/-- Number of possibilities for the interval of a specified key. -/
def records (r e : ℕ) :=
  count r e * count r e * (2*r*count r e + 2) * (r*(4*e))

/-- The palette is fixed before the keys and weights are selected. -/
theorem pack (U : Finset K) (hr : 0 < r) (he : 0 < e) (hU : U.card ≤ 2^e) :
    ∃ P : K → Finset Interval, (∀ x, (P x).card ≤ records r e) ∧
      ∀ S ⊆ U, ∀ w : K → ℕ, (∀ x ∈ S, 0 < w x) →
        4*(∑ x ∈ S, w x) ≤ 2^e →
        ∃ (I : K → Interval) (R : ℕ), Packed S w I R ∧
          (∀ x ∈ S, I x ∈ P x) ∧ r^4*R ≤ (r+1)^4*(∑ x ∈ S, w x) := by
  have tables (d : ℕ) : ∃ row : K → Finset ℕ, (∀ x, (row x).card ≤ r*(4*e)) ∧
      (0 < d → d ≤ 2^e → ∀ T ⊆ U, (r+1)*(T.card-1) ≤ r*d → T.card ≤ d →
        ∃ f : K → ℕ, Set.InjOn f ↑T ∧ ∀ x ∈ T, f x ∈ row x ∧ f x < d) := by
    by_cases h : 0 < d ∧ d ≤ 2^e
    · obtain ⟨row,h1,h2⟩ := Slots.lists U hr he hU h.1 h.2
      exact ⟨row,h1,fun _ _ => h2⟩
    · exact ⟨fun _ => ∅,by simp,fun a b => False.elim (h ⟨a,b⟩)⟩
  let row := fun d => (tables d).choose
  let A := choices r e
  let H := 2*r*count r e+2
  let P := fun x => ((A ×ˢ A) ×ˢ range H).biUnion fun z =>
    (row z.1.2 x).image fun i => (offset r (z.1.2*z.1.1) z.2 + i*z.1.1,z.1.1)
  refine ⟨P,?_,?_⟩
  · intro x
    unfold P
    refine card_biUnion_le.trans ?_
    have h := sum_le_card_nsmul ((A ×ˢ A) ×ˢ range H)
      (fun z => ((row z.1.2 x).image fun i =>
        (offset r (z.1.2*z.1.1) z.2 + i*z.1.1,z.1.1)).card)
      (r*(4*e)) (fun z _ => card_image_le.trans ((tables z.1.2).choose_spec.1 x))
    rw [smul_eq_mul,card_product,card_product,card_range] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (choices_size _ _) (choices_size _ _))))
  intro S hs w hw hsum
  let c := fun x => rounded r (w x)
  let C := S.image c
  let T := fun j => S.filter fun x => c x = j
  let d := fun j => rounded r (expand r (T j).card)
  have small (x) (hx : x ∈ S) : w x ≤ c x ∧ r*c x ≤ (r+1)*w x ∧ c x ∈ A :=
    rounded_spec hr (hw x hx) ((one_le_sum hx).trans (by omega))
  have hc : C ⊆ A := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (small x hx).2.2
  have sub (j) : T j ⊆ U := (filter_subset _ _).trans hs
  have ht (j) (hj : j ∈ C) : 0 < j ∧ 0 < (T j).card ∧ (T j).card ≤ d j ∧
      (r+1)*((T j).card-1) ≤ r*d j ∧ r^2*d j ≤ (r+1)^2 * (T j).card ∧
      d j ∈ A ∧ d j ≤ 2^e := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hn := card_pos.mpr (show (T (c x)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
    have hbound : (T (c x)).card ≤ ∑ x ∈ S, w x := by
      exact (card_filter_le _ _).trans (by
        simpa using sum_le_sum (s:=S) (f:=fun _ => 1) (g:=w) (fun y hy => hw _ hy))
    obtain ⟨ha,hb,hc,hd,he⟩ := round_twice (e:=e) hr hn (by omega)
    exact ⟨(hw x hx).trans_le (small x hx).1,hn,ha,hc,hd,he,hb.trans (by omega)⟩
  have assign (j) : ∃ f : K → ℕ, j ∈ C →
      Set.InjOn f ↑(T j) ∧ ∀ x ∈ T j, f x ∈ row (d j) x ∧ f x < d j := by
    by_cases hj : j ∈ C
    · obtain ⟨_,hn,ha,hb,_,_,he'⟩ := ht j hj
      obtain ⟨f,hf⟩ := (tables (d j)).choose_spec.2 (hn.trans_le ha) he' _ (sub j) hb ha
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hj h)⟩
  let f := fun j => (assign j).choose
  let t := fun j => d j*j
  obtain ⟨b,hb,hsep⟩ := align hr C t
  let I := fun x => (b (c x) + f (c x) x*c x,c x)
  let R := ∑ j ∈ C, expand r (t j)
  have mem (x) (hx : x ∈ S) := (assign (c x)).choose_spec (mem_image_of_mem c hx)
  have rowmem (x) (hx : x ∈ S) : f (c x) x ∈ row (d (c x)) x ∧ f (c x) x < d (c x) :=
    (mem x hx).2 _ (mem_filter.mpr ⟨hx,rfl⟩)
  have fits (x) (hx : x ∈ S) : (I x).1+(I x).2 ≤ b (c x)+t (c x) := by
    dsimp [I,t]
    rw [add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (rowmem x hx).2) _
  refine ⟨I,R,⟨?_,?_⟩,?_,?_⟩
  · exact fun x hx => ⟨(small x hx).1,(fits x hx).trans (hb _ (mem_image_of_mem c hx)).2⟩
  · intro x hx y hy z h1 h2
    have eq := hsep _ (mem_image_of_mem c hx) _ (mem_image_of_mem c hy) z
      ((Nat.le_add_right _ _).trans h1.1) (h1.2.trans_le (fits x hx))
      ((Nat.le_add_right _ _).trans h2.1) (h2.2.trans_le (fits y hy))
    apply (mem y hy).1
    · exact mem_filter.mpr ⟨hx,eq⟩
    · exact mem_filter.mpr ⟨hy,rfl⟩
    change f (c y) x = f (c y) y
    simp only [InSlot,I,eq] at h1 h2
    rcases lt_trichotomy (f (c y) x) (f (c y) y) with l|l|l
    · have h := Nat.mul_le_mul_right (c y) l
      rw [Nat.succ_mul] at h
      omega
    · exact l
    · have h := Nat.mul_le_mul_right (c y) l
      rw [Nat.succ_mul] at h
      omega
  · intro x hx
    have hj := mem_image_of_mem c hx
    obtain ⟨j,hj',heq⟩ := (hb _ hj).1
    have hbound : j < H := (mem_range.mp hj').trans_le (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ ((card_le_card hc).trans (choices_size r e))) _)
    exact mem_biUnion.mpr ⟨((c x,d (c x)),j),mem_product.mpr ⟨mem_product.mpr
      ⟨hc hj,(ht _ hj).2.2.2.2.2.1⟩,mem_range.mpr hbound⟩,mem_image.mpr
      ⟨f (c x) x,(rowmem x hx).1,by dsimp [I]; rw [heq]⟩⟩
  · exact grid_space (S:=S) (w:=w) (c:=c) C d (fun _ hx => mem_image_of_mem _ hx)
      (fun _ hx => (small _ hx).2.1) (fun j hj => (ht j hj).2.2.2.2.1) hr

end Grid
end TW
