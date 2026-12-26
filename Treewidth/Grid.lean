module

public import Treewidth.Slots
public import Treewidth.Layout

/-!
# Rounding and consecutive intervals

We round to a short mantissa at a dyadic scale. All estimates are in
natural numbers, with the denominator cleared.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V A : Type} {S : Finset V} {w : V → ℕ} {x y : V}

theorem one_le_sum (hx : x ∈ S) : w x ≤ ∑ z ∈ S, w z :=
  single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hx

/-- Exclusive prefix sum, with ties broken by a supplied unique index. -/
def before (S : Finset V) (id w : V → ℕ) (x : V) :=
  ∑ y ∈ S with id y < id x, w y

variable {id : V → ℕ}

theorem before_le (hx : x ∈ S) :
    before S id w x + w x ≤ ∑ z ∈ S, w z := by
  let R := S.filter fun y => id y < id x
  have hn : x ∉ R := by simp [R]
  rw [show before S id w x = ∑ z ∈ R, w z from rfl,add_comm,← sum_insert hn]
  exact sum_le_sum_of_subset (insert_subset hx (filter_subset _ _))

theorem before_sep (hx : x ∈ S) (h : id x < id y) :
    before S id w x + w x ≤ before S id w y := by
  have ht := before_le (id:=id) (w:=w) (mem_filter.mpr ⟨hx,h⟩ :
    x ∈ S.filter (fun z => id z < id y))
  unfold before at *
  rw [filter_filter] at ht
  exact le_trans (Nat.add_le_add_right (sum_le_sum_of_subset (by
    intro z hz
    obtain ⟨hs,hi⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hs,hi.trans h,hi⟩)) _) ht

theorem before_unique (hx : x ∈ S) (hy : y ∈ S)
    (hi : Set.InjOn id ↑S)
    (h1 : before S id w x < before S id w y + w y)
    (h2 : before S id w y < before S id w x + w x) : x = y := by
  rcases lt_trichotomy (id x) (id y) with h|h|h
  · exact False.elim (Nat.not_le.mpr h2 (before_sep hx h))
  · exact hi hx hy h
  · exact False.elim (Nat.not_le.mpr h1 (before_sep hy h))

namespace Grid
variable {e r n m z i : ℕ}

def up (g n : ℕ) := (n + (g-1))/g * g

theorem up_bounds (n : ℕ) {g : ℕ} (hg : 0 < g) :
    n ≤ up g n ∧ up g n ≤ n+(g-1) := by
  have h := Nat.div_add_mod (n+(g-1)) g
  rw [mul_comm g] at h
  have := Nat.mod_lt (n+(g-1)) hg
  unfold up
  omega

def width (r i : ℕ) := 2^i / r + 1

def rounded (r n : ℕ) := up (width r (Nat.log 2 n)) n

def choices (r e : ℕ) : Finset ℕ :=
  (range (e+1) ×ˢ range (2*r+2)).image fun p => p.2 * width r p.1

def count (r e : ℕ) := (e+1)*(2*r+2)

theorem choices_size (r e : ℕ) : (choices r e).card ≤ count r e := by
  unfold choices count
  exact card_image_le.trans (by simp)

theorem rounded_spec (hr : 0 < r) (hn : 0 < n) (he : n ≤ 2^e) :
    n ≤ rounded r n ∧ r * rounded r n ≤ (r+1)*n ∧ rounded r n ∈ choices r e := by
  let j := Nat.log 2 n
  let g := width r j
  have hg : 0 < g := Nat.succ_pos _
  obtain ⟨h1,h2⟩ := up_bounds n hg
  change n ≤ up g n ∧ r * up g n ≤ _ ∧ up g n ∈ _
  refine ⟨h1,?_,?_⟩
  · have hh : r*(g-1) ≤ n := (Nat.mul_div_le (2^j) r).trans
      (Nat.pow_log_le_self _ hn.ne')
    have := Nat.mul_le_mul_left r h2
    rw [mul_add] at this
    rw [add_mul,one_mul]
    omega
  · have hj : j ≤ e := by
      have := Nat.log_mono_right (b:=2) he
      rwa [Nat.log_pow (by decide)] at this
    have hu : n < 2*(r*g) := by
      have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      rw [pow_succ'] at hl
      exact hl.trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ hr) (by decide))
    have ht : (n+(g-1))/g < 2*r+2 := by
      rw [Nat.div_lt_iff_lt_mul hg,add_mul,mul_assoc]
      omega
    exact mem_image.mpr ⟨(j,(n+(g-1))/g),mem_product.mpr
      ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hj),mem_range.mpr ht⟩,rfl⟩

def expand (r n : ℕ) := n + n/r

theorem expand_spec (hr : 0 < r) (n : ℕ) :
    n ≤ expand r n ∧ expand r n ≤ 2*n ∧
    (r+1)*(n-1) ≤ r*expand r n ∧ r*expand r n ≤ (r+1)*n := by
  have hm := Nat.div_le_self n r
  have h := Nat.lt_mul_div_succ n hr
  rw [mul_add,mul_one] at h
  have hu := Nat.mul_div_le n r
  unfold expand
  rw [Nat.mul_sub,add_mul,one_mul,mul_one,mul_add]
  have hn := Nat.zero_le (n/r)
  have hd : n + 1 ≤ r * (n/r) + r := h
  omega

theorem round_twice (hr : 0 < r) (hn : 0 < n) (he : 2*n ≤ 2^e) :
    let d := rounded r (expand r n)
    n ≤ d ∧ d ≤ 4*n ∧ (r+1)*(n-1) ≤ r*d ∧ r^2*d ≤ (r+1)^2*n ∧ d ∈ choices r e := by
  obtain ⟨h1,h2,h3,h4⟩ := expand_spec hr n
  obtain ⟨hl,hu,hm⟩ := rounded_spec hr (hn.trans_le h1) (h2.trans he)
  refine ⟨h1.trans hl,?_,h3.trans (Nat.mul_le_mul_left _ hl),?_,hm⟩
  · have h : rounded r (expand r n) ≤ 2 * expand r n := by
      apply Nat.le_of_mul_le_mul_left _ hr
      rw [← mul_assoc]
      exact hu.trans (Nat.mul_le_mul_right _ (by omega))
    omega
  · rw [sq,sq,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left r hu).trans (by
      rw [mul_left_comm r]
      exact Nat.mul_le_mul_left _ h4)

end Grid
end TW
