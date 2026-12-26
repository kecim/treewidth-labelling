module

public import Treewidth.Join

/-!
# Discrete scales

A scale M = 2^e is bracketed by 2^(2^(j-1)) ≤ e ≤ 2^(2^j).
The parameter in the space inequality is u = 2^j. A full cut uses
B = 2^(u^32) and 2^(2j) as the accuracy parameter of interval packing.
A directory is allowed floor(u/1024) bits.
-/

@[expose] public section

namespace TW.Scale
open Dir

def block (e j : ℕ) := 2^(e-8*j)
def cap (j : ℕ) := 2^(2^j/1024)
def overhead (b p : ℕ) := 65536*b*p
def child (j : ℕ) := 2^(32*j)
def accuracy (j : ℕ) := 2^(2*j)

variable {k b p e u i j n : ℕ}

theorem sq_le (hn : 16 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2]; nlinarith

theorem large_j (h : Params k b p) (hj : threshold b p < j) : 65536 ≤ j := by
  have hb := h.big; have hp := h.small
  unfold threshold at hj
  nlinarith

theorem params_j (h : Params k b p) (hj : threshold b p < j) :
    b ≤ j ∧ p ≤ j ∧ (p+1)*b ≤ j/2 := by
  have hb := h.big; have hp := h.small; have := h.le
  unfold threshold at hj
  exact ⟨by nlinarith,by nlinarith,(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by nlinarith)⟩

/-- At each step the logarithm of the child scale has a shorter description. -/
theorem next (hj : 65536 ≤ j) :
    ∃ i, 6 ≤ i ∧ i < j ∧ 2^i ≤ 64*j ∧ 4*2^i ≤ 2^j ∧
      2^(2^(i-1)) ≤ child j ∧ child j ≤ 2^(2^i) := by
  let i := Nat.clog 2 (32*j)
  have hlo : 2^(i-1) < 32*j := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hhi : 32*j ≤ 2^i := Nat.le_pow_clog (by decide) _
  have h6 : 6 ≤ i := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 6 by omega)
    omega
  have hu : 2^i ≤ 64*j := by
    have he : 2^(i-1)*2 = 2^i := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have hv : 4*2^i ≤ 2^j := by nlinarith [sq_le (show 16 ≤ j by omega)]
  have hi : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  exact ⟨i,h6,hi,hu,hv,Nat.pow_le_pow_right (by decide) hlo.le,Nat.pow_le_pow_right
    (by decide) hhi⟩

theorem gap (hj : 65536 ≤ j) (he : 2^(2^(j-1)) ≤ e) :
    child j + 8*j + 2 ≤ e ∧ 2^j+1+8*j ≤ e := by
  have hl := sq_le (show 16 ≤ j-1 by omega)
  have h1 : 32*j+2 ≤ 2^(j-1) := by
    have hs : j-1+1 = j := by omega
    nlinarith
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2) h1).trans he
  rw [pow_add 2 (32*j) 2] at h2
  have h3 := bit_next (32*j)
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 32*j by omega)
  unfold child
  constructor <;> omega

theorem base_grid (hj : 6 ≤ j) (he : 2^(2^(j-1)) ≤ e) : 8*j ≤ e := by
  have hl : j+3 ≤ 2^(j-1) := by
    clear he
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-1 = j-1+1 by omega,pow_succ]; omega
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans he
  rw [pow_add] at hh
  have := bit_self j
  omega

theorem block_ratio (he : 8*j ≤ e) : 2^e = 2^(8*j)*block e j := by
  unfold block
  rw [← pow_add,Nat.add_sub_of_le he]

theorem type_cost (h : Params k b p) (hj : threshold b p < j)
    (hi : 2^i ≤ 64*j) : types b (cap i) ≤ 2^(j/2) := by
  have hb := h.big; have hp := h.small
  have hh : (2^i/1024) + (p+1)*b ≤ j/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have hl := Nat.div_mul_le_self (2^i) 1024
    unfold threshold at hj
    nlinarith
  exact bitmono (bitmul (le_refl (cap i) : cap i ≤ 2^(2^i/1024))
    (bitpow (bitinc h.bits) b)) hh

theorem main_grid (hj : 65536 ≤ j) (he : 2^(2^(j-1)) ≤ e)
    (ht : n ≤ 2^(j/2)) :
    4*(2^j)^2*2^child j ≤ 2^e ∧
    2*(2^j)^2*((1+n)*block e j) ≤ 2^e ∧
    (dirs n (block e j) (2^e)).card ≤ cap j := by
  obtain ⟨hg,ha⟩ := gap hj he
  have hl : 8*j ≤ e := base_grid (by omega) he
  have hx : 1+n ≤ 2^(j/2+1) := by rw [add_comm]; exact bitinc ht
  have hq : 0 < block e j := by unfold block; positivity
  refine ⟨?_,?_,?_⟩
  · exact bitmono (bitmul (bitmul (by decide : 4 ≤ 2^2)
      (bitpow (le_refl (2^j)) 2)) (le_refl (2^child j))) (by omega)
  · exact bitmono (bitmul (bitmul (by decide : 2 ≤ 2^1) (bitpow (le_refl (2^j)) 2))
      (bitmul hx (le_refl (2^(e-8*j))))) (by omega)
  rw [dirs_card,block_ratio hl,Nat.mul_div_cancel _ hq]
  apply bitmono (bitpow (bitinc (le_refl (2^(8*j)))) _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  have hh : (8*j+1)*1024 ≤ 2^(j-j/2) := by
    have hl' : j ≤ 2*(j-j/2) := by omega
    have hl'' : 32768 ≤ j-j/2 := by omega
    have hs := sq_le (show 16 ≤ j-j/2 by omega)
    nlinarith only [hl',hl'',hs]
  rw [mul_right_comm]
  exact (bitmul hh ht).trans_eq (by rw [Nat.sub_add_cancel (by omega)])

theorem accuracy_ok (h : Params k b p) (hj : threshold b p < j) :
    4*b*(2^j+1) ≤ accuracy j := by
  have h0 := large_j h hj
  have h1 := (params_j h hj).1
  have h2 : 8*b ≤ 2^j := by nlinarith [sq_le (show 16 ≤ j by omega)]
  rw [accuracy,two_mul,pow_add]
  nlinarith [Nat.mul_le_mul_right (2^j) h2,bit_self j]

end TW.Scale
