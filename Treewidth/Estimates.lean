module

public import Treewidth.Single

/-!
# Explicit capacity estimates

Write b for the port budget, p for a bound on its bit length, and u for a
bound on the bit length of the exponent e of the current scale. Constants
are chosen for convenient inequalities, without any attempt to optimize them.
-/

@[expose] public section

namespace TW
open Finset

structure Params (k b p : ℕ) : Prop where
  ports : 10*(k+1)+2 ≤ b
  big : 65536 ≤ b
  small : 16 ≤ p
  bits : b ≤ 2^p
  le : p ≤ b

def expo (b e : ℕ) := (e+1)*b^4
def threshold (b p : ℕ) := 4096*b*p

variable {k b p e s r u v t i j x y : ℕ}

theorem bitmul (hx : x ≤ 2^i) (hy : y ≤ 2^j) : x*y ≤ 2^(i+j) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem bitpow (hx : x ≤ 2^i) (n : ℕ) : x^n ≤ 2^(i*n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx n

theorem bitsum (hx : x ≤ 2^i) (hy : y ≤ 2^i) : x+y ≤ 2^(i+1) := by
  rw [pow_succ]; omega

theorem bitinc (hx : x ≤ 2^i) : x+1 ≤ 2^(i+1) :=
  bitsum hx (Nat.one_le_pow _ _ (by decide))

theorem bitmono (hx : x ≤ 2^i) (hi : i ≤ j) : x ≤ 2^j :=
  hx.trans (Nat.pow_le_pow_right (by decide) hi)

theorem bit_self (i : ℕ) : i ≤ 2^i := Nat.lt_two_pow_self.le

theorem bit_next (i : ℕ) : i+1 ≤ 2^i := Nat.lt_two_pow_self

theorem pool_bits (h : Params k b p) (hu : e+1 ≤ 2^u) :
    poolSize (k+1) e + b ≤ 2^(2*u+p+10) := by
  have ha := h.ports
  have h1 := bitmul (by decide : 32 ≤ 2^5) hu
  have h2 : 8*e+26 ≤ 2^(5+u) := le_trans (by omega) h1
  have h3 := bitmul h2 ((show k+1 ≤ b by omega).trans h.bits)
  have h4 := bitinc (bitmul hu (bitmul (by decide : 3 ≤ 2^2) h3))
  exact bitmono (bitsum h4 (bitmono h.bits (by omega))) (by omega)

theorem slot_bits (h : Params k b p) :
    (16*b)^b ≤ 2^((4+p)*b) := bitpow (bitmul (by decide : 16 ≤ 2^4) h.bits) _

theorem expo_ok (h : Params k b p) (e s : ℕ) :
    0 < expo b e ∧ 2^e * poolSize (k+1) e ≤ 2^expo b e ∧
    4*((16*b)^b*(32*2^(e-s))) ≤ 2^expo b e := by
  have hb := h.big
  have hp := h.le
  have hh : e + (2*e+p+10) + ((4+p)*b+8) ≤ expo b e := by
    have h1 : (p+4)*b ≤ (b+4)*b := Nat.mul_le_mul_right _ (by omega)
    have h2 : (b+4)*b + b + 18 ≤ b^4 := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 4)
      nlinarith [Nat.mul_le_mul_right (b*b) (by omega : 10 ≤ b)]
    have h3 := Nat.mul_le_mul_left e (show 3 ≤ b^4 by omega)
    unfold expo; nlinarith
  refine ⟨by omega,?_,?_⟩
  · have hc := (Nat.le_add_right (poolSize (k+1) e) b).trans (pool_bits h (bit_next e))
    exact bitmono (bitmul (le_refl (2^e)) hc) (by omega)
  · have hv := bitmul (by decide : 4 ≤ 2^2) (bitmul (slot_bits h)
      (bitmul (by decide : 32 ≤ 2^5) (le_refl (2^(e-s)))))
    exact bitmono hv (by omega)

theorem record_bits (h : Params k b p) (hu : e+1 ≤ 2^u) (hv : r ≤ 2^v) :
    Grid.records r (expo b e) + 1 ≤ 2^(64*(u+p+v)) := by
  have hp := h.small
  have hE : expo b e ≤ 2^(u+p*4) := bitmul hu (bitpow h.bits 4)
  have hc : Grid.count r (expo b e) ≤ 2^(u+p*4+1+(1+(v+1))) := by
    unfold Grid.count
    rw [show 2*r+2 = 2*(r+1) by omega]
    exact bitmul (bitinc hE) (bitmul (by decide : 2 ≤ 2^1) (bitinc hv))
  have hd := bitmul (bitmul (by decide : 2 ≤ 2^1) hv) hc
  have hi := bitsum hd (bitmono (by decide : 2 ≤ 2^1) (by omega))
  have hf := bitmul hv (bitmul (by decide : 4 ≤ 2^2) hE)
  exact bitmono (bitinc (bitmul (bitmul (bitmul hc hc) hi) hf)) (by omega)

theorem row_bits (h : Params k b p) (hu : e+1 ≤ 2^u) (hv : r ≤ 2^v)
    (s t : ℕ) (flat : Bool) :
    rowCost (k+1) b e (32*2^(e-s)*(k+1)) t r (expo b e) flat ≤
    2^((e-s) + (5+p+(2*u+p+10)*(2*b+1)+64*(u+p+v)*(Word.entries flat b*t))) := by
  have ha := h.ports
  have hz := bitmul (bitmul (by decide : 32 ≤ 2^5) (le_refl (2^(e-s))))
    ((show k+1 ≤ b by omega).trans h.bits)
  exact bitmono (bitmul hz (bitmul (bitpow (pool_bits h hu) _) (bitpow (record_bits h hu hv) _)))
    (by omega)

theorem flat_rows (h : Params k b p) (hu : e+1 ≤ 2^u) (s : ℕ) :
    rowCost (k+1) b e (32*2^(e-s)*(k+1)) 1 1 (expo b e) true ≤
    2^((e-s) + b^4*(u+p)) := by
  have hb := h.big
  have hp := h.small
  apply bitmono (row_bits h hu (by decide : 1 ≤ 2^0) s 1 true)
  have h1 : 5+p+(2*u+p+10)*(2*b+1) ≤ 16*b*(u+p) := by
    have hh := Nat.mul_le_mul (by omega : 2*u+p+10 ≤ 3*(u+p))
      (by omega : 2*b+1 ≤ 3*b)
    nlinarith
  have h2 : 16*b + 64*b^3 ≤ b^4 := by
    have hh : b ≤ b^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
    nlinarith [Nat.mul_le_mul_right (b^3) (by omega : 80 ≤ b)]
  unfold Word.entries
  simp only [ite_true,mul_one,add_zero]
  nlinarith [Nat.mul_le_mul_right (u+p) h2]

theorem scale_bound (h : Params k b p) :
    threshold b p ≤ b^3 := by
  unfold threshold
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right b (show 4096 ≤ b by have := h.big; omega)) h.le
  exact hh.trans_eq (by ring)

end TW
