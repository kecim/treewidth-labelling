module

public import Treewidth.Estimates

/-!
# The terminal range

The elementary scheme is used up to log M = b^12. Two further ranges
are covered by one cut each. The transition at each of these two cuts
costs at most 4 b p additional bits.
-/

@[expose] public section

namespace TW

variable {k b p e s u c : ℕ}

theorem paid_cut (h : Params k b p) (hu : e+1 ≤ 2^u) (hs : s ≤ e)
    (pay : b^4*(u+p) ≤ s) (sub : Universal k (2^s) (2^(s+c))) :
    Universal k (2^e) (2^(e+(c+4*b*p))) := by
  obtain ⟨he,h1,h2⟩ := expo_ok h e s
  apply (one_cut h.ports hs he h1 h2 sub).weaken
  have ha := bitmono (flat_rows h hu s) (show (e-s)+b^4*(u+p) ≤ e by omega)
  have hb := h.big; have hp := h.small
  have hd := bitmul (bitmul (slot_bits h) (bitmul (by decide : 32 ≤ 2^5)
    (le_refl (2^(e-s))))) (bitmul (le_refl (2^(s+c))) (le_refl (2^b)))
  have hh : (4+p)*b + b + 6 ≤ 4*b*p := by nlinarith
  exact bitmono (bitsum (bitmono ha (show e ≤ e+c+4*b*p-1 by omega))
    (bitmono hd (by omega))) (by omega)

theorem base_case (h : Params k b p) (he : e ≤ b^12) :
    Universal k (2^e) (2^(e+128*b*p)) := by
  have hb := h.big; have hp := h.small
  have ha := pool_bits h (bitinc (he.trans (bitpow h.bits 12)))
  apply (elementary k b e h.ports).weaken
  exact bitmono (bitmul (le_refl (2^e)) (bitpow ha _)) (by nlinarith)

theorem stage_one (h : Params k b p) (he : e ≤ 2^(b^6)) :
    Universal k (2^e) (2^(e+132*b*p)) := by
  have hb := h.big; have hp := h.le
  by_cases hs : e ≤ b^12
  · exact (base_case h hs).weaken (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hpay : b^4*(b^6+1+p) ≤ b^12 := by
    have h1 : b ≤ b^6 := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 6)
    have h2 : b^6+1+p ≤ b^8 := by
      have hh := Nat.mul_le_mul_right (b^6) (by nlinarith : 3 ≤ b^2)
      nlinarith
    exact (Nat.mul_le_mul_left _ h2).trans_eq (by ring)
  rw [show 132*b*p = 128*b*p+4*b*p by ring]
  exact paid_cut h (bitinc he) (by omega) hpay (base_case h le_rfl)

theorem terminal (h : Params k b p) (he : e ≤ 2^(2^threshold b p)) :
    Universal k (2^e) (2^(e+136*b*p)) := by
  have hb := h.big; have hp := h.le
  by_cases hs : e ≤ 2^(b^6)
  · exact (stage_one h hs).weaken (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hpay : b^4*(2^threshold b p+1+p) ≤ 2^(b^6) := by
    have hl := scale_bound h
    have h1 : p ≤ threshold b p := by unfold threshold; nlinarith
    have h2 : 2^threshold b p+1+p ≤ 2^(threshold b p+1) := by
      rw [pow_succ]; have := bit_next (threshold b p); omega
    have h3 := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 4 ≤ 6)
    have h4 : b ≤ b^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
    exact bitmono (bitmul (bitpow h.bits 4) h2)
      (by nlinarith [Nat.mul_le_mul_right (b^3) (by omega : 8 ≤ b)])
  rw [show 136*b*p = 132*b*p+4*b*p by ring]
  exact paid_cut h (bitinc he) (by omega) hpay (stage_one h le_rfl)

end TW
