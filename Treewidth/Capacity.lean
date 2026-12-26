module

public import Treewidth.Scales

/-!
# First-block capacity

The most expensive rows are charged only at separator vertices. Cutting
at scale 2^(u^32) saves u^32 bits in the vertex position, enough for
all records, the directory, the boundary vector, and the low-bit tag.
-/

@[expose] public section

namespace TW.Scale
open Dir

variable {k b p e i j t : ℕ}

theorem saved (h : Params k b p) (hj : threshold b p < j) (ht : t ≤ 2^(j/2)) :
    2^j+1 + (2^j/1024 + (5+p+(2*(2^j+1)+p+10)*(2*b+1) +
        64*((2^j+1)+p+2*j)*(Word.entries false b*t) + b)) + 8*j ≤ child j := by
  obtain ⟨hb,hp,hpb⟩ := params_j h hj
  have hh := large_j h hj
  have hn := bit_self j
  have hB := hb.trans hn
  have hP := hp.trans hn
  have hu : b^b ≤ 2^j := bitmono (bitpow h.bits b) (by rw [add_mul,one_mul] at hpb; omega)
  have he : Word.entries false b * t ≤ 2^(j+(j+j)+j) :=
    bitmul (bitmul hB (bitmul hu hB)) (bitmono ht (by omega))
  have small : 2^j+1 + (2^j/1024 + (5+p+b)) + 8*j ≤ 2^(4+j) := by
    rw [pow_add]
    have := Nat.div_le_self (2^j) 1024
    omega
  have term : (2*(2^j+1)+p+10)*(2*b+1) ≤ 2^(3+j+(2+j)) := by
    apply bitmul <;> rw [pow_add] <;> omega
  have hc : 64*((2^j+1)+p+2*j) ≤ 2^(9+j) := by rw [pow_add]; omega
  have big := bitmul hc he
  have bound := bitsum (bitsum (bitmono small (show 4+j ≤ 10+5*j by omega))
    (bitmono term (by omega))) (bitmono big (by omega))
  exact le_trans (by omega) (bitmono bound (show 10+5*j+1+1 ≤ 32*j by omega))

theorem header_space (h : Params k b p) (hj : threshold b p < j)
    (ht : t ≤ 2^(j/2)) (hl : 2^(2^(j-1)) ≤ e) (he : e ≤ 2^(2^j)) :
    2^(2^j+1)*(cap j*(topCost k b e (child j) t (accuracy j)*2^b)) ≤
      2^overhead b p * block e j := by
  obtain ⟨hs,hg⟩ := gap (large_j h hj) hl
  have hc := row_bits h (bitinc he) (le_refl (2^(2*j))) (child j) t false
  have hv := bitmul (le_refl (2^(2^j+1))) (bitmul (le_refl (2^(2^j/1024)))
    (bitmul hc (le_refl (2^b))))
  unfold block
  rw [← pow_add]
  apply bitmono hv
  have := saved h hj ht
  have := Nat.zero_le (overhead b p)
  omega

theorem terminal_space (h : Params k b p) (hj : j ≤ threshold b p) (e : ℕ) :
    2*(2^(e+136*b*p)*2^b) ≤ 2^overhead b p * block e j := by
  have hb := h.big; have hp := h.small
  have hl : 1+136*b*p+b+8*j ≤ overhead b p := by
    unfold threshold at hj
    unfold overhead
    nlinarith
  unfold block
  rw [← pow_add 2 (overhead b p)]
  apply bitmono (bitmul (by decide : 2 ≤ 2^1)
    (bitmul (le_refl (2^(e+136*b*p))) (le_refl (2^b))))
  omega

theorem produce (h : Params k b p) (j e : ℕ) (hj : 6 ≤ j)
    (hl : 2^(2^(j-1)) ≤ e) (he : e ≤ 2^(2^j)) :
    Works k b (2^overhead b p) (2^e) (block e j) (2^j) (cap j) := by
  have hq : 0 < block e j := by unfold block; positivity
  by_cases hs : j ≤ threshold b p
  · have hh := terminal h (he.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) hs)))
    have hh' : (2^j)^2 * block e j ≤ 2^e :=
      bitmono (bitmul (bitpow (le_refl (2^j)) 2) (le_refl (2^(e-8*j))))
        (by have := base_grid hj hl; omega)
    have hpos : 1 ≤ overhead b p := by have := h.big; have := h.small; unfold overhead; nlinarith
    have hd : 2 ∣ 2^overhead b p := by simpa only [pow_one] using pow_dvd_pow (2 : ℕ) hpos
    exact terminal_works hh (by unfold cap; positivity) (by positivity) hq
      hh' (terminal_space h hs e) hd
  have hj' := Nat.lt_of_not_ge hs
  have hlarge := large_j h hj'
  obtain ⟨i,hi,hij,hi',hv,hl',he'⟩ := next hlarge
  have sub := produce h i (child j) hi hl' he'
  have ht := type_cost h hj' hi'
  obtain ⟨hB,hg,hd⟩ := main_grid hlarge hl ht
  obtain ⟨hs',hcap⟩ := gap hlarge hl
  have hdiv : block (child j) i ∣ block e j := by
    unfold block
    exact pow_dvd_pow _ (by omega)
  have hz : 2^(2^j+1) ∣ 2^overhead b p * block e j :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ (show 2^j+1 ≤ e-8*j by omega)) _
  have hv' : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  exact recursive_step h sub (by unfold cap; positivity) (by omega) (by positivity) hq
    hdiv hv' hv hB hg (by unfold accuracy; positivity) (accuracy_ok h hj')
    hd (header_space h hj' ht hl he) hz
termination_by j

end TW.Scale
