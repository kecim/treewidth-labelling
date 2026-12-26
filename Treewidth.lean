module

public import Treewidth.Upper
public import Treewidth.Lower

/-!
# Optimal adjacency labelling for graphs of bounded treewidth

The upper and lower bounds meet in order, and neither uses a complexity
restriction on the decoder.
-/

public section

namespace TW

theorem upper (k : ℕ) : Admits k (2^37*(k+1)*Nat.clog 2 (k+2)) :=
  upper_bound k

theorem lower (k c : ℕ) (hk : 2^38 ≤ k) (hc : Admits k c) :
    k * Nat.clog 2 k ≤ 48*c :=
  Witness.lower_bound k c (by exact hk) hc

theorem least_overhead (k : ℕ) :
    ∃ c : ℕ, Admits k c ∧ (∀ d, Admits k d → c ≤ d) ∧
      c ≤ 2^37*(k+1)*Nat.clog 2 (k+2) ∧
      (2^38 ≤ k → k * Nat.clog 2 k ≤ 48*c) := by
  classical
  have he : ∃ c, Admits k c := ⟨_,upper k⟩
  have h := Nat.find_spec he
  exact ⟨Nat.find he,h,fun _ hd => Nat.find_min' he hd,
    Nat.find_min' he (upper k),fun hk => lower k _ hk h⟩

end TW
