module

public import Treewidth
public import Treewidth.Bridge

/-!
# Optimal adjacency labelling for graphs of bounded treewidth

Main results in terms of finite tree decompositions. The second theorem
includes existence of the least admissible additive constant at every width.
-/

public section

namespace Labelling

/-- Theorem 1. One decoder for all sizes at a fixed width, with an explicit
additive term of order k log k. -/
theorem theorem1 (k : ℕ) :
    Admits k (2^37 * (k+1) * Nat.clog 2 (k+2)) :=
  admits_iff.mpr (TW.upper k)

/-- Theorem 2. At every width the minimum overhead exists. From width 2^38
onwards it is at least k times the ceiling of log₂ k, divided by 48. -/
theorem theorem2 (k : ℕ) :
    ∃ c : ℕ, Admits k c ∧ (∀ d, Admits k d → c ≤ d) ∧
      (2^38 ≤ k → k * Nat.clog 2 k ≤ 48 * c) := by
  obtain ⟨c,hc,hmin,_,hlo⟩ := TW.least_overhead k
  exact ⟨c, admits_iff.mpr hc, fun d hd => hmin d (admits_iff.mp hd), hlo⟩

/-- The lower bound applies to each admissible overhead, with no injectivity
or common-length condition on the labels. -/
theorem lower_bound (k c : ℕ) (hk : 2^38 ≤ k) (hc : Admits k c) :
    k * Nat.clog 2 k ≤ 48 * c :=
  TW.lower k c hk (admits_iff.mp hc)

/-- The upper bound even gives injective labellings of a common length. -/
theorem fixed_length (k : ℕ) :
    ∃ dec : List Bool → List Bool → Bool,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), TreewidthAtMost G k →
        ∃ lab : V → List Bool, Function.Injective lab ∧
          (∀ x, (lab x).length = Nat.clog 2 (Fintype.card V) +
            2^37 * (k+1) * Nat.clog 2 (k+2)) ∧
          ∀ x y, dec (lab x) (lab y) = true ↔ G.Adj x y := by
  obtain ⟨dec,hd⟩ := TW.strings_of_universal (TW.explicit_size k)
  exact ⟨dec, fun V _ G hg => hd V G (to_words hg)⟩

end Labelling
