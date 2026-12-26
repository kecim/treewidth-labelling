module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Log

/-!
# Adjacency labelling for graphs of bounded treewidth

All graphs have finite vertex sets, may have isolated vertices, and are
simple and undirected. Logs are binary, with the ceiling taken in ℕ.
-/

@[expose] public section

namespace Labelling

/-- A tree decomposition of width at most k. Each vertex occurs in a nonempty
connected set of bags. The endpoints of every edge occur together in some bag. -/
def TreewidthAtMost {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (A : SimpleGraph T) (bag : T → Finset V),
    A.IsTree ∧ (∀ t, (bag t).card ≤ k+1) ∧
    (∀ x, (A.induce {t | x ∈ bag t}).Connected) ∧
    ∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t

/-- A single decoder on binary strings, uniform over graph sizes.
The labellings may use strings of different lengths and need not be injective.
Correctness is required on all ordered pairs, including equal vertices. -/
def Admits (k c : ℕ) : Prop :=
  ∃ dec : List Bool → List Bool → Bool,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), TreewidthAtMost G k →
      ∃ lab : V → List Bool,
        (∀ x, (lab x).length ≤ Nat.clog 2 (Fintype.card V) + c) ∧
        ∀ x y, dec (lab x) (lab y) = true ↔ G.Adj x y

/-- Theorem 1. One decoder for all sizes at a fixed width, with an explicit
additive term of order k log k. -/
theorem theorem1 (k : ℕ) :
    Admits k (2^37 * (k+1) * Nat.clog 2 (k+2)) := by
  sorry

/-- Theorem 2. At every width the minimum overhead exists. From width 2^38
onwards it is at least k times the ceiling of log₂ k, divided by 48. -/
theorem theorem2 (k : ℕ) :
    ∃ c : ℕ, Admits k c ∧ (∀ d, Admits k d → c ≤ d) ∧
      (2^38 ≤ k → k * Nat.clog 2 k ≤ 48 * c) := by
  sorry

end Labelling
