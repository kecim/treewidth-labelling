module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Log

/-!
# Adjacency labelling for graphs of bounded treewidth

A rooted tree is represented by words, ordered by prefix. One can give the children
of each node distinct letters and put empty bags at all unused words. In the converse
direction, for a finite graph take the prefix closure of one witness per vertex and
one per edge. This is a finite tree, and the support of each vertex stays connected.
-/

@[expose] public section

namespace TW

/-- A tree decomposition with bags of size at most `k+1`. Every vertex has a
highest occurrence and occurs on the path from there to any other occurrence. -/
def Width {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (α : Type) (bag : List α → Finset V),
    (∀ t, (bag t).card ≤ k + 1) ∧
    (∀ x, ∃ t, x ∈ bag t ∧ ∀ s, x ∈ bag s →
      t <+: s ∧ ∀ u, t <+: u → u <+: s → x ∈ bag u) ∧
    (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t)

/-- One decoder for all sizes. Encodings use arbitrary binary strings of at most
the specified length. No injectivity is imposed, and the test includes equal inputs. -/
def Admits (k c : ℕ) : Prop :=
  ∃ dec : List Bool → List Bool → Bool,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Width G k →
      ∃ lab : V → List Bool,
        (∀ x, (lab x).length ≤ Nat.clog 2 (Fintype.card V) + c) ∧
        ∀ x y, dec (lab x) (lab y) = true ↔ G.Adj x y

end TW
