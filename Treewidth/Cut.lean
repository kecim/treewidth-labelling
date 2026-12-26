module

public import Treewidth.Split

/-!
# Cutting into small regions

The frontier consists of the regions where we stop. The separator vertices
above the frontier form X. Each frontier boundary lies in X together with
the old boundary. Empty regions cause no problem, and sets remove duplicates.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a B : ℕ} {D L R : Region V}
  {C X Y : Finset V} {F J : Finset (Region V)}

/-- Invariants of one region left after a cut. -/
structure Below (G : SimpleGraph V) (a B : ℕ) (D : Region V) (X : Finset V)
    (Q : Region V) : Prop where
  good : Q.Good a
  size : Q.inside.card < B
  sub : Q.inside ⊆ D.inside
  free : Disjoint Q.inside X
  back : Q.bd ⊆ X ∪ D.bd
  cover : ∀ x ∈ Q.inside, ∀ y ∈ D.inside ∪ D.bd, G.Adj x y → y ∈ Q.inside ∪ Q.bd

structure Cut (G : SimpleGraph V) (a B : ℕ) (D : Region V) (X : Finset V)
    (F : Finset (Region V)) : Prop where
  good : D.Good a
  sub : X ⊆ D.inside
  below : ∀ Q ∈ F, Below G a B D X Q
  union : ∀ x ∈ D.inside, x ∈ X ∨ ∃ Q ∈ F, x ∈ Q.inside
  sep : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → Disjoint Q.inside Q'.inside

theorem Cut.sum_le (H : Cut G a B D X F) :
    ∑ Q ∈ F, Q.inside.card ≤ D.inside.card := by
  have hp : (F : Set (Region V)).PairwiseDisjoint Region.inside := by
    intro Q hQ Q' hQ' hn
    exact H.sep Q hQ Q' hQ' hn
  rw [← card_biUnion hp]
  exact card_le_card (biUnion_subset.mpr fun Q hQ => (H.below Q hQ).sub)

theorem Cut.tip (hd : D.Good a) (hs : D.inside.card < B) :
    Cut G a B D ∅ {D} := by
  refine ⟨hd,empty_subset _,?_,fun x hx => Or.inr ⟨D,mem_singleton_self _,hx⟩,?_⟩
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    exact ⟨hd,hs,Subset.refl _,by simp,by simp,fun _ _ _ hy _ => hy⟩
  · simp

theorem Split.lsub (H : Split G a D C L R) : L.inside ⊆ D.inside := by
  rw [H.eq]
  exact subset_union_left.trans subset_union_right

theorem Split.rsub (H : Split G a D C L R) : R.inside ⊆ D.inside := by
  rw [H.eq]
  exact subset_union_right.trans subset_union_right

theorem Below.up {Q : Region V} (h : Below G a B L X Q)
    (s : Son G a D C L) (sub : L.inside ⊆ D.inside)
    (free : Disjoint L.inside (C ∪ Y)) :
    Below G a B D (C ∪ (X ∪ Y)) Q := by
  refine ⟨h.good,h.size,h.sub.trans sub,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    have h1 := disjoint_left.mp free (h.sub hx)
    have h2 := disjoint_left.mp h.free hx
    simp only [mem_union] at h1 hx'
    tauto
  · intro x hx
    have hh := h.back hx
    have ht : x ∈ L.bd → x ∈ D.bd ∪ C := fun h => s.back h
    simp only [mem_union] at *
    tauto
  · exact fun x hx y hy he => h.cover x hx y (s.cover x (h.sub hx) y hy he) he

theorem Cut.join (hd : D.Good a) (s : Split G a D C L R)
    (l : Cut G a B L X F) (r : Cut G a B R Y J) :
    Cut G a B D (C ∪ (X ∪ Y)) (F ∪ J) := by
  have cross (Q) (hQ : Q ∈ F) (T) (hT : T ∈ J) : Disjoint Q.inside T.inside :=
    s.lr.mono (l.below Q hQ).sub (r.below T hT).sub
  refine ⟨hd,?_,?_,?_,?_⟩
  · rw [s.eq]
    exact union_subset_union (Subset.refl _) (union_subset_union l.sub r.sub)
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact (l.below Q hQ).up s.left s.lsub (disjoint_union_right.mpr
        ⟨(s.dis.mono_right subset_union_left).symm,s.lr.mono_right r.sub⟩)
    · rw [union_comm X Y]
      exact (r.below Q hQ).up s.right s.rsub (disjoint_union_right.mpr
        ⟨(s.dis.mono_right subset_union_right).symm,s.lr.symm.mono_right l.sub⟩)
  · intro x hx
    rw [s.eq,mem_union,mem_union] at hx
    rcases hx with h | h | h
    · exact Or.inl (mem_union_left _ h)
    · rcases l.union _ h with h | ⟨Q,hQ,h⟩
      · exact Or.inl (mem_union_right _ (mem_union_left _ h))
      · exact Or.inr ⟨Q,mem_union_left _ hQ,h⟩
    · rcases r.union _ h with h | ⟨Q,hQ,h⟩
      · exact Or.inl (mem_union_right _ (mem_union_right _ h))
      · exact Or.inr ⟨Q,mem_union_right _ hQ,h⟩
  · intro Q hQ T hT hn
    rcases mem_union.mp hQ with hQ|hQ <;> rcases mem_union.mp hT with hT|hT
    · exact l.sep _ hQ _ hT hn
    · exact cross _ hQ _ hT
    · exact (cross _ hT _ hQ).symm
    · exact r.sep _ hQ _ hT hn

/-- Height available for the binary tree above a cut. -/
def height (m : ℕ) := if m = 0 then 0 else Nat.log 2 (m^8) + 1

theorem height_drop {m n : ℕ} (hm : 0 < m) (h : 8*n ≤ 7*m) : height n < height m := by
  unfold height
  rw [ite_eq_right hm.ne']
  split
  · omega
  · rename_i hn
    have hp : 2 * n^8 ≤ m^8 := by
      have hh := Nat.pow_le_pow_left h 8
      rw [mul_pow,mul_pow] at hh
      norm_num at hh
      omega
    have ht : 2^(Nat.log 2 (n^8)+1) ≤ m^8 := by
      rw [pow_succ']
      rw [mul_comm 2] at hp
      rw [mul_comm 2]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by positivity))) hp
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
    omega

/-- Retain the splitting history to construct short names for the vertices of X. -/
inductive History (G : SimpleGraph V) (a B : ℕ) :
    Region V → Finset V → Finset (Region V) → ℕ → Prop where
  | tip {D : Region V} (hd : D.Good a) (hs : D.inside.card < B) :
      History G a B D ∅ {D} 1
  | join {D L R : Region V} {C X Y : Finset V} {F J : Finset (Region V)} {m n : ℕ} (hd : D.Good a) (big : B ≤ D.inside.card)
      (s : Split G a D C L R)
      (l : History G a B L X F m) (r : History G a B R Y J n) :
      History G a B D (C ∪ (X ∪ Y)) (F ∪ J) (m+n)

variable {m n : ℕ}

theorem History.cut (H : History G a B D X F m) : Cut G a B D X F := by
  induction H with
  | tip hd hs => exact Cut.tip hd hs
  | join hd _ s _ _ l r => exact Cut.join hd s l r

theorem make_history {k : ℕ} (hg : Width G k) (B : ℕ) (hb : 0 < B)
    (D : Region V) (hd : D.Good (k+1)) :
    ∃ X F m, History G (k+1) B D X F m := by
  by_cases hs : D.inside.card < B
  · exact ⟨_,_,_,History.tip hd hs⟩
  obtain ⟨C,L,R,s,_⟩ := split_exists hg D hd
  have hp : 0 < D.mass (k+1) := by have := (D.mass_bounds (k+1)).1; omega
  have hl := s.left.small
  have hr := s.right.small
  obtain ⟨X,F,m,l⟩ := make_history hg B hb L s.left.good
  obtain ⟨Y,J,n,r⟩ := make_history hg B hb R s.right.good
  exact ⟨_,_,_,History.join hd (le_of_not_gt hs) s l r⟩
termination_by D.mass (k+1)
decreasing_by all_goals omega

end TW
