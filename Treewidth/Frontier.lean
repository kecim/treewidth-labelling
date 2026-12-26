module

public import Treewidth.Cut

/-!
# Size of the frontier

We charge one or two units of unused capacity at each internal node. With
only one large son, either the size shrinks by a constant factor, or the
charge rises from one to two when moving to that son.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a B m n : ℕ} {D L R : Region V}
  {C X Y : Finset V} {F J : Finset (Region V)}

def credit (D : Region V) (a : ℕ) := if D.bd.card ≤ 8*a then 2 else 1

def Count (D : Region V) (a B m : ℕ) :=
  m = 1 ∨ m*B + credit D a*B ≤ 32*D.inside.card

theorem credit_bounds (D : Region V) (a B : ℕ) :
    B ≤ credit D a*B ∧ credit D a*B ≤ 2*B := by
  unfold credit; split <;> omega

theorem one_large (h : 8 * L.mass a ≤ 7 * D.mass a)
    (hs : L.inside.card ≤ D.inside.card) (hb : B ≤ D.inside.card) :
    32*L.inside.card + B + credit D a*B ≤ 32*D.inside.card + credit L a*B := by
  unfold Region.mass at h
  unfold credit
  split_ifs at * <;> omega

theorem History.count (H : History G a B D X F m) :
    1 ≤ m ∧ F.card ≤ m ∧ X.card + a ≤ m*a ∧ Count D a B m := by
  induction H with
  | tip hd hs => simp [Count]
  | @join D L R C X Y F J m n hd big s l r ihl ihr =>
    obtain ⟨hl,fl,xl,cl⟩ := ihl
    obtain ⟨hr,fr,xr,cr⟩ := ihr
    have hc := s.size
    have hcard := card_union_le C (X ∪ Y)
    have hxy := card_union_le X Y
    have hf := card_union_le F J
    refine ⟨by omega,by omega,by rw [add_mul]; omega,Or.inr ?_⟩
    rw [add_mul]
    have hsum : L.inside.card + R.inside.card ≤ D.inside.card := by
      rw [← card_union_of_disjoint s.lr,s.eq]
      exact card_le_card subset_union_right
    have hh := credit_bounds D a B
    have h1 := credit_bounds L a B
    have h2 := credit_bounds R a B
    rcases cl with h|h <;> rcases cr with j|j
    · subst m n; omega
    · have h' := one_large s.right.small (card_le_card s.rsub) big
      subst m; omega
    · have h' := one_large s.left.small (card_le_card s.lsub) big
      subst n; omega
    · omega

theorem History.budget (H : History G a B D X F m)
    (hB : 0 < B) {N : ℕ} (hN : D.inside.card ≤ B*N) (hn : 0 < N) :
    F.card ≤ 32*N ∧ X.card ≤ 32*N*a := by
  obtain ⟨_,hf,hx,hm⟩ := H.count
  have hh : m ≤ 32*N := by
    rcases hm with he|he
    · omega
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [mul_assoc, mul_comm N]
    exact le_trans (by omega : m*B ≤ 32*D.inside.card) (Nat.mul_le_mul_left _ hN)
  exact ⟨hf.trans hh, le_trans (by omega : X.card ≤ m*a) (Nat.mul_le_mul_right _ hh)⟩

theorem height_le {e : ℕ} (h : D.inside.card ≤ 2^e) :
    height (D.mass a) ≤ 8*e+25 := by
  unfold height
  split
  · omega
  · rename_i hn
    have hm : D.mass a ≤ 2^(3+e) := by
      rw [pow_add]
      exact (D.mass_bounds a).2.trans (Nat.mul_le_mul_left _ h)
    have hh : (D.mass a)^8 ≤ 2^((3+e)*8) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hm _
    have hl := Nat.log_mono_right (b:=2) hh
    rw [Nat.log_pow (by decide)] at hl
    omega

end TW
