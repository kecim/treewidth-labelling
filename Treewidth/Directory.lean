module

public import Treewidth.Machine

/-!
# Directories of arrays

An entry is the number of Q-blocks occupied by an array. A location
consists of its type and its slot. The half-open test below specifies
exactly what the decoder can recover without knowing the occupied slots.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

abbrev Directory (t : ℕ) := Fin t → ℕ

namespace Dir

variable {t Q K M c q o z : ℕ} {u v : Fin t} {D : Directory t} {W : Fin t → ℕ}

def dirs (t Q M : ℕ) : Finset (Directory t) :=
  Fintype.piFinset fun _ => range (M/Q+1)

noncomputable def read (t Q M d : ℕ) := unpack (dirs t Q M) (fun _ => 0) d

theorem dirs_card (t Q M) : (dirs t Q M).card = (M/Q+1)^t := by
  simp [dirs,Fintype.card_piFinset]

def length (Q : ℕ) (D : Directory t) := Q + ∑ i, D i * Q

def start (Q : ℕ) (D : Directory t) (u : Fin t) :=
  Q + before univ Fin.val (fun i => D i*Q) u

theorem length_dvd (Q) (D : Directory t) : Q ∣ length Q D :=
  dvd_add (dvd_refl Q) (dvd_sum fun _ _ => dvd_mul_left _ _)

theorem start_dvd (Q) (D : Directory t) (u) : Q ∣ start Q D u :=
  dvd_add (dvd_refl Q) (dvd_sum fun _ _ => dvd_mul_left _ _)

theorem start_bounds (Q) (D : Directory t) (u) :
    Q ≤ start Q D u ∧ start Q D u + D u*Q ≤ length Q D := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [start,length,add_assoc]
  exact Nat.add_le_add_left (before_le (mem_univ _)) _

theorem dirs_mem (hq : 0 < Q) (hl : length Q D ≤ M) : D ∈ dirs t Q M := by
  apply Fintype.mem_piFinset.mpr
  intro u
  have hh := (start_bounds Q D u).2.trans hl
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr (by omega)))

/-- The absolute address at the beginning of a slot. -/
def addr (K Q o : ℕ) (D : Directory t) (W : Fin t → ℕ) (u : Fin t) (i : ℕ) :=
  o + K * (start Q D u + i*W u)

/-- Observable location. The whole slot must fit in the padded array. -/
structure Find (K Q o : ℕ) (D : Directory t) (W : Fin t → ℕ)
    (z : ℕ) (u : Fin t) (i : ℕ) : Prop where
  fits : (i+1)*W u ≤ D u*Q
  left : addr K Q o D W u i ≤ z
  right : z < addr K Q o D W u i + K*W u

variable {i j : ℕ}

theorem address_lower (K Q o : ℕ) (D : Directory t) (W : Fin t → ℕ) (u i) :
    o+K*Q ≤ addr K Q o D W u i :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((start_bounds Q D u).1.trans (Nat.le_add_right _ _))) _

theorem address_upper (hf : (i+1)*W u ≤ D u*Q) (K o : ℕ) :
    addr K Q o D W u i + K*W u ≤ o + K * length Q D := by
  rw [addr,add_assoc,← mul_add,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((Nat.add_le_add_left hf _).trans (start_bounds ..).2)) _

theorem address_grid (h : q ∣ Q) (hw : q ∣ W u) (ho : K*Q ∣ o) (D : Directory t) (i) :
    K*q ∣ addr K Q o D W u i :=
  dvd_add (dvd_trans (mul_dvd_mul_left K h) ho) (mul_dvd_mul_left _
    (dvd_add (dvd_trans h (start_dvd ..)) (dvd_mul_of_dvd_right hw _)))

theorem Find.bounds (h : Find K Q o D W z u i) :
    o+K*Q ≤ z ∧ z < o + K * length Q D :=
  ⟨(address_lower ..).trans h.left,h.right.trans_le (address_upper h.fits _ _)⟩

theorem separate_groups (h : u.val < v.val) (hf : (i+1)*W u ≤ D u*Q) (K o j : ℕ) :
    addr K Q o D W u i + K*W u ≤ addr K Q o D W v j := by
  have hs : start Q D u + D u*Q ≤ start Q D v := by
    rw [start,start,add_assoc]
    exact Nat.add_le_add_left (before_sep (id:=Fin.val) (mem_univ _) h) _
  rw [addr,addr,add_assoc,← mul_add,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (((Nat.add_le_add_left hf _).trans hs).trans (Nat.le_add_right _ _))) _

theorem separate_slots (h : i < j) (K Q o : ℕ) (D : Directory t) (W : Fin t → ℕ) (u) :
    addr K Q o D W u i + K*W u ≤ addr K Q o D W u j := by
  rw [addr,addr,add_assoc,← mul_add,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)) _

theorem disjoint (hf : (i+1)*W u ≤ D u*Q) (hg : (j+1)*W v ≤ D v*Q)
    (h : ¬ (u = v ∧ i = j)) (K o) :
    addr K Q o D W u i + K*W u ≤ addr K Q o D W v j ∨
    addr K Q o D W v j + K*W v ≤ addr K Q o D W u i := by
  rcases lt_trichotomy u.val v.val with hl|he|hr
  · exact Or.inl (separate_groups hl hf _ _ _)
  · obtain rfl := Fin.ext he
    rcases lt_or_gt_of_ne (show i ≠ j from fun hh => h ⟨rfl,hh⟩) with hi|hi
    · exact Or.inl (separate_slots hi ..)
    · exact Or.inr (separate_slots hi ..)
  · exact Or.inr (separate_groups hr hg _ _ _)

theorem Find.unique (h : Find K Q o D W z u i) (h' : Find K Q o D W z v j) :
    u = v ∧ i = j := by
  by_contra hn
  rcases disjoint h.fits h'.fits hn K o with h1|h1
  · exact (Nat.not_le.mpr h.right) (h1.trans h'.left)
  · exact (Nat.not_le.mpr h'.right) (h1.trans h.left)

/-- Round each array up to a multiple of Q. -/
def make (Q : ℕ) (W N : Fin t → ℕ) : Directory t :=
  fun i => (N i*W i + (Q-1))/Q

theorem make_fits (hq : 0 < Q) (W N : Fin t → ℕ) (hi : i < N u) :
    (i+1)*W u ≤ make Q W N u * Q :=
  (Nat.mul_le_mul_right _ hi).trans (Grid.up_bounds _ hq).1

theorem make_length (hq : 0 < Q) (W N : Fin t → ℕ) :
    length Q (make Q W N) ≤ (1+t)*Q + ∑ i, N i * W i := by
  have h (i) (_ : i ∈ (univ : Finset (Fin t))) :
      make Q W N i * Q ≤ N i * W i + Q :=
    (Grid.up_bounds _ hq).2.trans (Nat.add_le_add_left (Nat.sub_le ..) _)
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  unfold length; rw [add_mul,one_mul]; omega

end Dir
end TW
