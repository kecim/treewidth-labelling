module

public import Treewidth.Capacity

/-!
# A single decoder on binary strings

Pick the universal decoder for each power-of-two size bound. The common
length of the two strings determines which decoder to use. Injectivity
is retained, though the lower bound never assumes it.
-/

@[expose] public section

namespace TW
open Finset Scale
open scoped Classical

variable {k b p e C : ℕ}

theorem all_scales (h : Params k b p) (e : ℕ) :
    Universal k (2^e) (2^(e + overhead b p)) := by
  by_cases he : e ≤ 2^(2^threshold b p)
  · apply (terminal h he).weaken
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : 136 ≤ 65536))) _
  have hbig := h.big; have hp := h.small
  have ht : 6 ≤ threshold b p := by unfold threshold; nlinarith
  let j := Nat.clog 2 (Nat.clog 2 e)
  have hu : e ≤ 2^(2^j) := (Nat.le_pow_clog (by decide : 1 < 2) e).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide) _))
  have hj : threshold b p < j := by
    by_contra! h'
    exact he (hu.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h')))
  have h6 : 6 ≤ j := ht.trans hj.le
  have h1 : 1 < Nat.clog 2 e := by
    by_contra! h'
    have hz : j ≤ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by simpa)
    omega
  have hl : 2^(2^(j-1)) < e :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.pow_pred_clog_lt_self 2 h1)
  rw [add_comm,pow_add]
  exact (produce h j e h6 hl.le hu).finish (by omega)

theorem explicit_size (k e : ℕ) :
    Universal k (2^e) (2^(e + 2^37*(k+1)*Nat.clog 2 (k+2))) := by
  let L := Nat.clog 2 (k+2)
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hL' : L ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    exact bit_next (k+1)
  have h : Params k (65536*(k+1)) (16+L) := by
    refine ⟨by omega,by omega,by omega,?_,by omega⟩
    exact bitmul (by decide : 65536 ≤ 2^16)
      ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))
  apply (all_scales h e).weaken
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.add_le_add_left
  unfold overhead
  change _ ≤ 2^37*(k+1)*L
  have hh := Nat.mul_le_mul_left (k+1) (show 16+L ≤ 32*L by omega)
  norm_num
  nlinarith

noncomputable def bin (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def write (n z : ℕ) : List Bool :=
  List.ofFn ((bin n).symm (Fin.ofNat (2^n) z))

@[simp] theorem write_length (n z : ℕ) : (write n z).length = n := by simp [write]

noncomputable def value (l : List Bool) : ℕ :=
  if h : ∃ z, z < 2^l.length ∧ write l.length z = l then h.choose else 0

theorem value_write {n z : ℕ} (h : z < 2^n) : value (write n z) = z := by
  unfold value
  simp only [write_length]
  have hw : ∃ i, i < 2^n ∧ write n i = write n z := ⟨z,h,rfl⟩
  rw [dite_eq_left hw]
  have hi := (bin n).symm.injective (List.ofFn_injective hw.choose_spec.2)
  have hv := congrArg Fin.val hi
  change hw.choose % 2^n = z % 2^n at hv
  rwa [Nat.mod_eq_of_lt hw.choose_spec.1,Nat.mod_eq_of_lt h] at hv

theorem strings_of_universal (all : ∀ e, Universal k (2^e) (2^(e+C))) :
    ∃ dec : List Bool → List Bool → Bool,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Width G k →
        ∃ lab : V → List Bool, Function.Injective lab ∧
          (∀ x, (lab x).length = Nat.clog 2 (Fintype.card V)+C) ∧
          ∀ x y, dec (lab x) (lab y) = true ↔ G.Adj x y := by
  let d := fun e => (all e).choose
  let dec := fun x y : List Bool =>
    decide (x.length = y.length ∧ d (x.length-C) (value x) (value y))
  refine ⟨dec,?_⟩
  intro V inst G hg
  let e := Nat.clog 2 (Fintype.card V)
  have he : (univ : Finset V).card ≤ 2^e := by
    rw [card_univ]; exact Nat.le_pow_clog (by decide) _
  obtain ⟨l,hl⟩ := (all e).choose_spec hg univ he
  have read (x) := value_write (hl.1 x (mem_univ _))
  refine ⟨fun x => write (e+C) (l x),?_,fun _ => write_length ..,?_⟩
  · intro x y heq
    have hh := congrArg value heq
    rw [read x,read y] at hh
    exact hl.2.1 (mem_univ x) (mem_univ y) hh
  · intro x y
    simp only [dec, decide_eq_true_iff, write_length, Nat.add_sub_cancel, read, true_and]
    exact hl.2.2 x (mem_univ _) y (mem_univ _)

theorem upper_bound (k : ℕ) : Admits k (2^37*(k+1)*Nat.clog 2 (k+2)) := by
  obtain ⟨dec,hd⟩ := strings_of_universal (explicit_size k)
  refine ⟨dec,?_⟩
  intro V inst G hg
  obtain ⟨lab,_,hlen,ok⟩ := hd V G hg
  exact ⟨lab,fun x => (hlen x).le,ok⟩

end TW
