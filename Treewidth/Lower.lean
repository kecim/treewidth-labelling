module

public import Treewidth.Descent

/-!
# The additive lower bound

Let r be maximal with 2 r 2^r ≤ k. Put t = 2^r, h = 2t, d = r,
q = 2^(7r). The first t levels alone give at least (t^d)^t choices.
We use this estimate instead of Stirling's formula and explicit powers
of two to avoid rounding issues in the choice of parameters.
-/

@[expose] public section

namespace TW.Witness
open Finset

/-- All strings of up to m bits, including the empty string. -/
def strings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => insert [] (((strings m).image (List.cons false)) ∪
                        ((strings m).image (List.cons true)))

theorem mem_strings (m : ℕ) (s : List Bool) (hs : s.length ≤ m) : s ∈ strings m := by
  induction m generalizing s with
  | zero => simp [strings, List.eq_nil_of_length_eq_zero (by omega : s.length = 0)]
  | succ m ih =>
    cases s with
    | nil => simp [strings]
    | cons b s =>
      have h := ih s (by simpa using hs)
      cases b <;> simp [strings, h]

theorem card_strings (m : ℕ) : (strings m).card < 2^(m+1) := by
  induction m with
  | zero => simp [strings]
  | succ m ih =>
    rw [strings, pow_succ _ (m+1)]
    refine lt_of_le_of_lt (card_insert_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _) ?_
    omega

/-- Raw factorial lower bound of Section 2 for arbitrary integral parameters.
We count all assignments of block labels *and* previous choices along a path. -/
theorem finite_lower {k c q h d N : ℕ}
    (scheme : Admits k c) (hk : h*d ≤ k) (hq : 0 < q)
    (hn : q^h + h*q^h*(h*d) ≤ 2^N)
    (hs : (N+c+2)*(h*d)*h < q) :
    (h*d).factorial < 2^(N+c+1+h) * d.factorial^h := by
  obtain ⟨dec, H⟩ := scheme
  let L := ↥(strings (N+c))
  have hl : Fintype.card L < 2^(N+c+1) := by
    rw [Fintype.card_coe]
    exact card_strings _
  have he : Fintype.card (State L h d) < 2^q := by
    simp only [State, Block, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_finset]
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) hs)
    rw [pow_mul 2 _ h, pow_mul 2 (N+c+2), pow_succ 2 (N+c+1), mul_pow (2^(N+c+1)) 2 (h*d)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl.le _)) _
  obtain ⟨B,hB,good⟩ := obstruction (fun x y : L => dec x.val y.val) hq he
  obtain ⟨l, hlen, ok⟩ := H _ _ (width B hB k hk)
  have hc : Nat.clog 2 (Fintype.card (Vertex h q d)) ≤ N :=
    Nat.clog_le_of_le_pow ((vertex_count _ _ _).trans hn)
  let lab : Vertex h q d → L := fun x => ⟨l x, mem_strings _ _
    ((hlen x).trans (Nat.add_le_add_right hc _))⟩
  rw [← factorial_identity,pow_add]
  exact Nat.mul_lt_mul_of_pos_right
    ((good lab ok).trans_lt (Nat.mul_lt_mul_of_pos_right hl (by positivity)))
    (pow_pos (Nat.factorial_pos _) _)

/-- In the first half, a block has at least (t+1)d vertices.
Even after d-1 draws at least td choices remain. -/
theorem first_half (t d : ℕ) : (t^d)^t ≤ weight (2*t) d (2*t) := by
  have one (i) (hi : i ∈ range t) : t^d ≤ choices (2*t) d i := by
    have hh := mem_range.mp hi
    have hw := Nat.mul_le_mul_right d (show t+1 ≤ 2*t-i by omega)
    rw [Nat.add_mul,one_mul] at hw
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos d)
    unfold choices
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ d^d * t^d := Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
      _ = (t*d)^d := by rw [← mul_pow,mul_comm d]
      _ ≤ ((2*t-i)*d+1-d)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_sub_le_descFactorial _ _
  calc
    _ = ∏ _i ∈ range t, t^d := by simp
    _ ≤ weight (2*t) d t := prod_le_prod one
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (range_mono (by omega))
      (fun i hi _ => choices_pos d ⟨i,mem_range.mp hi⟩)

/-- Width of the graph at scale r. -/
def cost (r : ℕ) := 2*r*2^r

theorem choose_scale (k : ℕ) (hk : cost 32 ≤ k) :
    ∃ r : ℕ, 32 ≤ r ∧ cost r ≤ k ∧ k ≤ 8*r*2^r := by
  have hex : ∃ n : ℕ, k < cost (n+1) := by
    refine ⟨k, ?_⟩
    unfold cost
    exact lt_of_lt_of_le (by omega : k < 2*(k+1)) (Nat.le_mul_of_pos_right _ (by positivity))
  let r := Nat.find hex
  have hr : k < cost (r+1) := Nat.find_spec hex
  have h32 : 32 ≤ r := by
    by_contra! h
    have hu : cost (r+1) ≤ cost 32 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.not_le.mpr hr) (hu.trans hk)
  refine ⟨r,h32, ?_, hr.le.trans ?_⟩
  · have hl := Nat.find_min hex (m := r-1) (show r-1 < r by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hl
    exact le_of_not_gt hl
  · unfold cost
    rw [pow_succ, ← mul_assoc, mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

theorem vertex_estimate (r : ℕ) (hr : 32 ≤ r) :
    (2^(7*r))^(2*2^r) + (2*2^r)*(2^(7*r))^(2*2^r)*(2*2^r*r) ≤ 2^(15*r*2^r) := by
  let t := 2^r
  have ht : r ≤ t := Nat.lt_two_pow_self.le
  have hp : 0 < t := by omega
  have hf : 1 + (2*t) * (2*t*r) ≤ 2^(r*t) := calc
    _ ≤ 4*t*t*t + (2*t)*(2*t*t) := Nat.add_le_add (by
      exact show 0 < 4*t*t*t by positivity) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
    _ = 2^(r+r+r+3) := by
      unfold t
      rw [pow_add,pow_add,pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    _ = (2^(7*r))^(2*t) * (1 + (2*t)*(2*t*r)) := by unfold t; ring
    _ ≤ (2^(7*r))^(2*t) * 2^(r*t) := Nat.mul_le_mul_left _ hf
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      unfold t
      congr 1
      ring

theorem state_estimate (r c : ℕ) (hr : 32 ≤ r)
    (hc : 15*r*2^r + c + 2 ≤ r*r*2^r) :
    (15*r*2^r+c+2)*(2*2^r*r)*(2*2^r) < 2^(7*r) := by
  let t := 2^r
  have ht : r ≤ t := Nat.lt_two_pow_self.le
  calc
    _ ≤ (t*t*t)*(2*t*t)*(2*t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht ht))) (Nat.mul_le_mul_left _ ht))
    _ = 2^(6*r+2) := by
      rw [pow_add,mul_comm 6,pow_mul]
      unfold t
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem scale_lower {r k c : ℕ} (hr : 32 ≤ r) (hk : cost r ≤ k)
    (scheme : Admits k c) : r*r*2^r ≤ 2*c := by
  by_contra! hh
  have ha : 15*r*2^r+c+1+2*2^r ≤ r*r*2^r := by
    have hr' : 30*r+6 ≤ r*r := by nlinarith
    have hz : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have h1 := Nat.mul_le_mul_right (2^r) hr'
    rw [Nat.add_mul, Nat.mul_assoc 30] at h1
    rw [Nat.mul_assoc 15]; omega
  have hn := state_estimate r c hr (by have := Nat.one_le_pow r 2 (by decide); omega)
  have hb : (2*2^r)*r ≤ k := by unfold cost at hk; nlinarith
  have he := finite_lower scheme hb (by positivity : 0 < 2^(7*r)) (vertex_estimate r hr) hn
  rw [← factorial_identity] at he
  have hh' := (first_half (2^r) r).trans_lt (Nat.lt_of_mul_lt_mul_right he)
  rw [← pow_mul, ← pow_mul, ← mul_assoc r r] at hh'
  exact (Nat.not_lt.mpr ha) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh')

theorem lower_bound (k c : ℕ) (hk : cost 32 ≤ k) (scheme : Admits k c) :
    k * Nat.clog 2 k ≤ 48*c := by
  obtain ⟨r,hr,hk',hu⟩ := choose_scale k hk
  have hl := scale_lower hr hk' scheme
  have hlog : Nat.clog 2 k ≤ 3*r := by
    apply Nat.clog_le_of_le_pow
    calc
      k ≤ 8*r*2^r := hu
      _ ≤ 2^3*2^r*2^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2^(3+r+r) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 8*r*2^r * (3*r) := Nat.mul_le_mul hu hlog
    _ = 24 * (r*r*2^r) := by ring
    _ ≤ 24 * (2*c) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

end TW.Witness
