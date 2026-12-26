module

public import Treewidth.Descent

/-!
# Parameters and the additive lower bound

For a width budget k, let r be maximal with 2 r 2^r ≤ k. Put
h = t = 2^r, d = r, and q = 2^(8r). Each choice has t^d alternatives.
The loss of one bit per step still leaves (r² - 1) h bits, whereas the
logarithm of the number of vertices is at most 12 r h.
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

/-- Raw lower bound for arbitrary integral parameters. -/
theorem finite_lower {k c q h d t a N : ℕ}
    (scheme : Admits k c) (hk : d*t + h*d ≤ k) (hq : 0 < q)
    (ha : 0 < a) (hm : 2*a ≤ t^d)
    (hn : q^h + h*q^h*(d*t) ≤ 2^N)
    (hs : ((N+c+1)*(d*t) + Nat.clog 2 (t^d))*h < q) :
    a^h < 2^(N+c+1) := by
  obtain ⟨dec, H⟩ := scheme
  let L := ↥(strings (N+c))
  have hl : Fintype.card L < 2^(N+c+1) := by
    rw [Fintype.card_coe]
    exact card_strings _
  have he : Fintype.card (State L h d t) < 2^q := by
    simp only [State, Block, Pattern, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) hs)
    rw [pow_mul 2 _ h, pow_add, pow_mul 2 (N+c+1)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hl.le _)
      (Nat.le_pow_clog (by decide : 1 < 2) _)) _
  obtain ⟨B,hB⟩ := obstruction (fun x y : L => dec x.val y.val) hq ha hm he
  obtain ⟨l, hlen, ok⟩ := H _ _ (width B k hk)
  have hc : Nat.clog 2 (Fintype.card (Vertex h q d t)) ≤ N :=
    Nat.clog_le_of_le_pow ((vertex_count _ _ _ _).trans hn)
  let lab : Vertex h q d t → L := fun x => ⟨l x, mem_strings _ _
    ((hlen x).trans (Nat.add_le_add_right hc _))⟩
  exact lt_of_le_of_lt (hB lab ok) hl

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
    (2^(8*r))^(2^r) + 2^r*(2^(8*r))^(2^r)*(r*2^r) ≤ 2^(12*r*2^r) := by
  let h := 2^r
  have hp : 0 < h := by unfold h; positivity
  have hh : r ≤ h := Nat.lt_two_pow_self.le
  have hf : 1 + h * (r*h) ≤ 2^(4*r*h) := calc
    _ ≤ h*h*h + h*(h*h) := Nat.add_le_add (by
      exact show 0 < h*h*h by positivity) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
    _ = 2^(3*r + 1) := by
      unfold h
      rw [show 3*r+1 = r+r+r+1 by omega, pow_succ, pow_add, pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (le_trans (by omega : 3*r + 1 ≤ 4*r) (Nat.le_mul_of_pos_right _ hp))
  calc
    _ = (2^(8*r))^h * (1 + h * (r*h)) := by unfold h; ring
    _ ≤ (2^(8*r))^h * 2^(4*r*h) := Nat.mul_le_mul_left _ hf
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      unfold h
      congr 1
      ring

theorem state_estimate (r c : ℕ) (hr : 32 ≤ r)
    (hc : 12*r*2^r + c + 1 ≤ r*r*2^r) :
    ((12*r*2^r+c+1)*(r*2^r) + Nat.clog 2 ((2^r)^r))*2^r < 2^(8*r) := by
  rw [← pow_mul, Nat.clog_pow _ _ (by decide)]
  let h := 2^r
  have hh : r ≤ h := Nat.lt_two_pow_self.le
  have hp : 0 < h := by unfold h; positivity
  have h2 : r*r ≤ h*h := Nat.mul_le_mul hh hh
  have h5 : r*r ≤ h*h*h*(h*h) := h2.trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ ≤ (h*h*h*(h*h) + h*h*h*(h*h))*h :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul
        (hc.trans (Nat.mul_le_mul_right _ h2)) (Nat.mul_le_mul_right _ hh)) h5)
    _ = 2^(6*r+1) := by
      rw [pow_succ, mul_comm 6, pow_mul]
      unfold h
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem scale_lower {r k c : ℕ} (hr : 32 ≤ r) (hk : cost r ≤ k)
    (scheme : Admits k c) : r*r*2^r ≤ 2*c := by
  by_contra! hh
  have harith : (12*r*2^r + c + 1) ≤ (r*r-1)*2^r := by
    have hr' : 24*r+4 ≤ r*r := by nlinarith
    have hz : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have h1 := Nat.mul_le_mul_right (2^r) hr'
    rw [Nat.sub_mul, one_mul]
    rw [Nat.add_mul, Nat.mul_assoc 24] at h1
    rw [Nat.mul_assoc 12]; omega
  have hn := state_estimate r c hr (harith.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have hb : r*2^r + 2^r*r ≤ k := by unfold cost at hk; nlinarith
  have hm : 2 * 2^(r*r-1) ≤ (2^r)^r := by
    rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith : 1 ≤ r*r)]
  have he := finite_lower scheme hb (by positivity : 0 < 2^(8*r)) (by positivity) hm
    (vertex_estimate r hr) hn
  rw [← pow_mul] at he
  exact (Nat.not_lt.mpr harith) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he)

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
