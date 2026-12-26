module

public import Treewidth.Correct

/-!
# The cost of the recursive intervals

Let u and v be the parameters of a region and its children. The difference
between 1/v and 1/u pays for the slot slack and the number of children.
The first block and array rounding are paid from the scale-dependent term.
-/

@[expose] public section

namespace TW
open Finset Dir Machine
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Region V}
  {a b k e j K Q M u v d c o N t B r q : ℕ} {p : V → Fin b}
  {A : Machine b} {R : RowDecoder b (types b c)}

theorem small_loss (n r : ℕ) :
    r*(r+1)^n ≤ r*r^n + n*(r+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := Nat.mul_le_mul_right (r+1) ih
    have hl := Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.le_succ r) n)
    rw [pow_succ,pow_succ r n]
    nlinarith only [hh,hl,Nat.zero_le ((r+1)^n)]

theorem quota_loss (hr : 0 < r) (hu : 4*b*(u+1) ≤ r)
    {w n : ℕ} (h : (r^4)^b*w ≤ ((r+1)^4*Word.mult false b)^b*n) :
    u*w ≤ (u+1)*n := by
  change _ ≤ ((r+1)^4*1)^b*n at h
  rw [mul_one,← pow_mul,← pow_mul] at h
  have hh : u*(r+1)^(4*b) ≤ (u+1)*r^(4*b) := by
    apply Nat.le_of_mul_le_mul_left _ hr
    have ht := Nat.mul_le_mul_right ((r+1)^(4*b)) hu
    have he := Nat.mul_le_mul_left (u+1) (small_loss (4*b) r)
    nlinarith only [ht,he]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < r^(4*b))
  nlinarith only [Nat.mul_le_mul_left u h, Nat.mul_le_mul_right n hh]

theorem Charge.limit {n R : ℕ} (h : Charge M u n R) (hn : n ≤ M) (hu : 0 < u) :
    R ≤ M := by
  unfold Charge at h
  have h1 : n ≤ u*n := Nat.le_mul_of_pos_left _ hu
  have h2 := Nat.mul_le_mul_right (M-n) (Nat.one_le_pow 2 u hu)
  rw [one_mul,Nat.mul_sub] at h2
  have h3 := Nat.mul_le_mul_left (u^2) hn
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < u^2)
  omega

theorem gain (hv : 64 ≤ v) (hu : 4*v ≤ u) :
    32*u*(u+1) + 2*u*v^2 ≤ u*(u+1)*v := by
  have hh : 32*(u+1)+2*v^2 ≤ (u+1)*v := by
    nlinarith only [Nat.mul_le_mul_right (u+1) hv,Nat.mul_le_mul_right v hu,Nat.zero_le v]
  nlinarith only [Nat.mul_le_mul_left u hh]

theorem charge_step {n w z δ R : ℕ} (hv : 64 ≤ v) (hu : 4*v ≤ u)
    (hB : 4*u^2*B ≤ M) (hg : 2*u^2*δ ≤ M)
    (hh : v^2*w + v*n ≤ v^2*n+B+32*n)
    (hz : u*z ≤ (u+1)*w) (hR : R ≤ δ+z) :
    Charge M u n R := by
  have h0 : 0 < v := by omega
  have h1 : u*(u+1)*B ≤ 2*u^2*B := Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : u*(u+1)*B + v^2*u^2*δ ≤ v^2*M := by
    have h3 := Nat.mul_le_mul_right M (Nat.one_le_pow 2 v h0)
    nlinarith only [h1,hB,h3,Nat.mul_le_mul_left (v^2) hg]
  unfold Charge
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < v^2)
  linarith only [Nat.mul_le_mul_left (v^2*u^2) hR, Nat.mul_le_mul_left (v^2*u) hz,
    Nat.mul_le_mul_left (u*(u+1)) hh, Nat.mul_le_mul_right n (gain hv hu), h2]

namespace Assembly

variable (H : Assembly G D p A R a B K q v N r)

noncomputable def occupied := ∑ T ∈ H.F, A.width c (H.tau T)

theorem sum_charge (hF : H.F.card * B ≤ B + 32*D.inside.card) (hv : 0 < v) :
    v^2*H.occupied + v*D.inside.card ≤ v^2*D.inside.card+B+32*D.inside.card := by
  have aux (T) (ht : T ∈ H.F) :
      v^2*A.width c (H.tau T)+v*T.inside.card ≤ v^2*T.inside.card+B :=
    (H.ready T ht).charge
  have hx := sum_le_sum aux
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,smul_eq_mul] at hx
  let l := ∑ T ∈ H.F, T.inside.card
  have hl : l ≤ D.inside.card := H.cut.sum_le
  have hd := Nat.mul_le_mul_right (D.inside.card-l) (show v ≤ v^2 by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hv)
  rw [Nat.mul_sub,Nat.mul_sub] at hd
  have hh := Nat.mul_le_mul_left v hl
  have hh' := Nat.mul_le_mul_left (v^2) hl
  change v^2*H.occupied + v*l ≤ v^2*l + H.F.card*B at hx
  omega

theorem sum_quota (hr : 0 < r) (hu : 4*b*(u+1) ≤ r) :
    u*(∑ i, H.row.quota i*A.width c i) ≤ (u+1)*H.occupied := by
  unfold occupied
  rw [← sum_fiberwise H.F H.tau (fun T => A.width c (H.tau T)),mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_const_nat (m:=A.width c i) (fun T ht =>
    congrArg (A.width c) (mem_filter.mp ht).2), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (quota_loss hr hu (H.row.tight i))

theorem budget (hF : H.F.card*B ≤ B+32*D.inside.card)
    (hv : 64 ≤ v) (hu : 4*v ≤ u)
    (hB : 4*u^2*B ≤ M) (hg : 2*u^2*((1+types b c)*Q) ≤ M)
    (hQ : 0 < Q) (hr : 0 < r) (hr' : 4*b*(u+1) ≤ r) :
    Charge M u D.inside.card (H.total Q) :=
  charge_step hv hu hB hg (H.sum_charge hF (by omega)) (H.sum_quota hr hr')
    (make_length hQ _ _)

end Assembly
end TW
