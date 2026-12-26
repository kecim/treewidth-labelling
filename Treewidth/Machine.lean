module

public import Treewidth.Terminal

/-!
# The interface for recursive intervals

Lengths are counted in positions, each worth K labels. Origins and labels
are absolute integers in the expanded address space. A description d gives
a length. The adjacency decoder is independent of d. Only the boundary test
takes d and the origin as inputs.

A label need not store the height of its home in a separate string. The
first nonzero low bit marks its scale. A terminal label is odd.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

structure Machine (b : ℕ) where
  span : ℕ → ℕ
  adj : ℕ → ℕ → Prop
  ask : ℕ → ℕ → ℕ → Fin b → Prop

variable {V : Type} {G : SimpleGraph V} {D : Region V}
  {k b p e j K Q M u d c o : ℕ}

/-- The extra right-hand term is the allowance for unused space.
This is Claim 8 with denominators cleared. -/
def Charge (M u n R : ℕ) :=
  u^2*R + u*n ≤ u^2*n + M

structure Encodes (G : SimpleGraph V) (D : Region V) (p : V → Fin b)
    (A : Machine b) (K u d o : ℕ) (l : V → ℕ) : Prop where
  bounds : ∀ x ∈ D.inside, o ≤ l x ∧ l x < o+K*A.span d
  tag : ∀ x ∈ D.inside, ¬ 2^(u+1) ∣ l x
  distinct : Set.InjOn l ↑D.inside
  correct : ∀ x ∈ D.inside, ∀ y ∈ D.inside, A.adj (l x) (l y) ↔ G.Adj x y
  right : ∀ x ∈ D.inside, ∀ z, o+K*A.span d ≤ z → ¬ A.adj (l x) z ∧ ¬ A.adj z (l x)
  boundary : ∀ x ∈ D.inside, ∀ y ∈ D.bd, A.ask o d (l x) (p y) ↔ G.Adj y x

/-- A region chooses a description before it knows its eventual origin. -/
structure Ready (G : SimpleGraph V) (D : Region V) (p : V → Fin b)
    (A : Machine b) (K M Q u c d : ℕ) : Prop where
  code : d < c
  positive : 0 < A.span d
  grid : Q ∣ A.span d
  space : A.span d ≤ M
  charge : Charge M u D.inside.card (A.span d)
  place : ∀ o, K*Q ∣ o → ∃ l, Encodes G D p A K u d o l

def Works (k b K M Q u c : ℕ) :=
  ∃ A : Machine b, ∀ {V : Type} {G : SimpleGraph V}, Width G k →
    ∀ D : Region V, D.Good (k+1) → D.inside.card ≤ M →
    ∀ p : V → Fin b, Ports D.bd p → ∃ d, Ready G D p A K M Q u c d

theorem Works.finish (h : Works k b K M Q u c) (hb : 0 < b) :
    Universal k M (K*M) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A.adj,?_⟩
  intro V G hg S hs
  obtain ⟨d,hd⟩ := hA hg ⟨S,∅⟩ (empty_good _ _) hs (fun _ => ⟨0,hb⟩)
    (by simp [Ports])
  obtain ⟨l,hl⟩ := hd.place 0 (dvd_zero _)
  exact ⟨l,fun x hx => (hl.bounds x hx).2.trans_le (by
    rw [zero_add]; exact Nat.mul_le_mul_left _ hd.space),hl.distinct,hl.correct⟩

/-- Interleave a payload with a power-of-two tag at an aligned origin. -/
def stamp (u o i : ℕ) := o + 2^u*(2*i+1)

def origin (L z : ℕ) := z / L * L

def payload (u L z : ℕ) := z % L / 2^u / 2

theorem origin_le (L z : ℕ) : origin L z ≤ z := Nat.div_mul_le_self _ _

theorem lt_next (z : ℕ) {L : ℕ} (h : 0 < L) : z < origin L z + L := by
  have := Nat.lt_mul_div_succ z h
  rwa [mul_add,mul_one,mul_comm L] at this

theorem origin_exact {L z : ℕ} (h : L ∣ o) (hz : o ≤ z) (hu : z < o+L) :
    origin L z = o := by
  obtain ⟨t,rfl⟩ := h
  have hL : 0 < L := by omega
  have h1 : t ≤ z/L := (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])
  have h2 : z/L < t+1 := (Nat.div_lt_iff_lt_mul hL).mpr (by rwa [add_mul,one_mul,mul_comm t])
  rw [origin,show z/L=t by omega,mul_comm]

theorem stamp_bounds {L i n : ℕ} (hi : i < n) (h : 2^(u+1)*n ≤ L) (o : ℕ) :
    o ≤ stamp u o i ∧ stamp u o i < o+L := by
  unfold stamp
  refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
  rw [pow_succ,mul_assoc] at h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 2*i+1 < 2*n)
    (by positivity)) h

theorem stamp_read {L i n : ℕ} (hi : i < n) (h : 2^(u+1)*n ≤ L) (ho : L ∣ o) :
    origin L (stamp u o i) = o ∧ payload u L (stamp u o i) = i := by
  obtain ⟨h1,h2⟩ := stamp_bounds hi h o
  have he := origin_exact ho h1 h2
  refine ⟨he,?_⟩
  have hh := Nat.mod_add_div (stamp u o i) L
  rw [mul_comm L,show stamp u o i / L * L = o from he] at hh
  have hm : stamp u o i % L = 2^u*(2*i+1) := by unfold stamp at *; omega
  rw [payload,hm,Nat.mul_div_cancel_left _ (by positivity : 0 < 2^u)]
  omega

theorem stamp_tag (ho : 2^(u+1) ∣ o) (i : ℕ) :
    2^u ∣ stamp u o i ∧ ¬ 2^(u+1) ∣ stamp u o i := by
  have h1 : 2^u ∣ o := dvd_trans (pow_dvd_pow _ (Nat.le_succ u)) ho
  refine ⟨dvd_add h1 (dvd_mul_right ..),?_⟩
  intro h
  have ht := (Nat.dvd_add_right ho).mp h
  rw [pow_succ] at ht
  have h2 : 2 ∣ 2*i+1 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^u) ht
  omega

abbrev Payload (b : ℕ) := ℕ × ℕ × (Fin b → Bool)

noncomputable def headers (b c N : ℕ) : Finset (Payload b) :=
  range c ×ˢ (range N ×ˢ univ)

theorem headers_card (b c N : ℕ) : (headers b c N).card = c*(N*2^b) := by simp [headers]

noncomputable def header (b c N u L z : ℕ) : Payload b :=
  unpack (headers b c N) (0,0,fun _ => false) (payload u L z)

noncomputable def terminalMachine (b N K Q : ℕ) (dec : ℕ → ℕ → Prop) : Machine b :=
  let L := K*Q
  let get := header b 1 N 0 L
  { span := fun _ => Q
    adj := fun x y => origin L x = origin L y ∧ dec (get x).2.1 (get y).2.1
    ask := fun _ _ x i => (get x).2.2 i = true }

theorem terminal_works {N : ℕ} (h : Universal k M N) (hc : 0 < c)
    (hu : 0 < u) (hq : 0 < Q) (hspace : u^2*Q ≤ M)
    (hcap : 2*(N*2^b) ≤ K*Q) (heven : 2 ∣ K) :
    Works k b K M Q u c := by
  obtain ⟨dec,hdec⟩ := h
  let A := terminalMachine b N K Q dec
  have hq' : Q ≤ M := (Nat.le_mul_of_pos_left _ (by positivity : 0 < u^2)).trans hspace
  refine ⟨A,?_⟩
  intro V G hg D hd hn p hp
  obtain ⟨l,hl⟩ := hdec hg _ hn
  refine ⟨0,hc,hq,dvd_refl Q,hq',?_,?_⟩
  · have hh : u ≤ u^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hu
    exact (Nat.add_le_add hspace (Nat.mul_le_mul_right _ hh)).trans_eq (add_comm ..)
  intro o ho
  let L := K*Q
  let S := headers b 1 N
  let R : V → Payload b := fun x => (0,l x,bits G D p x)
  let z := fun x => stamp 0 o (number S (R x))
  have mem (x) (hx : x ∈ D.inside) : R x ∈ S := by simp [S,R,headers,hl.1 x hx]
  have budget : 2^(0+1)*S.card ≤ L := by simpa [S,headers_card,L] using hcap
  have bounds x hx := stamp_bounds (number_lt (mem x hx)) budget o
  have read (x) (hx : x ∈ D.inside) : origin L (z x) = o ∧ header b 1 N 0 L (z x) = R x := by
    obtain ⟨ho',hp'⟩ := stamp_read (number_lt (mem x hx)) budget ho
    exact ⟨ho',by unfold header z; rw [hp']; exact unpack_number (mem x hx) _⟩
  refine ⟨z,bounds,?_,?_,?_,?_,?_⟩
  · intro x hx hh
    have ho' : 2^(0+1) ∣ o := dvd_trans (dvd_mul_of_dvd_left heven Q) ho
    exact (stamp_tag ho' _).2 (dvd_trans (pow_dvd_pow _ (by omega)) hh)
  · intro x hx y hy he
    have hh := (read x hx).2
    rw [he,(read y hy).2] at hh
    exact hl.2.1 hx hy (congrArg (fun r : Payload b => r.2.1) hh.symm)
  · intro x hx y hy
    change origin L (z x) = origin L (z y) ∧
      dec (header b 1 N 0 L (z x)).2.1 (header b 1 N 0 L (z y)).2.1 ↔ _
    rw [(read x hx).1,(read y hy).1,(read x hx).2,(read y hy).2]
    exact (and_iff_right rfl).trans (hl.2.2 x hx y hy)
  · intro x hx y hy
    have hL : 0 < L := by
      have hh := bounds x hx
      change o ≤ z x ∧ z x < o+L at hh
      omega
    change o+L ≤ y at hy
    have hh := lt_next y hL
    have he := (read x hx).1
    exact ⟨fun h => by have h' : origin L (z x) = origin L y := h.1; omega,
      fun h => by have h' : origin L y = origin L (z x) := h.1; omega⟩
  · intro x hx y hy
    change (header b 1 N 0 L (z x)).2.2 (p y) = true ↔ _
    rw [(read x hx).2]
    exact bits_test hp hy x

end TW
