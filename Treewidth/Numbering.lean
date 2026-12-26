module

public import Treewidth.Words

/-!
# Numbering bags by packing the levels of the word diagram

For each state we allocate a common interval. The local position of a bag
in that interval, together with the state, identifies the bag. The packed
positions at level zero are the slots.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

abbrev Gates (b : ℕ) := Fin b → Word b → Key → Interval

namespace Word

variable {b n r e : ℕ} {I : Type} {S : Finset I} {w : I → Word b}
    {flat : Bool} {U : Finset Key} {dict : Key → Finset Key}
    {P : Key → Finset Interval}

structure Plan (S : Finset I) (w : I → Word b) (flat : Bool)
    (P : Key → Finset Interval) (n : ℕ) where
  size : Word b → ℕ
  z : I → ℕ → ℕ
  gate : Gates b
  range : ∀ i ∈ S, z i n < size (state flat n (w i))
  inj : ∀ i ∈ S, ∀ j ∈ S, state flat n (w i) = state flat n (w j) →
    z i n = z j n → i = j
  cheap : ∀ j p k, gate j p k ∈ insert (0,0) (P k)
  step : ∀ i ∈ S, ∀ j : Fin b, n ≤ j.val →
    let a := gate j (state flat j.val (w i)) (w i j)
    InSlot (z i j.val) a ∧ z i (j.val+1) = z i j.val - a.1
  sound : ∀ i ∈ S, ∀ j : Fin b, n ≤ j.val → ∀ k,
    InSlot (z i j.val) (gate j (state flat j.val (w i)) k) → k = w i j

def Plan.total (D : Plan S w flat P n) := ∑ p ∈ states S w flat n, D.size p

theorem last_plan (S : Finset I) (w : I → Word b) (flat : Bool)
    (P : Key → Finset Interval) :
    ∃ D : Plan S w flat P b, D.total = S.card := by
  let f := fun i => state flat b (w i)
  let T := fun p => S.filter fun i => f i = p
  let D : Plan S w flat P b := {
    size := fun p => (T p).card
    z := fun i _ => number (T (f i)) i
    gate := fun _ _ _ => (0,0)
    range := fun i hi => number_lt (mem_filter.mpr ⟨hi,rfl⟩)
    inj := by
      intro i hi j hj he hz
      change f i = f j at he
      change number (T (f i)) i = number (T (f j)) j at hz
      rw [he] at hz
      exact number_inj (X:=T (f j)) (mem_filter.mpr ⟨hi,he⟩) (mem_filter.mpr ⟨hj,rfl⟩) hz
    cheap := fun _ _ _ => mem_insert_self _ _
    step := fun _ _ j hj => False.elim (Nat.not_le.mpr j.isLt hj)
    sound := fun _ _ j hj => False.elim (Nat.not_le.mpr j.isLt hj) }
  refine ⟨D,?_⟩
  have hh := sum_fiberwise_of_maps_to (s:=S) (t:=S.image f) (g:=f)
    (fun _ hi => mem_image_of_mem f hi) (fun _ => (1:ℕ))
  simpa [Plan.total,states,D,T,f] using hh

/-- All the local packings needed in one layer. -/
structure Layer (D : Plan S w flat P (n+1)) (j : Fin b) (r : ℕ) where
  len : Word b → ℕ
  pick : Word b → Key → Interval
  good : ∀ p, Packed (letters S w flat j p) (fun k => D.size (extend flat j p k))
    (pick p) (len p)
  cheap : ∀ p k, pick p k ∈ insert (0,0) (P k)
  absent : ∀ p k, k ∉ letters S w flat j p → pick p k = (0,0)
  bound : ∀ p, r^4*len p ≤ (r+1)^4 *
    ∑ k ∈ letters S w flat j p, D.size (extend flat j p k)

def CanPack (U : Finset Key) (P : Key → Finset Interval) (e r : ℕ) :=
  ∀ T ⊆ U, ∀ w : Key → ℕ, (∀ x ∈ T, 0 < w x) →
    4*(∑ x ∈ T, w x) ≤ 2^e →
    ∃ (I : Key → Interval) (R : ℕ), Packed T w I R ∧
      (∀ x ∈ T, I x ∈ P x) ∧ r^4*R ≤ (r+1)^4*(∑ x ∈ T, w x)

theorem layer (j : Fin b) (hf : Family S w U dict)
    (D : Plan S w flat P (j.val+1)) (hp : CanPack U P e r)
    (hsmall : 4*D.total ≤ 2^e) : Nonempty (Layer D j r) := by
  let T := letters S w flat j
  let A := fun p k => D.size (extend flat j p k)
  have ex (p) : ∃ f R, Packed (T p) (A p) f R ∧
      (∀ x ∈ T p, f x ∈ P x) ∧ r^4*R ≤ (r+1)^4 * ∑ x ∈ T p, A p x := by
    have mem (k) (hk : k ∈ T p) :
        k ∈ U ∧ 0 < A p k ∧ extend flat j p k ∈ states S w flat (j.val+1) := by
      obtain ⟨i,hi,hk'⟩ := mem_image.mp hk
      obtain ⟨hs,he⟩ := mem_filter.mp hi
      subst k p
      unfold A
      rw [extend_eq]
      exact ⟨hf.univ _ hs _, Nat.zero_lt_of_lt (D.range i hs),mem_image_of_mem _ hs⟩
    refine hp (T p) (fun k hk => (mem k hk).1) (A p)
      (fun k hk => (mem k hk).2.1) (le_trans (Nat.mul_le_mul_left _ ?_) hsmall)
    have inj : Set.InjOn (extend flat j p) ↑(T p) := by
      intro x _ y _ he
      simpa [extend] using congrFun he j
    unfold Plan.total A
    rw [← sum_image inj]
    apply sum_le_sum_of_subset
    exact image_subset_iff.mpr (fun k hk => (mem k hk).2.2)
  let f := fun p => (ex p).choose
  let R := fun p => (ex p).choose_spec.choose
  have hx p : Packed (T p) (A p) (f p) (R p) ∧
      (∀ x ∈ T p, f p x ∈ P x) ∧ r^4*R p ≤ (r+1)^4 * ∑ x ∈ T p, A p x :=
    (ex p).choose_spec.choose_spec
  let g := fun p k => if k ∈ T p then f p k else (0,0)
  have hg (p k) (hk : k ∈ T p) : g p k = f p k := ite_eq_left hk
  refine ⟨⟨R,g,?_,?_,fun _ _ h => ite_eq_right h,fun p => (hx p).2.2⟩⟩
  · intro p
    refine ⟨?_,?_⟩
    · intro k hk; rw [hg _ _ hk]; exact (hx p).1.fits _ hk
    · intro x hx1 y hy z
      rw [hg _ _ hx1,hg _ _ hy]
      exact (hx p).1.uniq x hx1 y hy z
  · intro p k
    unfold g
    split
    · rename_i h; exact mem_insert_of_mem ((hx p).2.1 _ h)
    · exact mem_insert_self _ _

theorem advance (j : Fin b) (D : Plan S w flat P (j.val+1)) (L : Layer D j r)
    (hf : Family S w U dict) :
    ∃ C : Plan S w flat P j.val, r^4*C.total ≤ (r+1)^4 * mult flat b * D.total := by
  let p := fun i => state flat j.val (w i)
  let l := fun i => L.pick (p i) (w i j)
  let z := fun i => (l i).1 + D.z i (j.val+1)
  have mem (i) (hi : i ∈ S) : w i j ∈ letters S w flat j (p i) :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩
  have fit (i) (hi : i ∈ S) : InSlot (z i) (l i) ∧ z i < L.len (p i) := by
    have h := (L.good (p i)).fits _ (mem i hi)
    have hh : D.size (state flat (j.val+1) (w i)) ≤ (l i).2 := by
      rw [← extend_eq]; exact h.1
    have hl := D.range i hi
    have he : (l i).1 + (l i).2 ≤ L.len (p i) := h.2
    unfold z InSlot; omega
  have uniq (i) (hi : i ∈ S) (k) (hk : InSlot (z i) (L.pick (p i) k)) : k = w i j := by
    by_cases h : k ∈ letters S w flat j (p i)
    · exact (L.good _).uniq _ h _ (mem i hi) _ hk (fit i hi).1
    -- Unused keys must have no outgoing interval.
    rw [L.absent _ _ h] at hk
    exact False.elim (by simp [InSlot] at hk)
  let C : Plan S w flat P j.val := {
    size := L.len
    z := fun i m => if m = j.val then z i else D.z i m
    gate := fun m => if m = j then L.pick else D.gate m
    range := by intro i hi; simpa using (fit i hi).2
    inj := by
      intro i hi i' hi' he hz
      simp only [ite_true] at hz
      have he' : p i = p i' := he
      have hh := (fit i hi).1
      unfold l at hh
      rw [he',hz] at hh
      have hk := uniq i' hi' _ hh
      apply D.inj i hi i' hi' (next_congr he hk)
      unfold z l at hz
      rw [he',hk] at hz
      exact Nat.add_left_cancel hz
    cheap := by
      intro m a k
      split
      · exact L.cheap a k
      · exact D.cheap m a k
    step := by
      intro i hi m hm
      by_cases h : m = j
      · subst m
        simp only [ite_true,Nat.succ_ne_self,ite_false]
        exact ⟨(fit i hi).1,(Nat.add_sub_cancel_left _ _).symm⟩
      · have he : m.val ≠ j.val := fun h' => h (Fin.ext h')
        simp only [h,he,show m.val+1 ≠ j.val by omega,ite_false]
        exact D.step i hi m (by omega)
    sound := by
      intro i hi m hm k
      by_cases h : m = j
      · subst m; simp only [ite_true]; exact uniq i hi k
      · have he : m.val ≠ j.val := fun h' => h (Fin.ext h')
        simp only [h,he,ite_false]
        exact D.sound i hi m (by omega) k }
  refine ⟨C,?_⟩
  unfold Plan.total
  rw [mul_assoc ((r+1)^4)]
  apply le_trans _ (Nat.mul_le_mul_left _ (load hf flat j D.size))
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun p _ => L.bound p)

theorem build (hf : Family S w U dict) (flat : Bool) (hr : 0 < r)
    (hp : CanPack U P e r) (hsmall : 4*((16*b)^b*S.card) ≤ 2^e)
    (n : ℕ) (hn : n ≤ b) :
    ∃ D : Plan S w flat P n, D.total ≤ (16*b)^(b-n)*S.card ∧
      (r^4)^(b-n)*D.total ≤ ((r+1)^4*mult flat b)^(b-n)*S.card := by
  by_cases h : n = b
  · subst n
    obtain ⟨D,hd⟩ := last_plan S w flat P
    exact ⟨D,by simp [hd]⟩
  let j : Fin b := ⟨n,by omega⟩
  obtain ⟨D,hd,hq⟩ := build hf flat hr hp hsmall (n+1) (by omega)
  have hD : 4*D.total ≤ 2^e := by
    apply le_trans _ hsmall
    exact Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by have := j.isLt; omega) (Nat.sub_le ..))))
  obtain ⟨L⟩ := layer j hf D hp hD
  obtain ⟨C,hC⟩ := advance j D L hf
  have hh : r^4*C.total ≤ (r+1)^4*mult flat b * D.total := hC
  refine ⟨C,?_⟩
  rw [show b-n = b-(n+1)+1 by omega, pow_succ' (a:=16*b),pow_succ (r^4),pow_succ' (a:=(r+1)^4*mult flat b)]
  constructor
  · have hfac : (r+1)^4*mult flat b ≤ r^4*(16*b) := by
      have hm : mult flat b ≤ b := by unfold mult; split <;> omega
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) 4) hm).trans_eq
        (by rw [mul_pow]; ring)
    have hc : C.total ≤ 16*b*D.total := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < r^4)
      exact hh.trans ((Nat.mul_le_mul_right _ hfac).trans_eq (mul_assoc ..))
    rw [mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ hd)
  · rw [mul_assoc,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ hh)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hq
termination_by b-n

end Word
end TW
