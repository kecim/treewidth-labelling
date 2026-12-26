module

public import Treewidth.Numbers

/-!
# Short lists of slots

This is the universal table in Lemma 5. We count the tables violating
one Hall inequality. The multiplier 2^(4e) for every constrained row
pays for the choice of both subsets and the final union over their sizes.
-/

@[expose] public section

namespace TW.Slots
open Finset
open scoped Classical

variable {K : Type} {r e d m : ℕ}

theorem amplification (hr : 0 < r) (hd : (r+1)*m ≤ r*d) : 2*m^r ≤ d^r := by
  by_cases hm : m = 0
  · simp [hm,hr.ne']
  have hmd : m ≤ d := Nat.le_of_mul_le_mul_left
    (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ r)) hd) hr
  have aux (i : ℕ) : (m + i*(d-m))*m^i ≤ m*d^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      rw [mul_right_comm _ (m^i),mul_right_comm _ (m^i)]
      apply Nat.mul_le_mul_right
      rw [Nat.succ_mul,← add_assoc,add_mul,mul_comm (d-m)]
      have := Nat.mul_le_mul_right (d-m) (show m ≤ m+i*(d-m) by omega)
      exact (Nat.add_le_add_left this _).trans_eq (by rw [← mul_add,Nat.add_sub_of_le hmd])
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
  rw [← mul_assoc]
  apply le_trans _ (aux r)
  apply Nat.mul_le_mul_right
  rw [Nat.mul_sub]
  rw [Nat.succ_mul] at hd
  omega

variable [Fintype K] [DecidableEq K]

abbrev Rows (K : Type) (d D : ℕ) := K → Fin D → Fin d

def event (D : ℕ) (A : Finset K) (T : Finset (Fin d)) : Finset (Rows K d D) :=
  Fintype.piFinset fun x => Fintype.piFinset fun _ : Fin D => if x ∈ A then T else univ

theorem event_bound (hr : 0 < r) (A : Finset K) (T : Finset (Fin d))
    (ht : (r+1)*T.card ≤ r*d) :
    (event (r*(4*e)) A T).card * (2^(4*e))^A.card ≤
      Fintype.card (Rows K d (r*(4*e))) := by
  let D := r*(4*e)
  have hc : T.card^D * 2^(4*e) ≤ d^D := by
    unfold D
    rw [pow_mul _ r,pow_mul d r,← mul_pow,mul_comm (T.card^r)]
    exact Nat.pow_le_pow_left (amplification hr ht) _
  have hid : (2^(4*e))^A.card = ∏ x : K, if x ∈ A then 2^(4*e) else 1 := by
    rw [prod_ite_mem _ A (fun _ => 2^(4*e)),univ_inter,prod_const]
  rw [event, Fintype.card_piFinset,hid,← prod_mul_distrib]
  change _ ≤ Fintype.card (K → Fin D → Fin d)
  rw [Fintype.card_pi]
  apply prod_le_prod
  intro x _
  by_cases hx : x ∈ A
  · simpa [Fintype.card_piFinset,hx,D] using hc
  · simp [hx,D]

def failure (K : Type) [Fintype K] [DecidableEq K] (r e d i : ℕ) :=
  (((univ : Finset K).powersetCard (i+1)) ×ˢ
    ((univ : Finset (Fin d)).powersetCard i)).biUnion fun z => event (r*(4*e)) z.1 z.2

theorem failure_bound (hr : 0 < r) (hk : Fintype.card K ≤ 2^e)
    (hd : d ≤ 2^e) {i : ℕ} (hi : (r+1)*i ≤ r*d) :
    (failure K r e d i).card * 2^(2*e) ≤ Fintype.card (Rows K d (r*(4*e))) := by
  let A := (univ : Finset K).powersetCard (i+1)
  let T := (univ : Finset (Fin d)).powersetCard i
  let F := A ×ˢ T
  let W := (2^(4*e))^(i+1)
  let total := Fintype.card (Rows K d (r*(4*e)))
  let E := fun z : Finset K × Finset (Fin d) => event (r*(4*e)) z.1 z.2
  have hE (z) (hz : z ∈ F) : (E z).card * W ≤ total := by
    obtain ⟨ha,ht⟩ := mem_product.mp hz
    have hu := (mem_powersetCard.mp ha).2
    have hv := (mem_powersetCard.mp ht).2
    unfold W
    rw [← hu]
    exact event_bound hr _ _ (by rw [hv]; exact hi)
  have hc : F.card * 2^(2*e) ≤ W := by
    unfold F A T W
    rw [card_product,card_powersetCard,card_powersetCard,card_univ,card_univ,Fintype.card_fin]
    calc
      _ ≤ ((2^e)^(i+1) * (2^e)^i) * 2^(2*e) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hk _))
          ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)))
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
  have hw : 0 < W := by unfold W; positivity
  apply Nat.le_of_mul_le_mul_right _ hw
  change (F.biUnion E).card * _ * W ≤ total * W
  calc
    _ = (F.biUnion E).card * W * 2^(2*e) := by ring
    _ ≤ ((∑ z ∈ F, (E z).card) * W) * 2^(2*e) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)
    _ ≤ (F.card * total) * 2^(2*e) := by
      rw [sum_mul]
      exact Nat.mul_le_mul_right _ (by simpa using sum_le_card_nsmul F _ total hE)
    _ = total * (F.card * 2^(2*e)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- A table expanding all small sets of keys simultaneously. -/
theorem expand (hr : 0 < r) (he : 0 < e) (hk : Fintype.card K ≤ 2^e)
    (hp : 0 < d) (hd : d ≤ 2^e) :
    ∃ row : K → Finset (Fin d),
      (∀ x, (row x).card ≤ r*(4*e)) ∧ ∀ S : Finset K,
        (r+1)*(S.card-1) ≤ r*d → S.card ≤ d → S.card ≤ (S.biUnion row).card := by
  let I := (range d).filter fun i => (r+1)*i ≤ r*d
  let total := Fintype.card (Rows K d (r*(4*e)))
  have ht : 0 < total := by simp [total]; positivity
  have hf : (I.biUnion (failure K r e d)).card < total := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(2*e)))
    calc
      _ ≤ (∑ i ∈ I, (failure K r e d i).card) * 2^(2*e) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ I.card * total := by
        rw [sum_mul]
        simpa using sum_le_card_nsmul I _ total (fun i hi =>
          failure_bound hr hk hd (mem_filter.mp hi).2)
      _ < total * 2^(2*e) := by
        rw [mul_comm total]
        exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt
          (((card_filter_le _ _).trans (card_range _).le).trans hd)
          (Nat.pow_lt_pow_right (by decide) (by omega))) ht
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card
    (show (I.biUnion (failure K r e d)).card < (univ : Finset (Rows K d (r*(4*e)))).card
      from hf)
  let row := fun x => univ.image (g x)
  refine ⟨row,fun x => card_image_le.trans (by simp),?_⟩
  intro S hs hs'
  by_contra! h
  let i := S.card - 1
  have hi : i < d := by unfold i; omega
  obtain ⟨T,hts,htu,htc⟩ := exists_subsuperset_card_eq
    (subset_univ (S.biUnion row)) (show (S.biUnion row).card ≤ i by unfold i; omega)
    (by simpa using hi.le)
  apply hg
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hs⟩,
    mem_biUnion.mpr ⟨(S,T),mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by dsimp [i]; omega⟩,mem_powersetCard.mpr ⟨htu,htc⟩⟩,?_⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro x
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases hx : x ∈ S
  · exact (ite_eq_left hx).symm ▸ hts (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ j)⟩)
  · simp [hx]


/-- Each key in an arbitrary universe U has a short fixed list. For every
sufficiently small subset these lists admit distinct representatives. -/
theorem lists {A : Type} [DecidableEq A] (U : Finset A)
    (hr : 0 < r) (he : 0 < e) (hk : U.card ≤ 2^e)
    (hp : 0 < d) (hd : d ≤ 2^e) :
    ∃ row : A → Finset ℕ,
      (∀ x, (row x).card ≤ r*(4*e)) ∧ ∀ S ⊆ U,
        (r+1)*(S.card-1) ≤ r*d → S.card ≤ d →
        ∃ f : A → ℕ, Set.InjOn f ↑S ∧ ∀ x ∈ S, f x ∈ row x ∧ f x < d := by
  obtain ⟨tab,ht,hall⟩ := expand (K := ↥U) hr he (by simpa using hk) hp hd
  let row : A → Finset ℕ := fun x => if h : x ∈ U then (tab ⟨x,h⟩).image Fin.val else ∅
  refine ⟨row,?_,?_⟩
  · intro x
    unfold row
    split
    · exact card_image_le.trans (ht _)
    · simp
  intro S hs hs1 hs2
  let g : ↥S → ↥U := fun x => ⟨x.val,hs x.property⟩
  have gi : Function.Injective g := fun x y h => Subtype.ext (congrArg (fun z : ↥U => z.val) h)
  have cond : ∀ R : Finset ↥S, R.card ≤ (R.biUnion fun i => tab (g i)).card := by
    intro R
    have hr' : (R.image g).card ≤ S.card := by
      rw [card_image_of_injective _ gi]
      simpa using card_le_univ R
    have h := hall (R.image g) ((Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right hr' _)).trans hs1) (hr'.trans hs2)
    rwa [card_image_of_injective _ gi,image_biUnion] at h
  obtain ⟨j,hj,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x => tab (g x))).mp cond
  let f := fun x => if h : x ∈ S then (j ⟨x,h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro x hx y hy he
    rw [show f x = _ from dite_eq_left (show x ∈ S from hx),
        show f y = _ from dite_eq_left (show y ∈ S from hy)] at he
    exact congrArg Subtype.val (hj (Fin.ext he))
  · intro x hx
    simp only [f,row,dite_eq_left hx,dite_eq_left (hs hx)]
    exact ⟨mem_image.mpr ⟨j ⟨x,hx⟩,hmem _,rfl⟩,Fin.isLt _⟩

end TW.Slots
