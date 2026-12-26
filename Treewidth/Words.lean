module

public import Treewidth.Packing

/-!
# Words for selected bags

Read a word from left to right. In the economical slot construction keep
the prefix. In the short-record construction remember only the last letter.
Every possible predecessor of a given letter belongs to its dictionary.
We use blank letters at the *beginning* of a short word.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

abbrev Name := ℕ × ℕ × ℕ × ℕ
abbrev Key := Option Name
abbrev Word (b : ℕ) := Fin b → Key

namespace Word

variable {b : ℕ} {I : Type} {S : Finset I} {w : I → Word b}
    {flat : Bool} {j : Fin b}

def state (flat : Bool) (n : ℕ) (w : Word b) : Word b :=
  fun i => if i.val < n ∧ (flat = false ∨ i.val+1 = n) then w i else none

@[simp] theorem state_zero (flat : Bool) (w : Word b) :
    state flat 0 w = fun _ => none := by funext; simp [state]

theorem state_congr {u v : Word b} (n : ℕ) (h : ∀ i : Fin b, i.val < n → u i = v i) :
    state flat n u = state flat n v := by
  funext i
  unfold state
  split
  · exact h i (by tauto)
  · rfl

theorem next_congr {u v : Word b} (h : state flat j.val u = state flat j.val v)
    (hj : u j = v j) : state flat (j.val+1) u = state flat (j.val+1) v := by
  funext i
  by_cases he : i = j
  · subst i; simp [state,hj]
  have hn : i.val ≠ j.val := fun e => he (Fin.ext e)
  by_cases hl : i.val < j.val
  · cases flat
    · simpa [state,hl,show i.val < j.val+1 by omega] using congrFun h i
    · simp [state,hn]
  · simp [state,show ¬i.val < j.val+1 by omega]

theorem last_eq {u v : Word b} (h : state flat (j.val+1) u = state flat (j.val+1) v) :
    u j = v j := by simpa [state] using congrFun h j

theorem prev_eq {u v : Word b} (h : state false (j.val+1) u = state false (j.val+1) v) :
    state false j.val u = state false j.val v := by
  apply state_congr
  intro i hi
  simpa [state,show i.val < j.val+1 by omega] using congrFun h i

def extend (flat : Bool) (j : Fin b) (p : Word b) (k : Key) : Word b :=
  fun i => if i = j then k else if flat then none else p i

theorem extend_eq (flat : Bool) (j : Fin b) (u : Word b) :
    extend flat j (state flat j.val u) (u j) = state flat (j.val+1) u := by
  funext i
  by_cases h : i = j
  · subst i; simp [extend,state]
  have hh : i.val ≠ j.val := fun e => h (Fin.ext e)
  have he : i.val < j.val+1 ↔ i.val < j.val := by omega
  cases flat <;> simp [extend,state,h,hh,he]

/-- Every occurrence of a letter uses only keys in its dictionary up to that point. -/
structure Family (S : Finset I) (w : I → Word b) (U : Finset Key) (dict : Key → Finset Key) : Prop where
  univ : ∀ i ∈ S, ∀ j, w i j ∈ U
  prev : ∀ i ∈ S, ∀ j k, k ≤ j → w i k ∈ dict (w i j)
  small : ∀ k, (dict k).card ≤ b

def states (S : Finset I) (w : I → Word b) (flat : Bool) (n : ℕ) :=
  S.image fun i => state flat n (w i)

noncomputable def pairs (S : Finset I) (w : I → Word b) (flat : Bool) (j : Fin b) :=
  S.image fun i => (state flat j.val (w i), w i j)

def letters (S : Finset I) (w : I → Word b) (flat : Bool) (j : Fin b) (p : Word b) :=
  (S.filter fun i => state flat j.val (w i) = p).image fun i => w i j

theorem mem_pairs {p : Word b} {k : Key} :
    (p,k) ∈ pairs S w flat j ↔ k ∈ letters S w flat j p := by
  simp only [pairs,letters,mem_image,Prod.mk.injEq,mem_filter]
  exact exists_congr fun _ => and_assoc.symm

def mult (flat : Bool) (b : ℕ) := if flat then b else 1

variable {U : Finset Key} {dict : Key → Finset Key}

theorem parents (hf : Family S w U dict) (flat : Bool) (j : Fin b) (q : Word b) :
    ((pairs S w flat j).filter fun z => extend flat j z.1 z.2 = q).card ≤ mult flat b := by
  let T := (pairs S w flat j).filter fun z => extend flat j z.1 z.2 = q
  have rep (z) (hz : z ∈ T) : ∃ i ∈ S, state flat j.val (w i) = z.1 ∧
      w i j = z.2 ∧ state flat (j.val+1) (w i) = q := by
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨i,hi,rfl,rfl,(extend_eq flat j (w i)).symm.trans he⟩
  have key (z) (hz : z ∈ T) : z.2 = q j := by
    obtain ⟨i,_,_,he,hq⟩ := rep z hz
    rw [← hq,← he]; simp [state]
  by_cases h : flat = true ∧ 0 < j.val
  · obtain ⟨rfl,hj⟩ := h
    let l : Fin b := ⟨j.val-1,by omega⟩
    have hl : l.val+1 = j.val := by simp [l,Nat.sub_add_cancel hj]
    change T.card ≤ b
    apply le_trans _ (hf.small (q j))
    apply card_le_card_of_injOn (fun z => z.1 l)
    · intro z hz
      obtain ⟨i,hi,hp,hk,_⟩ := rep z hz
      change z.1 l ∈ dict (q j)
      rw [← hp, ← key z hz, ← hk]
      have h' : l.val < j.val := by omega
      simpa [state,h',hl] using hf.prev i hi j l (by omega)
    · intro x hx y hy he
      apply Prod.ext _ ((key x hx).trans (key y hy).symm)
      obtain ⟨i,_,hp,_,_⟩ := rep x hx
      obtain ⟨i',_,hp',_,_⟩ := rep y hy
      funext a
      by_cases hal : a = l
      · exact hal.symm ▸ he
      have hh : a.val+1 ≠ j.val := fun e => hal (Fin.ext (by omega))
      rw [← hp,← hp']; simp [state,hh]
  · have hm : 1 ≤ mult flat b := by have := j.isLt; unfold mult; split <;> omega
    refine le_trans (card_le_one.mpr ?_) hm
    intro x hx y hy
    apply Prod.ext _ ((key x hx).trans (key y hy).symm)
    obtain ⟨i,_,hp,_,hq⟩ := rep x hx
    obtain ⟨i',_,hp',_,hq'⟩ := rep y hy
    rw [← hp,← hp']
    by_cases hz : j.val = 0
    · simp [hz]
    have he : flat = false := by cases flat <;> simp_all
    subst flat
    exact prev_eq (j:=j) (hq.trans hq'.symm)

theorem sum_letters (flat : Bool) (j : Fin b) (W : Word b → ℕ) :
    ∑ p ∈ states S w flat j.val, ∑ k ∈ letters S w flat j p, W (extend flat j p k) =
    ∑ z ∈ pairs S w flat j, W (extend flat j z.1 z.2) := by
  have h : ∀ z ∈ pairs S w flat j, z.1 ∈ states S w flat j.val := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) h (fun z => W (extend flat j z.1 z.2))]
  apply sum_congr rfl
  intro p _
  symm
  refine sum_bij' (fun z _ => z.2) (fun k _ => (p,k)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p',k⟩ hz
    obtain ⟨hh,hp⟩ := mem_filter.mp hz
    change p' = p at hp
    subst p'
    exact mem_pairs.mp hh
  · exact fun _ hk => mem_filter.mpr ⟨mem_pairs.mpr hk,rfl⟩
  · exact fun _ hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl
  · intro z hz
    rw [(mem_filter.mp hz).2]

theorem load (hf : Family S w U dict) (flat : Bool) (j : Fin b) (W : Word b → ℕ) :
    (∑ p ∈ states S w flat j.val, ∑ k ∈ letters S w flat j p, W (extend flat j p k)) ≤
      mult flat b * (∑ q ∈ states S w flat (j.val+1), W q) := by
  have h : ∀ z ∈ pairs S w flat j, extend flat j z.1 z.2 ∈ states S w flat (j.val+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simp only [extend_eq]
    exact mem_image_of_mem _ hi
  rw [sum_letters,← sum_fiberwise_of_maps_to
    (s:=pairs S w flat j) (g:=fun z => extend flat j z.1 z.2) h (fun z : Word b × Key => W (extend flat j z.1 z.2)),mul_sum]
  apply sum_le_sum
  intro q hq
  rw [sum_const_nat (m:=W q) (fun z hz => congrArg W (mem_filter.mp hz).2)]
  exact Nat.mul_le_mul_right _ (parents hf flat j q)

end Word
end TW
