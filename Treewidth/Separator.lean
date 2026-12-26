module

public import Treewidth.Tools

/-!
# A balanced separation for a specified set of vertices

Choose a deepest word with more than half of the designated tops below it.
Each component off this word has at most half the weight. A minimal union
of components reaching a quarter of the total has at most three quarters.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V A : Type}

/-- Group fibres of a map into two sides. The target weight n may include
vertices deleted by a separator. -/
theorem group_fibres [DecidableEq A] (S : Finset V) (n : ℕ) (f : V → A) (hn : S.card ≤ n)
    (hf : ∀ a, 2 * (S.filter fun x => f x = a).card ≤ n) :
    ∃ R : Finset A,
      4 * (S.filter fun x => f x ∈ R).card ≤ 3*n ∧
      4 * (S.filter fun x => f x ∉ R).card ≤ 3*n := by
  by_cases h : 4*S.card ≤ 3*n
  · exact ⟨∅, by simp, by simpa using h⟩
  let hit (R : Finset A) := S.filter fun x => f x ∈ R
  let F := (S.image f).powerset.filter fun R => n ≤ 4*(hit R).card
  have hall : hit (S.image f) = S := filter_true_of_mem (fun x hx => mem_image_of_mem f hx)
  have he : S.image f ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), by
    rw [hall]; omega⟩
  obtain ⟨R,hR,hmin⟩ := exists_min_image F Finset.card ⟨_,he⟩
  obtain ⟨hr,hw⟩ := mem_filter.mp hR
  have hne : R.Nonempty := by
    by_contra hb
    have hz : hit R = ∅ := by simp [not_nonempty_iff_eq_empty.mp hb, hit]
    rw [hz,card_empty] at hw
    omega
  obtain ⟨a,ha⟩ := hne
  have hm : 4*(hit (R.erase a)).card < n := by
    by_contra! h'
    have hc := hmin (R.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hr)), h'⟩)
    exact (Nat.not_le.mpr (card_erase_lt_of_mem ha)) hc
  have hsub : hit R ⊆ hit (R.erase a) ∪ S.filter (fun x => f x = a) := by
    intro x hx
    obtain ⟨hxs,hxr⟩ := mem_filter.mp hx
    by_cases hxa : f x = a
    · exact mem_union_right _ (mem_filter.mpr ⟨hxs,hxa⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hxs,mem_erase.mpr ⟨hxa,hxr⟩⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hh := hf a
  have hs := card_filter_add_card_filter_not (s:=S) (fun x => f x ∈ R)
  unfold hit at *
  exact ⟨R, by omega, by omega⟩

noncomputable def branch (t p : List A) : Option (List A) :=
  if t <+: p then some (p.take (t.length+1)) else none

/-- Extending a word keeps its component of the tree minus t, provided the
extension does not run through t. -/
theorem branch_eq {t p s : List A} (h : p <+: s) (hn : ¬ (p <+: t ∧ t <+: s)) :
    branch t p = branch t s := by
  unfold branch
  by_cases ht : t <+: s
  · have hp := (List.prefix_or_prefix_of_prefix h ht).resolve_left (fun h' => hn ⟨h',ht⟩)
    have hl : t.length < p.length := Nat.lt_of_not_ge fun h' =>
      hn ⟨List.prefix_of_prefix_length_le h ht h',ht⟩
    rw [ite_eq_left hp, ite_eq_left ht]
    have he := List.prefix_iff_eq_take.mp h
    conv => lhs; rw [he, List.take_take, Nat.min_eq_left hl]
  · rw [ite_eq_right ht, ite_eq_right (fun hp => ht (hp.trans h))]

theorem centroid (W : Finset V) (top : V → List A) (hw : W.Nonempty) :
    ∃ t : List A, W.card < 2*(W.filter (fun x => t <+: top x)).card ∧
      ∀ u : List A, t.length < u.length →
        2*(W.filter (fun x => u <+: top x)).card ≤ W.card := by
  let words := W.biUnion fun x => (top x).inits.toFinset
  let F := words.filter fun t => W.card < 2*(W.filter (fun x => t <+: top x)).card
  have mem (t : List A) (ht : W.card < 2*(W.filter (fun x => t <+: top x)).card) :
      t ∈ F := by
    have he : (W.filter (fun x => t <+: top x)).Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := he
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx',List.mem_toFinset.mpr
      ((List.mem_inits ..).mpr hx'')⟩,ht⟩
  have h0 := card_pos.mpr hw
  obtain ⟨t,ht,hm⟩ := exists_max_image F List.length ⟨[],mem [] (by simp; omega)⟩
  refine ⟨t,(mem_filter.mp ht).2,fun u hu => ?_⟩
  exact le_of_not_gt fun h => (Nat.not_le.mpr hu) (hm u (mem u h))

theorem separate {G : SimpleGraph V} {k : ℕ} (hg : Width G k) (W : Finset V) :
    ∃ (C : Finset V) (red : V → Prop), C.card ≤ k+1 ∧
      (∀ x y, G.Adj x y → x ∉ C → y ∉ C → (red x ↔ red y)) ∧
      4*((W \ C).filter red).card ≤ 3*W.card ∧
      4*((W \ C).filter fun x => ¬ red x).card ≤ 3*W.card := by
  obtain ⟨A,bag,size,support,edge⟩ := hg
  by_cases he : W.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,fun _ => False,by simp⟩
  let top := fun x => (support x).choose
  have ht (x s) (hs : x ∈ bag s) := (support x).choose_spec.2 s hs
  obtain ⟨t,hbig,hdeep⟩ := centroid W top he
  let f := fun x => branch t (top x)
  have same (x s) (hs : x ∈ bag s) (hn : x ∉ bag t) : f x = branch t s :=
    branch_eq (ht x s hs).1 fun h => hn ((ht x s hs).2 _ h.1 h.2)
  have hf (a) : 2 * ((W \ bag t).filter fun x => f x = a).card ≤ W.card := by
    cases a with
    | none =>
      have hsub : ((W \ bag t).filter fun x => f x = none) ⊆
          W.filter (fun x => ¬ t <+: top x) := by
        intro x hx
        obtain ⟨hw,hh⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨(mem_sdiff.mp hw).1,fun hp => ?_⟩
        simp [f,branch,hp] at hh
      have ha := card_le_card hsub
      have hc := card_filter_add_card_filter_not (s:=W) (fun x => t <+: top x)
      omega
    | some u =>
      have get (x) (hx : x ∈ (W \ bag t).filter fun x => f x = some u) :
          x ∈ W ∧ u <+: top x ∧ t.length < u.length := by
        obtain ⟨hw,hh⟩ := mem_filter.mp hx
        obtain ⟨hxw,hxn⟩ := mem_sdiff.mp hw
        unfold f branch at hh
        split at hh
        · rename_i hp
          have hl : t.length < (top x).length := by
            by_contra! h
            have heq := hp.eq_of_length_le h
            exact hxn (heq.symm ▸ (show x ∈ bag (top x) from (support x).choose_spec.1))
          rw [← Option.some.inj hh]
          exact ⟨hxw,List.take_prefix _ _,by simp [List.length_take,hl]⟩
        · contradiction
      by_cases h : ((W \ bag t).filter fun x => f x = some u).Nonempty
      · obtain ⟨x,hx⟩ := h
        apply le_trans _ (hdeep u (get x hx).2.2)
        apply Nat.mul_le_mul_left
        apply card_le_card
        exact fun y hy => mem_filter.mpr ⟨(get y hy).1,(get y hy).2.1⟩
      · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨R,hr,hb⟩ := group_fibres (W \ bag t) W.card f (card_le_card sdiff_subset) hf
  refine ⟨bag t,fun x => f x ∈ R,size _,?_,?_,?_⟩
  case refine_2 => convert hr using 3; congr 1
  case refine_3 => convert hb using 3; congr 1
  intro x y he hx hy
  obtain ⟨s,hxs,hys⟩ := edge x y he
  change f x ∈ R ↔ f y ∈ R
  rw [same x s hxs hx,same y s hys hy]

end TW
