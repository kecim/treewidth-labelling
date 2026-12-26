module

public import Treewidth.Statement
public import Treewidth.Basic

/-!
# Equivalence with finite tree decompositions

Address a node of a tree by the unique path from a root. Conversely,
truncate a prefix tree at the highest occurrences of all vertices.
For an edge the lower of the two highest occurrences already covers it.
-/

public section

namespace Labelling

open Finset SimpleGraph

variable {V T α : Type} {G : SimpleGraph V} {k : ℕ}

private lemma propagate {A : SimpleGraph T} (hA : A.Connected) (P : T → Prop)
    (step : ∀ u v, A.Adj u v → P u → P v) {r : T} (hr : P r) (v : T) : P v := by
  have h := (A.reachable_iff_reflTransGen r v).mp (hA r v)
  induction h with
  | refl => exact hr
  | tail _ h ih => exact step _ _ h ih

private lemma addresses {A : SimpleGraph T} (hA : A.IsTree) :
    ∃ f : T → List T, Function.Injective f ∧
      ∀ u v, A.Adj u v → f v = f u ++ [v] ∨ f u = f v ++ [u] := by
  let r := hA.connected.nonempty.some
  choose p hp using fun t => hA.connected.exists_isPath r t
  refine ⟨fun t => (p t).support, ?_, ?_⟩
  · intro u v huv
    have := List.getLast_congr (p u).support_ne_nil (p v).support_ne_nil huv
    simpa only [Walk.getLast_support] using this
  · intro u v huv
    by_cases h : u ∈ (p v).support
    · left
      exact (congrArg Walk.support (hA.isAcyclic.path_concat (hp u) (hp v) huv h)).trans
        ((p u).support_concat huv)
    · right
      have hv := hA.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp u) (hp v) huv h
      exact (congrArg Walk.support (hA.isAcyclic.path_concat (hp v) (hp u) huv.symm hv)).trans
        ((p v).support_concat huv.symm)

theorem to_words (h : TreewidthAtMost G k) : TW.Width G k := by
  classical
  obtain ⟨T,inst,A,b,hA,hsize,hconn,hedge⟩ := h
  obtain ⟨f,finj,fstep⟩ := addresses hA
  let B : List T → Finset V := fun w => if hw : ∃ t, f t = w then b hw.choose else ∅
  have hB (t : T) : B (f t) = b t := by
    have e : ∃ s, f s = f t := ⟨t,rfl⟩
    simp only [B, dite_eq_left e, finj e.choose_spec]
  refine ⟨T,B,?_,?_,?_⟩
  · intro w
    dsimp [B]
    split
    · exact hsize _
    · simp
  · intro x
    let U : Set T := {t | x ∈ b t}
    have hc : (A.induce U).Connected := hconn x
    let : Nonempty U := hc.nonempty
    obtain ⟨r,_,hmin⟩ := exists_min_image (univ : Finset U)
      (fun t => (f t.val).length) univ_nonempty
    have hr : x ∈ B (f r.val) := (hB _).symm ▸ (show x ∈ b r.val from r.property)
    let P (t : U) := f r.val <+: f t.val ∧
      ∀ w, f r.val <+: w → w <+: f t.val → x ∈ B w
    have start : P r := by
      refine ⟨List.prefix_rfl,fun w h₁ h₂ => ?_⟩
      rw [h₂.eq_of_length_le h₁.length_le]
      exact hr
    have nextP (s t : U) (hst : (A.induce U).Adj s t) (hs : P s) : P t := by
      rcases fstep _ _ (induce_adj.mp hst) with e | e
      · have hp : f s.val <+: f t.val := ⟨[t.val],e.symm⟩
        refine ⟨hs.1.trans hp,fun w h₁ h₂ => ?_⟩
        by_cases hw : w.length ≤ (f s.val).length
        · exact hs.2 _ h₁ (List.prefix_of_prefix_length_le h₂ hp hw)
        · have hl : (f t.val).length ≤ w.length := by simp [e]; omega
          rw [h₂.eq_of_length_le hl,hB]
          exact t.property
      · have hp : f t.val <+: f s.val := ⟨[s.val],e.symm⟩
        exact ⟨List.prefix_of_prefix_length_le hs.1 hp (hmin t (mem_univ t)),
          fun w h₁ h₂ => hs.2 w h₁ (h₂.trans hp)⟩
    refine ⟨f r.val,hr,fun w hw => ?_⟩
    by_cases he : ∃ t, f t = w
    · obtain ⟨t,rfl⟩ := he
      rw [hB] at hw
      exact propagate hc P nextP start ⟨t,hw⟩
    · simp [B,he] at hw
  · intro x y hxy
    obtain ⟨t,ht,ht'⟩ := hedge x y hxy
    exact ⟨f t,by rwa [hB],by rwa [hB]⟩

/-- If all intervals from a fixed root are present, single-letter steps give
connectivity. This applies both to the whole tree and to the support of a vertex. -/
private lemma interval_connected (A : SimpleGraph T) (f : T → List α)
    (inj : Function.Injective f) (r : T)
    (step : ∀ u v a, f v = f u ++ [a] → A.Adj u v)
    (base : ∀ v, f r <+: f v)
    (closed : ∀ v w, f r <+: w → w <+: f v → ∃ t, f t = w) :
    A.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨r, fun v => ?_⟩
  obtain ⟨l,hl⟩ := base v
  induction l using List.reverseRecOn generalizing v with
  | nil =>
    simp only [List.append_nil] at hl
    rw [← inj hl]
  | append_singleton l a ih =>
    rw [← List.append_assoc] at hl
    obtain ⟨t,ht⟩ := closed v (f r ++ l) (List.prefix_append _ _) ⟨[a],hl⟩
    exact (ih t ht.symm).trans (step _ _ a (by rw [ht,hl])).reachable

/-- Deleting the step from u to v separates the cone of v from u. -/
private lemma forced_step {A : SimpleGraph T} (hA : A.Connected)
    (f : T → List α) (inj : Function.Injective f)
    (steps : ∀ s t, A.Adj s t → ∃ b, f t = f s ++ [b] ∨ f s = f t ++ [b])
    (u v : T) (a : α) (e : f v = f u ++ [a]) : A.Adj u v := by
  by_contra hn
  have start : ¬ f v <+: f u := by
    intro hp
    have := hp.length_le
    simp [e] at this
  have step (s t : T) (hst : A.Adj s t) (hs : ¬ f v <+: f s) : ¬ f v <+: f t := by
    intro ht
    obtain ⟨b,hb|hb⟩ := steps s t hst
    · have hp : f s <+: f t := ⟨[b],hb.symm⟩
      have hlen : (f s).length < (f v).length :=
        Nat.lt_of_not_ge fun h => hs (List.prefix_of_prefix_length_le ht hp h)
      have eq := ht.eq_of_length_le (by rw [hb,List.length_append]; simp; omega)
      have ee : f u ++ [a] = f s ++ [b] := e.symm.trans (eq.trans hb)
      have hl := congrArg List.length ee
      simp only [List.length_append, List.length_singleton] at hl
      have eu := inj (List.append_inj_left ee (by omega))
      exact hn (by rw [eu,inj eq]; exact hst)
    · exact hs (ht.trans ⟨[b],hb.symm⟩)
  exact propagate hA (fun z => ¬ f v <+: f z) step start v List.prefix_rfl

private def wordGraph (S : Finset (List α)) : SimpleGraph S where
  Adj u v := ∃ a : α, v.val = u.val ++ [a] ∨ u.val = v.val ++ [a]
  symm := by
    constructor
    rintro u v ⟨a,h⟩
    exact ⟨a,h.symm⟩
  loopless := by
    constructor
    rintro u ⟨a,h⟩
    rcases h with h | h <;> have := congrArg List.length h <;> simp at this

private theorem wordGraph_tree (S : Finset (List α)) (h : [] ∈ S)
    (closed : ∀ v ∈ S, ∀ w, w <+: v → w ∈ S) : (wordGraph S).IsTree := by
  refine isTree_of_minimal_connected ⟨?_,?_⟩
  · apply interval_connected _ Subtype.val Subtype.val_injective ⟨[],h⟩
    · exact fun _ _ a e => ⟨a,.inl e⟩
    · exact fun _ => List.nil_prefix
    · exact fun v w _ hw => ⟨⟨w,closed _ v.property w hw⟩,rfl⟩
  · intro H hh hle u v huv
    have step := forced_step hh (fun x => x.val) Subtype.val_injective
      (fun _ _ he => hle he)
    obtain ⟨a,e|e⟩ := huv
    · exact step u v a e
    · exact (step v u a e).symm

theorem from_words [Fintype V] (h : TW.Width G k) : TreewidthAtMost G k := by
  classical
  obtain ⟨α,b,hsize,hconn,hedge⟩ := h
  choose top htop hpath using hconn
  let S : Finset (List α) := insert [] (univ.biUnion (fun x => (top x).inits.toFinset))
  have mem (w : List α) : w ∈ S ↔ w = [] ∨ ∃ x, w <+: top x := by
    simp [S,List.mem_inits]
  have sub (v) (hv : v ∈ S) (w) (hw : w <+: v) : w ∈ S := by
    rw [mem] at hv ⊢
    rcases hv with rfl|⟨x,hx⟩
    · exact .inl (hw.eq_of_length_le (Nat.zero_le _))
    · exact .inr ⟨x,hw.trans hx⟩
  have keep (x) : top x ∈ S := (mem _).mpr (.inr ⟨x,List.prefix_rfl⟩)
  let A := wordGraph S
  refine ⟨S, inferInstance, A, fun t => b t.val,
    wordGraph_tree _ ((mem _).mpr (.inl rfl)) sub, fun _ => hsize _, ?_, ?_⟩
  · intro x
    let U : Set S := {t | x ∈ b t.val}
    let r : U := ⟨⟨top x,keep x⟩,htop x⟩
    apply interval_connected (A.induce U) (fun u => u.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) r
    · exact fun _ _ a e => induce_adj.mpr ⟨a,.inl e⟩
    · exact fun v => (hpath x v.val.val v.property).1
    · intro v w hw hw'
      have h := (hpath x v.val.val v.property).2 w hw hw'
      exact ⟨⟨⟨w,sub _ v.val.property w hw'⟩,h⟩,rfl⟩
  · intro x y hxy
    obtain ⟨w,hx,hy⟩ := hedge x y hxy
    obtain ⟨px,cx⟩ := hpath x w hx
    obtain ⟨py,cy⟩ := hpath y w hy
    rcases List.prefix_or_prefix_of_prefix px py with p | p
    · exact ⟨⟨top y,keep y⟩,cx _ p py,htop y⟩
    · exact ⟨⟨top x,keep x⟩,htop x,cy _ p px⟩

theorem width_iff [Fintype V] : TreewidthAtMost G k ↔ TW.Width G k :=
  ⟨to_words,from_words⟩

theorem admits_iff {c : ℕ} : Admits k c ↔ TW.Admits k c := by
  unfold Admits TW.Admits
  simp_rw [width_iff]

end Labelling
