module

public import Treewidth.Numbers

/-!
# The lower-bound graph of Section 2

An internal node at depth i owns a block of (h-i)d vertices. Each child
selects a d-subset of its parent's block. A leaf is adjacent to precisely
the selections on its path. We use the same table at every node at a
given depth. The stronger simultaneous choice is proved in Selection.
-/

@[expose] public section

namespace TW.Witness
open Finset

abbrev Path (h q : ℕ) := Fin h → Fin q
abbrev Block (h d : ℕ) := Fin (h*d)
abbrev Table (h q d : ℕ) := Fin h → Fin q → Finset (Block h d)

variable {h q d : ℕ}

/-- The coordinates of the block at depth i, in a common coordinate space. -/
def active (h d i : ℕ) : Finset (Block h d) :=
  univ.map (Fin.castLEEmb (Nat.mul_le_mul_right d (Nat.sub_le h i)))

@[simp] theorem active_card (h d i : ℕ) : (active h d i).card = (h-i)*d := by
  simp [active]

def Legal (B : Table h q d) : Prop :=
  ∀ i r, B i r ⊆ active h d i.val ∧ (B i r).card = d

/-- The internal nodes, represented by the words of length strictly less than h. -/
def nodes (h q : ℕ) : Finset (List (Fin q)) :=
  univ.image (fun z : Fin h × Path h q => (List.ofFn z.2).take z.1.val)

abbrev Node (h q : ℕ) := ↥(nodes h q)

def depth (u : Node h q) : Fin h :=
  ⟨u.val.length, by
    obtain ⟨⟨j,p⟩, _, he⟩ := mem_image.mp u.property
    rw [← he, List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) j.isLt⟩

def atDepth (p : Path h q) (i : Fin h) : Node h q :=
  ⟨(List.ofFn p).take i.val, mem_image.mpr ⟨(i,p), mem_univ _, rfl⟩⟩

@[simp] theorem depth_atDepth (p : Path h q) (i : Fin h) : depth (atDepth p i) = i := by
  apply Fin.ext
  change ((List.ofFn p).take i.val).length = i.val
  simp

abbrev Item (h q d : ℕ) :=
  {z : Node h q × Block h d // z.2 ∈ active h d (depth z.1).val}

abbrev Vertex (h q d : ℕ) := Path h q ⊕ Item h q d

theorem vertex_count (h q d : ℕ) :
    Fintype.card (Vertex h q d) ≤ q^h + h * q^h * (h*d) := by
  have hn : (nodes h q).card ≤ h * q^h := by
    unfold nodes
    exact card_image_le.trans (by simp [Path])
  rw [Fintype.card_sum]
  apply Nat.add_le_add (by simp [Path])
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hn

def selected (B : Table h q d) (u : Node h q) (a : Block h d)
    (s : List (Fin q)) : Prop :=
  ∃ r : Fin q, u.val ++ [r] <+: s ∧ a ∈ B (depth u) r

def graph (B : Table h q d) : SimpleGraph (Vertex h q d) where
  Adj
    | .inl p, .inr z | .inr z, .inl p => selected B z.val.1 z.val.2 (List.ofFn p)
    | _, _ => False
  symm := ⟨by rintro (p | z) (p' | z') <;> exact id⟩
  loopless := ⟨by rintro (p | z) <;> exact id⟩

theorem eq_of_prefix {α : Type} {x y z : List α} (hx : x <+: z)
    (hy : y <+: z) (hl : x.length = y.length) : x = y := by
  rw [List.prefix_iff_eq_take.mp hx, List.prefix_iff_eq_take.mp hy, hl]

theorem step_prefix (p : Path h q) (i : Fin h) :
    (atDepth p i).val ++ [p i] <+: List.ofFn p := by
  have hi : i.val < (List.ofFn p).length := by simp
  have hp := List.take_prefix (i.val+1) (List.ofFn p)
  rw [List.take_succ_eq_append_getElem hi, List.getElem_ofFn] at hp
  exact hp

def itemAt (p : Path h q) (i : Fin h) (a : Block h d) (ha : a ∈ active h d i.val) :
    Item h q d :=
  ⟨(atDepth p i,a),by simpa using ha⟩

theorem adj_iff (B : Table h q d) (p : Path h q) (i : Fin h) (a : Block h d)
    (ha : a ∈ active h d i.val) :
    (graph B).Adj (.inl p) (.inr (itemAt p i a ha)) ↔ a ∈ B i (p i) := by
  change selected B (atDepth p i) a (List.ofFn p) ↔ _
  unfold selected
  rw [depth_atDepth]
  constructor
  · rintro ⟨r, hr, he⟩
    have e := eq_of_prefix hr (step_prefix p i) (by simp)
    have er : r = p i := by simpa using e
    exact er ▸ he
  · exact fun he => ⟨p i, step_prefix p i, he⟩

def occurs (B : Table h q d) (s : List (Fin q)) : Vertex h q d → Prop
  | .inl p => s = List.ofFn p
  | .inr z => z.val.1.val = s ∨ selected B z.val.1 z.val.2 s

/-- Distinguish the leaf, the current block, and inherited coordinates. -/
abbrev Place (h d : ℕ) := Unit ⊕ Block h d ⊕ (Fin h × Block h d)

def position (s : List (Fin q)) : Vertex h q d → Place h d
  | .inl _ => .inl ()
  | .inr z => if z.val.1.val = s then .inr (.inl z.val.2)
      else .inr (.inr (depth z.val.1,z.val.2))

theorem position_inj (B : Table h q d) (s : List (Fin q)) (x y : Vertex h q d)
    (hx : occurs B s x) (hy : occurs B s y) (he : position s x = position s y) :
    x = y := by
  rcases x with p | ⟨⟨u,a⟩,ha⟩ <;> rcases y with p' | ⟨⟨v,b⟩,hb⟩
  · exact congrArg Sum.inl (List.ofFn_injective (hx.symm.trans hy))
  · simp [position] at he
    split at he <;> contradiction
  · simp [position] at he
    split at he <;> contradiction
  · simp only [position] at he
    split at he <;> split at he <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq, reduceCtorEq] at he
    · rename_i hu hv
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext (hu.trans hv.symm)) he))
    · rename_i hu hv
      obtain ⟨r, hr, _⟩ := Or.resolve_left hx hu
      obtain ⟨w, hw, _⟩ := Or.resolve_left hy hv
      have hl : u.val.length = v.val.length := congrArg Fin.val he.1
      have eu := eq_of_prefix ((List.prefix_append _ _).trans hr)
        ((List.prefix_append _ _).trans hw) hl
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext eu) he.2))

def previous (h : ℕ) (s : List (Fin q)) : Finset (Fin h) :=
  univ.filter (fun i => i.val < s.length)

def inherited (B : Table h q d) (s : List (Fin q)) (i : Fin h) :
    Finset (Place h d) :=
  if hi : i.val < s.length then
    (B i s[i.val]).image (fun a => .inr (.inr (i,a)))
  else ∅

def places (B : Table h q d) (s : List (Fin q)) : Finset (Place h d) :=
  insert (.inl ()) (((active h d s.length).image (fun a => .inr (.inl a))) ∪
    (previous h s).biUnion (inherited B s))

theorem mem_places (B : Table h q d) (s : List (Fin q)) (x : Vertex h q d)
    (hx : occurs B s x) : position s x ∈ places B s := by
  rcases x with p | ⟨⟨u,a⟩,ha⟩
  · exact mem_insert_self _ _
  apply mem_insert_of_mem
  simp only [position]
  split
  · rename_i e
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨a,?_,rfl⟩
    change a ∈ active h d u.val.length at ha
    rwa [e] at ha
  · rename_i e
    obtain ⟨r,hr,hb⟩ := Or.resolve_left hx e
    have hi : (depth u).val < s.length := by
      change u.val.length < _
      simpa using hr.length_le
    have er : s[(depth u).val] = r := by
      have he := hr.getElem (show (depth u).val < (u.val ++ [r]).length by
        change u.val.length < _; simp)
      rw [List.getElem_append_right (by exact le_rfl)] at he
      simpa [show (depth u).val = u.val.length from rfl] using he.symm
    apply mem_union_right
    refine mem_biUnion.mpr ⟨depth u,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    rw [inherited,dite_eq_left hi,er]
    exact mem_image.mpr ⟨a,hb,rfl⟩

theorem places_card (B : Table h q d) (hB : Legal B) (s : List (Fin q)) :
    (places B s).card ≤ h*d+1 := by
  have hp : (previous h s).card ≤ min h s.length := by
    apply le_min
    · simpa using (card_le_univ (previous h s))
    · rw [← card_range s.length]
      exact card_le_card_of_injOn Fin.val
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ => Fin.ext)
  have hc : ((previous h s).biUnion (inherited B s)).card ≤ min h s.length * d := calc
    _ ≤ ∑ i ∈ previous h s, (inherited B s i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ previous h s, d := by
      apply sum_le_sum
      intro i hi
      rw [inherited,dite_eq_left (mem_filter.mp hi).2]
      exact card_image_le.trans (hB i _).2.le
    _ = (previous h s).card * d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hp
  unfold places
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le hc).trans ?_)
  rw [active_card,← Nat.add_mul,show h - s.length + min h s.length = h by omega]

theorem width (B : Table h q d) (hB : Legal B) (k : ℕ) (hk : h*d ≤ k) :
    Width (graph B) k := by
  classical
  let bag := fun s => univ.filter (occurs B s)
  have mem (s x) : x ∈ bag s ↔ occurs B s x := by simp [bag]
  refine ⟨Fin q, bag, ?_, ?_, ?_⟩
  · intro s
    have hi : Set.InjOn (position (h:=h) (d:=d) s) ↑(bag s) :=
      fun x hx y hy => position_inj B s x y ((mem s x).mp hx) ((mem s y).mp hy)
    exact (card_le_card_of_injOn _ (fun x hx => mem_places B s x ((mem _ _).mp hx)) hi).trans
      ((places_card B hB s).trans (Nat.add_le_add_right hk _))
  · simp only [mem]
    rintro (p | ⟨⟨u,a⟩,_⟩)
    · refine ⟨List.ofFn p, rfl, ?_⟩
      change ∀ s, s = List.ofFn p → _
      rintro s rfl
      exact ⟨List.prefix_rfl, fun v h1 h2 =>
        h2.eq_of_length_le h1.length_le⟩
    · refine ⟨u.val, Or.inl rfl, ?_⟩
      intro s hs
      rcases hs with he | ⟨r, hr, ha⟩
      · subst s
        exact ⟨List.prefix_rfl, fun v h1 h2 => Or.inl (h1.eq_of_length_le h2.length_le)⟩
      · refine ⟨(List.prefix_append _ _).trans hr, ?_⟩
        intro v hv hvs
        by_cases e : u.val = v
        · exact Or.inl e
        refine Or.inr ⟨r, ?_, ha⟩
        rcases List.prefix_or_prefix_of_prefix hr hvs with hrv | hvr
        · exact hrv
        · have hl := hvr.length_le
          simp at hl
          have hlt : u.val.length < v.length :=
            Nat.lt_of_not_ge (fun hh => e (hv.eq_of_length_le hh))
          exact (hvr.eq_of_length (by simp; omega)) ▸ List.prefix_rfl
  · simp only [mem]
    rintro (p | ⟨⟨u,a⟩,_⟩) (p' | ⟨⟨v,b⟩,_⟩) he
    · exact False.elim he
    · exact ⟨List.ofFn p, rfl, Or.inr he⟩
    · exact ⟨List.ofFn p', Or.inr he, rfl⟩
    · exact False.elim he

end TW.Witness
