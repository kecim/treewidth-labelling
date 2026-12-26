module

public import Treewidth.Tools

/-!
# The lower-bound graph

At every internal node of a complete q-ary tree we use d groups of t vertices.
A branch selects exactly one vertex from each group. A leaf is adjacent to
the selections made on its path. Every node has its own block, but the
selection table at a fixed depth is the same at all nodes.
-/

@[expose] public section

namespace TW.Witness
open Finset

abbrev Path (h q : ℕ) := Fin h → Fin q
abbrev Block (d t : ℕ) := Fin d × Fin t
abbrev Pattern (d t : ℕ) := Fin d → Fin t
abbrev Table (h q d t : ℕ) := Fin h → Fin q → Pattern d t

variable {h q d t : ℕ}

/-- The internal nodes, represented by the words of length strictly less than h. -/
def nodes (h q : ℕ) : Finset (List (Fin q)) :=
  univ.image (fun z : Fin h × Path h q => (List.ofFn z.2).take z.1.val)

abbrev Node (h q : ℕ) := ↥(nodes h q)
abbrev Vertex (h q d t : ℕ) := Path h q ⊕ (Node h q × Block d t)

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

theorem vertex_count (h q d t : ℕ) :
    Fintype.card (Vertex h q d t) ≤ q^h + h * q^h * (d*t) := by
  have hn : (nodes h q).card ≤ h * q^h := by
    unfold nodes
    exact card_image_le.trans (by simp [Path])
  simp only [Vertex, Node, Path, Block, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _

/-- The selected vertices of an internal block persist on every descendant
of the corresponding child. -/
def selected (B : Table h q d t) (u : Node h q) (a : Block d t)
    (s : List (Fin q)) : Prop :=
  ∃ r : Fin q, u.val ++ [r] <+: s ∧ B (depth u) r a.1 = a.2

def graph (B : Table h q d t) : SimpleGraph (Vertex h q d t) where
  Adj
    | .inl p, .inr (u,a) | .inr (u,a), .inl p => selected B u a (List.ofFn p)
    | _, _ => False
  symm := ⟨by rintro (p | ⟨u,a⟩) (p' | ⟨u',a'⟩) <;> exact id⟩
  loopless := ⟨by rintro (p | ⟨u,a⟩) <;> exact id⟩

theorem eq_of_prefix {α : Type} {x y z : List α} (hx : x <+: z)
    (hy : y <+: z) (hl : x.length = y.length) : x = y := by
  rw [List.prefix_iff_eq_take.mp hx, List.prefix_iff_eq_take.mp hy, hl]

theorem step_prefix (p : Path h q) (i : Fin h) :
    (atDepth p i).val ++ [p i] <+: List.ofFn p := by
  have hi : i.val < (List.ofFn p).length := by simp
  have hp := List.take_prefix (i.val+1) (List.ofFn p)
  rw [List.take_succ_eq_append_getElem hi, List.getElem_ofFn] at hp
  exact hp

theorem adj_iff (B : Table h q d t) (p : Path h q) (i : Fin h) (a : Block d t) :
    (graph B).Adj (.inl p) (.inr (atDepth p i, a)) ↔ B i (p i) a.1 = a.2 := by
  change selected B (atDepth p i) a (List.ofFn p) ↔ _
  unfold selected
  rw [depth_atDepth]
  constructor
  · rintro ⟨r, hr, he⟩
    have e := eq_of_prefix hr (step_prefix p i) (by simp)
    have er : r = p i := by simpa using e
    exact er ▸ he
  · exact fun he => ⟨p i, step_prefix p i, he⟩

def occurs (B : Table h q d t) (s : List (Fin q)) : Vertex h q d t → Prop
  | .inl p => s = List.ofFn p
  | .inr (u,a) => u.val = s ∨ selected B u a s

/-- A position in a bag is either the leaf, a member of its own block, or
one of at most d inherited vertices for each of h depths. -/
def position (s : List (Fin q)) : Vertex h q d t → Unit ⊕ Block d t ⊕ (Fin h × Fin d)
  | .inl _ => .inl ()
  | .inr (u,a) => if u.val = s then .inr (.inl a) else .inr (.inr (depth u, a.1))

theorem position_inj (B : Table h q d t) (s : List (Fin q)) (x y : Vertex h q d t)
    (hx : occurs B s x) (hy : occurs B s y) (he : position s x = position s y) :
    x = y := by
  rcases x with p | ⟨u,a⟩ <;> rcases y with p' | ⟨v,b⟩
  · exact congrArg Sum.inl (List.ofFn_injective (hx.symm.trans hy))
  · simp [position] at he
    split at he <;> contradiction
  · simp [position] at he
    split at he <;> contradiction
  · simp only [position] at he
    split at he <;> split at he <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq, reduceCtorEq] at he
    · rename_i hu hv
      rw [show u = v from Subtype.ext (hu.trans hv.symm), he]
    · rename_i hu hv
      obtain ⟨r, hr, ea⟩ := Or.resolve_left hx hu
      obtain ⟨w, hw, eb⟩ := Or.resolve_left hy hv
      have hl : u.val.length = v.val.length := congrArg Fin.val he.1
      have e := List.append_inj (eq_of_prefix hr hw (by simp [hl])) hl
      have huv : u = v := Subtype.ext e.1
      have erw : r = w := by simpa using e.2
      have hab : a = b := Prod.ext he.2 (by rw [← ea, ← eb, he.1, he.2, erw])
      rw [huv, hab]

theorem width (B : Table h q d t) (k : ℕ) (hk : d*t + h*d ≤ k) :
    Width (graph B) k := by
  classical
  let bag := fun s => univ.filter (occurs B s)
  have mem (s x) : x ∈ bag s ↔ occurs B s x := by simp [bag]
  refine ⟨Fin q, bag, ?_, ?_, ?_⟩
  · intro s
    have hi : Set.InjOn (position (h:=h) (d:=d) (t:=t) s) ↑(bag s) :=
      fun x hx y hy => position_inj B s x y ((mem s x).mp hx) ((mem s y).mp hy)
    have hcard := card_le_card_of_injOn _ (fun x _ => mem_univ _) hi
    simp [Fintype.card_prod, Block] at hcard
    omega
  · simp only [mem]
    rintro (p | ⟨u,a⟩)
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
    rintro (p | ⟨u,a⟩) (p' | ⟨v,b⟩) he
    · exact False.elim he
    · exact ⟨List.ofFn p, rfl, Or.inr he⟩
    · exact ⟨List.ofFn p', Or.inr he, rfl⟩
    · exact False.elim he

end TW.Witness
