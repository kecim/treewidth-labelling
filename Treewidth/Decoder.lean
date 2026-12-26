module

public import Treewidth.Directory

/-!
# A recursive decoder

The type of a child supplies its directory and the partial map from old
boundary positions to its own. This is equivalent to retaining numbers and
giving new ones to fresh vertices, but it permits arbitrary renumbering.
Passing a dropped position through the partial map always fails.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D T : Region V}
  {a b k e j K Q M u v d c o N t : ℕ}

abbrev Transition (b : ℕ) := Fin b → Option (Fin b)
abbrev Kind (b c : ℕ) := Fin c × Transition b

def types (b c : ℕ) := c * (b+1)^b

noncomputable def indexType (b c : ℕ) : Kind b c ≃ Fin (types b c) :=
  Fintype.equivFinOfCardEq (by simp [types,Kind,Transition])

noncomputable def transfer (D T : Region V) (p q : V → Fin b) : Transition b :=
  fun i => if h : ∃ x ∈ D.bd, p x = i ∧ x ∈ T.bd then some (q h.choose) else none

theorem transfer_iff {p q : V → Fin b} (hp : Ports D.bd p) {x : V} (hx : x ∈ D.bd)
    (T : Region V) (i : Fin b) :
    transfer D T p q (p x) = some i ↔ x ∈ T.bd ∧ q x = i := by
  unfold transfer
  split
  · rename_i h
    obtain ⟨hb,he,ht⟩ := h.choose_spec
    have hh := hp hb hx he
    rw [hh] at ht ⊢
    simp [ht]
  · rename_i h
    have hn : x ∉ T.bd := fun ht => h ⟨x,hx,rfl,ht⟩
    simp [hn]

namespace Machine
open Dir

variable (A : Machine b) (c : ℕ)

noncomputable def description (i : Fin (types b c)) :=
  ((indexType b c).symm i).1.val

noncomputable def move (i : Fin (types b c)) :=
  ((indexType b c).symm i).2

noncomputable def width (i : Fin (types b c)) := A.span (description c i)

/-- A top vertex locates the first child, reads its own position in the
child boundary and asks the child decoder for that bit. -/
noncomputable def fromTop (r : RowDecoder b (types b c))
    (K Q M o : ℕ) (h : Payload b) (y : ℕ) : Prop :=
  let d := read (types b c) Q M h.1
  ∃ i z, Find K Q o d (A.width c) y i z ∧ ∃ j, r.test h.2.1 i z j ∧
    A.ask (addr K Q o d (A.width c) i z) (description c i) y j

/-- An inherited position must be mapped at every step. -/
noncomputable def pass (K Q M o d y : ℕ) (j : Fin b) : Prop :=
  let f := read (types b c) Q M d
  ∃ i z, Find K Q o f (A.width c) y i z ∧ ∃ l, move c i j = some l ∧
    A.ask (addr K Q o f (A.width c) i z) (description c i) y l

noncomputable def join (r : RowDecoder b (types b c))
    (K Q M u N : ℕ) : Machine b :=
  let L := K*Q
  let get := header b (dirs (types b c) Q M).card N u L
  { span := fun d => length Q (read (types b c) Q M d)
    adj := fun x y =>
      if 2^u ∣ x then
        if 2^u ∣ y then origin L x = origin L y ∧ r.adj (get x).2.1 (get y).2.1
        else A.fromTop c r K Q M (origin L x) (get x) y
      else if 2^u ∣ y then A.fromTop c r K Q M (origin L y) (get y) x
      else A.adj x y
    ask := fun o d x j =>
      if 2^u ∣ x then (get x).2.2 j = true else A.pass c K Q M o d x j }

variable {c} {i : Fin (types b c)} {f : Directory (types b c)} {y z : ℕ}

theorem top_iff (r : RowDecoder b (types b c))
    {h : Payload b} (he : read (types b c) Q M h.1 = f)
    (hl : Find K Q o f (A.width c) y i z) :
    A.fromTop c r K Q M o h y ↔
      ∃ j, r.test h.2.1 i z j ∧ A.ask (addr K Q o f (A.width c) i z) (description c i) y j := by
  simp only [fromTop,he]
  constructor
  · rintro ⟨i',z',h',hh⟩
    obtain ⟨rfl,rfl⟩ := h'.unique hl
    exact hh
  · exact fun h => ⟨_,_,hl,h⟩

theorem pass_iff (he : read (types b c) Q M d = f)
    (hl : Find K Q o f (A.width c) y i z) (j : Fin b) :
    A.pass c K Q M o d y j ↔ ∃ l, move c i j = some l ∧
      A.ask (addr K Q o f (A.width c) i z) (description c i) y l := by
  simp only [pass,he]
  constructor
  · rintro ⟨i',z',h',hh⟩
    obtain ⟨rfl,rfl⟩ := h'.unique hl
    exact hh
  · exact fun h => ⟨_,_,hl,h⟩

theorem top_bounds {r : RowDecoder b (types b c)} {h : Payload b}
    (ht : A.fromTop c r K Q M o h y) :
    o+K*Q ≤ y ∧ y < o + K * length Q (read (types b c) Q M h.1) := by
  obtain ⟨i,z,hf,_⟩ := ht
  exact hf.bounds

end Machine
end TW
