module

public import Treewidth.Numbering
public import Treewidth.Palettes

/-!
# Reading a letter from its own record

A record retains only transitions whose state and letter are in a local
dictionary. A successful partial run necessarily agrees with the actual
word, by disjointness. Conversely the actual run to the requested letter
uses only retained transitions.
-/

@[expose] public section

namespace TW
open Finset
open scoped Classical

abbrev Arc (b : ℕ) := Fin b × Word b × Key
abbrev Record (b : ℕ) := Arc b → Interval

namespace Word

variable {b n r e : ℕ} {I : Type} {S : Finset I} {w : I → Word b}
    {flat : Bool} {U A : Finset Key} {dict : Key → Finset Key}
    {P : Key → Finset Interval}

def alphabet (flat : Bool) (A : Finset Key) (j : Fin b) : Finset (Word b) :=
  if flat then A.image (fun k i => if i.val+1 = j.val then k else none)
  else Fintype.piFinset (fun _ => A)

noncomputable def domain (b : ℕ) (flat : Bool) (A : Finset Key) : Finset (Arc b) :=
  univ.biUnion fun j : Fin b => {j} ×ˢ (alphabet flat A j ×ˢ A)

def entries (flat : Bool) (b : ℕ) := b*((if flat then b else b^b)*b)

theorem domain_card (hA : A.card ≤ b) (flat : Bool) :
    (domain b flat A).card ≤ entries flat b := by
  apply union_bound (by simp : (univ : Finset (Fin b)).card ≤ b)
  intro j _
  rw [card_product,card_singleton,one_mul,card_product]
  apply Nat.mul_le_mul _ hA
  unfold alphabet
  split
  · exact card_image_le.trans hA
  · simpa [Fintype.card_piFinset] using Nat.pow_le_pow_left hA b

theorem domain_mem (ha : none ∈ A) (u : Word b) (j : Fin b) (flat : Bool)
    (hu : ∀ i ≤ j, u i ∈ A) :
    (j,state flat j.val u,u j) ∈ domain b flat A := by
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,
    mem_product.mpr ⟨?_,hu j le_rfl⟩⟩⟩
  cases flat
  · apply Fintype.mem_piFinset.mpr
    intro i
    dsimp only [state]
    split
    · exact hu i (by omega)
    · exact ha
  · by_cases h : j.val = 0
    · exact mem_image.mpr ⟨none,ha,by funext i; simp [h]⟩
    let l : Fin b := ⟨j.val-1,by omega⟩
    refine mem_image.mpr ⟨u l,hu l (by change j.val-1 ≤ j.val; omega),?_⟩
    funext i
    by_cases he : i.val+1 = j.val
    · have h' : i = l := Fin.ext (by unfold l; simp; omega)
      simp [state,he,show i.val < j.val by omega,← h']
    · simp [state,he]

noncomputable def book (b : ℕ) (flat : Bool) (P : Key → Finset Interval) (A : Finset Key) :=
  tables (domain b flat A) (fun z => insert (0,0) (P z.2.2)) (0,0)

theorem book_card (hA : A.card ≤ b) (flat : Bool) (hp : ∀ k, (P k).card ≤ n) :
    (book b flat P A).card ≤ (n+1)^entries flat b := by
  exact (card_tables (fun x _ => (card_insert_le _ _).trans
    (Nat.add_le_add_right (hp x.2.2) 1))).trans (Nat.pow_le_pow_right (by omega)
      (domain_card hA flat))

noncomputable def record (flat : Bool) (g : Gates b) (A : Finset Key) : Record b :=
  fun z => if z ∈ domain b flat A then g z.1 z.2.1 z.2.2 else (0,0)

theorem record_mem (D : Plan S w flat P 0) (A : Finset Key) :
    record flat D.gate A ∈ book b flat P A := by
  exact mem_tables (g:=record flat D.gate A)
    (fun z hz => by rw [record,ite_eq_left hz]; exact D.cheap ..)
    (fun z hz => by rw [record,ite_eq_right hz])

/-- Reads uses no information about the rest of the graph or the other records. -/
def Reads (flat : Bool) (g : Record b) (slot : ℕ) (j : Fin b) (k : Key) :=
  ∃ (u : Word b) (z : ℕ → ℕ), u j = k ∧ z 0 = slot ∧
    ∀ i ≤ j, let a := g (i,state flat i.val u,u i)
             InSlot (z i.val) a ∧ z (i.val+1) = z i.val - a.1

theorem read_iff (hf : Family S w U dict) (D : Plan S w flat P 0)
    (k : Key) (hA : none ∈ dict k) {s} (hs : s ∈ S) (j : Fin b) :
    Reads flat (record flat D.gate (dict k)) (D.z s 0) j k ↔ w s j = k := by
  constructor
  · rintro ⟨u,z,hk,hz,h⟩
    have aux (n : ℕ) (hn : n ≤ j.val+1) :
        z n = D.z s n ∧ ∀ i : Fin b, i.val < n → u i = w s i := by
      induction n with
      | zero => exact ⟨hz,fun _ hi => by omega⟩
      | succ n ih =>
        obtain ⟨hzn,hprev⟩ := ih (by omega)
        let i : Fin b := ⟨n,by omega⟩
        have hst := state_congr (flat:=flat) n hprev
        have hi := h i (by change n ≤ j.val; omega)
        dsimp only [record,i] at hi
        rw [hzn,hst] at hi
        split at hi
        · have he : u i = w s i := D.sound s hs i (Nat.zero_le _) (u i) hi.1
          have hg : z (n+1) = D.z s (n+1) := by
            have step := (D.step s hs i (Nat.zero_le _)).2
            rw [← he] at step
            exact hi.2.trans step.symm
          refine ⟨hg,fun a ha => ?_⟩
          by_cases h' : a = i
          · exact h'.symm ▸ he
          exact hprev a (by have hneq : a.val ≠ n := fun e => h' (Fin.ext e); omega)
        · exact False.elim (by simp [InSlot] at hi)
    exact ((aux _ le_rfl).2 j (Nat.lt_succ_self _)).symm.trans hk
  · intro hk
    refine ⟨w s,D.z s,hk,rfl,fun i hi => ?_⟩
    have hm := domain_mem hA (w s) i flat (fun a ha => by
      rw [← hk]; exact hf.prev s hs j a (ha.trans hi))
    simp only [record,ite_eq_left hm]
    exact D.step s hs i (Nat.zero_le _)

theorem slot_lt (D : Plan S w flat P 0) {i} (hi : i ∈ S) :
    D.z i 0 < D.total :=
  (D.range i hi).trans_le (one_le_sum (mem_image_of_mem _ hi))

theorem slot_inj (D : Plan S w flat P 0) {i j} (hi : i ∈ S) (hj : j ∈ S)
    (he : D.z i 0 = D.z j 0) : i = j :=
  D.inj i hi j hj (by simp) he

end Word
end TW
