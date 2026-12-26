module

public import Treewidth.Space

/-!
# One recursive step

The new decoder is fixed first. A specific input then chooses its cut,
local port numbers, child descriptions, slots, and finally the directory.
Embedding the children at their final origins comes last.
-/

@[expose] public section

namespace TW
open Finset Dir Machine
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Region V}
  {a b k e j K Q M u v d c o N t B r q p s : ℕ} {port : V → Fin b}
  {A : Machine b} {R : RowDecoder b (types b c)}

theorem Assembly.complete (H : Assembly G D port A R a B K q v N r)
    (hp : Ports D.bd port) (hn : D.inside.card ≤ M)
    (hF : H.F.card*B ≤ B+32*D.inside.card)
    (hK : 0 < K) (hQ : 0 < Q) (hdiv : q ∣ Q)
    (hv : 64 ≤ v) (hu : 4*v ≤ u)
    (hB : 4*u^2*B ≤ M) (hg : 2*u^2*((1+types b c)*Q) ≤ M)
    (hr : 0 < r) (hr' : 4*b*(u+1) ≤ r)
    (hd : (dirs (types b c) Q M).card ≤ d)
    (hcap : 2^(u+1)*(d*(N*2^b)) ≤ K*Q)
    (halign : 2^(u+1) ∣ K*Q) :
    ∃ i, Ready G D port (A.join c R K Q M u N) K M Q u d i := by
  have hh := H.budget hF hv hu hB hg hQ hr hr'
  have hs := hh.limit hn (by omega)
  have he : (A.join c R K Q M u N).span (H.code Q M) = H.total Q := by
    simp only [Machine.join,(H.code_ok hQ hs).2,Assembly.total]
  refine ⟨H.code Q M,(H.code_ok hQ hs).1.trans_le hd,?_,?_,?_,?_,?_⟩
  · rw [he]; exact Nat.add_pos_left hQ _
  · rw [he]; exact length_dvd .. 
  · rwa [he]
  · rwa [he]
  · intro o ho
    have hc := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)).trans hcap
    obtain ⟨l,hl⟩ := H.place hQ hs hdiv hc halign ho
    exact ⟨l,hl.correct hQ hs (by omega) hK hp⟩

/-- Cost of the rows at the new level, before boundary bits and directory. -/
def topCost (k b e s t r : ℕ) :=
  rowCost (k+1) b e (32*2^(e-s)*(k+1)) t r (expo b e) false

theorem recursive_step (h : Params k b p) (hsub : Works k b K (2^s) q v c)
    (hc : 0 < c) (hs : s ≤ e) (hK : 0 < K) (hQ : 0 < Q) (hdiv : q ∣ Q)
    (hv : 64 ≤ v) (hu : 4*v ≤ u)
    (hB : 4*u^2*2^s ≤ 2^e) (hg : 2*u^2*((1+types b c)*Q) ≤ 2^e)
    (hr : 0 < r) (hr' : 4*b*(u+1) ≤ r)
    (hd : (dirs (types b c) Q (2^e)).card ≤ d)
    (hcap : 2^(u+1)*(d*(topCost k b e s (types b c) r*2^b)) ≤ K*Q)
    (halign : 2^(u+1) ∣ K*Q) :
    Works k b K (2^e) Q u d := by
  obtain ⟨he,h1,h2⟩ := expo_ok h e s
  obtain ⟨R,H⟩ := row_scheme (k+1) b e (32*2^(e-s)*(k+1)) (types b c)
    r (expo b e) false h.ports hr he h1 h2
  obtain ⟨A,hA⟩ := hsub
  refine ⟨A.join c R K Q (2^e) u (topCost k b e s (types b c) r),?_⟩
  intro V G hg' D hD hn port hp
  have hpos : 0 < 2^s := by positivity
  obtain ⟨X,F,m,Z⟩ := make_history hg' _ hpos D hD
  obtain ⟨hF,hX⟩ := Z.budget hpos (N:=2^(e-s)) (by
    rw [← pow_add,Nat.add_sub_of_le hs]; exact hn) (by positivity)
  have hf' : F.card*2^s ≤ 2^s + 32*D.inside.card := by
    obtain ⟨_,hfm,_,hm⟩ := Z.count
    have hb := Nat.mul_le_mul_right (2^s) hfm
    rcases hm with heq|hm
    · subst m; omega
    · omega
  obtain ⟨P,hP,hrow⟩ := H Z.cut (Z.layout hpos 0) hn hX hF
  have ex (T : Region V) : ∃ i : Fin c, T ∈ F →
      Ready G T (P T) A K (2^s) q v c i.val := by
    by_cases ht : T ∈ F
    · have hT := Z.cut.below T ht
      obtain ⟨d',hh⟩ := hA hg' T hT.good hT.size.le (P T) (hP T ht)
      exact ⟨⟨d',hh.code⟩,fun _ => hh⟩
    · exact ⟨⟨0,hc⟩,fun hh => False.elim (ht hh)⟩
  let τ := fun T => indexType b c ((ex T).choose,transfer D T port (P T))
  obtain ⟨rows⟩ := hrow τ
  let assembly : Assembly G D port A R (k+1) (2^s) K q v
      (topCost k b e s (types b c) r) r := {
    X := X
    F := F
    cut := Z.cut
    ports := P
    inj := hP
    tau := τ
    row := rows
    track := by intro T _; simp [τ,move]
    ready := by
      intro T ht
      simp only [description,τ,Equiv.symm_apply_apply]
      exact (ex T).choose_spec ht }
  exact assembly.complete hp hn hf' hK hQ hdiv hv hu hB hg hr hr' hd hcap halign

end TW
