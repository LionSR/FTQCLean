/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileLead
import FTQCLean.FT.Generic.DecGadget

/-!
# A level compiled from gadgets: Theorem 14.1

The rectangle of a location `j` that Procedure 14.1 leaves good is its gadget followed by the
EC gadgets of its outgoing links that are kept. On the inputs passing the filters of the leading
EC gadgets, the gadget acts as an ideal location with outputs in the filters of the number of
errors and faults so far (GPP and GCP, PPP and PCP, MCP), and the kept EC gadgets then act as
the logical identity (ECCP), the faults of the truncated exRec being at most `t`. With the
filters passed by the decoded state before `j`, this is Theorem 14.1 for the level: the good
rectangles are correct.

## Main statements

* `Compile.chanIdeal_of_kraus`: the gadget hypothesis from correctness of every Kraus operator.
* `SegLevel.kept_eccp`: the kept EC gadgets are the logical identity on filtered inputs.
* `SegLevel.exists_goodLoc`: a good rectangle is an ideal location on filtered inputs.
* `SegLevel.correctAt`, `SegLevel.decSim_correctBy`: **Theorem 14.1** for a compiled level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Compile

variable {n : ℕ} {B Lb M Out Lk S : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] [Fintype S] [DecidableEq S]

/-- **The gadget hypothesis from correctness of every Kraus operator** (Gottesman, Definitions
10.10–10.15 at the level of Kraus operators): a trace-preserving block-local family whose
operators act, on the inputs passing a filter `Fi` on the blocks of `j`, as the Kraus operator
of the decoded outcome of their branch times a syndrome operator, with outputs passing `Fo`,
acts as an ideal location in the sense of `Compile.ChanIdeal`. -/
theorem chanIdeal_of_kraus {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    (hgate : C.GateLocal Λ.blk) {j : Fin (n + 2)} {d : M} {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi)
    (hFl : Matrix.IsSupportedOn (X := fun _ : B => S) Fi (Λ.blk j))
    {I X : Type} [Fintype I] [DecidableEq X]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (htp : ∑ i, (G i)ᴴ * G i = 1)
    (hloc : ∀ i, IsBlockLocal (G i) (Λ.blk j)) (A : I → Matrix (B → S) (B → S) ℂ)
    (hA : ∀ i, G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) =
      C.gate j d (lab (gbr i)) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) *
        (G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) =
      G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) :
    ChanIdeal C Λ j d Fi Fo G gbr lab := by
  classical
  set Q := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi with hQdef
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hQQ : Q * Q = Q := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hFF]
  have hW : ∀ i, G i * Q = C.gate j d (lab (gbr i)) ⊗ₖ (A i * Fi) := fun i => by
    rw [← hQQ, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one]
  have hfib : ∀ a, ∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi) = Fi := by
    intro a
    have hsum : ∑ i, ((C.gate j d (lab (gbr i)))ᴴ * C.gate j d (lab (gbr i))) ⊗ₖ
        ((A i * Fi)ᴴ * (A i * Fi)) = Q := by
      have h1 : Q * (∑ i, (G i)ᴴ * G i) * Q = Q := by
        rw [htp, Matrix.mul_one, hQQ]
      rw [Matrix.mul_sum, Matrix.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Q * ((G i)ᴴ * G i) * Q = (G i * Q)ᴴ * (G i * Q) := by
        rw [conjTranspose_mul, hQ.eq]
        simp only [Matrix.mul_assoc]
      rw [e, hW, conjTranspose_kronecker, ← mul_kronecker_mul]
    have hs : ∑ a, ((C.gate j d a)ᴴ * C.gate j d a) ⊗ₖ
        (∑ i with lab (gbr i) = a, (A i * Fi)ᴴ * (A i * Fi)) = Q := by
      rw [← hsum, ← Finset.sum_fiberwise univ fun i => lab (gbr i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [HilbertExRec.kronecker_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    exact (C.gate_proj j d).eq_of_sum_kronecker (G := ⟨C.O j, C.gate j d⟩) hs a
  have hz : ∀ a, C.gate j d a ⊗ₖ (1 - Fi) * Q = 0 := fun a => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hFF, sub_self,
      kronecker_zero]
  refine ⟨hout, I ⊕ C.O j, inferInstance, inferInstance,
    Sum.elim (fun i => G i * Q) fun a => C.gate j d a ⊗ₖ (1 - Fi),
    Sum.elim (fun i => lab (gbr i)) id, Sum.elim (fun i => some (gbr i)) fun _ => none,
    ⟨Sum.elim (fun i => A i * Fi) fun _ => 1 - Fi, fun k => ?_, fun a => ?_⟩, fun k => ?_,
    fun k => ?_, fun k hk => ?_, fun k x hk d₂ _ => ?_, fun x σ h1 h2 => ?_⟩
  · rcases k with i | a
    · exact hW i
    · rfl
  · rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have h1 := hfib a
    rw [Finset.sum_filter] at h1
    have h2 : ∀ a' : C.O j, ∑ b : C.O j, (if b = a' then (1 - Fi)ᴴ * (1 - Fi) else 0) =
        1 - Fi := by
      intro a'
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [conjTranspose_sub, conjTranspose_one, hFi.eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero]
    have h3 : Fi + (1 - Fi) = (1 : Matrix (B → S) (B → S) ℂ) := by abel
    refine (congrArg₂ (· + ·) ?_ ?_).trans h3
    · convert h1 using 1
      exact Finset.sum_congr rfl fun x _ => by congr
    · convert h2 a using 1
      exact Finset.sum_congr rfl fun x _ => by congr
  · rcases k with i | a
    · exact (hloc i).mul
        (HilbertMB.isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFl)
    · exact HilbertMB.isBlockLocal_kronecker (hgate j d a) ((Matrix.isSupportedOn_one _).sub hFl)
  · rcases k with i | a
    · change (1 ⊗ₖ Fo) * (G i * Q * Q) = G i * Q * Q
      rw [Matrix.mul_assoc (G i), hQQ, hout]
    · change (1 ⊗ₖ Fo) * (C.gate j d a ⊗ₖ (1 - Fi) * Q) = C.gate j d a ⊗ₖ (1 - Fi) * Q
      rw [hz, Matrix.mul_zero]
  · rcases k with i | a
    · simp at hk
    · exact hz a
  · rcases k with i | a
    · simp only [Sum.elim_inl, Option.some.injEq] at hk
      rw [← hk]
      rfl
    · simp at hk
  · have h2' : σ * Q = σ := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, hQ.eq, h2.eq] at this
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero,
      add_zero, Option.some.injEq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2' (G i)]

end Compile

open Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ} {frag : Fin (n + 2) → Finset Lg}

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The rectangle of a location outside the truncation is its gadget followed by its kept EC
gadgets. -/
theorem rectList_of_notMem {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) :
    rectList H.e Λ Bd j = gadList H.e j ++ keptList H.e Λ Bd j := by
  simp [rectList, movedList, hj]

-- SKEL unit=g14.tc_rect size=L route=the kept locations are the EC gadgets of the links k
--   leaving j with a consumer outside Bd, on distinct blocks of j (lblk_prod, lblk_inj,
--   ec_sep); reorder the path into the paths of the single EC gadgets (mem_comm, disjoint
--   blocks); each has r₀ plus its faults at most t, IsFTF.ec gives 1 ⊗ A k on the r₀-filter of
--   its block; gFilt is the product of the place1 filters and the 1 ⊗ A k multiply
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The kept EC gadgets of a rectangle are the logical identity on filtered inputs**
(Gottesman, Definition 10.18): with `r₀` errors in each block of `j` and `r₀` plus the faults
of the kept EC gadgets at most `t`, every Kraus operator of their paths acts on the syndrome
registers only. -/
theorem kept_eccp (hft : H.IsFTF t frag) (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (r₀ : ℕ) (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  sorry

-- SKEL unit=g14.tc_rect size=L route=rectList_of_notMem; for a memory m of C take the chosen
--   memory m₀ = canon (rep j (gate j m)) and IsFTF.gad at m₀ with ρ = leadRho (budget from
--   nFaults_exRec_le): ideal operators K k in branches of gadget outcomes; the memory after
--   the gadget is runMem of the branch, so kept_eccp with r₀ = ∑ ρ + faults of the gadget
--   gives 1 ⊗ A x q after each branch x; the good location has the operators
--   gate (outc k) ⊗ (A x q * A k * Pf) for kbr k = some x, the K k with kbr k = none, and
--   gate a ⊗ (1 - Pf); completeness per outcome uses that the kept paths are trace
--   preserving and the output filter of K (choose the syndrome operators afresh for the
--   outcomes with gate a = 0); agree: sum over the branches, labels by the upd clause of
--   ChanIdeal and mdec_canon, gate_rep
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18): for
a location that Procedure 14.1 leaves good and none of whose fragile gadget locations is
faulty. -/
theorem exists_goodLoc (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : j ∉ fragBad H.e frag F') :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j) := by
  sorry

omit [Fintype Out] in
/-- **Theorem 14.1 for a level compiled from gadgets** (Gottesman, Theorem 14.1): the rectangle
of a location that Procedure 14.1 leaves good, none of whose fragile gadget locations is faulty,
is correct. -/
theorem correctAt (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : j ∉ fragBad H.e frag F') : (H.decWitness r e₀ (H.bad t F')).CorrectAt j := by
  obtain ⟨G, hG⟩ := H.exists_goodLoc r e₀ hft hj hfr
  refine ⟨G, fun m => ?_⟩
  rw [hG]
  exact H.decRect_state_filt r e₀ hft hj m

omit [Fintype Out] in
/-- **Theorem 14.1 for the decoded simulation of a level compiled from fault-tolerant gadgets**
(Gottesman, Theorem 14.1 with Definition 10.5): the exRecs with at most `t` faults are
correct. -/
theorem decSim_correctBy [Nonempty B'] (hft : H.IsFT t) :
    H.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro F' r j hj
  exact H.correctAt r.real _ hft hj (by simp [fragBad])

end SegLevel

end HilbertMB
