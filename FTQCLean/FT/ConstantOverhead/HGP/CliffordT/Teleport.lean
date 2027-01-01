/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Bridge
import FTQCLean.FT.ConstantOverhead.HGP.AdaptivePair
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveCompile

/-!
# Logical Clifford+T circuits by gate teleportation with supplied pair states

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through `(I ⊗ T)|Φ⟩`, and
the Clifford correction `S^b` is then teleported through `(I ⊗ S^b)|Φ⟩`, the bit `b` chosen from
the Bell outcome of the `T` step (§6, lines 441–449, line 573 and line 580).

This file proves that statement for logical Clifford+T circuits `Ct` on the `2 Np` data blocks of
`Np` pairs, with no bound on the number of `T` gates, for the protocol
`SingleShotCSSFamily.ctTeleProtocol` of the compiled chain `CliffordWord.ttPairs Ct`. The gate
slots of the `T` steps and of their correction steps (`CliffordWord.ttSupplied`) are supplied
with the states `teleState (ttMat c Ct k)` (`CliffordWord.ttPairState`), the correction bits `c`
read by `CliffordWord.ttRule` off the history of the logical frames of the earlier steps
(`SingleShotCSS.ttHist`). The compared law is the intermediate law `physAdaptLawG` with
adaptively chosen branches, the branch being the history of frames, and with the frame maps
`SingleShotCSS.ttGamma` of the circuit of each step on that branch. The proof matches the branches
of that law with the histories of
Bell outcomes of the logical compile theorem `CliffordWord.sum_re_sum_readOut_ttCompile`: both
sum over the fixed points of the rule, and these correspond one to one
(`CliffordWord.sum_ite_fix_eq_of_rule`), because at the even steps the frame is the Bell outcome
and the correction rule reads only the even steps.

## Main definitions

* `CliffordWord.ttSupplied`: the gate slots of the `T` steps and correction steps.
* `CliffordWord.ttPairState`: the supplied state of each gate slot on the correction bits `c`.
* `SingleShotCSS.ttGamma`: the frame maps of the steps on a history of frames.

## Main statements

* `CliffordWord.sum_re_sum_frames_ttCompile`: summed over the histories of logical frames, the
  signed law of the frames and the final read-out of the data blocks is the law of `Ct`.
* `SingleShotCSSFamily.fiberWeight_readFin_ttFrames`: the same for the signed logical law of the
  protocol, read out on the data blocks.
* `SingleShotCSSFamily.tvDist_readFin_le_of_ttFrames`,
  `SingleShotCSSFamily.exists_ctTeleProtocol_guarantee`: the steps shared with the end theorem of
  `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Tower.lean`, in which the correction pairs are
  prepared by towers.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply`: the end theorem.

**Scope restriction (supplied magic and correction pairs, classical choice in zero time):**
(a) both the magic pairs `(I ⊗ T)|Φ⟩` and the adaptively requested stabilizer pairs
`(I ⊗ S^b)|Φ⟩` at the gate slots are part of the supply hypothesis `MagicSupply`, not prepared by
the formalised towers: each is assumed to arrive encoded at the output of the scaffold tower of
its slot with a Pauli error supported, up to the stabilizers of the code on both blocks, in the
bad region of that tower, outside an event of weight at most `δ`; the bound is then `ε + δ`. The
towers, their noise and the supply event are the same whichever state is requested. No production of
magic states is formalised. (b) The choice of the correction bits, of the
frame maps and of the final bases takes no time step, location or noise (the classical
computation is assumed instantaneous, as in Gottesman line 125). (c) The faults are Pauli faults
of a local stochastic fault-set law; the adversary sees the fault path and the ideal records of
the towers, and chooses the Pauli faults at the counted locations of the engine by a causal
strategy from the outcomes of the engine of strictly earlier rounds, not from the outcomes of the
same round or the quantum state. (d) The compared law `physAdaptLawG` is an intermediate
law, the mixture over the joint noise of the engine's Born law on the pair states conjugated by
the residual errors of the towers; no identity with the law of a circuit preparing the supplied
states is formalised. The restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/MagicSupply.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCompile.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport CircuitMemory
open FTQCLean.Tower.Steane (pairBudgetExp)

/-! ### Summing over the histories of logical frames -/

namespace CliffordWord

open FTQCLean.Tower SingleShotBlocks SingleShotBlocks.TeleChain ComposableFT

/-- **Fixed points of two rules through one choice**: if the rules `F` and `G` on the choices
`R` satisfy `c₂ (G c) = c₁ (F c)`, the fixed points `a = F (c₁ a)` and `b = G (c₂ b)` correspond
one to one, and the sums of `Φ` over the choices of the fixed points satisfying `P` agree. -/
theorem sum_ite_fix_eq_of_rule {A B R M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [AddCommMonoid M] (c₁ : A → R) (c₂ : B → R) (F : R → A) (G : R → B)
    (hFG : ∀ c, c₂ (G c) = c₁ (F c)) (P : R → Prop) [DecidablePred P] (Φ : R → M) :
    ∑ a, (if F (c₁ a) = a ∧ P (c₁ a) then Φ (c₁ a) else 0) =
      ∑ b, (if G (c₂ b) = b ∧ P (c₂ b) then Φ (c₂ b) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => G (c₁ a)) (fun b => F (c₂ b)) (fun a ha => ?_)
    (fun b hb => ?_) (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hFG, ha.1]
    exact ⟨rfl, ha.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [← hFG, hb.1]
    exact ⟨rfl, hb.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hFG, ha.1, ha.1]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [← hFG, hb.1, hb.1]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hFG, ha.1]

/-- **Pushforward of a law indexed by its own first component**: the pushforward along `g` of
the second component of the law `o ↦ L o.1 o` is the sum over `f` of the pushforward of `L f`
along `id × g` at `(f, y)`. -/
theorem fiberWeight_snd_eq_sum {A O Y : Type} [Fintype A] [Fintype O] [DecidableEq A]
    [DecidableEq Y] (g : O → Y) (L : A → A × O → ℝ) (y : Y) :
    fiberWeight (fun o : A × O => g o.2) (fun o => L o.1 o) y =
      ∑ f, fiberWeight (Prod.map id g) (L f) (f, y) := by
  simp only [fiberWeight, Finset.sum_filter, Fintype.sum_prod_type, Prod.map, Prod.mk.injEq,
    id, ite_and]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single f (fun b _ hb => by simp [hb]) (by simp)]
  simp

open scoped ComplexOrder in
/-- **The vectorization state of a unitary is a density matrix**: `teleState U` is
`2^{-n}` times the projection onto the vectorization of the unitary `U`, of trace `1`. -/
theorem isDensity_teleState {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U ∈ unitaryGroup (ι → F2) ℂ) :
    MTower.IsDensity (teleState U) := by
  have he : teleState U = ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
      vecMulVec (fun u : ι ⊕ ι → F2 => U (fun q => u (Sum.inr q)) (fun q => u (Sum.inl q)))
        (star fun u : ι ⊕ ι → F2 => U (fun q => u (Sum.inr q)) (fun q => u (Sum.inl q))) := by
    ext u v
    simp [teleState, vecMulVec_apply]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (posSemidef_vecMulVec_self_star _).smul (by positivity)
  · have h1 := congrArg Matrix.trace (mem_unitaryGroup_iff.1 hU)
    rw [trace_one, Fintype.card_fun, ZMod.card] at h1
    rw [he, trace_smul, trace, sum_sumArrow]
    simp only [diag_apply, vecMulVec_apply, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, star_apply] at h1
    rw [h1]
    simp


section Logical

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The gate of every step of the compiled chain is unitary**: a Clifford circuit, a `T` gate,
a correction circuit or the identity. -/
theorem ttMat_mem_unitaryGroup (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) :
    ttMat c Ct k ∈ unitaryGroup (K → F2) ℂ := by
  unfold ttMat
  split_ifs
  · rcases ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · exact CliffordCircuit.toMatrix_mem_unitaryGroup g
    · exact Clifford.tGate_mem_unitaryGroup q
    · exact CliffordCircuit.toMatrix_mem_unitaryGroup _
  · exact one_mem _

/-- **The matrix of a Clifford+T circuit is unitary**, as a product of Clifford circuits and
`T` gates. -/
theorem ctWord_mem_unitaryGroup :
    ∀ C : List (CTStep Bd K), ctWord C ∈ unitaryGroup (Fin Bd × K → F2) ℂ
  | [] => one_mem _
  | s :: C => by
    rw [ctWord_cons]
    refine mul_mem (ctWord_mem_unitaryGroup C) ?_
    cases s with
    | cliff s => exact (CliffordCircuit.toMatrix_mem_unitaryGroup _ :
        cliffWord [s] ∈ unitaryGroup (Fin Bd × K → F2) ℂ)
    | t q => exact Clifford.tGate_mem_unitaryGroup q

open scoped ComplexOrder in
/-- **The output law of a Clifford+T circuit on a density matrix is a probability law**: the
Born probabilities of the read-out of the evolved density matrix. -/
theorem isProbDist_ctLawOn {σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ}
    (hσ : MTower.IsDensity σ) (bas : Fin Bd → Bool) (C : List (CTStep Bd K)) :
    IsProbDist (ctLawOn σ bas C) :=
  isProbDist_mixedBorn (isDensity_unitary_conj (ctWord_mem_unitaryGroup C) hσ) bas

open scoped ComplexOrder in
/-- **The output law of a Clifford+T circuit on a computational basis input is a probability
law.** -/
theorem isProbDist_ctLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CTStep Bd K)) : IsProbDist (ctLaw inp bas C) := by
  refine isProbDist_ctLawOn ⟨posSemidef_vecMulVec_self_star _, ?_⟩ bas C
  rw [vecMulVec_inputVec, CSSInput.trace_cssRho]

/-- Reordering the sums of real parts of a mixture of signed laws over a branch index `f`. -/
theorem re_sum_reorder {Fb X Z U : Type} [Fintype Fb] [Fintype X] [Fintype Z] [Fintype U]
    (a : X → Z → ℂ) (p : Fb → U → ℂ) (I : Fb → X → Z → U → ℂ) :
    ∑ f, (∑ x, ∑ z, a x z * ∑ u, p f u * I f x z u).re =
      (∑ x, ∑ z, ∑ u, ∑ f, a x z * (p f u * I f x z u)).re := by
  rw [← Complex.re_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

/-- Moving a sum over `s` inside the sums over `x`, `z` and `u`. -/
theorem sum_sum_mul_sum {S X Z U : Type} [Fintype S] [Fintype X] [Fintype Z] [Fintype U]
    (a : X → Z → ℂ) (p : U → ℂ) (I : S → X → Z → U → ℂ) :
    ∑ s, (∑ x, ∑ z, a x z * ∑ u, p u * I s x z u) =
      ∑ x, ∑ z, a x z * ∑ u, p u * ∑ s, I s x z u := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_)
  exact Finset.sum_comm

omit [Fintype K] [DecidableEq K] in
/-- A family of symplectic vectors equals the family of points `bpt` of bit pairs `h` exactly
when its bit pairs are `h`. -/
theorem fun_eq_bpt_iff {N : ℕ} (v : Fin N → Symp K F2) (h : Fin N → (K → Bool) × (K → Bool)) :
    (v = fun k => bpt (h k).1 (h k).2) ↔
      (fun k => (ofF (Symp.x (v k)), ofF (Symp.z (v k)))) = h := by
  constructor
  · rintro rfl
    funext k
    simp [bpt, ofF_toF]
  · rintro rfl
    funext k
    exact (bpt_ofF (v k)).symm

/-- Summing an indicator of `Z = Fin.append y s` over the last coordinates `s` leaves the
indicator that the first coordinates of `Z` are `y`. -/
theorem sum_ite_and_append {m n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (A : Prop)
    [Decidable A] (Z : Fin (m + n) → V) (y : Fin m → V) :
    ∑ s : Fin n → V, (if A ∧ Z = Fin.append y s then (1 : ℂ) else 0) =
      if A ∧ (fun i => Z (Fin.castAdd n i)) = y then 1 else 0 := by
  by_cases hA : A
  · simp only [hA, true_and]
    exact (SingleShotCSS.CliffCompile.ite_castAdd_eq_sum_append Z y).symm
  · simp [hA]

/-- **The logical compile theorem summed over histories of frames** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, lines 441–449, line 573 and line 580). For any linear
equivalence `e` of the symplectic vectors with a set `O` of frame labels, the sum over the
histories `f` of frame labels of the signed law in which the correction bits are read off `f`,
the logical frames `frameOut` of the steps take the values `f`, and the final read-out of the data
blocks is `y`, is the law `ctLawOn σ` of `Ct` at `y`. At the even steps the logical frame is the
Bell outcome (the frame map of the step is applied after it, and is the identity at the `T` and
correction steps), so the fixed histories of frames correspond one to one with the fixed histories
of Bell outcomes summed in `sum_re_sum_readOut_ttCompile`, and the spare blocks are summed out. -/
theorem sum_re_sum_frames_ttCompile {T : ℕ} (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (C : TeleChain (Bd + 2) T (2 * (ttPairs hBd Ct).length))
    (hg : C.gate = outPairTele (ttPairs hBd Ct)) (hl : C.link = outPairLink (ttPairs hBd Ct))
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) {O : Type} [Fintype O] [DecidableEq O] [AddCommGroup O]
    [Module F2 O] (e : Symp K F2 ≃ₗ[F2] O) (y : Fin Bd → (K → F2) × (K → F2)) :
    ∑ f : Fin (2 * (ttPairs hBd Ct).length) → O,
      (∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
        ∑ u : Fin (2 * (ttPairs hBd Ct).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
          (∏ k : Fin (2 * (ttPairs hBd Ct).length),
            ppCoef (teleState (ttMat (ttRule hBd Ct fun k => e.symm (f k)) Ct k))
              (u k).1 (u k).2) *
          if (fun k => e (C.frameOut linkSymp
                (fun k => ttFrame (ttRule hBd Ct fun k => e.symm (f k)) Ct k)
                (FTQCLean.Tower.blockFrame (bpt x z)) u k)) = f ∧
              (fun i => readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z))
                  (fun k G =>
                pairPt (ttFrame (ttRule hBd Ct fun k => e.symm (f k)) Ct k) (u k) +
                  ttFrame (ttRule hBd Ct fun k => e.symm (f k)) Ct k (G (C.gate k).data))
                (2 * (ttPairs hBd Ct).length)) (Fin.castAdd 2 i)) = y
          then 1 else 0).re =
      ctLawOn σ (fun i => bas (Fin.castAdd 2 i)) Ct y := by
  rw [← SingleShotCSS.CliffCompile.sum_ite_append_eq
      (fun y => ctLawOn σ (fun i => bas (Fin.castAdd 2 i)) Ct y) y (n := 2),
    Finset.sum_congr rfl fun s _ =>
      (sum_re_sum_readOut_ttCompile hBd Ct C hg hl σ hτ bas (Fin.append y s)).symm,
    Finset.sum_comm]
  rw [re_sum_reorder]
  conv_rhs => arg 2; ext h; rw [← Complex.re_sum, sum_sum_mul_sum]
  rw [re_sum_reorder]
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun u _ => ?_
  simp only [sum_ite_and_append, fun_eq_bpt_iff, mul_ite, mul_one, mul_zero]
  refine sum_ite_fix_eq_of_rule (fun f => ttRule hBd Ct fun k => e.symm (f k))
    (fun h => ttRule hBd Ct fun k => bpt (h k).1 (h k).2)
    (fun c k => e (C.frameOut linkSymp (fun k => ttFrame c Ct k)
        (FTQCLean.Tower.blockFrame (bpt x z)) u k))
    (fun c k => (ofF (Symp.x (C.bellRun linkSymp (fun k => ttFrame c Ct k)
        (FTQCLean.Tower.blockFrame (bpt x z)) u k)),
      ofF (Symp.z (C.bellRun linkSymp (fun k => ttFrame c Ct k)
        (FTQCLean.Tower.blockFrame (bpt x z)) u k))))
    (fun c => ?_)
    (fun c => (fun i => readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z))
        (fun k G =>
      pairPt (ttFrame c Ct k) (u k) + ttFrame c Ct k (G (C.gate k).data))
        (2 * (ttPairs hBd Ct).length)) (Fin.castAdd 2 i)) = y)
    (fun c => ppCoef (regTensor σ τ) x z *
      ∏ k : Fin (2 * (ttPairs hBd Ct).length), ppCoef (teleState (ttMat c Ct k)) (u k).1 (u k).2)
  simp only [bpt_ofF, LinearEquiv.symm_apply_apply]
  refine ttRule_congr hBd Ct fun k hk i q hs => ?_
  rw [C.frameOut_of_link_none linkSymp (fun k p q => map_add _ p q) _ u
    (by rw [hl]; simp [outPairLink, hk]), ttFrame, ttCirc, ite_eq_left hk, hs, slotCirc,
    CliffordCircuit.frameLin_nil]

/-- The slots whose gate state is supplied: the `T` pair and the correction pair of a `T` gate,
not a Clifford pair. -/
def TTSlot.supplied : TTSlot K → Bool
  | .cliff _ => false
  | .tOut _ _ => true
  | .corr _ _ => true

/-- **The supplied gate slots**: the gate slots of the even steps whose slot is a `T` pair or a
correction pair, among the `2 (ttPairs Ct).length + Ni` preparations of the protocol. -/
noncomputable def ttSupplied (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    Finset (Fin (2 * (ttPairs hBd Ct).length + Ni)) :=
  (univ.filter fun k : Fin (2 * (ttPairs hBd Ct).length) =>
    (k : ℕ) % 2 = 0 ∧ (ttSlot Ct 0 ((k : ℕ) / 2)).supplied = true).map (Fin.castAddEmb Ni)

/-- **The supplied states on the correction bits `c`**: the vectorization state
`teleState (ttMat c Ct k)` of the gate of step `k` at the gate slots, `(I ⊗ T)|Φ⟩` at a `T` step
and `(I ⊗ S^b)|Φ⟩` at a correction step (Gottesman `arXiv:1310.2984v3`, §6, lines 441–449), and
`0` at the initial pairs, which are not supplied. -/
noncomputable def ttPairState (hBd : 0 < Bd) (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    Fin (2 * (ttPairs hBd Ct).length + Ni) → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ :=
  Fin.append (fun k => teleState (ttMat c Ct k)) 0

/-- A gate slot is supplied exactly when it is an even step whose slot is supplied. -/
theorem castAdd_mem_ttSupplied_iff (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ)
    (k : Fin (2 * (ttPairs hBd Ct).length)) :
    Fin.castAdd Ni k ∈ ttSupplied hBd Ct Ni ↔
      (k : ℕ) % 2 = 0 ∧ (ttSlot Ct 0 ((k : ℕ) / 2)).supplied = true := by
  rw [ttSupplied, ← Fin.castAddEmb_apply, Finset.mem_map', Finset.mem_filter]
  simp

/-- No initial pair is supplied. -/
theorem natAdd_notMem_ttSupplied (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) {Ni : ℕ}
    (j : Fin Ni) : Fin.natAdd (2 * (ttPairs hBd Ct).length) j ∉ ttSupplied hBd Ct Ni := by
  simp only [ttSupplied, Finset.mem_map, Fin.castAddEmb_apply, not_exists, not_and]
  intro k _ h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- **The supplied states are density matrices**: at a supplied slot the state is the
vectorization state of a unitary (`isDensity_teleState`). -/
theorem isDensity_ttPairState (hBd : 0 < Bd) (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    ∀ x ∈ ttSupplied hBd Ct Ni, MTower.IsDensity (ttPairState hBd c Ct Ni x) := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
  rw [Fin.castAddEmb_apply, ttPairState, Fin.append_left]
  exact isDensity_teleState (ttMat_mem_unitaryGroup _ Ct k)

/-- At a step that is not supplied, the gate does not depend on the correction bits and is the
matrix of the circuit of the step. -/
theorem toMatrix_ttCirc_of_notMem (c c' : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ)
    (hk : ¬ (k % 2 = 0 ∧ (ttSlot Ct 0 (k / 2)).supplied = true)) :
    CliffordCircuit.toMatrix (ttCirc c' Ct k) = ttMat c Ct k := by
  unfold ttCirc ttMat
  split_ifs with h2
  · rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · rfl
    · exact absurd ⟨h2, by rw [hs]; rfl⟩ hk
    · exact absurd ⟨h2, by rw [hs]; rfl⟩ hk
  · rfl

end Logical

end CliffordWord

/-! ### The branches of the intermediate law -/

namespace SingleShotCSS

open CliffordWord FTQCLean.Tower HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The history of Bell outcomes of a history of logical frames**, each frame read back as a
symplectic vector of the logical qubits by `logReadEquiv`. -/
noncomputable def ttHist {H : Matrix κ ι F2} {n : ℕ} (f : Fin n → LogX H × LogZ H) :
    Fin n → Symp (cssLogPiv (hgpEngineCode H)) F2 :=
  fun k => (logReadEquiv H).symm (f k)

/-- **The frame maps of the steps on a history of frames**: the frame map of the encoded
circuit of step `k`, with the correction bits read off the history `f` by `ttRule`. -/
noncomputable def ttGamma (H : Matrix κ ι F2) {Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode H))))
    (f : Fin (2 * (ttPairs hBd Ct).length) → LogX H × LogZ H)
    (k : Fin (2 * (ttPairs hBd Ct).length)) : Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2 :=
  cssCliffFrame (hgpEngineCode H) (EncGate.encOfCirc (ttCirc (ttRule hBd Ct (ttHist f)) Ct k))

/-- **The frame maps are chosen causally**: the frame map of step `k` depends only on the frames
of the steps before `k` (`ttCirc_ttRule_congr`). -/
theorem causalSteps_ttGamma (H : Matrix κ ι F2) {Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode H)))) :
    SingleShotBlocks.Phys.CausalSteps (ttGamma H hBd Ct) := fun f f' k hff => by
  unfold ttGamma
  rw [ttCirc_ttRule_congr hBd Ct (hist := ttHist f) (hist' := ttHist f') k fun k' hk' =>
    congrArg _ (hff k' hk')]

/-- **The supplied states of the gate slots are chosen causally**: on the correction bits read
off a history of frames, the state at gate slot `k` depends only on the frames of the steps
before `k` (`ttMat_ttRule_congr`). -/
theorem causalSteps_suppliedRho_ttPairState {H : Matrix κ ι F2} {B Ni Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode H))))
    (Pr : CSSProtocol H B (2 * (ttPairs hBd Ct).length) Ni) :
    SingleShotBlocks.Phys.CausalSteps fun (f : Fin (2 * (ttPairs hBd Ct).length) →
        LogX H × LogZ H) k =>
      Pr.suppliedRho (ttSupplied hBd Ct Ni) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Ni)
        (Fin.castAdd Ni k) := fun f f' k hff => by
  simp only [CSSProtocol.suppliedRho, ttPairState, Fin.append_left]
  rw [ttMat_ttRule_congr hBd Ct (hist := ttHist f) (hist' := ttHist f') k fun k' hk' =>
    congrArg _ (hff k' hk')]

/-- **The states of the initial pairs do not depend on the correction bits.** -/
theorem suppliedRho_ttPairState_natAdd {H : Matrix κ ι F2} {B Ni Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode H))))
    (Pr : CSSProtocol H B (2 * (ttPairs hBd Ct).length) Ni) (c c' : ℕ → Bool) (j : Fin Ni) :
    Pr.suppliedRho (ttSupplied hBd Ct Ni) (ttPairState hBd c Ct Ni) (Fin.natAdd _ j) =
      Pr.suppliedRho (ttSupplied hBd Ct Ni) (ttPairState hBd c' Ct Ni) (Fin.natAdd _ j) := by
  simp only [CSSProtocol.suppliedRho, ttPairState, Fin.append_right]

end SingleShotCSS

/-! ### The end theorem -/

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The signed logical law of the protocol, read out on the data blocks, is the law of the
circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §6, lines 441–449). The pushforward to
the logical outcomes `readFin` of the data blocks of the signed logical law of
`tvDist_physAdaptLawG_suppliedRho_le` on the branch `o.1` of frames (the supplied states
`ttPairState` and the frame maps `ttGamma` on the correction bits read off `o.1`, the carried
frames `pairFrameOut` and the final read-outs of the logical run `pairLogicalOut`) is the output
law `ctLaw` of `Ct` in the final bases `d.finalBasis` of the data blocks. -/
theorem fiberWeight_readFin_ttFrames (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (d : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).PhysData) :
    fiberWeight
      (fun o => readFin hB (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds o.2)
      (fun o => ppPush (sigmaTensor ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp
          Ct).suppliedRho
          (ttSupplied (by omega) Ct Np) (ttPairState (by omega) (ttRule (by omega) Ct (ttHist o.1))
            Ct Np))) (fun x z =>
        ((fun k => ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
            (CnotCompile.injective_init hB) d).pairFrameOut (ttGamma (F.H m) (by omega) Ct o.1)
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (bitPairVec x z) k),
          fun m' : CnotCompile.finData hB
              (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds =>
            LogicalCSS.selPair (d.finalBasis m'.val.2)
              (((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
                (CnotCompile.injective_init hB) d).pairLogicalOut
                (ttGamma (F.H m) (by omega) Ct o.1)
                ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
                (fun k => cliffLogAct (F.H m)
                  (EncGate.encOfCirc (ttCirc (ttRule (by omega) Ct (ttHist o.1)) Ct k)))
                (bitPairVec x z) m'.val.2))) o) =
      ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct := by
  have hBd : 0 < 2 * Np := by omega
  funext y
  refine (fiberWeight_snd_eq_sum _ (fun f o => ppPush (sigmaTensor
    ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).suppliedRho
      (ttSupplied hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np))) (fun x z =>
        ((fun k => ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
            (CnotCompile.injective_init hB) d).pairFrameOut (ttGamma (F.H m) hBd Ct f)
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (bitPairVec x z) k),
          fun m' : CnotCompile.finData hB
              (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds =>
            LogicalCSS.selPair (d.finalBasis m'.val.2)
              (((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
                (CnotCompile.injective_init hB) d).pairLogicalOut
                (ttGamma (F.H m) hBd Ct f)
                ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
                (fun k => cliffLogAct (F.H m)
                  (EncGate.encOfCirc (ttCirc (ttRule hBd Ct (ttHist f)) Ct k)))
                (bitPairVec x z) m'.val.2))) o) y).trans ?_
  refine (Finset.sum_congr rfl fun f _ => fiberWeight_frames_readFin_ctTeleProtocol F s hs S₀ βt
    eT W m B hNp hB inp Ct (ttRule hBd Ct (ttHist f)) _ (fun k => ?_) (fun j => ?_) d d.finalBasis f
    y).trans ?_
  · rw [CSSProtocol.suppliedRho]
    split_ifs with hk
    · rw [ttPairState, Fin.append_left]
    · rw [prep_castAdd_ctTeleProtocol, outPairGate_ttPairs,
        toMatrix_ttCirc_of_notMem _ _ _ _ ((castAdd_mem_ttSupplied_iff hBd Ct Np k).not.1 hk)]
  · rw [CSSProtocol.suppliedRho, ite_eq_right (natAdd_notMem_ttSupplied hBd Ct j)]
  · exact sum_re_sum_frames_ttCompile hBd Ct _ rfl rfl _ (trace_ppoB 0 0) _ (logReadEquiv (F.H m)) y

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **From the signed logical law to the law of the circuit** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and §6, lines 441–449). Let `L` be a probability law on the frames and the final
read-outs of the protocol `ctTeleProtocol` of `Ct` that, for a target `ε < 1`, is within `ε` in
total variation of the signed logical law of `fiberWeight_readFin_ttFrames`. Then the law of the
logical outcomes `readFin` of the final read-outs of the data blocks under `L` is within `ε` of
the output law `ctLaw` of `Ct`; for `ε ≥ 1` this holds because both are probability laws. -/
theorem tvDist_readFin_le_of_ttFrames (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (d : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).PhysData)
    {L : (Fin (2 * (ttPairs (by omega) Ct).length) → LogX (F.H m) × LogZ (F.H m)) ×
      (CnotCompile.finData hB (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds →
        LogX (F.H m) × LogZ (F.H m)) → ℝ} (hL : IsProbDist L) {ε : ℝ}
    (h : ε < 1 → tvDist L
      (fun o => ppPush (sigmaTensor ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp
          Ct).suppliedRho
          (ttSupplied (by omega) Ct Np) (ttPairState (by omega) (ttRule (by omega) Ct (ttHist o.1))
            Ct Np))) (fun x z =>
        ((fun k => ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
            (CnotCompile.injective_init hB) d).pairFrameOut (ttGamma (F.H m) (by omega) Ct o.1)
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (bitPairVec x z) k),
          fun m' : CnotCompile.finData hB
              (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds =>
            LogicalCSS.selPair (d.finalBasis m'.val.2)
              (((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
                (CnotCompile.injective_init hB) d).pairLogicalOut
                (ttGamma (F.H m) (by omega) Ct o.1)
                ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
                (fun k => cliffLogAct (F.H m)
                  (EncGate.encOfCirc (ttCirc (ttRule (by omega) Ct (ttHist o.1)) Ct k)))
                (bitPairVec x z) m'.val.2))) o) ≤ ε) :
    tvDist (fiberWeight (fun o => readFin hB
        (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds o.2) L)
      (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  by_cases hε1 : ε < 1
  · rw [← F.fiberWeight_readFin_ttFrames s hs S₀ βt eT W m B hNp hB inp Ct d]
    exact (tvDist_fiberWeight_le _ _ _).trans (h hε1)
  · exact (tvDist_le_one (isProbDist_fiberWeight _ hL) (isProbDist_ctLaw _ _ _)).trans
      (not_lt.1 hε1)

/-- **The common part of the end theorems for Clifford+T circuits** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154): the stagger period, the threshold, the constants
(chosen before the target `ε`), the code member and the block count of
`constant_overhead_cliffProtocol_physIn` at every scale `V` of a count `W`, with at least `4`
blocks (a consequence of `Scale.count`: the count `W` exceeds `3 K₀ (⌊log₂ V⌋ + 1) ^ 2`), such
that for every circuit `Ct`
within the budget the protocol `ctTeleProtocol` has physical data and the protocol `pairsProtocol`
of the pairs `ttPairs Ct` with any circuits of at most one gate at the steps satisfies the space,
time and location bounds and the tower bound of `Guarantee`. -/
theorem exists_ctTeleProtocol_guarantee (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt eT : ℕ, pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          Nonempty (F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB inp
            Ct).PhysData ∧
          ∀ (g : Fin (2 * (ttPairs (by omega) Ct).length) →
              CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m)))) (hg : ∀ k, (g k).length ≤ 1),
            (F.pairsProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hB inp
              (ttPairs (by omega) Ct) g hg).Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ eT)
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ eT) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.constant_overhead_cliffProtocol_physIn hη
  refine ⟨s, hs, pT, hpT, fun βt eT heT => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt eT heT
  refine ⟨C, C', K₀, c₀ + 3 * K₀ + 1, max e₀ 2, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hN, hBN, h3⟩ := h2 ε hε V W
    (hVW.mono (by omega) (le_max_left _ _) le_rfl)
  -- the count beats `3 K₀ (⌊log₂ V⌋ + 1) ^ 2`, so there are at least `4` blocks
  have hB4 : 4 ≤ B := by
    by_contra hB
    have hkN : (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ≤
        Fintype.card (Qb (κ m) (ι m)) := Nat.sub_le _ _
    have h1 : W ≤ 3 * (K₀ * (Nat.log 2 V + 1) ^ 2) :=
      hk.trans (Nat.mul_le_mul (by omega) (hkN.trans hN))
    have hx : (Nat.log 2 V + 1) ^ 2 ≤ (Nat.log 2 V + 1) ^ max e₀ 2 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hx1 : 1 ≤ (Nat.log 2 V + 1) ^ max e₀ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 3 * (K₀ * (Nat.log 2 V + 1) ^ 2) + 1 ≤
        (c₀ + 3 * K₀ + 1) * (Nat.log 2 V + 1) ^ max e₀ 2 := by
      have := Nat.mul_le_mul_left (3 * K₀) hx
      nlinarith
    have := hVW.count
    omega
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  have hBd : 0 < 2 * Np := by omega
  have hb := (budget_ttPairs hBd Ct Np).1.trans hbud
  refine ⟨(h3 _ Np hb (CliffCompile.tele hB (ttPairs hBd Ct)) (CliffCompile.link hB _)
    (CliffCompile.link_ne hB _) (fun k => EncGate.encOfCirc (outPairGate (ttPairs hBd Ct) k))
    (F.hgs_ttPairs m hBd Ct) (CnotCompile.initL hB) (CnotCompile.initR hB)
    (CliffCompile.initCode inp)).1, fun g hg => ?_⟩
  exact (h3 _ Np hb (CliffCompile.tele hB (ttPairs hBd Ct)) (CliffCompile.link hB _)
    (CliffCompile.link_ne hB _) (fun k => EncGate.encOfCirc (g k))
    (fun k => F.hgs_of_length_le_one m (hg k)) (CnotCompile.initL hB) (CnotCompile.initR hB)
    (CliffCompile.initCode inp)).2.1

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through supplied pairs, with
constant space overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical
Clifford+T circuits; the `π/8` gate teleported through `(I ⊗ T)|Φ⟩` and its Clifford correction
`S^b` teleported through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the earlier outcome, §6, lines 441–449,
line 573 and line 580).

In words: there are a stagger period `s`, a threshold `pT > 0` and, for every exponent `βt`,
constants `C, C', K₀, c₀, e₀`, which do not depend on the target `ε`, and for every `ε > 0`, every
scale `V` and every count `W` with `Scale c₀ e₀ ε V W` a code member `m` and a block count `B ≥ 4`
with at least `W` logical qubits, at most `η / R · W` physical qubits of data and at most
`K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block, such that for every `Np > 0`
with `2 Np + 2 ≤ B`, input pattern `inp` and Clifford+T circuit `Ct` on the `2 Np` data blocks with
`16 · length Ct + 2 + Np ≤ V ^ βt` (no bound on the number of `T` gates), the protocol
`Pr = ctTeleProtocol` of `Ct` is well scheduled, its preparations are free of syndrome, it has
physical data, its final read-outs are at the last step on blocks occupied once, it satisfies the
space, time and location bounds and the tower bound of `Pr.Guarantee`, and: at every rate `p ≤ pT`,
for every choice `d` of the data of the physical circuit, every fault-set law `w` local stochastic
of rate `p`, every `δ` and every adversary's kernel `κP`, which sees the fault path and the ideal
records of the towers and chooses the faults of the towers and a causal strategy of the cell faults
(`Phys.Spec.Strategy`: the fault at a counted location is chosen from the outcomes of the engine of
strictly earlier rounds, without the outcomes of the same or later rounds or the quantum state),
under which the states of the gate slots `ttSupplied Ct` of the `T` steps and correction steps are
delivered with failure probability at most `δ` (`MagicSupply`), the law of the logical outcomes
`readFin` of the final read-outs of the data blocks, under the intermediate law `physAdaptLawG` with
adaptively chosen branches (the branch is the history of logical frames; on it the correction bits
are `ttRule` of the history, the frame maps are `ttGamma` and the gate slots carry `ttPairState`),
is within `ε + δ` in total variation of the output law `ctLaw` of `Ct` in the final bases
`d.finalBasis` of the data blocks.

The scope restriction of the module docstring applies: the magic pairs and the adaptively
requested stabilizer pairs `(I ⊗ S^b)|Φ⟩` are both supplied by the hypothesis `MagicSupply` with
a residual Pauli error supported, up to the stabilizers of the code on both blocks, in the bad
region of the scaffold tower of the slot outside an event of weight at most `δ`, with the same
towers, noise and supply event for either requested state; the classical choices take zero time
(Gottesman line 125); the faults are Pauli faults of a local stochastic law; the compared law is the
intermediate law `physAdaptLawG`, not identified with the law of a circuit preparing the supplied
states; no production of magic states is formalised.
`exists_protocol_of_cliffordTCircuit_of_magicSupply` assumes only magic initial pairs, one per
`T` gate, and so is not a corollary of this theorem. Nor is
`exists_protocol_of_cliffordTCircuit_of_towerMenu`, which supplies only the magic pairs and
prepares the correction pairs by towers: its noise lives on the locations of two candidate towers
at every gate slot. -/
theorem exists_protocol_of_cliffordTCircuit_of_pairSupply (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp V m B hNp hB
            inp Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → TowerRec Pr.jointTowers →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply (ttSupplied (by omega) Ct Np) w κP δ →
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawG
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun k => Steane.steanePT (Pr.prep k).X Pr.level)
                  (fun f => Pr.suppliedRho (ttSupplied (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_ctTeleProtocol_guarantee hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt pairBudgetExp le_rfl
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 ε hε V W hVW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr
  have hBd : 0 < 2 * Np := by omega
  obtain ⟨hd, g⟩ := h3 Np hNp hB inp Ct hbud
  have gPr := g (outPairGate (ttPairs hBd Ct)) fun k =>
    ((isEncPairs_ttPairs hBd Ct).gate_outPairGate k).1
  have hsyn := F.synFree_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp V m B hNp hB
    inp Ct
  have hsch := F.isWellScheduled_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp V m
    B hNp hB
    inp Ct
  refine ⟨hsch, hsyn, hd, CliffCompile.finData_occ hB _ _, gPr,
    fun p hp d w hw κP hκ0 hκ1 δ hq => ?_⟩
  have hσ := fun f => isDensity_ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np
  have hnorm := fun ω : JointSampleOf Pr.jointTowers Pr.Cells
      (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy =>
    (Pr.physSpec (CnotCompile.injective_init hB) d).sum_adaptLawG_adaptFrames (ssfDecS (F.H m) B)
      (ssfDecS₁ (F.H m))
      ((logRead (F.H m)).prod (logReadZ (F.H m))) (CnotCompile.finData hB Pr.rounds)
      (causalSteps_ttGamma (F.H m) hBd Ct) (fun f c => Pr.isDensity_suppliedRho (hσ f) c)
      (causalSteps_suppliedRho_ttPairState hBd Ct Pr)
      (fun f f' j => suppliedRho_ttPairState_natAdd hBd Ct Pr _ _ j)
      ((Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
        (fun k => Steane.steanePT (Pr.prep k).X Pr.level) ω.1.1 ω.1.2.2 ω.2)
      (F := fun r l => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf
        ((Pr.physSpec (CnotCompile.injective_init hB) d).cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val)
      fun _ _ l h => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf_cellFault_congr
        ω.1.1 ω.1.2.1.property l.val h
  refine F.tvDist_readFin_le_of_ttFrames s hs _ βt pairBudgetExp V m B hNp hB inp Ct d ?_ fun hε1 =>
    ?_
  · exact (Pr.physSpec (CnotCompile.injective_init hB) d).isProbDist_physAdaptLawM _ _ _ _ _ _ _
      _ _ (fun f => Pr.isDensity_suppliedRho (hσ f)) (Pr.isLocalStochastic_protocolLoc hw)
      (fun Ψ r x => hκ0 _ r x) (fun Ψ r => hκ1 _ r) hnorm
  exact (Pr.tvDist_physAdaptLawG_suppliedRho_le F.one_le_deg (F.card_cn_le m)
    (F.card_rn_le m) (gPr.towerBound p hp) hε1 hsch (budget_ttPairs hBd Ct Np).2 hsyn d
    (CnotCompile.finData hB Pr.rounds) (CliffCompile.finData_occ hB _ _)
    (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct)
    (fun _ _ => cssCliffFrame_mem_hgpSympStab _) (fun _ _ => hgpSympCheck_cssCliffFrame _)
    (fun f k => cliffLogAct (F.H m)
      (EncGate.encOfCirc (ttCirc (ttRule hBd Ct (ttHist f)) Ct k)))
    (fun _ _ _ hv => logRead_prod_cssCliffFrame _ hv) (χ := Prod.fst)
    ((Pr.physSpec (CnotCompile.injective_init hB) d).isRuleFix_adaptFrames (ssfDecS (F.H m) B)
      (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (causalSteps_ttGamma (F.H m) hBd Ct))
    (ttSupplied hBd Ct Np) (fun f => ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np) hσ
    w hw κP hκ0 hκ1 hq fun ω _ => hnorm ω).2

end SingleShotCSSFamily
