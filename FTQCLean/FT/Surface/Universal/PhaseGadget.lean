/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.HadThreshold

/-!
# Protocol 17.7: the phase gate of the surface code from grown and distilled `|Y⟩` patches

Protocol 17.7 performs the logical `R_{π/4}` in four steps: small patches in `|0⟩ + i|1⟩`, their
growth into full patches by lattice merges, distillation with the 7-qubit code, and gate
teleportation. `Protocol17_7.gadget` is the whole protocol as one gadget for the data register:

1. and 2. `SrcFactory.leaf`: the raw `|Y⟩` patch of distance two, grown to the full patch;
3. `SrcFactory.yFactory … r`: `r` levels of 7-to-1 rounds run by lattice surgery (`round7`);
4. `phaseProg x`: the ancilla patch is reset to the distilled `|Y⟩`, `Z̄_x Z̄_a` is measured by a
   smooth merge, `X̄_a` by a merge with a `|+̄⟩` patch, and the ancilla is reset to `|0̄⟩`.

* `phaseProg_tens`: for every word of records the program of step 4 acts as `Z^b R_{π/4}` on the
  data up to a scalar, `b` the sum of the outcomes of the two merges. (The book's Figure 13.7
  measures the data qubit after a CNOT into the ancilla and corrects by `Y`; the merge
  `Z̄_x Z̄_a` followed by the measurement of `X̄_a` keeps the data patch, and the correction
  becomes `Z`, a Pauli frame.)
* `Protocol17_7.threshold`: **Protocol 17.7 as one theorem.** Below the explicit threshold
  `pthSrc` there are `a`, `b` such that for every `N` and `ε` a distance `K + 2` and a number of
  rounds `r` with `K + 2, 3 ^ r ≤ a log (N / ε) + b` suffice: for every data register of at most
  `N - 3` patches, every data patch `x`, every local stochastic noise of strength `p` on the fault
  slots of the four steps (the waiting patches included) and every state of the register, the
  protocol fails with probability at most `ε`, and unless it fails it acts on every encoded state
  as a multiple of the encoded `R_{π/4}` on `x`.

**Restrictions:** those of `HadThreshold`: phenomenological noise, perfect last rounds, noiseless
Pauli frames, fresh patches in code states, raw states prepared exactly before their growth.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4 (Protocol 17.7), with Protocol 13.3 and Figure 13.7.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector LogicalCompile

open Classical in
/-- **The failure probability of a gadget**: under local stochastic noise `ν` on its slots, the
gadget run on a normalized state fails with probability at most its weight. -/
theorem Gadget.prob_fails_le {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)} {K : F2 → Matrix W W ℂ} {p β : ℝ} (g : Gadget enc K p β)
    {ν : Finset g.Slot → ℝ} (noise : IsLocalStochastic ν (fun _ => p)) {Ψ : V → ℂ}
    (hΨ : vecNormSq Ψ = 1) :
    ∑ θ with g.fails θ, ν θ.1 * vecNormSq (g.op θ.1 θ.2 *ᵥ Ψ) ≤ β := by
  have h : fiberWeight (fun θ : Finset g.Slot × g.Rec => θ.1)
      (fun θ => ν θ.1 * vecNormSq (g.op θ.1 θ.2 *ᵥ Ψ)) = ν := by
    funext S
    rw [fiberWeight, sum_filter, Fintype.sum_prod_type, sum_eq_single S]
    · simp only [↓reduceIte]
      rw [← mul_sum, g.complete, hΨ, mul_one]
    · intro F _ hF
      simp [hF]
    · simp
  have hμ : ∀ θ : Finset g.Slot × g.Rec, 0 ≤ ν θ.1 * vecNormSq (g.op θ.1 θ.2 *ᵥ Ψ) :=
    fun θ => mul_nonneg (noise.nonneg _) (vecNormSq_nonneg _)
  exact Witnessed.prob_le hμ (h.symm ▸ noise) g.witnessed

section Program

variable {κ : Type}

/-- **Step 4 of Protocol 17.7 as a program with the ancilla `none`**: the ancilla in `|Y⟩`, the
measurements of `Z_x Z_a` and `X_a`, the ancilla back in `|0⟩`. -/
def phaseProg (x : κ) : List (GInstr (Option κ)) :=
  [ug (.prep none .stateY), ug (.mzz (some x) none), ug (.mx none), ug (.prep none .zero)]

/-- The program of the phase gate has four steps. -/
@[simp] theorem length_phaseProg (x : κ) : (phaseProg x).length = 4 := rfl

variable [Fintype κ] [DecidableEq κ]

/-- **The Kraus family of the phase gate** on the qubit `x`: `R_{π/4}` with the recorded bit
`0`. -/
noncomputable def phaseKraus (x : κ) : F2 → Matrix (κ → F2) (κ → F2) ℂ :=
  fun b => if b = 0 then Clifford.phaseGate x else 0

/-- The diagonal operator read from `|Y⟩` shifted by `b`, with the sign of the outcome `a`, is a
multiple of `Z^{a + b} R_{π/4}`. -/
theorem dg_ketY_eq (x : κ) (b a : F2) (φ : (κ → F2) → ℂ) :
    dg x (fun y => ketY (y + b) * F2.sign ℂ (a * (y + b))) φ =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ b.val * F2.sign ℂ (a * b)) •
        (pauliAt x 0 (a + b) *ᵥ (Clifford.phaseGate x *ᵥ φ)) := by
  funext u
  rw [Clifford.phaseGate, rot_mulVec]
  have hY : ∀ z, ketY z = MagicRealize.rf (Real.pi / 4) z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
    stateY_vec_apply
  simp only [Pi.smul_apply, smul_eq_mul, pauliAt_mulVec, dg, Pi.single_zero, add_zero, F2.sign_add,
    mul_add, add_mul]
  have key : ketY (u x + b) = Complex.I ^ b.val * F2.sign ℂ (b * u x) * ketY (u x) := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp
    · rw [ketY_add_one]; simp [show (1 : F2).val = 1 from rfl]
  rw [key, hY]
  ring

/-- **The program of the phase gate as a product of its four operators.** -/
theorem progProd_phaseProg (x : κ) (l : Fin 4 → F2) :
    progProd (phaseProg x) l =
      resetOp none GateTeleportation.ketZero (l 3) *
        (xProj (Pi.single none 1) (l 2) *
          (zProj (Pi.single (some x) 1 + Pi.single none 1) (l 1) *
            (resetOp none ketY (l 0) * 1))) :=
  rfl

/-- The Pauli frame of the phase gate: `Z^b` with `b` the sum of the outcomes of `Z_x Z_a` and
`X_a`. -/
def phaseFrame (x : κ) (l : Fin (phaseProg x).length → F2) : F2 × F2 :=
  (0, l ⟨2, by simp⟩ + l ⟨1, by simp⟩)

/-- **Step 4 of Protocol 17.7 on product states**: for every word of records `l` the program
sends `φ ⊗ |0⟩` to a multiple of `(Z^b R_{π/4} φ) ⊗ |0⟩`. -/
theorem phaseProg_tens (x : κ) (l : Fin (phaseProg x).length → F2) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      progProd (phaseProg x) l *ᵥ tens φ (Pi.single 0 1) =
        c • tens (pauliAt x (phaseFrame x l).1 (phaseFrame x l).2 *ᵥ (phaseKraus x 0 *ᵥ φ))
          (Pi.single 0 1) := by
  change Fin 4 → F2 at l
  refine ⟨(Pi.single 0 1 : F2 → ℂ) (l 0) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ (l 1).val *
    F2.sign ℂ (l 2 * l 1)) * (2⁻¹ * F2.sign ℂ (l 2 * l 3)), fun φ => ?_⟩
  rw [progProd_phaseProg, mul_one]
  simp only [← mulVec_mulVec]
  rw [resetOp_none_tens, ← tens_smul_left, teleport_tens, resetOp_none_tens, dg_ketY_eq]
  simp only [phaseKraus, phaseFrame, ↓reduceIte, mulVec_smul, tens_smul_left, smul_smul,
    smul_tens]
  congr 2
  ring

/-- **The gadgets of the steps of `phaseProg x`**, with the source `S` of `|Y⟩`, while all patches
that a step does not touch wait; for a step whose guard fails, all patches wait. All have weight
`(1 + n) U + β_S` on the `n` patches of the register. -/
noncomputable def CliffLib.phaseSteps {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (C : CliffLib d c Δ p)
    {βS : ℝ} (S : PatchSource (d - 1) PrepState.stateY.vec p βS) (hβS : 0 ≤ βS) (x : κ) :
    ∀ y : Fin (phaseProg x).length × Bool,
      Gadget (ancEnc (d - 1)) (stepInstr (phaseProg x) y).kraus p
        ((1 + nPatch κ) * uniformBound c Δ p d + βS)
  | (⟨0, _⟩, true) => C.ancStep (C.ancY S) le_rfl {ancPatch none}
  | (⟨1, _⟩, true) =>
    C.ancStep (C.ancZZ x) (le_add_of_nonneg_right hβS) {ancPatch (some x), ancPatch none}
  | (⟨2, _⟩, true) =>
    C.ancStep C.ancX (le_add_of_nonneg_right hβS) {ancPatch none, sparePlus}
  | (⟨3, _⟩, true) => C.ancStep C.ancZero (le_add_of_nonneg_right hβS) {ancPatch none}
  | (⟨n + 4, h⟩, true) => absurd h (by rw [length_phaseProg]; omega)
  | (_, false) =>
    C.ancStep (Gadget.trivial (by simp [stepInstr, LInstr.kraus]) C.uniformBound_nonneg)
      (le_add_of_nonneg_right hβS) ∅

/-- **The gadget of the logical phase gate on `x`** from gadgets of the steps of `phaseProg x`:
weight `8 β`. -/
noncomputable def phaseGadget {m : ℕ} {p β : ℝ} (x : κ)
    (G : ∀ y : Fin (phaseProg x).length × Bool,
      Gadget (ancEnc m) (stepInstr (phaseProg x) y).kraus p β) :
    Gadget (regEnc m) (phaseKraus x) p ((phaseProg x).length * (2 * β)) :=
  progGadget G x (phaseFrame x) (phaseProg_tens x)

end Program

namespace Protocol17_7

open SrcFactory

/-- The failure weight of Protocol 17.7 at distance `K + 2` with `r` rounds of distillation on a
register of `n` patches: eight times one lattice-surgery operation while the other patches wait and
one distilled `|Y⟩`. -/
noncomputable def weight (p : ℝ) (K n r : ℕ) : ℝ :=
  8 * ((1 + n) * uniformBound 36 40 p (K + 2) +
    F round15 round7 (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r)

/-- **Protocol 17.7 as a gadget**: the logical `R_{π/4}` on the patch `x` of a register of
surface-code patches of distance `K + 2`, through `|Y⟩` patches grown from distance two and
distilled by `r` levels of 7-to-1 rounds. -/
noncomputable def gadget (alg : Selection) {p : ℝ} (hp : 0 < p) (hpth : p < pthSrc) (K r : ℕ)
    {κ : Type} [Fintype κ] [DecidableEq κ] (x : κ) :
    Gadget (regEnc (K + 1)) (phaseKraus x) p (weight p K (nPatch κ) r) :=
  let C : CliffLib (K + 2) 36 40 p := Classical.choice (nonempty_cliffLib alg (by omega)
    (by norm_num) le_rfl hp.le (lt_pthSrc hp.le hpth).1)
  (phaseGadget x (C.phaseSteps (yFactory round15 round7 C (lt_pthSrc hp.le hpth).2.1 r)
    (F_nonneg round15 round7 C r) x)).weaken
      (le_of_eq (by rw [length_phaseProg, weight]; push_cast; ring))

open Classical in
/-- **Protocol 17.7: a fault-tolerant `R_{π/4}` from noisy `|0⟩ + i|1⟩` patches.** For every
selection rule `alg` and every `p` below the explicit threshold `pthSrc` there are `a`, `b` such
that for every `N ≥ 1` and every `ε ∈ (0, 1]` a distance `K + 2` and a number of rounds `r` with
`K + 2, 3 ^ r ≤ a log (N / ε) + b` suffice: for every register `κ` of patches with `|κ| + 3 ≤ N`,
every patch `x`, every local stochastic noise `ν` of strength `p` on the fault slots of the
protocol (growth, distillation rounds, merges, waiting patches) and every state `Ψ` of the
physical register,

* the protocol fails with probability at most `ε`;
* on every fault set `F` and record `r` without failure it acts on every encoded state as a
  multiple of the encoded phase gate `R_{π/4}` on `x`.

**Restrictions:** those of `HadThreshold` (see the module docstring). -/
theorem threshold (alg : Selection) {p : ℝ} (hp : 0 < p) (hpth : p < pthSrc) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (x : κ), Fintype.card κ + 3 ≤ N →
          (∀ (ν : Finset (gadget alg hp hpth K r x).Slot → ℝ)
            (Ψ : SurfReg (nPatch κ) (K + 1) → ℂ), IsLocalStochastic ν (fun _ => p) →
            vecNormSq Ψ = 1 →
            ∑ θ with (gadget alg hp hpth K r x).fails θ,
              ν θ.1 * vecNormSq ((gadget alg hp hpth K r x).op θ.1 θ.2 *ᵥ Ψ) ≤ ε) ∧
          ∀ F l, ¬ (gadget alg hp hpth K r x).fails (F, l) →
            ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
              (gadget alg hp hpth K r x).op F l *ᵥ regEnc (K + 1) φ =
                c • regEnc (K + 1) (Clifford.phaseGate x *ᵥ φ) := by
  have hε₀ : 0 < SurfaceDelivery.injWeight 0 p := by
    unfold SurfaceDelivery.injWeight
    positivity
  obtain ⟨h40, -, hq⟩ := lt_pthSrc hp.le hpth
  obtain ⟨a, b, h⟩ := surface_threshold_numbers30_sq (Δ := 40) (c := 36)
    (cR := (opsR round15 round7 : ℝ)) (k := 8) (by norm_num) (by norm_num)
    (Nat.cast_nonneg _) hp h40 hε₀ hq (by norm_num)
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨K, r, hKa, hra, hbound⟩ := h N ε hN hε hε1
  refine ⟨K, r, hKa, hra, fun {κ} _ _ x hκ => ⟨fun ν Ψ noise hΨ => ?_, fun F l hF => ?_⟩⟩
  · obtain ⟨C⟩ := nonempty_cliffLib (d := K + 2) alg (by omega) (show 10 ≤ 40 by norm_num)
      (le_refl (36 : ℝ)) hp.le h40
    have hU := C.uniformBound_nonneg
    have hF := F_nonneg round15 round7 C r
    refine ((Gadget.prob_fails_le _ noise hΨ).trans ?_).trans hbound
    change 8 * ((1 + (nPatch κ : ℝ)) * uniformBound 36 40 p (K + 2) +
      F round15 round7 (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r) ≤
        ((8 : ℕ) : ℝ) * (N : ℝ) ^ 2 * (uniformBound 36 40 p (K + 2) +
          F round15 round7 (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r)
    set U := uniformBound 36 40 p (K + 2)
    set f := F round15 round7 (SurfaceDelivery.injWeight 0 p) U r
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNs : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN1 two_ne_zero
    have hn : 1 + (nPatch κ : ℝ) ≤ N := by
      exact_mod_cast (show 1 + nPatch κ ≤ N by simp only [nPatch]; omega)
    calc 8 * ((1 + (nPatch κ : ℝ)) * U + f)
        ≤ 8 * ((N : ℝ) ^ 2 * U + (N : ℝ) ^ 2 * f) := by
          have h1 : f ≤ (N : ℝ) ^ 2 * f := le_mul_of_one_le_left hF (hN1.trans hNs)
          have h2 := hn.trans hNs
          gcongr
      _ = ((8 : ℕ) : ℝ) * (N : ℝ) ^ 2 * (U + f) := by push_cast; ring
  · have hbit : (gadget alg hp hpth K r x).bit l = 0 := rfl
    simpa [phaseKraus, hbit] using (gadget alg hp hpth K r x).law F l hF

end Protocol17_7

end SurfaceComputation
