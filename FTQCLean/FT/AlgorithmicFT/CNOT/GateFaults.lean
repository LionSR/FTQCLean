/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.CorrFaults

/-!
# Two-qubit gate faults of transversal CNOT circuits

Zhou et al., arXiv:2406.17653v2, SI Theorem 10, assume local stochastic noise on every location of
the circuit, the two-qubit gates included. A faulty CNOT from qubit `(c, q)` to qubit `(t, q)`
applies an arbitrary nontrivial two-qubit Pauli operator to the pair after the gate. Here every
CNOT pair of every transversal layer receives the `15` nontrivial two-qubit Pauli faults as
separate mechanisms (`AFT.CNOTCircuit.gateFaults`), an instance of the transversal correlated
faults of `FT/AlgorithmicFT/CNOT/CorrFaults.lean`. The fault is placed right after the layer; the
CNOTs of a layer act on disjoint qubits, so this is the same as right after its own gate.

## Main results

* `AFT.CNOTCircuit.gateFaults`: the gate faults, touching at most `2` blocks
  (`AFT.CNOTCircuit.card_xPat_gateFaults_le`), at most `8` of them of one slot and position
  touching a given block in each Pauli part (`AFT.CNOTCircuit.card_gateFaults_x_le`).
* `AFT.CNOTCircuit.tvDist_born_le_gate`: Zhou et al.'s SI Theorem 10 for the Born-rule output
  distributions of a transversal CNOT circuit on a CSS code with single-qubit faults, gate faults
  and readout faults, with `t = 1`, `p₀ = zhouThreshold (max (max c 3) (4 c)) (9 r + 2)`.
* `AFT.CNOTCircuit.surface_tvDist_born_le_gate`: on `surfaceCode m`, the bound
  `|faults| / (1216 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (29184 e)^{-2}`, for `0 ≤ p ≤ 1.3 · 10⁻¹⁰`.

**Scope restriction (noise model):** readout errors are a single-qubit error on a pivot qubit of
the check before and after its measurement, which flips the recorded outcome only
(`AFT.FOp.simP_measFlip`, `FT/AlgorithmicFT/Decoder/MeasFlip.lean`); the syndrome-extraction
circuits are not written out. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] (C : CNOTCircuit B ι κX κZ LX LZ)

/-- The data of a gate fault: the layer, the target block of a CNOT of that layer, the qubit
position, and the two-qubit Pauli pattern `((x_c, x_t), (z_c, z_t))` on (control, target). -/
abbrev GateData := Fin C.T × Fin B × ι × ((F2 × F2) × (F2 × F2))

/-- A gate fault: its block is the target of a CNOT of its layer and its pattern is nontrivial. -/
def IsGateFault (g : C.GateData) : Prop :=
  (∃ c, (C.layers g.1).gate g.2.1 = .cnotTgt c) ∧ g.2.2.2 ≠ 0

instance : DecidablePred C.IsGateFault := fun g => by unfold IsGateFault; infer_instance

/-- **The gate-fault mechanisms** (Zhou et al., arXiv:2406.17653v2, SI §"Noise model": local
stochastic noise on the two-qubit gates): one for every CNOT pair of every layer and every
nontrivial two-qubit Pauli operator. -/
abbrev GateMech := {g : C.GateData // C.IsGateFault g}

instance : DecidableEq C.GateMech := fun a b =>
  decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-- **The gate faults as transversal correlated faults**: the fault `((n, t, q), ((x_c, x_t),
(z_c, z_t)))` applies `X^{x_c} Z^{z_c}` to the control `(partner t, q)` and `X^{x_t} Z^{z_t}` to
the target `(t, q)` right after layer `n`, that is at the start of fault slot `n + 1`. -/
def gateFaults : C.CorrFaults C.GateMech where
  slot g := ⟨(g.val.1 : ℕ) + 1, by have := g.val.1.isLt; omega⟩
  qubit g := g.val.2.2.1
  xPat g b := if b = g.val.2.1 then g.val.2.2.2.1.2
    else if b = (C.layers g.val.1).partner g.val.2.1 then g.val.2.2.2.1.1 else 0
  zPat g b := if b = g.val.2.1 then g.val.2.2.2.2.2
    else if b = (C.layers g.val.1).partner g.val.2.1 then g.val.2.2.2.2.1 else 0

/-- A pattern supported on the target and its partner touches at most two blocks. -/
theorem card_pat_le (L : TransversalCSSLayer B) (t : Fin B) (a a' : F2) :
    #(univ.filter fun b => (if b = t then a else if b = L.partner t then a' else 0) ≠ 0) ≤ 2 := by
  refine (card_le_card (t := ({t, L.partner t} : Finset (Fin B))) fun b hb => ?_).trans
    card_le_two
  simp only [mem_filter, mem_univ, true_and] at hb
  simp only [mem_insert, mem_singleton]
  by_contra h
  push Not at h
  exact hb (by simp [h.1, h.2])

/-- Every gate fault touches at most two blocks in its `X` part. -/
theorem card_xPat_gateFaults_le (g : C.GateMech) :
    #(univ.filter fun b => C.gateFaults.xPat g b ≠ 0) ≤ 2 :=
  card_pat_le _ _ _ _

/-- Every gate fault touches at most two blocks in its `Z` part. -/
theorem card_zPat_gateFaults_le (g : C.GateMech) :
    #(univ.filter fun b => C.gateFaults.zPat g b ≠ 0) ≤ 2 :=
  card_pat_le _ _ _ _

/-- A block is the target or the control of at most one CNOT of a layer. -/
theorem eq_of_mem_pair (L : TransversalCSSLayer B) {t₁ t₂ c₁ c₂ b : Fin B}
    (h₁ : L.gate t₁ = .cnotTgt c₁) (h₂ : L.gate t₂ = .cnotTgt c₂)
    (hb₁ : b = t₁ ∨ b = L.partner t₁) (hb₂ : b = t₂ ∨ b = L.partner t₂) : t₁ = t₂ := by
  rw [TransversalCSSLayer.partner_of_cnotTgt L h₁] at hb₁
  rw [TransversalCSSLayer.partner_of_cnotTgt L h₂] at hb₂
  have hc₁ := (L.tgt_pair _ _ h₁).2
  have hc₂ := (L.tgt_pair _ _ h₂).2
  rcases hb₁ with e₁ | e₁ <;> rcases hb₂ with e₂ | e₂
  · exact e₁.symm.trans e₂
  · rw [← e₁] at h₁; rw [← e₂, h₁] at hc₂; cases hc₂
  · rw [← e₂] at h₂; rw [← e₁, h₂] at hc₁; cases hc₁
  · rw [← e₁] at hc₁; rw [← e₂, hc₁] at hc₂; exact BlockGate.cnotCtrl.inj hc₂

/-- **Counting the gate faults of a slot and position that touch a block**: at most `8`, for
any choice of the Pauli part through the selectors `sel` (the part read) and `oth` (the other
part). The target block is determined by the block and the layer (`eq_of_mem_pair`), and the
pattern by the three bits other than the bit of the block, which is `1`. -/
theorem card_gate_le (sel oth : (F2 × F2) × (F2 × F2) → F2 × F2)
    (hinj : ∀ x y, sel x = sel y → oth x = oth y → x = y) (u : ℕ) (b : Fin B) (q : ι) :
    #(univ.filter fun g : C.GateMech => (g.val.1 : ℕ) + 1 = u ∧ g.val.2.2.1 = q ∧
      (if b = g.val.2.1 then (sel g.val.2.2.2).2
        else if b = (C.layers g.val.1).partner g.val.2.1 then (sel g.val.2.2.2).1 else 0) ≠ 0)
      ≤ 8 := by
  set φ : C.GateMech → F2 × F2 × F2 := fun g =>
    (if b = g.val.2.1 then (sel g.val.2.2.2).1 else (sel g.val.2.2.2).2, oth g.val.2.2.2)
  have hcard : Fintype.card (F2 × F2 × F2) = 8 := by simp [ZMod.card]
  refine (card_le_card_of_injOn φ (t := univ) (fun _ _ => mem_univ _) ?_).trans
    (by rw [card_univ, hcard])
  rintro ⟨⟨n₁, t₁, q₁, x₁⟩, hg₁⟩ h₁ ⟨⟨n₂, t₂, q₂, x₂⟩, hg₂⟩ h₂ hφ
  obtain ⟨c₁, hc₁⟩ := hg₁.1
  obtain ⟨c₂, hc₂⟩ := hg₂.1
  obtain ⟨hu₁, hq₁, hb₁⟩ := (mem_filter.1 (mem_coe.1 h₁)).2
  obtain ⟨hu₂, hq₂, hb₂⟩ := (mem_filter.1 (mem_coe.1 h₂)).2
  simp only at hu₁ hq₁ hb₁ hu₂ hq₂ hb₂ hc₁ hc₂ hφ
  subst hq₁ hq₂
  have hn : n₁ = n₂ := Fin.ext (by omega)
  subst hn
  have hmem : ∀ {t : Fin B} {a a' : F2},
      (if b = t then a else if b = (C.layers n₁).partner t then a' else 0) ≠ 0 →
        b = t ∨ b = (C.layers n₁).partner t := fun h => by
    by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2])
  have ht : t₁ = t₂ := eq_of_mem_pair (C.layers n₁) hc₁ hc₂ (hmem hb₁) (hmem hb₂)
  subst ht
  simp only [φ, Prod.mk.injEq] at hφ
  obtain ⟨hφ1, hφ2⟩ := hφ
  have hsel : sel x₁ = sel x₂ := by
    by_cases hbt : b = t₁
    · simp only [hbt, ite_true] at hφ1 hb₁ hb₂
      exact Prod.ext hφ1 ((F2.eq_one_of_ne_zero hb₁).trans (F2.eq_one_of_ne_zero hb₂).symm)
    · simp only [hbt, ite_false] at hφ1 hb₁ hb₂
      have hp : b = (C.layers n₁).partner t₁ := by
        by_contra hp; exact hb₁ (by simp [hp])
      simp only [hp, ite_true] at hb₁ hb₂
      exact Prod.ext ((F2.eq_one_of_ne_zero hb₁).trans (F2.eq_one_of_ne_zero hb₂).symm) hφ1
  have hx : x₁ = x₂ := hinj _ _ hsel hφ2
  subst hx
  rfl

/-- At most `8` gate faults of one slot and position touch a given block in their `X` part. -/
theorem card_gateFaults_x_le (u : ℕ) (b : Fin B) (q : ι) :
    #(univ.filter fun g => (C.gateFaults.slot g : ℕ) = u ∧ C.gateFaults.qubit g = q ∧
      C.gateFaults.xPat g b ≠ 0) ≤ 8 :=
  C.card_gate_le Prod.fst Prod.snd (fun _ _ h h' => Prod.ext h h') u b q

/-- At most `8` gate faults of one slot and position touch a given block in their `Z` part. -/
theorem card_gateFaults_z_le (u : ℕ) (b : Fin B) (q : ι) :
    #(univ.filter fun g => (C.gateFaults.slot g : ℕ) = u ∧ C.gateFaults.qubit g = q ∧
      C.gateFaults.zPat g b ≠ 0) ≤ 8 :=
  C.card_gate_le Prod.snd Prod.fst (fun _ _ h h' => Prod.ext h' h) u b q

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for transversal CNOT circuits with
gate faults, Born-rule form** (`t = 1`): for a transversal CNOT circuit on a CSS code of distance
`d` (in both sectors) with checks of row weight `≤ r` and column weight `≤ c` and readout pivots
`π`, with single-qubit faults at every time step, the `15` two-qubit Pauli faults of every CNOT
pair, and pivot readout faults as separate mechanisms, under local stochastic noise of rate
`p < (121/144) p₀`, `p₀ = zhouThreshold (max (max c 3) (4 c)) (9 r + 2)`, with a minimum-weight
decoder, the decoded output distribution computed from the Born rule is within
`|faults| / (4 e · max (max c 3) (4 c) · (9 r + 2)) · (p/p₀)^{d/2}` of the ideal Born-rule output
distribution. -/
theorem tvDist_born_le_gate (π : C.Pivots) (hCSS : C.HX * C.HZᵀ = 0)
    (L : FOp.StabLaw (LOp.circ (C.gateFaults.opsE π)) (LOp.zeroStab (Fin B × ι))) {d r c : ℕ}
    (hd : 0 < d) (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c)
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    {dec : Decoder (L.recordModel (C.gateFaults.detPE π) (C.gateFaults.detOKE π hCSS)
      (C.gateFaults.outPE π)).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ C.GateMech) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max (max c 3) (4 * c)) (9 * r + 2)) :
    tvDist (L.bornDecodedDist (L.recordModel (C.gateFaults.detPE π)
        (C.gateFaults.detOKE π hCSS) (C.gateFaults.outPE π)) wt dec.decode)
      (FOp.bornIdealDist (LOp.circ (C.gateFaults.opsE π)) (LOp.zeroStab (Fin B × ι))
        (C.gateFaults.outPE π)) ≤
      (Fintype.card (C.PMech ⊕ C.GateMech) : ℝ) /
          (4 * Real.exp 1 * ((max (max c 3) (4 * c) : ℕ) : ℝ) * ((9 * r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max (max c 3) (4 * c)) (9 * r + 2)) ^ ((d : ℝ) / 2) := by
  have hc : 2 * 2 * c = 4 * c := by ring
  have hr : r + 2 + r * 8 = 9 * r + 2 := by ring
  have h := C.gateFaults.tvDist_born_le π hCSS L (w := 2) (K := 8) hd hrowX hcolX hrowZ hcolZ
    hdistX hindZ hdistZ hindX C.card_xPat_gateFaults_le C.card_zPat_gateFaults_le
    C.card_gateFaults_x_le C.card_gateFaults_z_le hdec hw hp0 (by rwa [hc, hr])
  rwa [hc, hr] at h

/-- **Numeric threshold of the surface-code instance with gate faults**:
`1.3 · 10⁻¹⁰ < (121/144) (29184 e)^{-2}`. -/
theorem lt_zhouThreshold_eight_thirtyEight :
    (13 : ℝ) / 10 ^ 11 < (121 / 144 : ℝ) * zhouThreshold 8 38 := by
  have hz : zhouThreshold 8 38 = ((29184 * Real.exp 1) ^ 2)⁻¹ := by
    unfold zhouThreshold; push_cast; ring_nf
  rw [hz]
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hlt : (29184 * Real.exp 1) ^ 2 < (29184 * 2.7182818286) ^ 2 := by
    have : 29184 * Real.exp 1 < 29184 * 2.7182818286 := by linarith
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  have hinv : ((29184 * (2.7182818286 : ℝ)) ^ 2)⁻¹ < ((29184 * Real.exp 1) ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) hlt
  have hnum : (13 : ℝ) / 10 ^ 11 < (121 / 144 : ℝ) * ((29184 * (2.7182818286 : ℝ)) ^ 2)⁻¹ := by
    norm_num
  linarith

/-- **Surface-code instance with gate faults, Born-rule form** (Zhou et al., arXiv:2406.17653v2,
SI Theorems 10 and 11, `t = 1`, `d = m + 1`): for a transversal CNOT circuit on `surfaceCode m`
with the readout pivots `surfacePivots`, single-qubit faults at every time step, the `15`
two-qubit Pauli faults of every CNOT pair, and pivot readout faults, any Born-rule outcome law `L`
of the circuit (one exists, `CorrFaults.nonempty_stabLaw`), a minimum-weight decoder and local
stochastic noise of rate `0 ≤ p ≤ 1.3 · 10⁻¹⁰`, the decoded output distribution of both sectors
computed from the Born rule is within `|faults| / (1216 e) · (p/p₀)^{(m+1)/2}`,
`p₀ = (29184 e)^{-2}`, of the ideal Born-rule output distribution. -/
theorem surface_tvDist_born_le_gate {m : ℕ}
    {C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit}
    (hC : C.IsSurface m)
    (L : FOp.StabLaw (LOp.circ (C.gateFaults.opsE (C.surfacePivots hC)))
      (LOp.zeroStab (Fin B × SurfaceQubit m)))
    {dec : Decoder (L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
      (C.gateFaults.detOKE (C.surfacePivots hC)
        (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
      (C.gateFaults.outPE (C.surfacePivots hC))).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ C.GateMech) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 13 / 10 ^ 11) :
    tvDist (L.bornDecodedDist (L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
        (C.gateFaults.detOKE (C.surfacePivots hC)
          (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
        (C.gateFaults.outPE (C.surfacePivots hC))) wt dec.decode)
      (FOp.bornIdealDist (LOp.circ (C.gateFaults.opsE (C.surfacePivots hC)))
        (LOp.zeroStab (Fin B × SurfaceQubit m)) (C.gateFaults.outPE (C.surfacePivots hC))) ≤
      (Fintype.card (C.PMech ⊕ C.GateMech) : ℝ) / (1216 * Real.exp 1) *
        (p / zhouThreshold 8 38) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold (max (max 2 3) (4 * 2)) (9 * 4 + 2) :=
    hp.trans_lt lt_zhouThreshold_eight_thirtyEight
  have h := C.tvDist_born_le_gate (C.surfacePivots hC)
    (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m) L
    (d := m + 1) (r := 4) (c := 2) (Nat.succ_pos m)
    (hC.HX_eq ▸ rowWeightLe_surfaceCodeHX m) (hC.HX_eq ▸ colWeightLe_surfaceCodeHX m)
    (hC.HZ_eq ▸ rowWeightLe_surfaceCodeHZ m) (hC.HZ_eq ▸ colWeightLe_surfaceCodeHZ m)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m (hC.HZ_eq ▸ hx)
      (by rw [hC.zLog_eq] at hl; exact hl))
    (hC.zLog_eq ▸ linearIndependent_unit (surfaceCodeZLog_ne_zero m))
    (fun x hx _ hl => surfaceCode_zDistance_of_xLog_dotProduct_ne_zero m (hC.HX_eq ▸ hx)
      (by rw [hC.xLog_eq] at hl; exact hl))
    (hC.xLog_eq ▸ linearIndependent_unit (surfaceCodeXLog_ne_zero m)) hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max (max 2 3) (4 * 2) : ℕ) : ℝ) * ((9 * 4 + 2 : ℕ) : ℝ)) =
      1216 * Real.exp 1 := by
    norm_num; ring
  have hm : max (max 2 3) (4 * 2) = 8 := by norm_num
  rw [hc, hm, show 9 * 4 + 2 = 38 by norm_num] at h
  exact h

end CNOTCircuit

end AFT
