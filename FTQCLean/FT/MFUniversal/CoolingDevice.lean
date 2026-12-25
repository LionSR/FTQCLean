/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.CoolingPool
import FTQCLean.FT.MFUniversal.ChannelNoise
import FTQCLean.FT.MFUniversal.CoolingGate

/-!
# A circuit without measurement on a pool of cooled registers (Section 15.4.3)

Gottesman, Section 15.4.3: with only unitary gates and a non-unital noise, the ancillas come from a
pool in which used ancillas wait and are cooled again. This file runs a circuit without measurement
on the pool of `FTQCLean.FT.Assumptions.CoolingSchedule`, with the gates of
`FTQCLean.FT.MFUniversal.CoolingGate`.

For every location the channel of the pool circuit, with the noise on the wires of the location, on
its registers and in the cycles of these registers, is compared with a channel that acts as the
location without fault on the wires. The noise of a location is thus a channel on its wires and
their registers, and the registers are the environment that later locations on the same wires see.
So the errors are not independent, and the bound is the one of Section 15.8.3 for noise with a
coherent environment (`HilbertMB.WSpec.sum_abs_chanOut_sub_le`).

## Main statements

* `NonUnitalQubit.exists_map_regFams`: the register at the disposal of an erasing location has just
  gone through a cycle.
* `HilbertMB.WSpec.exists_coolCircuit`: **the outcome distribution of the circuit on the pool**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 15.4.3, 15.8.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open BravyiKoenig (IsLayer layerMat)
open scoped Kronecker ComplexOrder

namespace NonUnitalQubit

/-! ### The circuit on the pool -/

section Device

variable {W : Type} [Fintype W] [DecidableEq W] {N L m : ℕ} {P T : ℕ} {S : Fin m → Finset W}
  {τ : Fin m → ℕ} {lg : Fin m → BravyiKoenig.Gate (CoolQ W N L)}
  {u : ℕ → Matrix.unitaryGroup (Bits L) ℂ}
  {K : KrausFamily (ZMod 2) (ZMod 2)}

theorem mem_regFams {j : Fin m} {F : KrausFamily (CoolQ W N L → ZMod 2) _}
    (h : F ∈ regFams P T S τ lg u K j) : ∃ v ∈ S j, ∃ p t, F = gateNoise K (regGate u v p t) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨v, hv, p, t, -, -, -, rfl⟩ := mem_regSeg.1 he
  exact ⟨v, hv, p, t, rfl⟩

/-- The steps of the registers act on the registers of the wires of the location. -/
theorem regFams_supported (j : Fin m) (i : (seqFam (regFams P T S τ lg u K j)).Index) :
    ((seqFam (regFams P T S τ lg u K j)).op i).IsSupportedOn
      ((regQ W N L ∩ blockQ (S j) : Finset (CoolQ W N L))) :=
  seqFam_forall (p := fun M => M.IsSupportedOn (regQ W N L ∩ blockQ (S j)))
    (isSupportedOn_one _) (fun _ _ hA hB => hA.mul hB) (fun F hF i => by
      obtain ⟨v, hv, p, t, rfl⟩ := mem_regFams hF
      refine (gateNoise_supported _ i).mono fun x hx => ?_
      obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
      exact mem_inter.2 ⟨inr_mem_regQ _, inr_mem_blockQ.2 hv⟩) i

theorem regFams_isTP (hK : K.IsTP) (j : Fin m) : (seqFam (regFams P T S τ lg u K j)).IsTP :=
  seqFam_isTP fun F hF => by
    obtain ⟨v, -, p, t, rfl⟩ := mem_regFams hF
    exact gateNoise_isTP hK _

theorem useSites_subset_blockQ (A : Finset W) (t : ℕ) :
    (useSites A t : Finset (CoolQ W N L)) ⊆ blockQ A := by
  rintro (w | y) hx
  · exact inl_mem_blockQ.2 (inl_mem_useSites.1 hx)
  · exact inr_mem_blockQ.2 (inr_mem_useSites.1 hx).1

/-- **The register at the disposal of an erasing location has just gone through a cycle.** -/
theorem exists_map_regFams {j : Fin m} {q : W} (hS : S j = {q}) (hN : N ≤ P) (hP : P ≤ τ j)
    (hT : τ j < T) :
    ∃ Fs : List (KrausFamily (CoolQ W N L → ZMod 2) _),
      (seqFam (regFams P T S τ lg u K j)).map =
        (placeFam (regEmb q (phase N (τ j)))
          (noisyRun K ((List.range N).map fun i => (u i).val))).map ∘ₗ (seqFam Fs).map ∧
      ∀ F ∈ Fs, F ∈ regFams P T S τ lg u K j := by
  obtain ⟨l₀, hl₀⟩ := runTimes_phase hN hP hT
  let l : List (CoolE W N m) := (l₀.map fun t => Sum.inr (q, phase N (τ j), t)) ++
    ((List.finRange (N + 1)).filter fun p => decide (p ≠ phase N (τ j))).flatMap fun p =>
      (S j).toList.flatMap fun v => (runTimes N P T p (τ j)).map fun t => Sum.inr (v, p, t)
  have h1 : regSeg P T S τ j = ((List.range N).map fun i =>
      (Sum.inr (q, phase N (τ j), τ j - N + i) : CoolE W N m)).reverse ++ l := by
    rw [regSeg, List.flatMap_cons, ← List.append_assoc]
    refine congrArg (· ++ _) ?_
    rw [hS, toList_singleton, List.flatMap_singleton, hl₀, List.map_append, List.map_reverse,
      List.map_map]
    rfl
  refine ⟨l.map fun e => gateNoise K (elGate lg u e), ?_, fun F hF => ?_⟩
  · have h2 : ((List.range N).map fun i => (u i).val) =
        ((List.range N).map u).map fun U => U.val := by rw [List.map_map]; rfl
    rw [h2, map_placeFam_noisyRun, map_seqFam, map_seqFam, regFams, h1, List.map_append,
      List.map_append, List.prod_append, List.map_reverse, List.map_reverse, List.map_map,
      List.map_map, ← List.map_reverse, ← List.map_reverse]
    change _ ∘ₗ _ = _ ∘ₗ _
    refine congrArg (· ∘ₗ _) (congrArg List.prod ?_)
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < N := by simpa using hi
    have h3 : (τ j - N + i + (N - (phase N (τ j) : ℕ))) % (N + 1) = i := by
      have h4 : (phase N (τ j) : ℕ) = τ j % (N + 1) := rfl
      have h5 := Nat.mod_add_div (τ j) (N + 1)
      have h6 := Nat.mod_lt (τ j) (Nat.succ_pos N)
      rw [h4]
      have h7 : τ j - N + i + (N - τ j % (N + 1)) = i + (N + 1) * (τ j / (N + 1)) := by omega
      rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    change (gateNoise K (placeGate _ (u ((τ j - N + i + (N - (phase N (τ j) : ℕ))) % (N + 1))))).map
      = _
    rw [h3]
    rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hF
    exact List.mem_map.2 ⟨e, h1 ▸ List.mem_append_right _ he, rfl⟩

end Device

end NonUnitalQubit

namespace HilbertMB

open HilbertStrip NonUnitalQubit

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **A circuit without measurement on a pool of cooled registers** (Gottesman, Section 15.4.3 with
Section 15.8.3). Let the locations of a circuit without measurement have time steps `τ j < T` such
that every wire is in exactly one location in every time step, in the order of the locations, and
let every location be a unitary gate or erase its wire. Let the noise `K` be within `δ` of the
identity, and let a cycle `u 0, …, u (N - 1)` of a register be within `η` of the cycle followed by a
reset of the root. Let the fault paths that change the outcome distribution `τ₀` have the cost `κ <
1` at rates of at least `|S_j| (1 + 3^L) δ + η`.

Then there are layers `Rs` of gates on the registers and layers `Ls` of gates on the wires and the
registers, of a size that does not depend on the length of the circuit, such that the following
holds for every initial state `σ` of the registers. The registers run through the layers `Rs`, then
the wires arrive in the input state of the circuit, all qubits run through the layers `Ls`, and the
wires are read. If the noise `K` acts on every qubit after every layer, the outcome distribution is
within `κ` of `τ₀`. -/
theorem WSpec.exists_coolCircuit (Ws : WSpec W n Out) {K : KrausFamily (ZMod 2) (ZMod 2)}
    (hK : K.IsTP) {N L T : ℕ} {τ : Fin (n + 2) → ℕ} (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ Ws.supp j ∧ τ j = s)
    (hloc : ∀ j, IsUnitaryLoc (Ws.kind j) ∨ IsEraseLoc (Ws.kind j)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, (Ws.supp j).card ≤ k) (u : ℕ → Matrix.unitaryGroup (Bits L) ℂ) {δ η : ℝ}
    (hδ : diamondNorm (K.map - LinearMap.id) ≤ δ) (hη0 : 0 ≤ η)
    (hη : diamondNorm ((noisyRun K ((List.range N).map fun i => (u i).val)).map -
      (resetRoot L).map ∘ₗ (noisyRun K ((List.range N).map fun i => (u i).val)).map) ≤ η)
    {ρ : Fin (n + 2) → ℝ} (hρ : ∀ j, (Ws.supp j).card * (1 + 3 ^ L) * δ + η ≤ ρ j)
    {τ₀ : Out → ℝ} {κ : ℝ} (hκ : CohClose Ws.noisy τ₀ ρ κ) (hκ1 : κ < 1) :
    ∃ (Rs : List (List (BravyiKoenig.Gate (PoolQ W N L))))
      (Ls : List (List (BravyiKoenig.Gate (CoolQ W N L)))),
      (∀ gs ∈ Rs, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ 3 ^ L) ∧
      (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ k * (1 + 3 ^ L)) ∧
      ∀ σ : Op (PoolQ W N L), σ.PosSemidef → σ.trace = 1 →
        ∑ o, |poolOut Ws.read ((noisyRun K (Ls.map layerMat)).map (withPool
          (vecMulVec Ws.input (star Ws.input)) ((noisyRun K (Rs.map layerMat)).map σ))) o -
            τ₀ o| ≤ κ := by
  classical
  -- the time steps, after those in which there are only the registers
  let τ' : Fin (n + 2) → ℕ := fun j => N + τ j
  have h0' : ∀ j, N ≤ τ' j := fun j => Nat.le_add_right _ _
  have h1' : ∀ j, τ' j < N + T := fun j => Nat.add_lt_add_left (h1 j) N
  have h2' : ∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → τ' j < τ' j' :=
    fun j j' w hj hw hw' => Nat.add_lt_add_left (h2 j j' w hj hw hw') N
  have h3' : ∀ w, ∀ s < N + T, N ≤ s → ∃ j, w ∈ Ws.supp j ∧ τ' j = s := fun w s hs hs' => by
    obtain ⟨j, hj, h⟩ := h3 w (s - N) (by omega)
    exact ⟨j, hj, by change N + τ j = s; omega⟩
  have hT : N < N + T := (h0' 0).trans_lt (h1' 0)
  -- the gates, and what happens to the register before the gate of a location without fault
  have hg : ∀ j, ∃ (g : BravyiKoenig.Gate (CoolQ W N L))
      (R : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)),
      g.supp = useSites (Ws.supp j) (τ' j) ∧ R.IsTP ∧
      (∀ i, (R.op i).IsSupportedOn (blockQ (Ws.supp j))) ∧
      KFam.CohIdealOn (Ws.kind j).fam (onBlocks ((KrausFamily.single g.mat).comp R)) ∧
      ∀ lg : Fin (n + 2) → BravyiKoenig.Gate (CoolQ W N L),
        diamondNorm ((seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).map -
          R.map ∘ₗ (seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).map) ≤ η := by
    intro j
    rcases hloc j with h | h
    · obtain ⟨g, hg, hi⟩ := h.exists_gate (N := N) (L := L) (τ' j)
      refine ⟨g, KrausFamily.single 1, hg, isTP_single (by rw [conjTranspose_one,
        Matrix.one_mul]), fun _ => isSupportedOn_one _, fun i => ?_, fun lg => ?_⟩
      · obtain ⟨A, hA⟩ := hi i.1
        exact ⟨A, (congrArg (fun M : Op (CoolQ W N L) => M.submatrix (coolEquiv W N L).symm
          (coolEquiv W N L).symm) (Matrix.mul_one g.mat)).trans hA⟩
      · rw [map_single_one, LinearMap.id_comp, sub_self, diamondNorm_zero]
        exact hη0
    · obtain ⟨g, q, hq, hg, hi⟩ := h.exists_gate (N := N) (L := L) (τ' j)
      have hq' : Ws.supp j = {q} := hq
      refine ⟨g, placeFam (regEmb q (phase N (τ' j))) (resetRoot L), hg,
        placeFam_isTP _ resetRoot_isTP, fun i =>
          (placeFam_supported (regEmb q (phase N (τ' j))) (resetRoot L) i).mono fun x hx => ?_,
        hi, fun lg => ?_⟩
      · obtain ⟨c, rfl⟩ := mem_map_regEmb.1 hx
        exact inr_mem_blockQ.2 (hq' ▸ mem_singleton_self q)
      · obtain ⟨Fs, hFs, hmem⟩ := exists_map_regFams (lg := lg) (u := u) (K := K) hq' le_rfl
          (h0' j) (h1' j)
        set C := noisyRun K ((List.range N).map fun i => (u i).val)
        have h4 : (seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).map -
            (placeFam (regEmb q (phase N (τ' j))) (resetRoot L)).map ∘ₗ
              (seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).map =
            ((placeFam (regEmb q (phase N (τ' j))) C).map -
              (placeFam (regEmb q (phase N (τ' j))) ((resetRoot L).comp C)).map) ∘ₗ
                (seqFam Fs).map := by
          rw [hFs, map_placeFam_comp, LinearMap.sub_comp, LinearMap.comp_assoc]
        rw [h4]
        have h5 : (seqFam Fs).IsTP := seqFam_isTP fun F hF => by
          obtain ⟨v, -, p, t, rfl⟩ := mem_regFams (hmem F hF)
          exact gateNoise_isTP hK _
        refine ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_right (diamondNorm_nonneg _)
          (diamondNorm_map_le_one h5))).trans ((diamondNorm_placeFam_sub_le _ _ _).trans ?_)
        have h6 : ((resetRoot L).comp C).map = (resetRoot L).map ∘ₗ C.map :=
          LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
        rwa [h6]
  choose lg R hlg hRT hRs hRi hR using hg
  refine ⟨poolLayers N (N + T) Ws.supp τ' u, coolLayers N (N + T) Ws.supp τ' lg u, fun gs hgs =>
    ⟨isLayer_poolLayers h0' h1' h2' hlg gs hgs, card_supp_poolLayers gs hgs⟩, fun gs hgs =>
    ⟨isLayer_coolLayers h0' h1' h2' hlg gs hgs, card_supp_coolLayers hlg hk1 hk gs hgs⟩,
    fun σ hσ hσ1 => ?_⟩
  -- the registers as the environment of the wires
  let c : (W → RegEnv N L) ≃ (PoolQ W N L → ZMod 2) := (Equiv.curry W _ (ZMod 2)).symm
  set env : Matrix (W → RegEnv N L) (W → RegEnv N L) ℂ := σ.submatrix c c with henv
  have henv0 : env.PosSemidef := hσ.submatrix _
  have henv1 : env.trace = 1 := by
    rw [← hσ1, trace, trace]
    exact c.sum_comp fun x => σ x x
  let F := segFam N (N + T) Ws.supp τ' lg u K
  let G : Fin (n + 2) → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2) := fun j =>
    ((KrausFamily.single (lg j).mat).comp (R j)).comp
      (seqFam (regFams N (N + T) Ws.supp τ' lg u K j))
  have hls : ∀ j, (lg j).supp ⊆ blockQ (Ws.supp j) := fun j => by
    rw [hlg]
    exact useSites_subset_blockQ _ _
  have hseg : ∀ j i, ((seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).op i).IsSupportedOn
      (blockQ (Ws.supp j)) := fun j i => (regFams_supported j i).mono inter_subset_right
  have hGT : ∀ j, (G j).IsTP := fun j =>
    ((isTP_single (gate_isometry (lg j))).comp (hRT j)).comp (regFams_isTP hK j)
  have key := Ws.sum_abs_chanOut_sub_le henv0 henv1 (T := fun j => onBlocks (F j))
    (G := fun j => onBlocks (G j)) (fun j => onBlocks_isTP ((gateNoise_isTP hK (lg j)).comp
      (regFams_isTP hK j))) (fun j => onBlocks_isTP (hGT j))
    (fun j i => isBlockLocal_of_blockQ (((gateNoise_supported (lg j) i.1).mono (hls j)).mul
      (hseg j i.2)))
    (fun j i => isBlockLocal_of_blockQ ((((lg j).isSupportedOn.mono (hls j)).mul
      (hRs j i.1.2)).mul (hseg j i.2)))
    (fun j => cohIdealOn_comp (hRi j) fun i => (regFams_supported j i).mono inter_subset_left)
    (ρ := ρ) (fun j => ?_) hκ hκ1
  · refine le_of_eq_of_le (sum_congr rfl fun o _ => ?_) key
    refine congrArg (fun x => |x - τ₀ o|) ?_
    -- the state at the end
    set Y := (noisyRun K ((coolLayers N (N + T) Ws.supp τ' lg u).map layerMat)).map (withPool
      (vecMulVec Ws.input (star Ws.input))
        ((noisyRun K ((poolLayers N (N + T) Ws.supp τ' u).map layerMat)).map σ)) with hY
    have h4 : Ws.circuit.shadow.chanState env (fun j => onBlocks (F j)) =
        Y.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm := by
      have h5 := prod_onBlocks (vecMulVec Ws.input (star Ws.input) ⊗ₖ env)
        ((List.finRange (n + 2)).map fun i : Fin (n + 2) => F i.rev)
      rw [List.map_map, List.map_map] at h5
      have h6 := LinearMap.congr_fun (map_noisyRun_cooling (u := u) h0' h1' h2' hlg hT h3' K)
        (withPool (vecMulVec Ws.input (star Ws.input)) σ)
      rw [LinearMap.comp_apply, map_placeFam_withPool, List.ofFn_eq_map, ← hY] at h6
      rw [StripCircuit.chanState, List.ofFn_eq_map, h6]
      exact h5
    rw [StripCircuit.chanOut, h4]
    change ∑ x : CoolQ W N L → ZMod 2 with _, _ = ∑ x : W → F2 with _, _
    rw [sum_filter, sum_filter, ← (coolEquiv W N L).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Ws.read x = o
    · rw [ite_eq_left (show Ws.circuit.shadow.read x = o from hx)]
      exact sum_congr rfl fun r _ => ite_eq_left hx
    · rw [ite_eq_right (show ¬Ws.circuit.shadow.read x = o from hx)]
      exact sum_eq_zero fun r _ => ite_eq_right hx
  · refine (diamondNorm_onBlocks_sub_le _ _).trans (le_trans ?_ (hρ j))
    set Q := (seqFam (regFams N (N + T) Ws.supp τ' lg u K j)).map with hQ
    have h4 : (F j).map - (G j).map =
        ((gateNoise K (lg j)).map - (KrausFamily.single (lg j).mat).map) ∘ₗ Q +
          (KrausFamily.single (lg j).mat).map ∘ₗ (Q - (R j).map ∘ₗ Q) := by
      have h5 : (F j).map = (gateNoise K (lg j)).map ∘ₗ Q :=
        LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
      have h6 : (G j).map = (KrausFamily.single (lg j).mat).map ∘ₗ (R j).map ∘ₗ Q :=
        LinearMap.ext fun X => (KrausFamily.map_comp _ _ _).trans (KrausFamily.map_comp _ _ _)
      rw [h5, h6, LinearMap.sub_comp, LinearMap.comp_sub]
      abel
    rw [h4]
    have hQ1 : diamondNorm Q ≤ 1 := diamondNorm_map_le_one (regFams_isTP hK j)
    refine (diamondNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_right (diamondNorm_nonneg _)
        hQ1)).trans ((diamondNorm_gateNoise_sub_le hK _).trans ?_)
      rw [hlg, card_useSites]
      push_cast
      exact mul_le_mul_of_nonneg_left hδ (by positivity)
    · exact ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_left (diamondNorm_nonneg _)
        (diamondNorm_map_le_one (isTP_single (gate_isometry (lg j)))))).trans (hR j lg)

end HilbertMB
