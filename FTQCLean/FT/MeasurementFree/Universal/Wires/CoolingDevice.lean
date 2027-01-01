/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.CoolingPool
import FTQCLean.FT.MeasurementFree.Universal.Wires.ChannelNoise
import FTQCLean.FT.MeasurementFree.Universal.Wires.CoolingGate
import FTQCLean.FT.MeasurementFree.Universal.Wires.InitialState

/-!
# A circuit without measurement on a pool of cooled registers (Section 15.4.3)

Gottesman, Section 15.4.3: with only unitary gates and a non-unital noise, the ancillas come from a
pool in which used ancillas wait and are cooled again. This file runs a circuit without measurement
on the pool of `FTQCLean.FT.Noise.FreshAncillas.CoolingSchedule`, with the gates of
`FTQCLean.FT.MeasurementFree.Universal.Wires.CoolingGate`. All qubits, the wires and the registers,
are in an arbitrary joint state at the beginning, and the measurements at the end are noisy. The
bound is also proved for registers that go through given channels before the circuit begins
(`HilbertMB.WSpec.exists_poolCircuit`), which includes ancillas that are prepared at the beginning.

For every location the channel of the pool circuit, with the noise on the wires of the location, on
its registers and in the cycles of these registers, is compared with a channel that acts as the
location without fault on the wires. The noise of a location is thus a channel on its wires and
their registers, and the registers are the environment that later locations on the same wires see.
So the errors are not independent, and the bound is the one of Section 15.8.3 for noise with a
coherent environment (`HilbertMB.WSpec.sum_abs_chanOut_sub_le`). The noise of a measurement is part
of the noise of the last location on the wire.

## Main statements

* `NonUnitalQubit.exists_map_regFams`: the register at the disposal of an erasing location has just
  gone through a cycle.
* `NonUnitalQubit.map_noisyRun_readout`: the noise of the final measurements as noise of the last
  locations.
* `HilbertMB.WSpec.exists_poolCircuit`: the outcome distribution of the circuit on registers that
  go through given channels before it begins.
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

variable {W : Type} [Fintype W] [DecidableEq W] {N L m T : ℕ} {S : Fin m → Finset W}
  {τ : Fin m → ℕ} {lg : Fin m → BravyiKoenig.Gate (CoolQ W N L)}
  {u : W → Fin (N + 1) → ℕ → Matrix.unitaryGroup (Bits L) ℂ}
  {K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)}

theorem mem_regFams {j : Fin m} {F : KrausFamily (CoolQ W N L → ZMod 2) _}
    (h : F ∈ regFams T S τ lg u K j) : ∃ v ∈ S j, ∃ p t, F = gateNoise K (regGate u v p t) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨v, hv, p, t, -, -, -, rfl⟩ := mem_regSeg.1 he
  exact ⟨v, hv, p, t, rfl⟩

/-- The steps of the registers act on the registers of the wires of the location. -/
theorem regFams_supported (j : Fin m) (i : (seqFam (regFams T S τ lg u K j)).Index) :
    ((seqFam (regFams T S τ lg u K j)).op i).IsSupportedOn
      ((regQ W N L ∩ blockQ (S j) : Finset (CoolQ W N L))) :=
  seqFam_forall (p := fun M => M.IsSupportedOn (regQ W N L ∩ blockQ (S j)))
    (isSupportedOn_one _) (fun _ _ hA hB => hA.mul hB) (fun F hF i => by
      obtain ⟨v, hv, p, t, rfl⟩ := mem_regFams hF
      refine (gateNoise_supported _ i).mono fun x hx => ?_
      obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
      exact mem_inter.2 ⟨inr_mem_regQ _, inr_mem_blockQ.2 hv⟩) i

theorem regFams_isTP (hK : ∀ q, (K q).IsTP) (j : Fin m) : (seqFam (regFams T S τ lg u K j)).IsTP :=
  seqFam_isTP fun F hF => by
    obtain ⟨v, -, p, t, rfl⟩ := mem_regFams hF
    exact gateNoise_isTP hK _

theorem useSites_subset_blockQ (A : Finset W) (t : ℕ) :
    (useSites A t : Finset (CoolQ W N L)) ⊆ blockQ A := by
  rintro (w | y) hx
  · exact inl_mem_blockQ.2 (inl_mem_useSites.1 hx)
  · exact inr_mem_blockQ.2 (inr_mem_useSites.1 hx).1

/-- **The register at the disposal of an erasing location has just gone through a cycle.** -/
theorem exists_map_regFams {j : Fin m} {q : W} (hS : S j = {q}) (hN : N ≤ τ j)
    (hT : τ j < T) :
    ∃ Fs : List (KrausFamily (CoolQ W N L → ZMod 2) _),
      (seqFam (regFams T S τ lg u K j)).map =
        (placeFam (regEmb q (phase N (τ j)))
          (noisyRun (fun c => K (regEmb q (phase N (τ j)) c))
            ((List.range N).map fun i => (u q (phase N (τ j)) i).val))).map ∘ₗ (seqFam Fs).map ∧
      ∀ F ∈ Fs, F ∈ regFams T S τ lg u K j := by
  obtain ⟨l₀, hl₀⟩ := runTimes_phase hN hT
  let l : List (CoolE W N m) := (l₀.map fun t => Sum.inr (q, phase N (τ j), t)) ++
    ((List.finRange (N + 1)).filter fun p => decide (p ≠ phase N (τ j))).flatMap fun p =>
      (S j).toList.flatMap fun v => (runTimes N T p (τ j)).map fun t => Sum.inr (v, p, t)
  have h1 : regSeg T S τ j = ((List.range N).map fun i =>
      (Sum.inr (q, phase N (τ j), τ j - N + i) : CoolE W N m)).reverse ++ l := by
    rw [regSeg, List.flatMap_cons, ← List.append_assoc]
    refine congrArg (· ++ _) ?_
    rw [hS, toList_singleton, List.flatMap_singleton, hl₀, List.map_append, List.map_reverse,
      List.map_map]
    rfl
  refine ⟨l.map fun e => gateNoise K (elGate lg u e), ?_, fun F hF => ?_⟩
  · have h2 : ((List.range N).map fun i => (u q (phase N (τ j)) i).val) =
        ((List.range N).map (u q (phase N (τ j)))).map fun U => U.val := by rw [List.map_map]; rfl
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
    change (gateNoise K (placeGate _ (u q (phase N (τ j))
      ((τ j - N + i + (N - (phase N (τ j) : ℕ))) % (N + 1))))).map = _
    rw [h3]
    rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hF
    exact List.mem_map.2 ⟨e, h1 ▸ List.mem_append_right _ he, rfl⟩

/-! ### The final measurements -/

/-- A location with the steps of the registers acts on its wires and their registers. -/
theorem segFam_supported (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) (j : Fin m)
    (i : (segFam T S τ lg u K j).Index) :
    ((segFam T S τ lg u K j).op i).IsSupportedOn (blockQ (S j)) :=
  ((gateNoise_supported (lg j) i.1).mono ((hlg j).subset.trans (useSites_subset_blockQ _ _))).mul
    ((regFams_supported j i.2).mono inter_subset_right)

variable (T S τ) in
/-- The wires whose last location is `j`: those of the locations of the last time step. -/
def lastOn (j : Fin m) : Finset W :=
  if τ j + 1 = T then S j else ∅

omit [Fintype W] [DecidableEq W] in
theorem lastOn_subset (j : Fin m) : lastOn T S τ j ⊆ S j := by
  rw [lastOn]
  split_ifs
  exacts [subset_rfl, empty_subset _]

/-- **The noise of the final measurements is part of the noise of the last locations of the wires**:
the circuit in time steps followed by the noise `M q` on every wire `q` is the product of the
channels of its locations, those of the last time step followed by this noise on their wires. -/
theorem map_noisyRun_readout (hT : 0 < T) (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ S j ∧ τ j = s)
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j))
    (K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2))
    (M : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)) :
    ((noiseOn M (wireQ univ)).map : Module.End ℂ (QubitOp (CoolQ W N L))) *
        (noisyRun K ((coolLayers T S τ lg u).map layerMat)).map =
      (List.ofFn fun i : Fin m => (((noiseOn M (wireQ (lastOn T S τ i.rev))).comp
        (segFam T S τ lg u K i.rev)).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod := by
  have hlast : ∀ j i w, w ∈ lastOn T S τ j → j < i → w ∉ S i := by
    intro j i w hw hji hw'
    have h4 : τ j + 1 = T := by
      by_contra h
      simp [lastOn, h] at hw
    have h5 := h2 j i w hji (lastOn_subset j hw) hw'
    have h6 := h1 i
    omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (lastOn T S τ i) (lastOn T S τ j) := by
    intro i j hij
    refine disjoint_left.2 fun w hw hw' => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlast i j w hw h (lastOn_subset j hw')
    · exact hlast j i w hw' h (lastOn_subset i hw)
  have huniv : univ.biUnion (lastOn T S τ) = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨j, hj, hjT⟩ := h3 w (T - 1) (by omega)
    refine mem_biUnion.2 ⟨j, mem_univ _, ?_⟩
    rwa [lastOn, ite_eq_left (by omega)]
  have h6 : (fun i : Fin m => (((noiseOn M (wireQ (lastOn T S τ i.rev))).comp
      (segFam T S τ lg u K i.rev)).map : Module.End ℂ (QubitOp (CoolQ W N L)))) =
        fun i => ((noiseOn M (wireQ (lastOn T S τ i.rev))).map :
          Module.End ℂ (QubitOp (CoolQ W N L))) * (segFam T S τ lg u K i.rev).map :=
    funext fun i => LinearMap.ext fun X => KrausFamily.map_comp _ _ X
  rw [h6, List.prod_ofFn_rev_mul
    (fun j => ((noiseOn M (wireQ (lastOn T S τ j))).map : Module.End ℂ (QubitOp (CoolQ W N L))))
    (fun j => (segFam T S τ lg u K j).map) fun i j hij => ?_, List.prod_ofFn_rev_biUnion
      (f := fun A => ((noiseOn M (wireQ A)).map : Module.End ℂ (QubitOp (CoolQ W N L))))
      (noiseOn_empty M) (fun A A' h => ?_) _ hdisj, huniv, map_noisyRun_cooling h1 h2 hlg h3 K]
  · refine (noiseOn_union M (disjoint_left.2 fun x hx hx' => ?_)).symm.trans
      (congrArg (fun S => (noiseOn M S).map) (map_union A A').symm)
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact disjoint_left.1 h hw (inl_mem_wireQ.1 hx')
  · refine map_commute_of_disjoint (segFam_supported hlg i) (noiseOn_supported M _)
      (disjoint_left.2 fun x hx hx' => ?_)
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx'
    exact hlast j i w hw hij (inl_mem_blockQ.1 hx)

/-- **The outcome of the circuit in time steps as a product of the channels of its locations**, if
the registers go through channels `P j` before the circuit begins: a channel `P i` that commutes
with the steps before the location `i` acts just before this location. -/
theorem map_noisyRun_prod (hT : 0 < T) (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ S j ∧ τ j = s)
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j))
    (K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2))
    (M : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2))
    {P : Fin m → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)}
    (hPs : ∀ j i, ((P j).op i).IsSupportedOn (regQ W N L ∩ blockQ (S j)))
    (hPc : ∀ i j, j < i →
      Commute ((P i).map : Module.End ℂ (QubitOp (CoolQ W N L))) (segFam T S τ lg u K j).map)
    (σ : QubitOp (CoolQ W N L)) :
    (List.ofFn fun i : Fin m => ((((noiseOn M (wireQ (lastOn T S τ i.rev))).comp
      (segFam T S τ lg u K i.rev)).comp (P i.rev)).map :
        Module.End ℂ (QubitOp (CoolQ W N L)))).prod σ =
      (noiseOn M (wireQ univ)).map ((noisyRun K ((coolLayers T S τ lg u).map layerMat)).map
        ((List.ofFn fun i : Fin m =>
          ((P i.rev).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod σ)) := by
  have h5 : (fun i : Fin m => ((((noiseOn M (wireQ (lastOn T S τ i.rev))).comp
      (segFam T S τ lg u K i.rev)).comp (P i.rev)).map : Module.End ℂ (QubitOp (CoolQ W N L)))) =
      fun i => (((noiseOn M (wireQ (lastOn T S τ i.rev))).comp (segFam T S τ lg u K i.rev)).map :
        Module.End ℂ (QubitOp (CoolQ W N L))) * (P i.rev).map :=
    funext fun i => LinearMap.ext fun X => KrausFamily.map_comp _ _ X
  rw [h5, List.prod_ofFn_rev_mul
    (fun j => (((noiseOn M (wireQ (lastOn T S τ j))).comp (segFam T S τ lg u K j)).map :
      Module.End ℂ (QubitOp (CoolQ W N L)))) (fun j => (P j).map) fun i j hij => ?_,
    ← map_noisyRun_readout hT h1 h2 h3 hlg K M]
  · rfl
  · have h6 : (((noiseOn M (wireQ (lastOn T S τ j))).comp (segFam T S τ lg u K j)).map :
        Module.End ℂ (QubitOp (CoolQ W N L))) =
          (noiseOn M (wireQ (lastOn T S τ j))).map * (segFam T S τ lg u K j).map :=
      LinearMap.ext fun X => KrausFamily.map_comp _ _ X
    rw [h6]
    refine Commute.mul_right (map_commute_of_disjoint (hPs i) (noiseOn_supported M _)
      (disjoint_left.2 fun x hx hx' => ?_)) (hPc i j hij)
    obtain ⟨w, -, rfl⟩ := mem_map.1 hx'
    exact inl_notMem_regQ w (mem_inter.1 hx).1

/-- **The errors of successive channels add up**: in the product of the channels `P`, `F`, `G`, `A`
the channel `A` is close to the identity, `G` is close to `U`, and `F` after `P` is not changed much
by `R`. -/
theorem diamondNorm_comp_sub_comp_le {X : Type} [Fintype X] [DecidableEq X]
    {A G F P R U : KrausFamily X X} (hG : G.IsTP) (hF : F.IsTP) (hP : P.IsTP) (hU : U.IsTP) :
    diamondNorm (((A.comp (G.comp F)).comp P).map - ((U.comp R).comp (F.comp P)).map) ≤
      diamondNorm (A.map - LinearMap.id) + (diamondNorm (G.map - U.map) +
        diamondNorm (F.map ∘ₗ P.map - R.map ∘ₗ F.map ∘ₗ P.map)) := by
  have hc : ∀ K L : KrausFamily X X, (K.comp L).map = K.map ∘ₗ L.map := fun K L =>
    LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
  have h4 : ((A.comp (G.comp F)).comp P).map - ((U.comp R).comp (F.comp P)).map =
      (A.map - LinearMap.id) ∘ₗ ((G.comp F).comp P).map +
        ((G.map - U.map) ∘ₗ (F.comp P).map +
          U.map ∘ₗ (F.map ∘ₗ P.map - R.map ∘ₗ F.map ∘ₗ P.map)) := by
    simp only [hc, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_assoc]
    abel
  rw [h4]
  exact (diamondNorm_add_le _ _).trans (add_le_add ((diamondNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (diamondNorm_nonneg _) (diamondNorm_map_le_one ((hG.comp hF).comp hP))))
    ((diamondNorm_add_le _ _).trans (add_le_add ((diamondNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (diamondNorm_nonneg _) (diamondNorm_map_le_one (hF.comp hP))))
      ((diamondNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (diamondNorm_nonneg _) (diamondNorm_map_le_one hU))))))

/-- **The fault of a location with its registers**: the noise of the measurements, the noise of the
gate and of its registers, and the error `η` of the registers after the channel `P`. -/
theorem diamondNorm_segFam_sub_le (hK : ∀ q, (K q).IsTP)
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) {δ η : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ q, diamondNorm ((K q).map - LinearMap.id) ≤ δ)
    {M : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)} (hM : ∀ q, (M q).IsTP)
    (hMδ : ∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) (j : Fin m)
    {P R : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)} (hP : P.IsTP)
    (hR : diamondNorm ((seqFam (regFams T S τ lg u K j)).map ∘ₗ P.map -
      R.map ∘ₗ (seqFam (regFams T S τ lg u K j)).map ∘ₗ P.map) ≤ η) :
    diamondNorm ((((noiseOn M (wireQ (lastOn T S τ j))).comp (segFam T S τ lg u K j)).comp P).map -
      (((KrausFamily.single (lg j).mat).comp R).comp
        ((seqFam (regFams T S τ lg u K j)).comp P)).map) ≤ (S j).card * ((2 + 3 ^ L) * δ) + η := by
  have b1 : diamondNorm ((noiseOn M (wireQ (lastOn T S τ j))).map - LinearMap.id) ≤
      (S j).card * δ := by
    refine (diamondNorm_noiseOn_sub_id_le hM fun q _ => hMδ q).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hδ0
    rw [wireQ, card_map]
    exact_mod_cast card_le_card (lastOn_subset j)
  have b2 : diamondNorm ((gateNoise K (lg j)).map - (KrausFamily.single (lg j).mat).map) ≤
      (S j).card * (1 + 3 ^ L) * δ := by
    refine (diamondNorm_gateNoise_sub_le hK hδ _).trans_eq ?_
    rw [hlg, card_useSites]
    push_cast
    rfl
  exact ((diamondNorm_comp_sub_comp_le (gateNoise_isTP hK (lg j)) (regFams_isTP hK j) hP
    (isTP_single (gate_isometry (lg j)))).trans (add_le_add b1 (add_le_add b2 hR))).trans_eq
      (by ring)

end Device

end NonUnitalQubit

namespace HilbertMB

open HilbertStrip NonUnitalQubit

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **A circuit without measurement on the wires and the registers** (Gottesman, Section 15.4.3 with
Section 15.8.3). Let the locations of a circuit without measurement have time steps `τ j < T` such
that every wire is in exactly one location in every time step, in the order of the locations, and
let every location be a unitary gate or erase its wire. Let the fault paths that change the outcome
distribution `τ₀`, with any faults at an initial set `I` of locations, have the cost `κ < 1` at
rates of at least `(2 + 3^L) δ + η` for every wire of a location outside `I`.

Then there are `T` layers `Ls` of gates on the wires and the registers, of a size that does not
depend on the length of the circuit, with the following property. Let the noise `K q` of every qubit
`q` be a channel within `δ` of the identity. Let the registers of the wires of every location `j` go
through a channel `P j` before the circuit begins, which commutes with the steps before `j`, and let
the root of the register at the disposal of an erasing location be within `η` of `|0⟩` when it is
used. Then all qubits, in any joint state `σ` before the channels `P j`, run through the layers
`Ls`, and the wires are read. If the noise `K q` acts on every qubit `q` after every layer, and the
measurement of every wire `q` is an ideal measurement after a channel `M q` within `δ` of the
identity, the outcome distribution is within `κ` of `τ₀`. -/
theorem WSpec.exists_poolCircuit (Ws : WSpec W n Out) {N L T : ℕ} {τ : Fin (n + 2) → ℕ}
    (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ Ws.supp j ∧ τ j = s)
    (hloc : ∀ j, IsUnitaryLoc (Ws.kind j) ∨ IsEraseLoc (Ws.kind j)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, (Ws.supp j).card ≤ k)
    (u : W → Fin (N + 1) → ℕ → Matrix.unitaryGroup (Bits L) ℂ) {δ η : ℝ} (hδ0 : 0 ≤ δ)
    (hη0 : 0 ≤ η) {I : Finset (Fin (n + 2))} (hI : Ws.IsInitial I) {ρ : Fin (n + 2) → ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ j) (hρ : ∀ j ∉ I, (Ws.supp j).card * ((2 + 3 ^ L) * δ + η) ≤ ρ j)
    {τ₀ : Out → ℝ} {κ : ℝ} (hκ : CohClose Ws.noisy I τ₀ ρ κ) (hκ1 : κ < 1) :
    ∃ lg : Fin (n + 2) → BravyiKoenig.Gate (CoolQ W N L),
      (∀ j, (lg j).supp = useSites (Ws.supp j) (τ j)) ∧
      (∀ gs ∈ coolLayers T Ws.supp τ lg u, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ k * (1 + 3 ^ L)) ∧
      ∀ K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (K q).IsTP) →
        (∀ q, diamondNorm ((K q).map - LinearMap.id) ≤ δ) →
      ∀ P : Fin (n + 2) → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2),
        (∀ j, (P j).IsTP) →
        (∀ j i, ((P j).op i).IsSupportedOn (regQ W N L ∩ blockQ (Ws.supp j))) →
        (∀ i j, j < i → Commute ((P i).map : Module.End ℂ (QubitOp (CoolQ W N L)))
          (segFam T Ws.supp τ lg u K j).map) →
        (∀ j q, ¬IsUnitaryLoc (Ws.kind j) → Ws.supp j = {q} →
          diamondNorm ((seqFam (regFams T Ws.supp τ lg u K j)).map ∘ₗ (P j).map -
            (placeFam (regEmb q (phase N (τ j))) (resetRoot L)).map ∘ₗ
              (seqFam (regFams T Ws.supp τ lg u K j)).map ∘ₗ (P j).map) ≤ η) →
        ∀ M : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (M q).IsTP) →
          (∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) →
          ∀ σ : QubitOp (CoolQ W N L), σ.PosSemidef → σ.trace = 1 →
            ∑ o, |poolOut Ws.read ((noiseOn M (wireQ univ)).map
              ((noisyRun K ((coolLayers T Ws.supp τ lg u).map layerMat)).map
                ((List.ofFn fun i : Fin (n + 2) =>
                  ((P i.rev).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod σ))) o - τ₀ o| ≤ κ :=
                    by
  classical
  -- the gates, and what happens to the register before the gate of a location without fault
  have hg : ∀ j, ∃ (g : BravyiKoenig.Gate (CoolQ W N L))
      (R : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)),
      g.supp = useSites (Ws.supp j) (τ j) ∧ R.IsTP ∧
      (∀ i, (R.op i).IsSupportedOn (blockQ (Ws.supp j))) ∧
      KFam.CohIdealOn (Ws.kind j).fam (onBlocks ((KrausFamily.single g.mat).comp R)) ∧
      (R = KrausFamily.single 1 ∨ ¬IsUnitaryLoc (Ws.kind j) ∧ ∃ q, Ws.supp j = {q} ∧
        R = placeFam (regEmb q (phase N (τ j))) (resetRoot L)) := by
    intro j
    by_cases h : IsUnitaryLoc (Ws.kind j)
    · obtain ⟨g, hg, hi⟩ := h.exists_gate (N := N) (L := L) (τ j)
      refine ⟨g, KrausFamily.single 1, hg, isTP_single (by rw [conjTranspose_one,
        Matrix.one_mul]), fun _ => isSupportedOn_one _, fun i => ?_, Or.inl rfl⟩
      obtain ⟨A, hA⟩ := hi i.1
      exact ⟨A, (congrArg (fun M : QubitOp (CoolQ W N L) => M.submatrix (coolEquiv W N L).symm
        (coolEquiv W N L).symm) (Matrix.mul_one g.mat)).trans hA⟩
    · obtain ⟨g, q, hq, hg, hi⟩ := ((hloc j).resolve_left h).exists_gate (N := N) (L := L) (τ j)
      have hq' : Ws.supp j = {q} := hq
      refine ⟨g, placeFam (regEmb q (phase N (τ j))) (resetRoot L), hg,
        placeFam_isTP _ resetRoot_isTP, fun i =>
          (placeFam_supported (regEmb q (phase N (τ j))) (resetRoot L) i).mono fun x hx => ?_,
        hi, Or.inr ⟨h, q, hq', rfl⟩⟩
      obtain ⟨c, rfl⟩ := mem_map_regEmb.1 hx
      exact inr_mem_blockQ.2 (hq' ▸ mem_singleton_self q)
  choose lg R hlg hRT hRs hRi hR using hg
  refine ⟨lg, hlg, fun gs hgs => ⟨isLayer_coolLayers h1 h2 hlg gs hgs,
    card_supp_coolLayers hlg hk1 hk gs hgs⟩,
    fun K hK hδ P hPT hPs hPc hP M hM hMδ σ hσ hσ1 => ?_⟩
  let F₀ := segFam T Ws.supp τ lg u K
  -- the steps of the registers after the channels `P j`
  let Q : Fin (n + 2) → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2) := fun j =>
    (seqFam (regFams T Ws.supp τ lg u K j)).comp (P j)
  -- the noise of the measurements is part of the noise of the locations of the last time step
  let F : Fin (n + 2) → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2) := fun j =>
    ((noiseOn M (wireQ (lastOn T Ws.supp τ j))).comp (F₀ j)).comp (P j)
  let G : Fin (n + 2) → KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2) := fun j =>
    ((KrausFamily.single (lg j).mat).comp (R j)).comp (Q j)
  have hls : ∀ j, (lg j).supp ⊆ blockQ (Ws.supp j) := fun j => by
    rw [hlg]
    exact useSites_subset_blockQ _ _
  have hAl : ∀ j, (wireQ (lastOn T Ws.supp τ j) : Finset (CoolQ W N L)) ⊆ blockQ (Ws.supp j) := by
    intro j x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact inl_mem_blockQ.2 (lastOn_subset j hw)
  have hQs : ∀ j i, ((Q j).op i).IsSupportedOn (regQ W N L ∩ blockQ (Ws.supp j)) := fun j i =>
    (regFams_supported j i.1).mul (hPs j i.2)
  have hGT : ∀ j, (G j).IsTP := fun j => ((isTP_single (gate_isometry (lg j))).comp (hRT j)).comp
    ((regFams_isTP hK j).comp (hPT j))
  have hσ' : (σ.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm).trace = 1 := by
    rw [← hσ1, trace, trace]
    exact (coolEquiv W N L).symm.sum_comp fun x => σ x x
  have hF : ∀ j, (F j).IsTP := fun j => ((noiseOn_isTP hM _).comp
    ((gateNoise_isTP hK (lg j)).comp (regFams_isTP hK j))).comp (hPT j)
  have hFl : ∀ j i, IsBlockLocal ((onBlocks (F j)).op i) (Ws.supp j) := fun j i =>
    isBlockLocal_of_blockQ ((((noiseOn_supported M _ i.1.1).mono (hAl j)).mul
      (segFam_supported hlg j i.1.2)).mul ((hPs j i.2).mono inter_subset_right))
  have key := Ws.sum_abs_chanOut_sub_le hI (hσ.submatrix (coolEquiv W N L).symm) hσ'
    (T := fun j => onBlocks (F j))
    (G := I.piecewise (fun j => onBlocks (F j)) fun j => onBlocks (G j))
    (fun j => onBlocks_isTP (hF j)) (fun j => ?_) hFl (fun j => ?_) (fun j hj => ?_)
    (ρ := ρ) (fun j => ?_) hκ hκ1
  · refine le_of_eq_of_le (sum_congr rfl fun o _ => ?_) key
    refine congrArg (fun x => |x - τ₀ o|) ?_
    -- the state at the end
    set Y := (noiseOn M (wireQ univ)).map
      ((noisyRun K ((coolLayers T Ws.supp τ lg u).map layerMat)).map
        ((List.ofFn fun i : Fin (n + 2) =>
          ((P i.rev).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod σ))
    have hprod : (List.ofFn fun i : Fin (n + 2) =>
        ((F i.rev).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod σ = Y :=
      map_noisyRun_prod ((Nat.zero_le _).trans_lt (h1 0)) h1 h2 h3 hlg K M hPs hPc σ
    have h4 : StripCircuit.chanState (σ.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm)
        (fun j => onBlocks (F j)) =
          Y.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm := by
      have h5 := prod_onBlocks (σ.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm)
        (List.ofFn fun i : Fin (n + 2) => F i.rev)
      rw [List.map_ofFn, List.map_ofFn, submatrix_submatrix, Equiv.symm_comp_self,
        submatrix_id_id] at h5
      exact h5.trans (congrArg (fun Z : QubitOp (CoolQ W N L) => Z.submatrix (coolEquiv W N L).symm
        (coolEquiv W N L).symm) hprod)
    rw [StripCircuit.chanOut, h4]
    change ∑ x : CoolQ W N L → ZMod 2 with _, _ = ∑ x : W → F2 with _, _
    rw [sum_filter, sum_filter, ← (coolEquiv W N L).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Ws.read x = o
    · rw [ite_eq_left (show Ws.circuit.shadow.read x = o from hx)]
      exact sum_congr rfl fun r _ => ite_eq_left hx
    · rw [ite_eq_right (show ¬Ws.circuit.shadow.read x = o from hx)]
      exact sum_eq_zero fun r _ => ite_eq_right hx
  · by_cases hj : j ∈ I
    · rw [piecewise_eq_of_mem _ _ _ hj]
      exact onBlocks_isTP (hF j)
    · rw [piecewise_eq_of_notMem _ _ _ hj]
      exact onBlocks_isTP (hGT j)
  · by_cases hj : j ∈ I
    · rw [piecewise_eq_of_mem _ _ _ hj]
      exact hFl j
    · rw [piecewise_eq_of_notMem _ _ _ hj]
      exact fun i => isBlockLocal_of_blockQ ((((lg j).isSupportedOn.mono (hls j)).mul
        (hRs j i.1.2)).mul ((hQs j i.2).mono inter_subset_right))
  · rw [piecewise_eq_of_notMem _ _ _ hj]
    exact cohIdealOn_comp (hRi j) fun i => (hQs j i).mono inter_subset_left
  · by_cases hj : j ∈ I
    · rw [piecewise_eq_of_mem _ _ _ hj, sub_self, diamondNorm_zero]
      exact hρ0 j
    rw [piecewise_eq_of_notMem _ _ _ hj]
    refine (diamondNorm_onBlocks_sub_le _ _).trans (le_trans ?_ (hρ j hj))
    refine (diamondNorm_segFam_sub_le hK hlg hδ0 hδ hM hMδ j (hPT j) (R := R j)
      (η := (Ws.supp j).card * η) ?_).trans_eq (by ring)
    rcases hR j with h | ⟨h, q, hq, hRq⟩
    · rw [h, map_single_one, LinearMap.id_comp, sub_self, diamondNorm_zero]
      positivity
    · rw [hRq]
      refine (hP j q h hq).trans_eq ?_
      rw [hq, card_singleton, Nat.cast_one, one_mul]

/-- **A circuit without measurement on a pool of cooled registers** (Gottesman, Section 15.4.3 with
Section 15.8.3): in the circuit of `HilbertMB.WSpec.exists_poolCircuit`, let every location that
erases a wire be in a time step from `N` on, and let the cycle `u v p 0, …, u v p (N - 1)` of the
register `p` of the wire `v` be within `η` of the cycle followed by a reset of the root. Then the
outcome distribution is within `κ` of `τ₀` for every joint initial state `σ` of all qubits. -/
theorem WSpec.exists_coolCircuit (Ws : WSpec W n Out) {N L T : ℕ}
    {K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)} (hK : ∀ q, (K q).IsTP) {τ : Fin (n + 2) → ℕ}
    (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ Ws.supp j ∧ τ j = s)
    (hloc : ∀ j, IsUnitaryLoc (Ws.kind j) ∨ IsEraseLoc (Ws.kind j) ∧ N ≤ τ j) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, (Ws.supp j).card ≤ k)
    (u : W → Fin (N + 1) → ℕ → Matrix.unitaryGroup (Bits L) ℂ) {δ η : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ q, diamondNorm ((K q).map - LinearMap.id) ≤ δ) (hη0 : 0 ≤ η)
    (hη : ∀ v p, diamondNorm
      ((noisyRun (fun c => K (regEmb v p c)) ((List.range N).map fun i => (u v p i).val)).map -
        (resetRoot L).map ∘ₗ (noisyRun (fun c => K (regEmb v p c))
          ((List.range N).map fun i => (u v p i).val)).map) ≤ η)
    {I : Finset (Fin (n + 2))} (hI : Ws.IsInitial I) {ρ : Fin (n + 2) → ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ j) (hρ : ∀ j ∉ I, (Ws.supp j).card * ((2 + 3 ^ L) * δ + η) ≤ ρ j)
    {τ₀ : Out → ℝ} {κ : ℝ} (hκ : CohClose Ws.noisy I τ₀ ρ κ) (hκ1 : κ < 1) :
    ∃ Ls : List (List (BravyiKoenig.Gate (CoolQ W N L))), Ls.length = T ∧
      (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ k * (1 + 3 ^ L)) ∧
      ∀ M : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (M q).IsTP) →
        (∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) →
        ∀ σ : QubitOp (CoolQ W N L), σ.PosSemidef → σ.trace = 1 →
          ∑ o, |poolOut Ws.read ((noiseOn M (wireQ univ)).map
            ((noisyRun K (Ls.map layerMat)).map σ)) o - τ₀ o| ≤ κ := by
  have h1' : ((KrausFamily.single (1 : QubitOp (CoolQ W N L))).map : Module.End ℂ _) = 1 :=
    map_single_one
  obtain ⟨lg, -, hLs, h⟩ := Ws.exists_poolCircuit h1 h2 h3
    (fun j => (hloc j).imp_right And.left) hk1 hk u hδ0 hη0 hI hρ0 hρ hκ hκ1
  refine ⟨_, by rw [coolLayers, List.length_map, List.length_range], hLs,
    fun M hM hMδ σ hσ hσ1 => ?_⟩
  have h4 := h K hK hδ (fun _ => KrausFamily.single 1)
    (fun _ => isTP_single (by rw [conjTranspose_one, Matrix.one_mul]))
    (fun _ _ => isSupportedOn_one _) (fun _ _ _ => by rw [h1']; exact Commute.one_left _)
    (fun j q hj hq => ?_) M hM hMδ σ hσ hσ1
  · simp only [h1', List.ofFn_const, List.prod_replicate, one_pow] at h4
    exact h4
  · obtain ⟨Fs, hFs, hmem⟩ := exists_map_regFams (lg := lg) (u := u) (K := K) hq
      ((hloc j).resolve_left hj).2 (h1 j)
    set C := noisyRun (fun c => K (regEmb q (phase N (τ j)) c))
      ((List.range N).map fun i => (u q (phase N (τ j)) i).val)
    have h4 : (seqFam (regFams T Ws.supp τ lg u K j)).map -
        (placeFam (regEmb q (phase N (τ j))) (resetRoot L)).map ∘ₗ
          (seqFam (regFams T Ws.supp τ lg u K j)).map =
        ((placeFam (regEmb q (phase N (τ j))) C).map -
          (placeFam (regEmb q (phase N (τ j))) ((resetRoot L).comp C)).map) ∘ₗ
            (seqFam Fs).map := by
      rw [hFs, map_placeFam_comp, LinearMap.sub_comp, LinearMap.comp_assoc]
    rw [map_single_one, LinearMap.comp_id, h4]
    have h5 : (seqFam Fs).IsTP := seqFam_isTP fun F hF => by
      obtain ⟨v, -, p, t, rfl⟩ := mem_regFams (hmem F hF)
      exact gateNoise_isTP hK _
    refine ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_right (diamondNorm_nonneg _)
      (diamondNorm_map_le_one h5))).trans ((diamondNorm_placeFam_sub_le _ _ _).trans ?_)
    have h6 : ((resetRoot L).comp C).map = (resetRoot L).map ∘ₗ C.map :=
      LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
    rw [h6]
    exact hη q (phase N (τ j))

end HilbertMB
