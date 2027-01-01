/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.BornTV
import FTQCLean.FT.AlgorithmicFT.Decoder.Skeleton

/-!
# Transversal CNOT circuits with correlated faults

Zhou et al., arXiv:2406.17653v2, SI Theorem 10, allow any local stochastic noise on the locations
of the circuit; in a transversal circuit a fault of a two-qubit gate acting on qubit `q` of two
blocks spreads to one qubit of each block (SI Lemma *transversal*). The labelled circuit of
`FT/AlgorithmicFT/CNOT/Born.lean` (`AFT.CNOTCircuit.ops`) has single-qubit faults and pivot readout
errors only. Here its noise model is extended, once for all, by an arbitrary family of **transversal
correlated faults** (`AFT.CNOTCircuit.CorrFaults`): a fault mechanism `g` applies, at the start of
the fault slot `slot g`, a Pauli operator acting on qubit position `qubit g` of the blocks, with
`X` part `xPat g` and `Z` part `zPat g` across the blocks. The faults of the transversal CNOT
gates (`AFT.CNOTCircuit.gateFaults`, `FT/AlgorithmicFT/CNOT/GateFaults.lean`) are such a family.

## Main results

* `AFT.CNOTCircuit.CorrFaults.opsE`: the labelled circuit with the correlated faults inserted.
* `AFT.CNOTCircuit.CorrFaults.sameSkel`: it has the skeleton of `AFT.CNOTCircuit.ops`, so its
  detectors are deterministic for a CSS code (`AFT.CNOTCircuit.CorrFaults.detOKE`, from
  `AFT.CNOTCircuit.detOK` through `AFT.LOp.SameSkel.lmat_mulVec_eq_zero`).
* `AFT.CNOTCircuit.CorrFaults.simEq`: its record flips are those of the original circuit under the
  equivalent configuration of single-qubit faults `AFT.CNOTCircuit.CorrFaults.emb`.
* `AFT.CNOTCircuit.CorrFaults.dist_spread`: the transversal distance property with `t = 1`; the
  data faults of a logical configuration occupy at least `d` qubit positions
  (`AFT.SectorCircuit.dist_le_card_of_dataQubits`), and a correlated fault occupies one.
* `AFT.CNOTCircuit.CorrFaults.degree_le`: adjacency degree at most
  `(r + 2 + r K) · max (max c 3) (2 w c)` when every correlated fault touches at most `w` blocks
  and at most `K` correlated faults of one slot and position touch a given block.
* `AFT.CNOTCircuit.CorrFaults.tvDist_born_le`: Zhou et al.'s SI Theorem 10 for the Born-rule
  output distributions of the circuit with the extended noise model.

**Scope restriction (noise model):** the faults are single-qubit `X` and `Z` errors on every
qubit at every time step, the correlated faults of the family, and readout errors modelled by a
single-qubit error on a pivot qubit of the check before and after its measurement. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

namespace AFT

/-- In `F₂`, a nonzero element is `1`-valued in products: `hammingNorm (H *ᵥ v)` is at most the
sum of the weights of the columns of `H` at the support of `v`. -/
theorem hammingNorm_mulVec_le_sum_col {ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (H : Matrix ρ μ F2) (v : μ → F2) :
    hammingNorm (H *ᵥ v) ≤ ∑ ν ∈ F2.support v, hammingNorm (H.col ν) := by
  classical
  have hsub : (univ.filter fun i => (H *ᵥ v) i ≠ 0) ⊆
      (F2.support v).biUnion fun ν => univ.filter fun i => H i ν ≠ 0 := by
    intro i hi
    have hi' : ∑ ν, H i ν * v ν ≠ 0 := by
      simpa [mulVec, dotProduct] using (mem_filter.1 hi).2
    obtain ⟨ν, -, hν⟩ := exists_ne_zero_of_sum_ne_zero hi'
    exact mem_biUnion.2 ⟨ν, F2.mem_support.2 (right_ne_zero_of_mul hν),
      by simpa using left_ne_zero_of_mul hν⟩
  exact (card_le_card hsub).trans card_biUnion_le

namespace SectorCircuit

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] (S : SectorCircuit β ι κ Lg)

/-- A data fault flips at most `c` detectors, for checks of column weight `≤ c` (Zhou et al.,
arXiv:2406.17653v2, SI §"Decoding graph": a data error at time `u` flips the checks of time `u`
containing its qubit). -/
theorem hammingNorm_col_data_le {c : ℕ} (hcol : S.check.ColWeightLe c)
    (p : Fin (S.T + 2) × β × ι) : hammingNorm (S.recordModel.problem.H.col (.inl p)) ≤ c := by
  obtain ⟨u, cb, q⟩ := p
  have hsub : (univ.filter fun d => S.recordModel.problem.H.col (.inl (u, cb, q)) d ≠ 0) ⊆
      (univ.filter fun j => S.check j q ≠ 0).image fun j => (u, cb, j) := by
    intro d hd
    replace hd : S.recordModel.problem.H d _ ≠ 0 := (Finset.mem_filter.1 hd).2
    rcases S.H_ne_zero_cases d _ hd with ⟨q', hq, he⟩ | ⟨s, -, he⟩ | ⟨s, c', -, -, he⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact Finset.mem_image.2 ⟨d.2.2, by simpa using hq, rfl⟩
    · exact absurd he (by simp)
    · exact absurd he (by simp)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcol q))

end SectorCircuit

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] (C : CNOTCircuit B ι κX κZ LX LZ)

/-- **A family of transversal correlated faults** of a transversal CNOT circuit (Zhou et al.,
arXiv:2406.17653v2, SI Lemma *transversal*: a fault of a transversal gate acts on one qubit
position of the blocks it touches). The mechanism `g` applies, at the start of the fault slot
`slot g` (just after the layer `slot g - 1`), the Pauli operator on the qubits
`(b, qubit g)` with `X` part `xPat g b` and `Z` part `zPat g b`. -/
structure CorrFaults (G : Type*) where
  /-- The fault slot. -/
  slot : G → Fin (C.T + 2)
  /-- The qubit position, the same in every block. -/
  qubit : G → ι
  /-- The `X` part across the blocks. -/
  xPat : G → Fin B → F2
  /-- The `Z` part across the blocks. -/
  zPat : G → Fin B → F2

namespace CorrFaults

variable {C} {G : Type*} [Fintype G] (F : C.CorrFaults G) (π : C.Pivots)

/-- The `X` part of the fault `g` as a block matrix. -/
def xMat (g : G) : Matrix (Fin B) ι F2 := fun b q => if q = F.qubit g then F.xPat g b else 0

/-- The `Z` part of the fault `g` as a block matrix. -/
def zMat (g : G) : Matrix (Fin B) ι F2 := fun b q => if q = F.qubit g then F.zPat g b else 0

/-- The Pauli operator of the fault `g` (phase irrelevant). -/
def pauli (g : G) : Pauli (Fin B × ι) := ofSymp (blockSymp (F.xMat g) (F.zMat g))

/-- The correlated fault locations of slot `n`. -/
noncomputable def extraOps (n : ℕ) : List (LOp (Fin B × ι) (C.PMech ⊕ G) C.Lbl) :=
  LOp.faults ((univ : Finset G).filter fun g => (F.slot g : ℕ) = n).toList
    fun g => (Sum.inr g, F.pauli g)

/-- An operation list of the original circuit, with its mechanisms relabelled into
`C.PMech ⊕ G`. -/
abbrev lift (A : List C.POp) : List (LOp (Fin B × ι) (C.PMech ⊕ G) C.Lbl) :=
  A.map (LOp.mapMech Sum.inl)

/-- Time step `n` of the extended circuit: the correlated faults of slot `n`, then the time step
`n` of the original circuit. -/
noncomputable def stageE (n : ℕ) : List (LOp (Fin B × ι) (C.PMech ⊕ G) C.Lbl) :=
  F.extraOps n ++ lift (C.stage π n)

/-- **The transversal CNOT circuit with the correlated faults** as a labelled stabilizer circuit:
the circuit `AFT.CNOTCircuit.ops` with the correlated faults of slot `n` inserted at the start of
every fault slot `n`. -/
noncomputable def opsE : List (LOp (Fin B × ι) (C.PMech ⊕ G) C.Lbl) :=
  lift C.prep ++ (List.range' 0 (C.T + 1)).flatMap (F.stageE π) ++
    (F.extraOps (C.T + 1) ++ lift (C.slot (C.T + 1))) ++ lift C.final

/-- The single-qubit data faults equivalent to the correlated faults `e`: in the `X` sector,
qubit `q` of block `b` in slot `u` receives `∑ e g · xPat g b` over the faults `g` of slot `u` at
position `q`; similarly in the `Z` sector. -/
def extra (e : G → F2) : C.PMech → F2
  | .inl (.inl p) =>
    ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = p.1 ∧ F.qubit g = p.2.2), e g * F.xPat g p.2.1
  | .inr (.inl p) =>
    ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = p.1 ∧ F.qubit g = p.2.2), e g * F.zPat g p.2.1
  | .inl (.inr _) => 0
  | .inr (.inr _) => 0

/-- **The equivalent configuration of the original mechanisms**: the original faults of `e`
plus the single-qubit data faults of its correlated faults. -/
def emb (e : C.PMech ⊕ G → F2) : C.PMech → F2 :=
  fun μ => e (.inl μ) + F.extra (fun g => e (.inr g)) μ

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem extra_zero : F.extra 0 = 0 := by
  funext μ
  rcases μ with (p | p) | (p | p) <;> simp [extra]

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem emb_zero : F.emb 0 = 0 := by
  funext μ
  simp only [emb, Pi.zero_apply, zero_add]
  exact congrFun F.extra_zero μ

/-! ### Forward propagation -/

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_extraOps (e : C.PMech ⊕ G → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (F.extraOps n) s =
      s + ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = n), e (.inr g) • (F.pauli g).toSymp := by
  rw [extraOps, LOp.fwdS_faults, Finset.sum_map_toList]

omit [Fintype κX] [Fintype κZ] in
theorem lflip_extraOps (e : C.PMech ⊕ G → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (F.extraOps n) s = 0 :=
  LOp.lflip_faults _ _ _ _

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem sum_extra_eq_blockSymp (e : C.PMech ⊕ G → F2) {n : ℕ} (hn : n < C.T + 2) :
    ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = n), e (.inr g) • (F.pauli g).toSymp =
      blockSymp (C.xSector.dataErr (C.fX (F.extra fun g => e (.inr g))) n)
        (C.zSector.dataErr (C.fZ (F.extra fun g => e (.inr g))) n) := by
  funext i
  rcases i with ⟨b, q⟩ | ⟨b, q⟩
  · have hL : ∀ g, (F.pauli g).toSymp (.inl (b, q)) = F.xMat g b q := fun g => by
      rw [pauli, GenPauli.toSymp_ofSymp]; rfl
    change (∑ g ∈ _, e (.inr g) • (F.pauli g).toSymp) (.inl (b, q)) =
      C.xSector.dataErr _ n b q
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, hL, smul_eq_mul, SectorCircuit.dataErr,
      show n < C.xSector.T + 2 from hn, ↓reduceDIte, fX, extra, xMat]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : (F.slot g : ℕ) = n
    · by_cases h2 : q = F.qubit g
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  · have hL : ∀ g, (F.pauli g).toSymp (.inr (b, q)) = F.zMat g b q := fun g => by
      rw [pauli, GenPauli.toSymp_ofSymp]; rfl
    change (∑ g ∈ _, e (.inr g) • (F.pauli g).toSymp) (.inr (b, q)) =
      C.zSector.dataErr _ n b q
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, hL, smul_eq_mul, SectorCircuit.dataErr,
      show n < C.zSector.T + 2 from hn, ↓reduceDIte, fZ, extra, zMat]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : (F.slot g : ℕ) = n
    · by_cases h2 : q = F.qubit g
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]

omit [Fintype ι] [DecidableEq ι] in
theorem blockSymp_add (X Z X' Z' : Matrix (Fin B) ι F2) :
    blockSymp X Z + blockSymp X' Z' = blockSymp (X + X') (Z + Z') := by
  funext i; rcases i with p | p <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem eq_blockSymp (s : Symp (Fin B × ι) F2) :
    s = blockSymp (Matrix.of fun b q => s (.inl (b, q)))
      (Matrix.of fun b q => s (.inr (b, q))) := by
  funext i; rcases i with p | p <;> rfl

omit [Fintype κX] [Fintype κZ] in
/-- **The correlated faults of slot `n` followed by the fault slot `n`** propagate frames as the
fault slot `n` with the equivalent single-qubit faults. -/
theorem simEq_slot (e : C.PMech ⊕ G → F2) {n : ℕ} (hn : n < C.T + 2) :
    LOp.SimEq e (F.extraOps n ++ lift (C.slot n)) (F.emb e) (C.slot n) := by
  intro s
  rw [LOp.fwdS_append, LOp.lflip_append, (LOp.fwdS_lflip_map _ _ _ _).1,
    (LOp.fwdS_lflip_map _ _ _ _).2, F.fwdS_extraOps, F.lflip_extraOps, C.lflip_slot,
    C.lflip_slot, zero_add, F.sum_extra_eq_blockSymp e hn, eq_blockSymp s, blockSymp_add,
    C.fwdS_slot, C.fwdS_slot]
  refine ⟨?_, rfl⟩
  have hX : C.fX (F.emb e) = C.fX (fun μ => e (.inl μ)) + C.fX (F.extra fun g => e (.inr g)) :=
    rfl
  have hZ : C.fZ (F.emb e) = C.fZ (fun μ => e (.inl μ)) + C.fZ (F.extra fun g => e (.inr g)) :=
    rfl
  rw [hX, hZ, SectorCircuit.dataErr_add, SectorCircuit.dataErr_add]
  congr 1 <;> abel

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
/-- On the mechanisms that are not data faults, the equivalent configuration is the original
one. -/
theorem emb_inl_inr (e : C.PMech ⊕ G → F2) (μ : C.xSector.Mech) (p : Fin (C.T + 1) × Fin B × κZ)
    (h : μ = .inr p) : F.emb e (.inl μ) = e (.inl (.inl μ)) := by
  subst h; simp [emb, extra]

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem emb_inr_inr (e : C.PMech ⊕ G → F2) (μ : C.zSector.Mech) (p : Fin (C.T + 1) × Fin B × κX)
    (h : μ = .inr p) : F.emb e (.inr μ) = e (.inl (.inr μ)) := by
  subst h; simp [emb, extra]

omit [Fintype κX] [Fintype κZ] in
theorem simEq_lift_of (e : C.PMech ⊕ G → F2) (A : List C.POp)
    (h : ∀ μ E, LOp.fault μ E ∈ A → F.emb e μ = e (.inl μ)) :
    LOp.SimEq e (lift A) (F.emb e) A :=
  LOp.simEq_map _ A fun μ E hm => (h μ E hm).symm

omit [Fintype κX] [Fintype κZ] in
theorem simEq_prep (e : C.PMech ⊕ G → F2) : LOp.SimEq e (lift C.prep) (F.emb e) C.prep :=
  F.simEq_lift_of e _ fun _ _ h => by
    obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg

omit [Fintype κX] [Fintype κZ] in
theorem simEq_final (e : C.PMech ⊕ G → F2) : LOp.SimEq e (lift C.final) (F.emb e) C.final :=
  F.simEq_lift_of e _ fun _ _ h => by
    obtain ⟨p, -, hp⟩ := LOp.mem_meass h; cases hp

omit [Fintype κX] [Fintype κZ] in
theorem simEq_layerOps (e : C.PMech ⊕ G → F2) (n : ℕ) :
    LOp.SimEq e (lift (C.layerOps n)) (F.emb e) (C.layerOps n) :=
  F.simEq_lift_of e _ fun _ _ h => absurd h (C.not_fault_mem_layerOps n)

omit [Fintype κX] in
theorem simEq_zRound (e : C.PMech ⊕ G → F2) (n : ℕ) :
    LOp.SimEq e (lift (C.zRound π n)) (F.emb e) (C.zRound π n) :=
  F.simEq_lift_of e _ fun _ _ h => by
    unfold zRound at h
    split_ifs at h
    · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
      · cases ha; exact F.emb_inl_inr e _ _ rfl
      · cases ha
    · simp at h

omit [Fintype κZ] in
theorem simEq_xRound (e : C.PMech ⊕ G → F2) (n : ℕ) :
    LOp.SimEq e (lift (C.xRound π n)) (F.emb e) (C.xRound π n) :=
  F.simEq_lift_of e _ fun _ _ h => by
    unfold xRound at h
    split_ifs at h
    · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
      · cases ha; exact F.emb_inr_inr e _ _ rfl
      · cases ha
    · simp at h

theorem simEq_stage (e : C.PMech ⊕ G → F2) {n : ℕ} (hn : n < C.T + 2) :
    LOp.SimEq e (F.stageE π n) (F.emb e) (C.stage π n) := by
  have h := (((F.simEq_slot e hn).append (F.simEq_zRound π e n)).append
    (F.simEq_xRound π e n)).append (F.simEq_layerOps e n)
  unfold stageE CNOTCircuit.stage
  simp only [List.map_append, List.append_assoc] at h ⊢
  exact h

/-- **The record flips of the extended circuit** are those of the original circuit under the
equivalent configuration `emb e`, for every input frame. -/
theorem simEq (e : C.PMech ⊕ G → F2) : LOp.SimEq e (F.opsE π) (F.emb e) (C.ops π) := by
  unfold opsE CNOTCircuit.ops CNOTCircuit.stages
  refine (((F.simEq_prep e).append (LOp.SimEq.flatMap _ fun n hn => F.simEq_stage π e ?_)).append
    (F.simEq_slot e (by omega))).append (F.simEq_final e)
  rw [List.mem_range'] at hn
  omega

theorem lflip_opsE (e : C.PMech ⊕ G → F2) :
    LOp.lflip e (F.opsE π) 0 = C.physFlip (F.emb e) := by
  rw [((F.simEq π e) 0).2, C.lflip_ops]

omit [DecidableEq κX] [DecidableEq κZ] in
/-- **The extended circuit has the skeleton of the original one.** -/
theorem sameSkel : LOp.SameSkel (C.ops π) (F.opsE π) := by
  unfold opsE CNOTCircuit.ops CNOTCircuit.stages
  refine (((LOp.sameSkel_map _ _).append (LOp.SameSkel.flatMap _ fun n _ => ?_)).append
    ?_).append (LOp.sameSkel_map _ _)
  · exact (LOp.sameSkel_map _ _).faultsR _ _
  · exact (LOp.sameSkel_map _ _).faultsR _ _

omit [DecidableEq κX] [DecidableEq κZ] in
theorem measHerm_opsE : FOp.MeasHerm (LOp.circ (F.opsE π)) :=
  (F.sameSkel π).measHerm (C.measHerm_ops π)

/-- The Born-rule outcome law of the extended circuit exists. -/
theorem nonempty_stabLaw [DecidableEq G] :
    Nonempty (FOp.StabLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι))) :=
  FOp.nonempty_stabLaw _ (F.measHerm_opsE π) LOp.isStabState_zeroStab

/-! ### Detectors, outputs and the decoding problem -/

/-- **The detector matrix of the extended circuit**: the detectors of both sectors. -/
noncomputable def detPE : Matrix C.PDet (Fin (FOp.nMeas (LOp.circ (F.opsE π)))) F2 :=
  LOp.lmat (F.opsE π) fun d ℓ => C.detLinP (Pi.single ℓ 1) d

/-- **The output matrix of the extended circuit**: the logical outputs of both sectors. -/
noncomputable def outPE : Matrix C.POut (Fin (FOp.nMeas (LOp.circ (F.opsE π)))) F2 :=
  LOp.lmat (F.opsE π) fun o ℓ => C.outLinP (Pi.single ℓ 1) o

/-- **The detectors of the extended circuit are deterministic** for a CSS code (Zhou et al.,
arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*): the circuit has the skeleton of
`AFT.CNOTCircuit.ops`, whose detectors are deterministic (`AFT.CNOTCircuit.detOK`). -/
theorem detOKE (hCSS : C.HX * C.HZᵀ = 0) :
    ∀ v, FOp.probR 0 (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)) v ≠ 0 →
      F.detPE π *ᵥ v = 0 :=
  (F.sameSkel π).lmat_mulVec_eq_zero _ (C.detOK π hCSS)

theorem detPE_mulVec (v : Fin (FOp.nMeas (LOp.circ (F.opsE π))) → F2) :
    F.detPE π *ᵥ v = C.detLinP (LOp.push (F.opsE π) v) := by
  funext d
  rw [detPE, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.detLinP) _).symm

theorem outPE_mulVec (v : Fin (FOp.nMeas (LOp.circ (F.opsE π))) → F2) :
    F.outPE π *ᵥ v = C.outLinP (LOp.push (F.opsE π) v) := by
  funext d
  rw [outPE, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.outLinP) _).symm

variable [DecidableEq G]

theorem push_fault_mulVec (e : C.PMech ⊕ G → F2) :
    LOp.push (F.opsE π) (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (F.opsE π))) *ᵥ e) =
      C.physFlip (F.emb e) := by
  rw [LinearMap.toMatrix'_mulVec]
  change LOp.push (F.opsE π) (FOp.faultFlip e (LOp.circ (F.opsE π))) = _
  rw [LOp.push_faultFlip, lflip_opsE]

section RecordModel

variable {π} (L : FOp.StabLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)))
  (hdet : ∀ v, FOp.probR 0 (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)) v ≠ 0 →
    F.detPE π *ᵥ v = 0)

/-- **The detectors flipped by a fault configuration** are those of the two sectors under the
equivalent configuration. -/
theorem det_fault_mulVec (f : C.PMech ⊕ G → F2) :
    (L.recordModel (F.detPE π) hdet (F.outPE π)).det *ᵥ
        ((L.recordModel (F.detPE π) hdet (F.outPE π)).fault *ᵥ f) =
      Sum.elim (C.xSector.recordModel.det *ᵥ (C.xSector.recordModel.fault *ᵥ C.fX (F.emb f)))
        (C.zSector.recordModel.det *ᵥ (C.zSector.recordModel.fault *ᵥ C.fZ (F.emb f))) := by
  change F.detPE π *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (F.opsE π))) *ᵥ f) = _
  rw [detPE_mulVec, push_fault_mulVec, detLinP_physFlip, sector_det_fault, sector_det_fault]

/-- **The outputs flipped by a fault configuration** are those of the two sectors under the
equivalent configuration. -/
theorem out_fault_mulVec (f : C.PMech ⊕ G → F2) :
    (L.recordModel (F.detPE π) hdet (F.outPE π)).out *ᵥ
        ((L.recordModel (F.detPE π) hdet (F.outPE π)).fault *ᵥ f) =
      Sum.elim (C.xSector.recordModel.out *ᵥ (C.xSector.recordModel.fault *ᵥ C.fX (F.emb f)))
        (C.zSector.recordModel.out *ᵥ (C.zSector.recordModel.fault *ᵥ C.fZ (F.emb f))) := by
  change F.outPE π *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (F.opsE π))) *ᵥ f) = _
  rw [outPE_mulVec, push_fault_mulVec, outLinP_physFlip, sector_out_fault, sector_out_fault]

/-- **A logical fault configuration is logical in one of the sectors**, after replacing the
correlated faults by their equivalent single-qubit data faults. -/
theorem isLogical_sector [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ]
    (f : C.PMech ⊕ G → F2)
    (hf : (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.IsLogical f) :
    C.xSector.recordModel.problem.IsLogical (C.fX (F.emb f)) ∨
      C.zSector.recordModel.problem.IsLogical (C.fZ (F.emb f)) := by
  rw [RecordModel.problem_isLogical_iff, det_fault_mulVec] at hf
  obtain ⟨hdz, hnl⟩ := hf
  by_contra hcon
  rw [not_or, RecordModel.problem_isLogical_iff, RecordModel.problem_isLogical_iff] at hcon
  obtain ⟨hnx, hnz⟩ := hcon
  obtain ⟨gX, hgX⟩ := not_not.1 (not_and.1 hnx (funext fun d => congrFun hdz (Sum.inl d)))
  obtain ⟨gZ, hgZ⟩ := not_not.1 (not_and.1 hnz (funext fun d => congrFun hdz (Sum.inr d)))
  obtain ⟨g, hg⟩ := L.exists_frame_eq_flipVec LOp.isStabState_zeroStab.1
    (LOp.ofZ_mem_zeroStab (C.frameW gX gZ))
  apply hnl
  refine ⟨g, ?_⟩
  rw [out_fault_mulVec, RecordModel.frameLogical, ← mulVec_mulVec]
  change F.outPE π *ᵥ (L.frame *ᵥ g) = _
  rw [hg, outPE_mulVec, LOp.push_flipVec, ((F.simEq π 0) _).2, F.emb_zero, lflip_frame,
    lflip_ops, outLinP_physFlip, ← hgX, ← hgZ, SectorCircuit.frameLogical_mulVec,
    SectorCircuit.frameLogical_mulVec]
  simp only [SectorCircuit.recordModel, LinearMap.toMatrix'_mulVec]
  rfl

/-- The qubit positions of a mechanism: that of a data fault or of a correlated fault; none for a
readout fault. -/
def qpos : C.PMech ⊕ G → Finset ι :=
  Sum.elim (Sum.elim (Sum.elim (fun p => {p.2.2}) fun _ => ∅) (Sum.elim (fun p => {p.2.2})
    fun _ => ∅)) fun g => {F.qubit g}

omit [DecidableEq κX] [DecidableEq κZ] [DecidableEq G] in
theorem card_qpos_le (f : C.PMech ⊕ G → F2) :
    #((F2.support f).biUnion F.qpos) ≤ hammingNorm f := by
  rw [← F2.card_support]
  refine card_biUnion_le.trans ?_
  calc ∑ μ ∈ F2.support f, #(F.qpos μ) ≤ ∑ _μ ∈ F2.support f, 1 :=
        Finset.sum_le_sum fun μ _ => by rcases μ with ((p | p) | (p | p)) | g <;> simp [qpos]
    _ = #(F2.support f) := by simp

omit [DecidableEq κX] [DecidableEq κZ] [DecidableEq G] in
theorem mem_qpos_of_fX (f : C.PMech ⊕ G → F2) (u : Fin (C.xSector.T + 2)) (b : Fin B) (q : ι)
    (h : C.fX (F.emb f) (.inl (u, b, q)) ≠ 0) : q ∈ (F2.support f).biUnion F.qpos := by
  change f (.inl (.inl (.inl (u, b, q)))) + ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = u ∧
    F.qubit g = q), f (.inr g) * F.xPat g b ≠ 0 at h
  by_cases h0 : f (.inl (.inl (.inl (u, b, q)))) = 0
  · rw [h0, zero_add] at h
    obtain ⟨g, hg, hgf⟩ := exists_ne_zero_of_sum_ne_zero h
    simp only [mem_filter, mem_univ, true_and] at hg
    exact mem_biUnion.2 ⟨.inr g, F2.mem_support.2 (left_ne_zero_of_mul hgf), by simp [qpos, hg.2]⟩
  · exact mem_biUnion.2 ⟨.inl (.inl (.inl (u, b, q))), F2.mem_support.2 h0, by simp [qpos]⟩

omit [DecidableEq κX] [DecidableEq κZ] [DecidableEq G] in
theorem mem_qpos_of_fZ (f : C.PMech ⊕ G → F2) (u : Fin (C.zSector.T + 2)) (b : Fin B) (q : ι)
    (h : C.fZ (F.emb f) (.inl (u, b, q)) ≠ 0) : q ∈ (F2.support f).biUnion F.qpos := by
  change f (.inl (.inr (.inl (u, b, q)))) + ∑ g ∈ univ.filter (fun g => (F.slot g : ℕ) = u ∧
    F.qubit g = q), f (.inr g) * F.zPat g b ≠ 0 at h
  by_cases h0 : f (.inl (.inr (.inl (u, b, q)))) = 0
  · rw [h0, zero_add] at h
    obtain ⟨g, hg, hgf⟩ := exists_ne_zero_of_sum_ne_zero h
    simp only [mem_filter, mem_univ, true_and] at hg
    exact mem_biUnion.2 ⟨.inr g, F2.mem_support.2 (left_ne_zero_of_mul hgf), by simp [qpos, hg.2]⟩
  · exact mem_biUnion.2 ⟨.inl (.inr (.inl (u, b, q))), F2.mem_support.2 h0, by simp [qpos]⟩

/-- **Transversal spread of the extended circuit** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal*, with `t = 1`): a logical fault configuration, correlated faults included, has
weight at least the distance `d` of the code. A correlated fault acts on one qubit position of
every block, and the data faults of a logical configuration occupy at least `d` positions
(`AFT.SectorCircuit.dist_le_card_of_dataQubits`). -/
theorem dist_spread [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] {d : ℕ}
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ) (f : C.PMech ⊕ G → F2)
    (hf : (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.IsLogical f) :
    d ≤ 1 * hammingNorm f := by
  rw [one_mul]
  refine le_trans ?_ (F.card_qpos_le f)
  rcases F.isLogical_sector L hdet f hf with h | h
  · exact C.xSector.dist_le_card_of_dataQubits hdistX hindZ _ h _
      fun u b q hq => F.mem_qpos_of_fX f u b q hq
  · exact C.zSector.dist_le_card_of_dataQubits hdistZ hindX _ h _
      fun u b q hq => F.mem_qpos_of_fZ f u b q hq

/-! ### The degree of the decoding problem -/

theorem col_eq [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ]
    (f : C.PMech ⊕ G → F2) :
    (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.H *ᵥ f =
      Sum.elim (C.xSector.recordModel.problem.H *ᵥ C.fX (F.emb f))
        (C.zSector.recordModel.problem.H *ᵥ C.fZ (F.emb f)) := by
  rw [RecordModel.problem_H_mulVec, det_fault_mulVec, RecordModel.problem_H_mulVec,
    RecordModel.problem_H_mulVec]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem emb_single_inl (μ : C.PMech) : F.emb (Pi.single (.inl μ) 1) = Pi.single μ 1 := by
  funext ν
  have h0 : (fun g => (Pi.single (.inl μ) 1 : C.PMech ⊕ G → F2) (.inr g)) = 0 :=
    funext fun g => by simp
  simp only [emb, h0, extra_zero, Pi.zero_apply, add_zero]
  by_cases h : ν = μ
  · subst h; simp
  · simp [h]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem emb_single_inr (g : G) : F.emb (Pi.single (.inr g) 1) = F.extra (Pi.single g 1) := by
  funext ν
  have h0 : (fun g' => (Pi.single (.inr g) 1 : C.PMech ⊕ G → F2) (.inr g')) = Pi.single g 1 :=
    funext fun g' => by by_cases h : g' = g <;> simp [h]
  simp [emb, h0]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem fX_single (ν : C.xSector.Mech) :
    C.fX (Pi.single (.inl ν) 1 : C.PMech → F2) = Pi.single ν 1 := by
  funext ν'; by_cases h : ν' = ν <;> simp [fX, h]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem fZ_single_inl (ν : C.xSector.Mech) : C.fZ (Pi.single (.inl ν) 1 : C.PMech → F2) = 0 := by
  funext ν'; simp [fZ]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem fX_single_inr (ν : C.zSector.Mech) : C.fX (Pi.single (.inr ν) 1 : C.PMech → F2) = 0 := by
  funext ν'; simp [fX]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem fZ_single (ν : C.zSector.Mech) :
    C.fZ (Pi.single (.inr ν) 1 : C.PMech → F2) = Pi.single ν 1 := by
  funext ν'; by_cases h : ν' = ν <;> simp [fZ, h]

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
/-- The `X`-sector data faults equivalent to the correlated fault `g` sit at slot `slot g`,
position `qubit g`, on the blocks of its `X` part. -/
theorem fX_extra_single_ne_zero {g : G} {ν : C.xSector.Mech}
    (h : C.fX (F.extra (Pi.single g 1)) ν ≠ 0) :
    ∃ b, F.xPat g b ≠ 0 ∧ ν = .inl (F.slot g, b, F.qubit g) := by
  rcases ν with ⟨u, b, q⟩ | ν'
  · change ∑ g' ∈ univ.filter (fun g' => (F.slot g' : ℕ) = u ∧ F.qubit g' = q),
      (Pi.single g 1 : G → F2) g' * F.xPat g' b ≠ 0 at h
    obtain ⟨g', hg', hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have hgg : g' = g := by
      by_contra hgg; exact hne (by simp [hgg])
    subst hgg
    simp only [mem_filter, mem_univ, true_and] at hg'
    refine ⟨b, right_ne_zero_of_mul hne, ?_⟩
    rw [hg'.2]
    congr
    exact Fin.ext hg'.1.symm
  · exact absurd rfl h

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
/-- The `Z`-sector data faults equivalent to the correlated fault `g`. -/
theorem fZ_extra_single_ne_zero {g : G} {ν : C.zSector.Mech}
    (h : C.fZ (F.extra (Pi.single g 1)) ν ≠ 0) :
    ∃ b, F.zPat g b ≠ 0 ∧ ν = .inl (F.slot g, b, F.qubit g) := by
  rcases ν with ⟨u, b, q⟩ | ν'
  · change ∑ g' ∈ univ.filter (fun g' => (F.slot g' : ℕ) = u ∧ F.qubit g' = q),
      (Pi.single g 1 : G → F2) g' * F.zPat g' b ≠ 0 at h
    obtain ⟨g', hg', hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have hgg : g' = g := by
      by_contra hgg; exact hne (by simp [hgg])
    subst hgg
    simp only [mem_filter, mem_univ, true_and] at hg'
    refine ⟨b, right_ne_zero_of_mul hne, ?_⟩
    rw [hg'.2]
    congr
    exact Fin.ext hg'.1.symm
  · exact absurd rfl h

theorem hammingNorm_comp_extra_le {β ι' κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg]
    (S : SectorCircuit β ι' κ Lg) {c w : ℕ} (hcol : S.check.ColWeightLe c) (v : S.Mech → F2)
    (P : Finset S.Mech) (hP : #P ≤ w) (hv : F2.support v ⊆ P)
    (hdata : ∀ ν ∈ P, ∃ p, ν = .inl p) :
    hammingNorm (S.recordModel.problem.H *ᵥ v) ≤ w * c := by
  refine (hammingNorm_mulVec_le_sum_col _ v).trans ?_
  calc ∑ ν ∈ F2.support v, hammingNorm (S.recordModel.problem.H.col ν)
      ≤ ∑ ν ∈ P, hammingNorm (S.recordModel.problem.H.col ν) :=
        Finset.sum_le_sum_of_subset hv
    _ ≤ ∑ _ν ∈ P, c := Finset.sum_le_sum fun ν hν => by
        obtain ⟨p, rfl⟩ := hdata ν hν
        exact S.hammingNorm_col_data_le hcol p
    _ = #P * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * c := Nat.mul_le_mul_right _ hP

variable [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] {r c w K : ℕ}

/-- **Row weights of the decoding problem of the extended circuit**: at most `r + 3 + r K`. -/
theorem hammingNorm_row_le (hrowX : C.HX.RowWeightLe r) (hrowZ : C.HZ.RowWeightLe r)
    (hKX : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.xPat g b ≠ 0) ≤ K)
    (hKZ : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.zPat g b ≠ 0) ≤ K)
    (k : C.PDet) :
    hammingNorm ((L.recordModel (F.detPE π) hdet (F.outPE π)).problem.H.row k) ≤
      r + 3 + r * K := by
  set H := (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.H
  have hsplit : H.row k = Sum.elim (fun μ => H k (.inl μ)) (fun g => H k (.inr g)) := by
    funext μ'; rcases μ' with μ | g <;> rfl
  have hcolv : ∀ μ', H k μ' = (H *ᵥ Pi.single μ' 1) k := fun μ' => by
    rw [mulVec_single_one]; rfl
  rw [hsplit, F2.hammingNorm_sumElim]
  refine Nat.add_le_add ?_ ?_
  · rcases k with d | d
    · have : (fun μ => H (.inl d) (.inl μ)) =
          Sum.elim (C.xSector.recordModel.problem.H.row d) (0 : C.zSector.Mech → F2) := by
        funext μ
        rw [hcolv, col_eq, emb_single_inl]
        rcases μ with ν | ν
        · simp only [Sum.elim_inl]; rw [fX_single, mulVec_single_one]; rfl
        · simp only [Sum.elim_inl, Sum.elim_inr]; rw [fX_single_inr, mulVec_zero]; rfl
      rw [this, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, add_zero]
      exact C.xSector.hammingNorm_row_le (a := 2) (by norm_num) hrowZ
        (fun n => (C.layers n).xMat_rowWeightLe) d
    · have : (fun μ => H (.inr d) (.inl μ)) =
          Sum.elim (0 : C.xSector.Mech → F2) (C.zSector.recordModel.problem.H.row d) := by
        funext μ
        rw [hcolv, col_eq, emb_single_inl]
        rcases μ with ν | ν
        · simp only [Sum.elim_inr, Sum.elim_inl]; rw [fZ_single_inl, mulVec_zero]; rfl
        · simp only [Sum.elim_inr]; rw [fZ_single, mulVec_single_one]; rfl
      rw [this, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, zero_add]
      exact C.zSector.hammingNorm_row_le (a := 2) (by norm_num) hrowX
        (fun n => (C.layers n).zMat_rowWeightLe) d
  · rcases k with d | d
    · set T := (univ.filter fun q => C.HZ d.2.2 q ≠ 0).biUnion fun q =>
        univ.filter fun g => (F.slot g : ℕ) = d.1 ∧ F.qubit g = q ∧ F.xPat g d.2.1 ≠ 0
      have hsub : (univ.filter fun g => H (.inl d) (.inr g) ≠ 0) ⊆ T := by
        intro g hg
        replace hg : H (.inl d) (.inr g) ≠ 0 := (mem_filter.1 hg).2
        rw [hcolv, col_eq, emb_single_inr] at hg
        simp only [Sum.elim_inl, mulVec, dotProduct] at hg
        obtain ⟨ν, -, hν⟩ := exists_ne_zero_of_sum_ne_zero hg
        obtain ⟨b, hb, rfl⟩ := F.fX_extra_single_ne_zero (right_ne_zero_of_mul hν)
        rcases C.xSector.H_ne_zero_cases d _ (left_ne_zero_of_mul hν) with
          ⟨q', hq, he⟩ | ⟨s, -, he⟩ | ⟨s, c', -, -, he⟩
        · have he' := Sum.inl_injective he
          have h1 : ((F.slot g : Fin (C.T + 2)) : ℕ) = (d.1 : ℕ) :=
            congrArg (fun x => (x.1 : ℕ)) he'
          have h2 : b = d.2.1 := congrArg (fun x => x.2.1) he'
          have h3 : F.qubit g = q' := congrArg (fun x => x.2.2) he'
          refine mem_biUnion.2 ⟨q', by simpa using hq, ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨h1, h3, h2 ▸ hb⟩
        · exact absurd he (by simp)
        · exact absurd he (by simp)
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ q ∈ univ.filter (fun q => C.HZ d.2.2 q ≠ 0), #(univ.filter fun g =>
            (F.slot g : ℕ) = d.1 ∧ F.qubit g = q ∧ F.xPat g d.2.1 ≠ 0)
          ≤ ∑ _q ∈ univ.filter (fun q => C.HZ d.2.2 q ≠ 0), K :=
            Finset.sum_le_sum fun q _ => hKX _ _ q
        _ = #(univ.filter fun q => C.HZ d.2.2 q ≠ 0) * K := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ r * K := Nat.mul_le_mul_right _ (hrowZ d.2.2)
    · set T := (univ.filter fun q => C.HX d.2.2 q ≠ 0).biUnion fun q =>
        univ.filter fun g => (F.slot g : ℕ) = d.1 ∧ F.qubit g = q ∧ F.zPat g d.2.1 ≠ 0
      have hsub : (univ.filter fun g => H (.inr d) (.inr g) ≠ 0) ⊆ T := by
        intro g hg
        replace hg : H (.inr d) (.inr g) ≠ 0 := (mem_filter.1 hg).2
        rw [hcolv, col_eq, emb_single_inr] at hg
        simp only [Sum.elim_inr, mulVec, dotProduct] at hg
        obtain ⟨ν, -, hν⟩ := exists_ne_zero_of_sum_ne_zero hg
        obtain ⟨b, hb, rfl⟩ := F.fZ_extra_single_ne_zero (right_ne_zero_of_mul hν)
        rcases C.zSector.H_ne_zero_cases d _ (left_ne_zero_of_mul hν) with
          ⟨q', hq, he⟩ | ⟨s, -, he⟩ | ⟨s, c', -, -, he⟩
        · have he' := Sum.inl_injective he
          have h1 : ((F.slot g : Fin (C.T + 2)) : ℕ) = (d.1 : ℕ) :=
            congrArg (fun x => (x.1 : ℕ)) he'
          have h2 : b = d.2.1 := congrArg (fun x => x.2.1) he'
          have h3 : F.qubit g = q' := congrArg (fun x => x.2.2) he'
          refine mem_biUnion.2 ⟨q', by simpa using hq, ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨h1, h3, h2 ▸ hb⟩
        · exact absurd he (by simp)
        · exact absurd he (by simp)
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ q ∈ univ.filter (fun q => C.HX d.2.2 q ≠ 0), #(univ.filter fun g =>
            (F.slot g : ℕ) = d.1 ∧ F.qubit g = q ∧ F.zPat g d.2.1 ≠ 0)
          ≤ ∑ _q ∈ univ.filter (fun q => C.HX d.2.2 q ≠ 0), K :=
            Finset.sum_le_sum fun q _ => hKZ _ _ q
        _ = #(univ.filter fun q => C.HX d.2.2 q ≠ 0) * K := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ r * K := Nat.mul_le_mul_right _ (hrowX d.2.2)

/-- **Column weights of the decoding problem of the extended circuit**: at most
`max (max c 3) (2 w c)`. -/
theorem hammingNorm_col_le (hcolX : C.HX.ColWeightLe c) (hcolZ : C.HZ.ColWeightLe c)
    (hwX : ∀ g, #(univ.filter fun b => F.xPat g b ≠ 0) ≤ w)
    (hwZ : ∀ g, #(univ.filter fun b => F.zPat g b ≠ 0) ≤ w) (μ' : C.PMech ⊕ G) :
    hammingNorm ((L.recordModel (F.detPE π) hdet (F.outPE π)).problem.H.col μ') ≤
      max (max c 3) (2 * w * c) := by
  set H := (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.H
  rw [← mulVec_single_one, col_eq]
  rcases μ' with (ν | ν) | g
  · rw [emb_single_inl, fX_single, fZ_single_inl, mulVec_zero, mulVec_single_one,
      F2.hammingNorm_sumElim, hammingNorm_zero, add_zero]
    exact (C.xSector.hammingNorm_col_le (a := 2) (by norm_num) hcolZ
      (fun n => (C.layers n).xMat_colWeightLe) ν).trans (le_max_left _ _)
  · rw [emb_single_inl, fX_single_inr, fZ_single, mulVec_zero, mulVec_single_one,
      F2.hammingNorm_sumElim, hammingNorm_zero, zero_add]
    exact (C.zSector.hammingNorm_col_le (a := 2) (by norm_num) hcolX
      (fun n => (C.layers n).zMat_colWeightLe) ν).trans (le_max_left _ _)
  · rw [emb_single_inr, F2.hammingNorm_sumElim]
    refine le_trans ?_ (le_max_right _ _)
    have hX := hammingNorm_comp_extra_le C.xSector hcolZ (C.fX (F.extra (Pi.single g 1)))
      ((univ.filter fun b => F.xPat g b ≠ 0).image fun b =>
        (Sum.inl (F.slot g, b, F.qubit g) : C.xSector.Mech))
      (card_image_le.trans (hwX g)) (fun ν hν => by
        obtain ⟨b, hb, rfl⟩ := F.fX_extra_single_ne_zero (F2.mem_support.1 hν)
        exact mem_image.2 ⟨b, by simpa using hb, rfl⟩)
      (fun ν hν => by obtain ⟨b, -, rfl⟩ := mem_image.1 hν; exact ⟨_, rfl⟩)
    have hZ := hammingNorm_comp_extra_le C.zSector hcolX (C.fZ (F.extra (Pi.single g 1)))
      ((univ.filter fun b => F.zPat g b ≠ 0).image fun b =>
        (Sum.inl (F.slot g, b, F.qubit g) : C.zSector.Mech))
      (card_image_le.trans (hwZ g)) (fun ν hν => by
        obtain ⟨b, hb, rfl⟩ := F.fZ_extra_single_ne_zero (F2.mem_support.1 hν)
        exact mem_image.2 ⟨b, by simpa using hb, rfl⟩)
      (fun ν hν => by obtain ⟨b, -, rfl⟩ := mem_image.1 hν; exact ⟨_, rfl⟩)
    calc _ ≤ w * c + w * c := Nat.add_le_add hX hZ
      _ = 2 * w * c := by ring

/-- **The degree of the decoding problem of the extended circuit**: at most
`(r + 2 + r K) · max (max c 3) (2 w c)`, for checks of row weight `≤ r` and column weight `≤ c`,
correlated faults touching at most `w` blocks in each part, and at most `K` correlated faults of
one slot and position touching a given block in each part. -/
theorem degree_le (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c)
    (hwX : ∀ g, #(univ.filter fun b => F.xPat g b ≠ 0) ≤ w)
    (hwZ : ∀ g, #(univ.filter fun b => F.zPat g b ≠ 0) ≤ w)
    (hKX : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.xPat g b ≠ 0) ≤ K)
    (hKZ : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.zPat g b ≠ 0) ≤ K)
    (μ : C.PMech ⊕ G) :
    ((L.recordModel (F.detPE π) hdet (F.outPE π)).problem.adjGraph.neighborFinset μ).card ≤
      (r + 2 + r * K) * max (max c 3) (2 * w * c) := by
  have h := (L.recordModel (F.detPE π) hdet (F.outPE π)).problem.degree_adjGraph_le
    (F.hammingNorm_row_le L hdet hrowX hrowZ hKX hKZ)
    (F.hammingNorm_col_le L hdet hcolX hcolZ hwX hwZ) μ
  rwa [show r + 3 + r * K - 1 = r + 2 + r * K by omega] at h

end RecordModel

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for transversal CNOT circuits with
correlated faults, Born-rule form** (`t = 1`): for a transversal CNOT circuit on a CSS code of
distance `d` (in both sectors) with checks of row weight `≤ r` and column weight `≤ c`, readout
pivots `π` and a family `F` of transversal correlated faults touching at most `w` blocks in each
Pauli part, at most `K` of them of one slot and position touching a given block, under local
stochastic noise of rate `p < (121/144) p₀` on all mechanisms (single-qubit, readout and
correlated), `p₀ = zhouThreshold c' r'` with `c' = max (max c 3) (2 w c)`, `r' = r + 2 + r K`, and
with a minimum-weight decoder, the decoded output distribution computed from the Born rule is
within `|faults| / (4 e c' r') · (p/p₀)^{d/2}` of the ideal Born-rule output distribution. -/
theorem tvDist_born_le [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ]
    (hCSS : C.HX * C.HZᵀ = 0)
    (L : FOp.StabLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι))) {d r c w K : ℕ}
    (hd : 0 < d) (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c)
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    (hwX : ∀ g, #(univ.filter fun b => F.xPat g b ≠ 0) ≤ w)
    (hwZ : ∀ g, #(univ.filter fun b => F.zPat g b ≠ 0) ≤ w)
    (hKX : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.xPat g b ≠ 0) ≤ K)
    (hKZ : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.zPat g b ≠ 0) ≤ K)
    {dec : Decoder (L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ G) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max (max c 3) (2 * w * c)) (r + 2 + r * K)) :
    tvDist (L.bornDecodedDist (L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)) wt
        dec.decode)
      (FOp.bornIdealDist (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)) (F.outPE π)) ≤
      (Fintype.card (C.PMech ⊕ G) : ℝ) / (4 * Real.exp 1 * ((max (max c 3) (2 * w * c) : ℕ) : ℝ) *
          ((r + 2 + r * K : ℕ) : ℝ)) *
        (p / zhouThreshold (max (max c 3) (2 * w * c)) (r + 2 + r * K)) ^ ((d : ℝ) / 2) := by
  have hle : (r + 2 + r * K) * max (max c 3) (2 * w * c) ≤
      48 * max (max c 3) (2 * w * c) * (r + 2 + r * K) := by
    rw [mul_comm (r + 2 + r * K)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 48))
  have h := L.tvDist_born_le_zhou (F.detPE π) (F.detOKE π hCSS) (F.outPE π) (t := 1)
    (c := max (max c 3) (2 * w * c)) (r := r + 2 + r * K)
    (le_max_of_le_left (le_max_of_le_right (by norm_num))) (by omega) hd one_pos
    (F.dist_spread L (F.detOKE π hCSS) hdistX hindZ hdistZ hindX)
    (fun μ => (F.degree_le L (F.detOKE π hCSS) hrowX hcolX hrowZ hcolZ hwX hwZ hKX hKZ μ).trans
      hle)
    hdec hw hp0 hp
  simpa using h

end CorrFaults

end CNOTCircuit

end AFT
