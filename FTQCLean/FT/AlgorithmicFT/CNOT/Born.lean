/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.LabelledGates
import FTQCLean.FT.AlgorithmicFT.CNOT.Layer

/-!
# Transversal CNOT circuits as stabilizer circuits

A transversal CNOT circuit on a CSS code (`AFT.CNOTCircuit`) is written out as a labelled
stabilizer circuit (`AFT.CNOTCircuit.ops`): all qubits start in `|0⟩`, the blocks initialized in
`|+⟩` receive a Hadamard on every qubit, every time step has a slot of single-qubit `X` and `Z`
faults on every qubit, a round of ideal `Z`-check and `X`-check measurements (each between two
copies of a readout fault, a single-qubit error anticommuting with the check only), and a
transversal CNOT layer written as single-qubit-pair CNOTs; the circuit ends with a fault slot and
the transversal `Z` or `X` measurement of every block.

## Main results

* `AFT.CNOTCircuit.lflip_ops`: the record flips of a fault configuration, read through the labels,
  are those of the two sector circuits (`AFT.CNOTCircuit.xSector`, `AFT.CNOTCircuit.zSector`).
* `AFT.CNOTCircuit.lflip_frame`: the frame configurations of the sectors are record flips of
  `Z`-type stabilizers of the input `|0…0⟩`.
* For a Born-rule outcome law of the circuit with deterministic detectors
  (`AFT.CNOTCircuit.DetOK`, proved in `FT/AlgorithmicFT/CNOT/Det.lean`), the decoding problem of its
  record model is block diagonal with the decoding problems of the two sectors
  (`AFT.CNOTCircuit.col_inl`, `AFT.CNOTCircuit.col_inr`); a logical fault configuration is logical
  in one sector (`AFT.CNOTCircuit.isLogical_sector`), whence the transversal distance property
  (`AFT.CNOTCircuit.dist_spread`) and the degree bound (`AFT.CNOTCircuit.degree_le`).

The physical record is not distributed as the record of the sector model: the final outcomes of a
block are random in a coset and the physical frame has more variables. The identification is at the
level of detectors, outputs and frame logicals, which is what the decoding bound uses.
-/

open Matrix Pauli Finset

namespace AFT

namespace TransversalCSSLayer

variable {B : ℕ}

/-- The `X`-sector matrix of a transversal CNOT layer is an involution. -/
theorem xMat_mul_self (L : TransversalCSSLayer B) : L.xMat * L.xMat = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, xMat, Matrix.one_apply]
  cases hg : L.gate b with
  | cnotTgt c₀ =>
    obtain ⟨hne, hc⟩ := L.tgt_pair b c₀ hg
    have hc' : ∀ x, L.gate c₀ ≠ .cnotTgt x := fun x h => by rw [hc] at h; cases h
    have : ∀ c, (if c = b ∨ BlockGate.cnotTgt c₀ = .cnotTgt c then (1 : F2) else 0) *
        (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0) =
        (if c = b then (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0) else 0) +
          (if c = c₀ then (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0) else 0) := by
      intro c
      by_cases h1 : c = b
      · subst h1; simp [hne, Ne.symm hne]
      · by_cases h2 : c = c₀
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h2]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg,
      BlockGate.cnotTgt.injEq]
    by_cases hb : b' = b
    · subst hb
      simp [Ne.symm hne, hc' b']
    · by_cases hb0 : b' = c₀
      · subst hb0; simp only [or_true, ↓reduceIte, true_or, Ne.symm hb]; decide
      · simp [hb, hb0, hc' b', Ne.symm hb0, Ne.symm hb]
  | id =>
    simp only [reduceCtorEq, or_false]
    have : ∀ c, (if c = b then (1 : F2) else 0) * (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0)
        = if c = b then (if b' = b ∨ L.gate b = .cnotTgt b' then 1 else 0) else 0 := by
      intro c; by_cases h : c = b <;> simp [h]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg]
    by_cases hb : b' = b
    · simp [hb]
    · simp [hb, Ne.symm hb]
  | hadamard =>
    have : ∀ c, (if c = b then (1 : F2) else 0) * (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0)
        = if c = b then (if b' = b ∨ L.gate b = .cnotTgt b' then 1 else 0) else 0 := by
      intro c; by_cases h : c = b <;> simp [h]
    simp only [reduceCtorEq, or_false]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg]
    by_cases hb : b' = b
    · simp [hb]
    · simp [hb, Ne.symm hb]
  | cnotCtrl t =>
    have : ∀ c, (if c = b then (1 : F2) else 0) * (if b' = c ∨ L.gate c = .cnotTgt b' then 1 else 0)
        = if c = b then (if b' = b ∨ L.gate b = .cnotTgt b' then 1 else 0) else 0 := by
      intro c; by_cases h : c = b <;> simp [h]
    simp only [reduceCtorEq, or_false]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg]
    by_cases hb : b' = b
    · simp [hb]
    · simp [hb, Ne.symm hb]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The (control, target) qubit pairs of the CNOTs of a transversal CNOT layer. -/
noncomputable def cnotPairs (L : TransversalCSSLayer B) : List ((Fin B × ι) × (Fin B × ι)) :=
  ((univ : Finset (Fin B × ι)).filter fun p => ∃ c, L.gate p.1 = .cnotTgt c).toList.map
    fun p => ((L.partner p.1, p.2), p)

/-- **The qubit-pair CNOTs of a transversal CNOT layer** act on Pauli operators as the layer. -/
theorem apply_cnotGates_cnotPairs (L : TransversalCSSLayer B) (hL : L.IsCNOTLayer)
    (P : Pauli (Fin B × ι)) :
    CliffordCircuit.apply (LOp.cnotGates (cnotPairs (ι := ι) L)) P = L.applyFun P := by
  rw [LOp.apply_cnotGates]
  · ext1
    · funext i
      simp only [cnotPairs, List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [Finset.sum_ite_eq']
      simp only [applyFun, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hg : L.gate i.1 with
      | cnotTgt c => simp [partner_of_cnotTgt L hg]
      | id => simp
      | hadamard => exact absurd hg (hL _)
      | cnotCtrl t => simp
    · funext i
      simp only [cnotPairs, List.map_map, Function.comp_def, Finset.sum_map_toList]
      simp only [applyFun]
      cases hg : L.gate i.1 with
      | cnotCtrl t =>
        have ht := (L.ctrl_pair _ _ hg).2
        rw [Finset.sum_eq_single (t, i.2)]
        · simp [partner_of_cnotTgt L ht]
        · rintro ⟨b, q⟩ hb hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          obtain ⟨c, hc⟩ := hb
          rw [partner_of_cnotTgt L hc, ite_eq_right_iff]
          rintro h
          obtain ⟨rfl, rfl⟩ := h
          have := (L.tgt_pair _ _ hc).2
          rw [hg] at this
          cases this
          exact absurd rfl hne
        · intro h; exact absurd (by simp [ht]) h
      | id =>
        refine (add_eq_left.2 (Finset.sum_eq_zero fun p hp => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨c, hc⟩ := hp
        rw [partner_of_cnotTgt L hc, ite_eq_right_iff]
        rintro h
        have := (L.tgt_pair _ _ hc).2
        rw [show c = i.1 from congrArg Prod.fst h, hg] at this
        cases this
      | hadamard => exact absurd hg (hL _)
      | cnotTgt c' =>
        refine (add_eq_left.2 (Finset.sum_eq_zero fun p hp => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨c, hc⟩ := hp
        rw [partner_of_cnotTgt L hc, ite_eq_right_iff]
        rintro h
        have := (L.tgt_pair _ _ hc).2
        rw [show c = i.1 from congrArg Prod.fst h, hg] at this
        cases this
    · simp only [applyFun]
      refine (add_eq_left.2 (Finset.sum_eq_zero fun b _ => ?_)).symm
      exact ite_eq_right_iff.2 fun h => absurd h (hL b)
  · intro a ha b hb h
    simp only [cnotPairs, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha hb
    obtain ⟨p, ⟨c, hc⟩, rfl⟩ := ha
    obtain ⟨p', ⟨c', hc'⟩, rfl⟩ := hb
    simp only at h
    rw [partner_of_cnotTgt L hc] at h
    have := (L.tgt_pair _ _ hc).2
    rw [show c = p'.1 from congrArg Prod.fst h, hc'] at this
    cases this

end TransversalCSSLayer

/-- The vector on the qubits `Fin B × ι` that is `h` on block `b` and `0` elsewhere. -/
def blockVec {B : ℕ} {ι : Type*} (b : Fin B) (h : ι → F2) : Fin B × ι → F2 :=
  fun p => if p.1 = b then h p.2 else 0

/-- The symplectic vector with block `X` part `X` and block `Z` part `Z`. -/
def blockSymp {B : ℕ} {ι : Type*} (X Z : Matrix (Fin B) ι F2) : Symp (Fin B × ι) F2 :=
  Symp.mk (fun p => X p.1 p.2) (fun p => Z p.1 p.2)

theorem toSymp_eq_blockSymp {B : ℕ} {ι : Type*} [Fintype ι] (P : Pauli (Fin B × ι)) :
    P.toSymp = blockSymp (blockX P) (blockZ P) := by
  funext i; rcases i with p | p <;> rfl

theorem blockX_ofSymp_blockSymp {B : ℕ} {ι : Type*} [Fintype ι] (X Z : Matrix (Fin B) ι F2) :
    blockX (ofSymp (blockSymp X Z) : Pauli (Fin B × ι)) = X := rfl

theorem blockZ_ofSymp_blockSymp {B : ℕ} {ι : Type*} [Fintype ι] (X Z : Matrix (Fin B) ι F2) :
    blockZ (ofSymp (blockSymp X Z) : Pauli (Fin B × ι)) = Z := rfl

theorem dotProduct_blockVec {B : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin B) ι F2) (b : Fin B)
    (h : ι → F2) : (fun p : Fin B × ι => X p.1 p.2) ⬝ᵥ blockVec b h = ∑ q, X b q * h q := by
  simp only [dotProduct, blockVec, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem form_blockSymp_ofZ {B : ℕ} {ι : Type*} [Fintype ι] (X Z : Matrix (Fin B) ι F2)
    (w : Fin B × ι → F2) :
    Symp.form (blockSymp X Z) (GenPauli.ofZ w : Pauli (Fin B × ι)).toSymp =
      (fun p : Fin B × ι => X p.1 p.2) ⬝ᵥ w := by
  rw [Symp.form_eq_add]
  simp [blockSymp, GenPauli.toSymp]

theorem form_blockSymp_ofX {B : ℕ} {ι : Type*} [Fintype ι] (X Z : Matrix (Fin B) ι F2)
    (w : Fin B × ι → F2) :
    Symp.form (blockSymp X Z) (GenPauli.ofX w : Pauli (Fin B × ι)).toSymp =
      (fun p : Fin B × ι => Z p.1 p.2) ⬝ᵥ w := by
  rw [Symp.form_eq_add]
  simp [blockSymp, GenPauli.toSymp, dotProduct_comm]

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] (C : CNOTCircuit B ι κX κZ LX LZ)

/-- **Readout pivots**: for every check a qubit on which it acts. A readout error of a check is
modelled by a single-qubit error on its pivot, applied just before the measurement and undone
just after it. -/
structure Pivots where
  /-- The pivot of an `X` check. -/
  pX : κX → ι
  /-- The pivot of a `Z` check. -/
  pZ : κZ → ι
  hX : ∀ k, C.HX k (pX k) = 1
  hZ : ∀ j, C.HZ j (pZ j) = 1

/-- The measurement labels: the `Z`-check and `X`-check outcomes of rounds `0, …, T`, and the
final single-qubit outcomes. -/
abbrev Lbl := (Fin (C.T + 1) × Fin B × κZ) ⊕ (Fin (C.T + 1) × Fin B × κX) ⊕ (Fin B × ι)

/-- The fault mechanisms: those of the two sectors. -/
abbrev PMech := C.xSector.Mech ⊕ C.zSector.Mech

instance instDecidableEqPMech : DecidableEq C.PMech :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq C.xSector.Mech))
    (inferInstanceAs (DecidableEq C.zSector.Mech))

/-- The labelled operations of the circuit. -/
abbrev POp := LOp (Fin B × ι) C.PMech C.Lbl

variable (π : C.Pivots)

/-- The fault slot `n`: an `X` and a `Z` error on every qubit. -/
noncomputable def slot (n : ℕ) : List C.POp :=
  if h : n < C.T + 2 then
    LOp.faults (univ : Finset (Fin B × ι)).toList
        (fun p => (Sum.inl (Sum.inl (⟨n, h⟩, p.1, p.2)), GenPauli.X p)) ++
      LOp.faults (univ : Finset (Fin B × ι)).toList
        (fun p => (Sum.inr (Sum.inl (⟨n, h⟩, p.1, p.2)), GenPauli.Z p))
  else []

/-- The `Z`-check measurements of round `n`. -/
noncomputable def zRound (n : ℕ) : List C.POp :=
  if h : n < C.T + 1 then
    LOp.trips (univ : Finset (Fin B × κZ)).toList fun a =>
      (Sum.inl (⟨n, h⟩, a.1, a.2), GenPauli.ofZ (blockVec a.1 (C.HZ a.2)),
        Sum.inl (Sum.inr (⟨n, h⟩, a.1, a.2)), GenPauli.X (a.1, π.pZ a.2))
  else []

/-- The `X`-check measurements of round `n`. -/
noncomputable def xRound (n : ℕ) : List C.POp :=
  if h : n < C.T + 1 then
    LOp.trips (univ : Finset (Fin B × κX)).toList fun a =>
      (Sum.inr (Sum.inl (⟨n, h⟩, a.1, a.2)), GenPauli.ofX (blockVec a.1 (C.HX a.2)),
        Sum.inr (Sum.inr (⟨n, h⟩, a.1, a.2)), GenPauli.Z (a.1, π.pX a.2))
  else []

/-- The CNOTs of layer `n`. -/
noncomputable def layerOps (n : ℕ) : List C.POp :=
  if h : n < C.T then LOp.gates (LOp.cnotGates (C.layers ⟨n, h⟩).cnotPairs) else []

/-- Time step `n`: faults, `Z` checks, `X` checks, layer. -/
noncomputable def stage (n : ℕ) : List C.POp :=
  C.slot n ++ C.zRound π n ++ C.xRound π n ++ C.layerOps n

/-- The time steps `a, …, a + k - 1`. -/
noncomputable def stages (a k : ℕ) : List C.POp :=
  (List.range' a k).flatMap (C.stage π)

/-- The preparation: Hadamards on the qubits of the `|+⟩` blocks. -/
noncomputable def prep : List C.POp :=
  LOp.gates (LOp.hadGates ((univ : Finset (Fin B × ι)).filter fun p => C.plusBlk p.1).toList)

/-- The final transversal measurements. -/
noncomputable def final : List C.POp :=
  LOp.meass (univ : Finset (Fin B × ι)).toList fun p =>
    (Sum.inr (Sum.inr p), if C.xMeasBlk p.1 then GenPauli.X p else GenPauli.Z p)

/-- **The transversal CNOT circuit as a labelled stabilizer circuit.** -/
noncomputable def ops : List C.POp :=
  C.prep ++ C.stages π 0 (C.T + 1) ++ C.slot (C.T + 1) ++ C.final

/-! ### Forward propagation -/

/-- The faults of the `X` sector. -/
def fX (e : C.PMech → F2) : C.xSector.Mech → F2 := fun μ => e (Sum.inl μ)

/-- The faults of the `Z` sector. -/
def fZ (e : C.PMech → F2) : C.zSector.Mech → F2 := fun μ => e (Sum.inr μ)

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem xSector_frameBlk (b : Fin B) : C.xSector.frameBlk b = C.plusBlk b := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem zSector_frameBlk (b : Fin B) : C.zSector.frameBlk b = !C.plusBlk b := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem xSector_measBlk (b : Fin B) : C.xSector.measBlk b = !C.xMeasBlk b := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem zSector_measBlk (b : Fin B) : C.zSector.measBlk b = C.xMeasBlk b := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem xSector_T : C.xSector.T = C.T := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem zSector_T : C.zSector.T = C.T := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem xSector_check : C.xSector.check = C.HZ := rfl
omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
@[simp] theorem zSector_check : C.zSector.check = C.HX := rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_slot (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.fwdS e (C.slot n) (blockSymp X Z) =
      blockSymp (X + C.xSector.dataErr (C.fX e) n) (Z + C.zSector.dataErr (C.fZ e) n) := by
  unfold slot
  split_ifs with h
  · rw [LOp.fwdS_append, LOp.fwdS_faults, LOp.fwdS_faults]
    simp only [Finset.sum_map_toList]
    funext i
    rcases i with p | p
    · simp [blockSymp, SectorCircuit.dataErr, fX, GenPauli.toSymp, Finset.sum_apply,
        Pi.single_apply, show n < C.xSector.T + 2 from h]
    · simp [blockSymp, SectorCircuit.dataErr, fZ, GenPauli.toSymp, Finset.sum_apply,
        Pi.single_apply, show n < C.zSector.T + 2 from h]
  · have hX : C.xSector.dataErr (C.fX e) n = 0 := by
      funext b q; simp [SectorCircuit.dataErr, show ¬ n < C.xSector.T + 2 from h]
    have hZ : C.zSector.dataErr (C.fZ e) n = 0 := by
      funext b q; simp [SectorCircuit.dataErr, show ¬ n < C.zSector.T + 2 from h]
    rw [hX, hZ, add_zero, add_zero]
    rfl

omit [Fintype κX] [Fintype κZ] in
theorem lflip_slot (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (C.slot n) s = 0 := by
  unfold slot
  split_ifs
  · rw [LOp.lflip_append, LOp.lflip_faults, LOp.lflip_faults, add_zero]
  · rfl

/-- The record flips of the `Z`-check round `n` on the frame with `X` part `X`. -/
def zRoundFlip (e : C.PMech → F2) (n : ℕ) (X : Matrix (Fin B) ι F2) : C.Lbl → F2 :=
  Sum.elim (fun m => if m.1.val = n then
    (C.xSector.syn X + C.xSector.roErr (C.fX e) n) m.2.1 m.2.2 else 0) 0

/-- The record flips of the `X`-check round `n` on the frame with `Z` part `Z`. -/
def xRoundFlip (e : C.PMech → F2) (n : ℕ) (Z : Matrix (Fin B) ι F2) : C.Lbl → F2 :=
  Sum.elim 0 (Sum.elim (fun m => if m.1.val = n then
    (C.zSector.syn Z + C.zSector.roErr (C.fZ e) n) m.2.1 m.2.2 else 0) 0)

omit [Fintype κX] [DecidableEq κX] [DecidableEq κZ] in
theorem fwdS_zRound (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (C.zRound π n) s = s := by
  unfold zRound; split_ifs
  · exact LOp.fwdS_trips _ _ _ _
  · rfl

omit [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_xRound (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (C.xRound π n) s = s := by
  unfold xRound; split_ifs
  · exact LOp.fwdS_trips _ _ _ _
  · rfl

theorem form_X_ofZ_blockVec (b : Fin B) (q : ι) (h : ι → F2) :
    Symp.form (K := F2) (GenPauli.X (b, q) : Pauli (Fin B × ι)).toSymp
      (GenPauli.ofZ (blockVec b h) : Pauli (Fin B × ι)).toSymp = h q := by
  rw [Symp.form_eq_add]
  simp [GenPauli.toSymp, blockVec]

theorem form_Z_ofX_blockVec (b : Fin B) (q : ι) (h : ι → F2) :
    Symp.form (K := F2) (GenPauli.Z (b, q) : Pauli (Fin B × ι)).toSymp
      (GenPauli.ofX (blockVec b h) : Pauli (Fin B × ι)).toSymp = h q := by
  rw [Symp.form_eq_add]
  simp [GenPauli.toSymp, blockVec]

omit [Fintype κX] in
theorem lflip_zRound (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.lflip e (C.zRound π n) (blockSymp X Z) = C.zRoundFlip e n X := by
  unfold zRound
  split_ifs with h
  · rw [LOp.lflip_trips]
    funext ℓ
    rcases ℓ with ⟨m, b, j⟩ | ℓ
    · by_cases hm : m.val = n
      · obtain rfl : m = ⟨n, h⟩ := Fin.ext hm
        have := LOp.sum_map_toList_single_apply (univ : Finset (Fin B × κZ))
          (fun a => (Sum.inl (⟨n, h⟩, a.1, a.2) : C.Lbl)) (fun a a' h' => by
            simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
            exact Prod.ext h'.2.1 h'.2.2) (fun a => Symp.form (K := F2) (blockSymp X Z)
              (GenPauli.ofZ (blockVec a.1 (C.HZ a.2)) : Pauli (Fin B × ι)).toSymp +
              e (Sum.inl (Sum.inr (⟨n, h⟩, a.1, a.2))) * Symp.form (K := F2)
                (GenPauli.X (a.1, π.pZ a.2) : Pauli (Fin B × ι)).toSymp
                (GenPauli.ofZ (blockVec a.1 (C.HZ a.2)) : Pauli (Fin B × ι)).toSymp)
          (Finset.mem_univ (b, j))
        refine this.trans ?_
        simp only [zRoundFlip, Sum.elim_inl, ite_true, form_blockSymp_ofZ, dotProduct_blockVec,
          form_X_ofZ_blockVec, π.hZ, mul_one, Matrix.add_apply, SectorCircuit.syn,
          SectorCircuit.roErr, Matrix.mul_apply, Matrix.transpose_apply]
        simp [fX, xSector, h]
      · rw [LOp.sum_map_toList_single_apply_of_notMem]
        · simp [zRoundFlip, hm]
        · intro a _ h'
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
          exact hm (h'.1 ▸ rfl)
    · rw [LOp.sum_map_toList_single_apply_of_notMem]
      · rfl
      · intro a _ h'; cases h'
  · funext ℓ
    rcases ℓ with ⟨m, b, j⟩ | ℓ
    · have : m.val ≠ n := fun hm => h (hm ▸ m.isLt)
      simp [LOp.lflip, zRoundFlip, this]
    · rfl

omit [Fintype κZ] in
theorem lflip_xRound (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.lflip e (C.xRound π n) (blockSymp X Z) = C.xRoundFlip e n Z := by
  unfold xRound
  split_ifs with h
  · rw [LOp.lflip_trips]
    funext ℓ
    rcases ℓ with ℓ | ⟨m, b, k⟩ | ℓ
    · rw [LOp.sum_map_toList_single_apply_of_notMem]
      · rfl
      · intro a _ h'; cases h'
    · by_cases hm : m.val = n
      · obtain rfl : m = ⟨n, h⟩ := Fin.ext hm
        have := LOp.sum_map_toList_single_apply (univ : Finset (Fin B × κX))
          (fun a => (Sum.inr (Sum.inl (⟨n, h⟩, a.1, a.2)) : C.Lbl)) (fun a a' h' => by
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
            exact Prod.ext h'.2.1 h'.2.2) (fun a => Symp.form (K := F2) (blockSymp X Z)
              (GenPauli.ofX (blockVec a.1 (C.HX a.2)) : Pauli (Fin B × ι)).toSymp +
              e (Sum.inr (Sum.inr (⟨n, h⟩, a.1, a.2))) * Symp.form (K := F2)
                (GenPauli.Z (a.1, π.pX a.2) : Pauli (Fin B × ι)).toSymp
                (GenPauli.ofX (blockVec a.1 (C.HX a.2)) : Pauli (Fin B × ι)).toSymp)
          (Finset.mem_univ (b, k))
        refine this.trans ?_
        simp only [xRoundFlip, Sum.elim_inl, Sum.elim_inr, ite_true, form_blockSymp_ofX,
          dotProduct_blockVec, form_Z_ofX_blockVec, π.hX, mul_one, Matrix.add_apply,
          SectorCircuit.syn, SectorCircuit.roErr, Matrix.mul_apply, Matrix.transpose_apply]
        simp [fZ, zSector, h]
      · rw [LOp.sum_map_toList_single_apply_of_notMem]
        · simp [xRoundFlip, hm]
        · intro a _ h'
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
          exact hm (h'.1 ▸ rfl)
    · rw [LOp.sum_map_toList_single_apply_of_notMem]
      · rfl
      · intro a _ h'; cases h'
  · funext ℓ
    rcases ℓ with ℓ | ⟨m, b, k⟩ | ℓ
    · rfl
    · have : m.val ≠ n := fun hm => h (hm ▸ m.isLt)
      simp [LOp.lflip, xRoundFlip, this]
    · rfl

omit [Fintype ι] [DecidableEq ι] in
theorem blockSymp_zero : blockSymp (0 : Matrix (Fin B) ι F2) 0 = 0 := by
  funext i; rcases i with p | p <;> rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_layerOps (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.fwdS e (C.layerOps n) (blockSymp X Z) =
      blockSymp (C.xSector.lay n * X) (C.zSector.lay n * Z) := by
  unfold layerOps
  split_ifs with h
  · rw [show blockSymp X Z = (ofSymp (blockSymp X Z) : Pauli (Fin B × ι)).toSymp from
      (GenPauli.toSymp_ofSymp _).symm, LOp.fwdS_gates,
      TransversalCSSLayer.apply_cnotGates_cnotPairs _ (C.isCNOT _), toSymp_eq_blockSymp,
      TransversalCSSLayer.blockX_applyFun _ (C.isCNOT _),
      TransversalCSSLayer.blockZ_applyFun _ (C.isCNOT _)]
    simp [SectorCircuit.lay, xSector, zSector, h, blockX_ofSymp_blockSymp,
      blockZ_ofSymp_blockSymp]
  · simp [SectorCircuit.lay, xSector, zSector, h]
    rfl

omit [Fintype κX] [Fintype κZ] in
theorem lflip_layerOps (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (C.layerOps n) s = 0 := by
  unfold layerOps
  split_ifs
  · exact LOp.lflip_gates _ _ _
  · rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_prep_zero (e : C.PMech → F2) : LOp.fwdS e C.prep 0 = 0 := by
  rw [prep, show (0 : Symp (Fin B × ι) F2) = (1 : Pauli (Fin B × ι)).toSymp from
    (GenPauli.toSymp_one).symm, LOp.fwdS_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
  funext i; rcases i with p | p <;> simp [GenPauli.toSymp]

omit [Fintype κX] [Fintype κZ] in
theorem lflip_prep (e : C.PMech → F2) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e C.prep s = 0 :=
  LOp.lflip_gates _ _ _

/-- The record flips of the final measurements on the frame with parts `X`, `Z`. -/
def finalFlip (X Z : Matrix (Fin B) ι F2) : C.Lbl → F2 :=
  Sum.elim 0 (Sum.elim 0 fun p => if C.xMeasBlk p.1 then Z p.1 p.2 else X p.1 p.2)

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdS_final (e : C.PMech → F2) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e C.final s = s :=
  LOp.fwdS_meass _ _ _ _

omit [Fintype κX] [Fintype κZ] in
theorem lflip_final (e : C.PMech → F2) (X Z : Matrix (Fin B) ι F2) :
    LOp.lflip e C.final (blockSymp X Z) = C.finalFlip X Z := by
  rw [final, LOp.lflip_meass]
  funext ℓ
  rcases ℓ with ℓ | ℓ | p
  · rw [LOp.sum_map_toList_single_apply_of_notMem]
    · rfl
    · intro a _ h'; cases h'
  · rw [LOp.sum_map_toList_single_apply_of_notMem]
    · rfl
    · intro a _ h'; cases h'
  · refine (LOp.sum_map_toList_single_apply (univ : Finset (Fin B × ι))
      (fun p => (Sum.inr (Sum.inr p) : C.Lbl)) (fun a a' h' => by simpa using h')
      (fun p => Symp.form (K := F2) (blockSymp X Z)
        (if C.xMeasBlk p.1 then GenPauli.X p else GenPauli.Z p : Pauli (Fin B × ι)).toSymp)
      (Finset.mem_univ p)).trans ?_
    simp only [finalFlip, Sum.elim_inr]
    split_ifs
    · rw [GenPauli.X, form_blockSymp_ofX, dotProduct_single, mul_one]
    · rw [GenPauli.Z, form_blockSymp_ofZ, dotProduct_single, mul_one]

omit [DecidableEq κX] [DecidableEq κZ] in
theorem fwdS_stage (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.fwdS e (C.stage π n) (blockSymp X Z) =
      blockSymp (C.xSector.lay n * (X + C.xSector.dataErr (C.fX e) n))
        (C.zSector.lay n * (Z + C.zSector.dataErr (C.fZ e) n)) := by
  rw [stage, LOp.fwdS_append, LOp.fwdS_append, LOp.fwdS_append, fwdS_slot, fwdS_zRound,
    fwdS_xRound, fwdS_layerOps]

theorem lflip_stage (e : C.PMech → F2) (n : ℕ) (X Z : Matrix (Fin B) ι F2) :
    LOp.lflip e (C.stage π n) (blockSymp X Z) =
      C.zRoundFlip e n (X + C.xSector.dataErr (C.fX e) n) +
        C.xRoundFlip e n (Z + C.zSector.dataErr (C.fZ e) n) := by
  rw [stage, LOp.lflip_append, LOp.lflip_append, LOp.lflip_append, LOp.fwdS_append,
    LOp.fwdS_append, lflip_slot, fwdS_slot, lflip_zRound, fwdS_zRound, lflip_xRound,
    fwdS_xRound, lflip_layerOps]
  abel

end CNOTCircuit

/-- The errors of a sector before the data errors of slot `n`. -/
def SectorCircuit.pre {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] (S : SectorCircuit β ι κ Lg)
    (f : S.Mech → F2) : ℕ → Matrix β ι F2
  | 0 => 0
  | n + 1 => S.lay n * S.xErr f n

theorem SectorCircuit.xErr_eq_pre_add {β ι κ Lg : Type*} [Fintype β] [DecidableEq β]
    (S : SectorCircuit β ι κ Lg) (f : S.Mech → F2) (n : ℕ) :
    S.xErr f n = S.pre f n + S.dataErr f n := by
  cases n with
  | zero => exact (zero_add _).symm
  | succ n => rfl

namespace SectorCircuit

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (S : SectorCircuit β ι κ Lg)

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem frameEmbed_inl (g : S.Frame → F2) (p : Fin (S.T + 2) × β × ι) :
    S.frameEmbed g (Sum.inl p) =
      if h : p.1.val = 0 ∧ S.frameBlk p.2.1 = true then g (⟨p.2.1, h.2⟩, p.2.2) else 0 :=
  rfl

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem frameEmbed_inr (g : S.Frame → F2) (p : Fin (S.T + 1) × β × κ) :
    S.frameEmbed g (Sum.inr p) = 0 :=
  rfl

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem vsyn_congr {z z' : S.Meas → F2} (h1 : ∀ m, z (.inl m) = z' (.inl m)) {n : ℕ}
    (hn : n < S.T + 1) : S.vsyn z n = S.vsyn z' n := by
  simp only [vsyn, hn, ↓reduceDIte]
  ext b j; exact h1 _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The detectors read the final record only on the measured blocks. -/
theorem detFun_congr {z z' : S.Meas → F2} (h1 : ∀ m, z (.inl m) = z' (.inl m))
    (h2 : ∀ p : β × ι, S.measBlk p.1 = true → z (.inr p) = z' (.inr p)) :
    S.detFun z = S.detFun z' := by
  funext d
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  simp only [detFun]
  split_ifs with ha h0
  · simp only [Matrix.add_apply]
    rw [S.vsyn_congr h1 (by omega)]
  · simp only [Matrix.add_apply]
    rw [S.vsyn_congr (z := z) (z' := z') h1 (n := t - 1) (by omega)]
    congr 1
    by_cases htT : t < S.T + 1
    · rw [S.vsyn_congr h1 htT]
    · have hb := ha.2 (by omega)
      simp only [vsyn, htT, ↓reduceDIte, syn, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun q _ => by rw [h2 (b, q) hb]
  · rfl

omit [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem outLin_congr {z z' : S.Meas → F2}
    (h2 : ∀ p : β × ι, S.measBlk p.1 = true → z (.inr p) = z' (.inr p)) :
    S.outLin z = S.outLin z' := by
  funext o
  change (if S.measBlk o.1 then _ else _) = (if S.measBlk o.1 then _ else _)
  split_ifs with h
  · exact Finset.sum_congr rfl fun q _ => by rw [h2 (o.1, q) h]
  · rfl

omit [Fintype κ] in
theorem detFun_single_inl (m : Fin (S.T + 1) × β × κ) (d : S.Det) :
    S.detFun (Pi.single (Sum.inl m) 1) d =
      if S.active d.1 d.2.1 then
        (if (m.1 : ℕ) = d.1 ∧ m.2.1 = d.2.1 ∧ m.2.2 = d.2.2 then 1 else 0) +
          (if (d.1 : ℕ) ≠ 0 ∧ (m.1 : ℕ) = d.1 - 1 ∧ m.2.2 = d.2.2 then
            S.lay (d.1 - 1) d.2.1 m.2.1 else 0)
      else 0 := by
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  obtain ⟨⟨m, hm⟩, c, j'⟩ := m
  have hv : ∀ n b, S.vsyn (Pi.single (Sum.inl (⟨m, hm⟩, c, j')) 1) n b j =
      if m = n ∧ c = b ∧ j' = j then 1 else 0 := by
    intro n b
    by_cases hn : n < S.T + 1
    · simp only [vsyn, hn, ↓reduceDIte, Matrix.of_apply, Pi.single_apply, Sum.inl.injEq,
        Prod.mk.injEq, Fin.mk.injEq]
      exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩,
        fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩⟩ rfl rfl
    · have : ¬ (m = n) := by omega
      simp only [vsyn, hn, ↓reduceDIte, this, false_and, ite_false, syn, Matrix.mul_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun q _ => by simp
  simp only [detFun]
  by_cases ha : S.active t b
  · simp only [ha, ↓reduceIte]
    by_cases h0 : t = 0
    · subst h0
      simp [hv]
    · simp only [h0, ↓reduceIte, Matrix.add_apply, hv, Matrix.mul_apply, ne_eq,
        not_false_eq_true, true_and]
      congr 1
      rw [Finset.sum_eq_single c]
      · by_cases h1 : m = t - 1 <;> by_cases h3 : j' = j <;> simp [h1, h3]
      · intro c' _ hc'; simp [hc'.symm]
      · simp
  · simp [ha]

omit [Fintype κ] in
theorem detFun_single_inr (p : β × ι) (d : S.Det) :
    S.detFun (Pi.single (Sum.inr p) 1) d =
      if S.active d.1 d.2.1 ∧ (d.1 : ℕ) = S.T + 1 ∧ p.1 = d.2.1 then S.check d.2.2 p.2
      else 0 := by
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  obtain ⟨c, q⟩ := p
  have h0 : ∀ n, n < S.T + 1 → S.vsyn (Pi.single (Sum.inr (c, q)) 1) n = 0 := by
    intro n hn
    simp only [vsyn, hn, ↓reduceDIte]
    ext b j; simp
  simp only [detFun]
  by_cases ha : S.active t b
  · simp only [ha, true_and, ↓reduceIte]
    by_cases htT : t = S.T + 1
    · subst htT
      have hne : S.T + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      rw [h0 S.T (by omega), Matrix.mul_zero, add_zero]
      simp only [vsyn, lt_irrefl, ↓reduceDIte, syn, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq, true_and]
      by_cases hc : c = b
      · subst hc
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hq'; simp [hq']
        · simp
      · simp [hc, Ne.symm hc]
    · simp only [htT, false_and, ↓reduceIte, h0 t (by omega)]
      split_ifs
      · rfl
      · rw [h0 (t - 1) (by omega)]; simp
  · simp [ha]

end SectorCircuit

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] (C : CNOTCircuit B ι κX κZ LX LZ) (π : C.Pivots)

omit [DecidableEq κX] [DecidableEq κZ] in
theorem stages_succ (k : ℕ) : C.stages π 0 (k + 1) = C.stages π 0 k ++ C.stage π k := by
  simp [stages, List.range'_concat]

theorem fwdS_lflip_stages (e : C.PMech → F2) (k : ℕ) :
    LOp.fwdS e (C.stages π 0 k) 0 =
        blockSymp (C.xSector.pre (C.fX e) k) (C.zSector.pre (C.fZ e) k) ∧
      LOp.lflip e (C.stages π 0 k) 0 = ∑ n ∈ Finset.range k,
        (C.zRoundFlip e n (C.xSector.xErr (C.fX e) n) +
          C.xRoundFlip e n (C.zSector.xErr (C.fZ e) n)) := by
  induction k with
  | zero => exact ⟨blockSymp_zero.symm, rfl⟩
  | succ k ih =>
    rw [stages_succ, LOp.fwdS_append, LOp.lflip_append, ih.1, fwdS_stage, lflip_stage, ih.2,
      Finset.sum_range_succ, ← SectorCircuit.xErr_eq_pre_add, ← SectorCircuit.xErr_eq_pre_add]
    exact ⟨rfl, rfl⟩

/-- The record flips of the fault configuration `e`, read through the labels: the check outcomes
of the `X` sector on the `Z`-check labels, those of the `Z` sector on the `X`-check labels, and
on the final labels the final errors of the sector measured in that block. -/
def physFlip (e : C.PMech → F2) : C.Lbl → F2 :=
  Sum.elim (fun m => C.xSector.faultFun (C.fX e) (Sum.inl m))
    (Sum.elim (fun m => C.zSector.faultFun (C.fZ e) (Sum.inl m))
      fun p => if C.xMeasBlk p.1 then C.zSector.faultFun (C.fZ e) (Sum.inr p)
        else C.xSector.faultFun (C.fX e) (Sum.inr p))

/-- **The record flips of the circuit are those of the two sectors.** -/
theorem lflip_ops (e : C.PMech → F2) : LOp.lflip e (C.ops π) 0 = C.physFlip e := by
  rw [ops, LOp.lflip_append, LOp.lflip_append, LOp.lflip_append, LOp.fwdS_append,
    LOp.fwdS_append, LOp.fwdS_append, lflip_prep, fwdS_prep_zero, (C.fwdS_lflip_stages π e _).2,
    (C.fwdS_lflip_stages π e _).1, lflip_slot, fwdS_slot, lflip_final,
    ← SectorCircuit.xErr_eq_pre_add, ← SectorCircuit.xErr_eq_pre_add, zero_add, add_zero]
  funext ℓ
  rcases ℓ with ⟨m, b, j⟩ | ⟨m, b, k⟩ | p
  · simp only [Pi.add_apply, Finset.sum_apply, zRoundFlip, xRoundFlip, finalFlip, Sum.elim_inl,
      Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single m.val]
    · simp only [ite_true]
      rfl
    · intro n _ hn; simp [Ne.symm hn]
    · intro hm; exact absurd (Finset.mem_range.2 m.isLt) hm
  · simp only [Pi.add_apply, Finset.sum_apply, zRoundFlip, xRoundFlip, finalFlip, Sum.elim_inr,
      Sum.elim_inl, Pi.zero_apply, zero_add, add_zero]
    rw [Finset.sum_eq_single m.val]
    · simp only [ite_true]
      rfl
    · intro n _ hn; simp [Ne.symm hn]
    · intro hm; exact absurd (Finset.mem_range.2 m.isLt) hm
  · simp only [Pi.add_apply, Finset.sum_apply, zRoundFlip, xRoundFlip, finalFlip, Sum.elim_inr,
      Pi.zero_apply, Finset.sum_const_zero, zero_add, add_zero]
    simp only [physFlip, Sum.elim_inr, SectorCircuit.faultFun, Sum.elim_inr]
    rfl

/-! ### Detectors, outputs and fault flips -/

/-- The records of the `X` sector read through the labels. -/
def rhoX : (C.Lbl → F2) →ₗ[F2] (C.xSector.Meas → F2) where
  toFun u := Sum.elim (fun m => u (Sum.inl m)) (fun p => u (Sum.inr (Sum.inr p)))
  map_add' u u' := by funext m; rcases m with m | m <;> rfl
  map_smul' a u := by funext m; rcases m with m | m <;> rfl

/-- The records of the `Z` sector read through the labels. -/
def rhoZ : (C.Lbl → F2) →ₗ[F2] (C.zSector.Meas → F2) where
  toFun u := Sum.elim (fun m => u (Sum.inr (Sum.inl m))) (fun p => u (Sum.inr (Sum.inr p)))
  map_add' u u' := by funext m; rcases m with m | m <;> rfl
  map_smul' a u := by funext m; rcases m with m | m <;> rfl

/-- The detectors of the circuit: those of the two sectors. -/
abbrev PDet := C.xSector.Det ⊕ C.zSector.Det

/-- The logical outputs of the circuit: those of the two sectors. -/
abbrev POut (_C : CNOTCircuit B ι κX κZ LX LZ) := (Fin B × LZ) ⊕ (Fin B × LX)

/-- The detectors as a linear map of the labelled record. -/
def detLinP : (C.Lbl → F2) →ₗ[F2] (C.PDet → F2) where
  toFun u := Sum.elim (C.xSector.detLin (C.rhoX u)) (C.zSector.detLin (C.rhoZ u))
  map_add' u u' := by funext d; rcases d with d | d <;> simp
  map_smul' a u := by funext d; rcases d with d | d <;> simp

/-- The outputs as a linear map of the labelled record. -/
def outLinP : (C.Lbl → F2) →ₗ[F2] (C.POut → F2) where
  toFun u := Sum.elim (C.xSector.outLin (C.rhoX u)) (C.zSector.outLin (C.rhoZ u))
  map_add' u u' := by funext d; rcases d with d | d <;> simp
  map_smul' a u := by funext d; rcases d with d | d <;> simp

/-- **The detector matrix of the circuit**: the detectors of both sectors as parities of the
record. -/
noncomputable def detP : Matrix C.PDet (Fin (FOp.nMeas (LOp.circ (C.ops π)))) F2 :=
  LOp.lmat (C.ops π) fun d ℓ => C.detLinP (Pi.single ℓ 1) d

/-- **The output matrix of the circuit**: the logical outputs of both sectors as parities of the
record. -/
noncomputable def outP : Matrix C.POut (Fin (FOp.nMeas (LOp.circ (C.ops π)))) F2 :=
  LOp.lmat (C.ops π) fun o ℓ => C.outLinP (Pi.single ℓ 1) o

theorem detP_mulVec (v : Fin (FOp.nMeas (LOp.circ (C.ops π))) → F2) :
    C.detP π *ᵥ v = C.detLinP (LOp.push (C.ops π) v) := by
  funext d
  rw [detP, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.detLinP) _).symm

theorem outP_mulVec (v : Fin (FOp.nMeas (LOp.circ (C.ops π))) → F2) :
    C.outP π *ᵥ v = C.outLinP (LOp.push (C.ops π) v) := by
  funext d
  rw [outP, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.outLinP) _).symm

theorem push_fault_mulVec (e : C.PMech → F2) :
    LOp.push (C.ops π) (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (C.ops π))) *ᵥ e) =
      C.physFlip e := by
  rw [LinearMap.toMatrix'_mulVec]
  change LOp.push (C.ops π) (FOp.faultFlip e (LOp.circ (C.ops π))) = _
  rw [LOp.push_faultFlip, lflip_ops]

omit [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem detLinP_physFlip (e : C.PMech → F2) :
    C.detLinP (C.physFlip e) =
      Sum.elim (C.xSector.detLin (C.xSector.faultFun (C.fX e)))
        (C.zSector.detLin (C.zSector.faultFun (C.fZ e))) := by
  change Sum.elim (C.xSector.detFun _) (C.zSector.detFun _) = Sum.elim (C.xSector.detFun _)
    (C.zSector.detFun _)
  congr 1
  · refine C.xSector.detFun_congr (fun m => rfl) fun p hp => ?_
    have : C.xMeasBlk p.1 = false := by simpa [xSector] using hp
    simp [rhoX, physFlip, this]
  · refine C.zSector.detFun_congr (fun m => rfl) fun p hp => ?_
    have : C.xMeasBlk p.1 = true := hp
    simp [rhoZ, physFlip, this]

omit [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem outLinP_physFlip (e : C.PMech → F2) :
    C.outLinP (C.physFlip e) =
      Sum.elim (C.xSector.outLin (C.xSector.faultFun (C.fX e)))
        (C.zSector.outLin (C.zSector.faultFun (C.fZ e))) := by
  change Sum.elim (C.xSector.outLin _) (C.zSector.outLin _) = Sum.elim (C.xSector.outLin _)
    (C.zSector.outLin _)
  congr 1
  · refine C.xSector.outLin_congr fun p hp => ?_
    have : C.xMeasBlk p.1 = false := by simpa [xSector] using hp
    simp [rhoX, physFlip, this]
  · refine C.zSector.outLin_congr fun p hp => ?_
    have : C.xMeasBlk p.1 = true := hp
    simp [rhoZ, physFlip, this]

omit [DecidableEq κX] [DecidableEq κZ] in
theorem measHerm_ops : FOp.MeasHerm (LOp.circ (C.ops π)) := by
  refine LOp.measHerm_circ _ fun ℓ P h => ?_
  simp only [ops, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
  · obtain ⟨n, -, h⟩ := List.mem_flatMap.1 h
    simp only [stage, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · unfold slot at h; split_ifs at h
      · rcases List.mem_append.1 h with h | h <;>
          (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
      · simp at h
    · unfold zRound at h; split_ifs at h
      · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
        · cases ha
        · cases ha; exact LOp.Pauli.isHermitian_ofZ _
      · simp at h
    · unfold xRound at h; split_ifs at h
      · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
        · cases ha
        · cases ha; exact LOp.isHermitian_ofX _
      · simp at h
    · unfold layerOps at h; split_ifs at h
      · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
      · simp at h
  · unfold slot at h; split_ifs at h
    · rcases List.mem_append.1 h with h | h <;>
        (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
    · simp at h
  · obtain ⟨p, -, hp⟩ := LOp.mem_meass h
    cases hp
    split_ifs
    · exact LOp.isHermitian_ofX _
    · exact LOp.Pauli.isHermitian_ofZ _


/-! ### Frame variables -/

/-- The `Z`-type operator on `|0…0⟩` whose image after the preparation is the frame
configuration `(hX, hZ)`: `X` errors on the `|+⟩` blocks, `Z` errors on the `|0⟩` blocks. -/
def frameW (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2) : Fin B × ι → F2 :=
  fun p => if h : C.plusBlk p.1 = true then hX (⟨p.1, h⟩, p.2)
    else hZ (⟨p.1, by simpa [zSector] using h⟩, p.2)

/-- The fault configuration of a frame configuration of the two sectors. -/
def frameE (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2) : C.PMech → F2 :=
  Sum.elim (C.xSector.frameEmbed hX) (C.zSector.frameEmbed hZ)

/-- The operations after the fault slot `0`. -/
noncomputable def rest : List C.POp :=
  C.zRound π 0 ++ C.xRound π 0 ++ C.layerOps 0 ++ C.stages π 1 C.T ++ C.slot (C.T + 1) ++
    C.final

omit [DecidableEq κX] [DecidableEq κZ] in
theorem ops_eq : C.ops π = C.prep ++ (C.slot 0 ++ C.rest π) := by
  simp [ops, rest, stages, stage, List.range'_succ, List.append_assoc]

theorem dataErr_zero {β ι κ Lg : Type*} (S : SectorCircuit β ι κ Lg) (n : ℕ) :
    S.dataErr 0 n = 0 := by
  funext b q; simp [SectorCircuit.dataErr]

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem frameE_slot {n : ℕ} (hn : n ≠ 0) (hX : C.xSector.Frame → F2)
    (hZ : C.zSector.Frame → F2) {μ : C.PMech} {E : Pauli (Fin B × ι)}
    (h : LOp.fault μ E ∈ C.slot n) : C.frameE hX hZ μ = 0 := by
  unfold slot at h
  split_ifs at h with hn'
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨p, -, hp⟩ := LOp.mem_faults h <;>
      cases hp <;>
      simp [frameE, SectorCircuit.frameEmbed_inl, hn]
  · simp at h

omit [Fintype ι] [Fintype κX] [DecidableEq κX] [DecidableEq κZ] in
theorem frameE_zRound (n : ℕ) (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2)
    {μ : C.PMech} {E : Pauli (Fin B × ι)} (h : LOp.fault μ E ∈ C.zRound π n) :
    C.frameE hX hZ μ = 0 := by
  unfold zRound at h
  split_ifs at h
  · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
    · cases ha; simp [frameE, SectorCircuit.frameEmbed_inr]
    · cases ha
  · simp at h

omit [Fintype ι] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem frameE_xRound (n : ℕ) (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2)
    {μ : C.PMech} {E : Pauli (Fin B × ι)} (h : LOp.fault μ E ∈ C.xRound π n) :
    C.frameE hX hZ μ = 0 := by
  unfold xRound at h
  split_ifs at h
  · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
    · cases ha; simp [frameE, SectorCircuit.frameEmbed_inr]
    · cases ha
  · simp at h

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem not_fault_mem_layerOps (n : ℕ) {μ : C.PMech} {E : Pauli (Fin B × ι)} :
    LOp.fault μ E ∉ C.layerOps n := by
  intro h
  unfold layerOps at h
  split_ifs at h
  · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
  · simp at h

omit [DecidableEq κX] [DecidableEq κZ] in
theorem frameE_rest (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2) (μ : C.PMech)
    (E : Pauli (Fin B × ι)) (h : LOp.fault μ E ∈ C.rest π) : C.frameE hX hZ μ = 0 := by
  simp only [rest, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact C.frameE_zRound π 0 hX hZ h
  · exact C.frameE_xRound π 0 hX hZ h
  · exact absurd h (C.not_fault_mem_layerOps 0)
  · obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
    have hn0 : n ≠ 0 := by rw [List.mem_range'] at hn; omega
    simp only [stage, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact C.frameE_slot hn0 hX hZ h
    · exact C.frameE_zRound π n hX hZ h
    · exact C.frameE_xRound π n hX hZ h
    · exact absurd h (C.not_fault_mem_layerOps n)
  · exact C.frameE_slot (by omega) hX hZ h
  · obtain ⟨p, -, hp⟩ := LOp.mem_meass h; cases hp

/-- **Frame variables are input-stabilizer elements**: the record flips of the frame
configuration `(hX, hZ)` are those of the `Z`-type operator `frameW hX hZ` on `|0…0⟩`, which
the Hadamards of the preparation turn into the frame errors. -/
theorem lflip_frame (hX : C.xSector.Frame → F2) (hZ : C.zSector.Frame → F2) :
    LOp.lflip 0 (C.ops π) (GenPauli.ofZ (C.frameW hX hZ) : Pauli (Fin B × ι)).toSymp =
      LOp.lflip (C.frameE hX hZ) (C.ops π) 0 := by
  have hs : LOp.fwdS 0 C.prep (GenPauli.ofZ (C.frameW hX hZ) : Pauli (Fin B × ι)).toSymp =
      blockSymp (C.xSector.dataErr (C.fX (C.frameE hX hZ)) 0)
        (C.zSector.dataErr (C.fZ (C.frameE hX hZ)) 0) := by
    rw [prep, LOp.fwdS_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
    funext i
    rcases i with ⟨b, q⟩ | ⟨b, q⟩
    · by_cases hb : C.plusBlk b = true
      · simp [GenPauli.toSymp, blockSymp, hb, SectorCircuit.dataErr, fX, frameE,
          SectorCircuit.frameEmbed_inl, frameW]
      · simp [GenPauli.toSymp, blockSymp, hb, SectorCircuit.dataErr, fX, frameE,
          SectorCircuit.frameEmbed_inl]
    · by_cases hb : C.plusBlk b = true
      · simp [GenPauli.toSymp, blockSymp, hb, SectorCircuit.dataErr, fZ, frameE,
          SectorCircuit.frameEmbed_inl]
      · simp [GenPauli.toSymp, blockSymp, hb, SectorCircuit.dataErr, fZ, frameE,
          SectorCircuit.frameEmbed_inl, frameW]
  rw [ops_eq]
  conv_lhs => rw [LOp.lflip_append, LOp.lflip_append, lflip_prep, lflip_slot, hs, fwdS_slot,
    show C.fX 0 = 0 from rfl, show C.fZ 0 = 0 from rfl, dataErr_zero, dataErr_zero, add_zero,
    add_zero, zero_add, zero_add]
  conv_rhs => rw [LOp.lflip_append, LOp.lflip_append, lflip_prep, fwdS_prep_zero, lflip_slot,
    ← blockSymp_zero, fwdS_slot, zero_add, zero_add, zero_add, zero_add]
  exact (LOp.lflip_congr _ (fun μ E h => (C.frameE_rest π hX hZ μ E h).symm) _).1

/-! ### The record model of the circuit and its decoding problem -/

/-- The detectors vanish on every fault-free record of positive Born-rule probability. -/
def DetOK : Prop :=
  ∀ v, FOp.probR 0 (LOp.circ (C.ops π)) (LOp.zeroStab (Fin B × ι)) v ≠ 0 → C.detP π *ᵥ v = 0

section RecordModel

variable {π} (L : FOp.StabLaw (LOp.circ (C.ops π)) (LOp.zeroStab (Fin B × ι))) (hdet : C.DetOK π)

theorem sector_det_fault {β ι' κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    (S : SectorCircuit β ι' κ Lg) (g : S.Mech → F2) :
    S.recordModel.det *ᵥ (S.recordModel.fault *ᵥ g) = S.detLin (S.faultFun g) := by
  simp only [SectorCircuit.recordModel, LinearMap.toMatrix'_mulVec]
  rfl

theorem sector_out_fault {β ι' κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    (S : SectorCircuit β ι' κ Lg) (g : S.Mech → F2) :
    S.recordModel.out *ᵥ (S.recordModel.fault *ᵥ g) = S.outLin (S.faultFun g) := by
  simp only [SectorCircuit.recordModel, LinearMap.toMatrix'_mulVec]
  rfl

/-- **The detectors flipped by a fault configuration are those of the two sectors.** -/
theorem det_fault_mulVec (f : C.PMech → F2) :
    (L.recordModel (C.detP π) hdet (C.outP π)).det *ᵥ
        ((L.recordModel (C.detP π) hdet (C.outP π)).fault *ᵥ f) =
      Sum.elim (C.xSector.recordModel.det *ᵥ (C.xSector.recordModel.fault *ᵥ C.fX f))
        (C.zSector.recordModel.det *ᵥ (C.zSector.recordModel.fault *ᵥ C.fZ f)) := by
  change C.detP π *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (C.ops π))) *ᵥ f) = _
  rw [detP_mulVec, push_fault_mulVec, detLinP_physFlip, sector_det_fault, sector_det_fault]

/-- **The outputs flipped by a fault configuration are those of the two sectors.** -/
theorem out_fault_mulVec (f : C.PMech → F2) :
    (L.recordModel (C.detP π) hdet (C.outP π)).out *ᵥ
        ((L.recordModel (C.detP π) hdet (C.outP π)).fault *ᵥ f) =
      Sum.elim (C.xSector.recordModel.out *ᵥ (C.xSector.recordModel.fault *ᵥ C.fX f))
        (C.zSector.recordModel.out *ᵥ (C.zSector.recordModel.fault *ᵥ C.fZ f)) := by
  change C.outP π *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ (C.ops π))) *ᵥ f) = _
  rw [outP_mulVec, push_fault_mulVec, outLinP_physFlip, sector_out_fault, sector_out_fault]

variable [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ]

/-- **A logical fault configuration of the circuit is logical in one of the sectors.** The
frame configurations of the sectors are frame flips of the Born-rule record, because the
corresponding operators stabilize the input `|0…0⟩` (`lflip_frame`). -/
theorem isLogical_sector (f : C.PMech → F2)
    (hf : (L.recordModel (C.detP π) hdet (C.outP π)).problem.IsLogical f) :
    C.xSector.recordModel.problem.IsLogical (C.fX f) ∨
      C.zSector.recordModel.problem.IsLogical (C.fZ f) := by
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
  change C.outP π *ᵥ (L.frame *ᵥ g) = _
  rw [hg, outP_mulVec, LOp.push_flipVec, lflip_frame, lflip_ops, outLinP_physFlip, ← hgX,
    ← hgZ, SectorCircuit.frameLogical_mulVec, SectorCircuit.frameLogical_mulVec]
  simp only [SectorCircuit.recordModel, LinearMap.toMatrix'_mulVec]
  rfl

theorem hammingNorm_comp_le {α β : Type*} [Fintype α] [Fintype β] (f : β → F2) {g : α → β}
    (hg : Function.Injective g) : hammingNorm (f ∘ g) ≤ hammingNorm f := by
  unfold hammingNorm
  exact Finset.card_le_card_of_injOn g (fun a ha => by simpa using ha) hg.injOn

/-- **Transversal spread of the circuit** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal*, with `t = 1`): a logical fault configuration has weight at least the distance
`d` of the code. -/
theorem dist_spread {d : ℕ}
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ) (f : C.PMech → F2)
    (hf : (L.recordModel (C.detP π) hdet (C.outP π)).problem.IsLogical f) :
    d ≤ 1 * hammingNorm f := by
  rcases C.isLogical_sector L hdet f hf with h | h
  · refine (C.xSector.dist_spread hdistX hindZ _ h).trans ?_
    rw [one_mul, one_mul]
    exact hammingNorm_comp_le f Sum.inl_injective
  · refine (C.zSector.dist_spread hdistZ hindX _ h).trans ?_
    rw [one_mul, one_mul]
    exact hammingNorm_comp_le f Sum.inr_injective

theorem col_eq (f : C.PMech → F2) :
    (L.recordModel (C.detP π) hdet (C.outP π)).problem.H *ᵥ f =
      Sum.elim (C.xSector.recordModel.problem.H *ᵥ C.fX f)
        (C.zSector.recordModel.problem.H *ᵥ C.fZ f) := by
  rw [RecordModel.problem_H_mulVec, det_fault_mulVec, RecordModel.problem_H_mulVec,
    RecordModel.problem_H_mulVec]

theorem col_inl (μ : C.xSector.Mech) :
    (L.recordModel (C.detP π) hdet (C.outP π)).problem.H.col (.inl μ) =
      Sum.elim (C.xSector.recordModel.problem.H.col μ) (0 : C.zSector.Det → F2) := by
  rw [← mulVec_single_one, col_eq, ← mulVec_single_one]
  congr 1
  · congr 1; funext ν; simp [fX, Pi.single_apply]
  · rw [show C.fZ (Pi.single (Sum.inl μ) 1) = 0 by funext ν; simp [fZ], mulVec_zero]

theorem col_inr (μ : C.zSector.Mech) :
    (L.recordModel (C.detP π) hdet (C.outP π)).problem.H.col (.inr μ) =
      Sum.elim (0 : C.xSector.Det → F2) (C.zSector.recordModel.problem.H.col μ) := by
  rw [← mulVec_single_one, col_eq, ← mulVec_single_one]
  congr 1
  · rw [show C.fX (Pi.single (Sum.inr μ) 1) = 0 by funext ν; simp [fX], mulVec_zero]
  · congr 1; funext ν; simp [fZ, Pi.single_apply]

theorem row_inl (d : C.xSector.Det) :
    (L.recordModel (C.detP π) hdet (C.outP π)).problem.H.row (.inl d) =
      Sum.elim (C.xSector.recordModel.problem.H.row d) (0 : C.zSector.Mech → F2) := by
  funext μ
  rcases μ with μ | μ
  · exact congrFun (C.col_inl L hdet μ) (.inl d)
  · exact congrFun (C.col_inr L hdet μ) (.inl d)

theorem row_inr (d : C.zSector.Det) :
    (L.recordModel (C.detP π) hdet (C.outP π)).problem.H.row (.inr d) =
      Sum.elim (0 : C.xSector.Mech → F2) (C.zSector.recordModel.problem.H.row d) := by
  funext μ
  rcases μ with μ | μ
  · exact congrFun (C.col_inl L hdet μ) (.inr d)
  · exact congrFun (C.col_inr L hdet μ) (.inr d)

/-- **The degree of the decoding problem of the circuit**: at most `(r + 2) · max c 3` for
checks of row weight `≤ r` and column weight `≤ c`. -/
theorem degree_le {r c : ℕ} (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c) (μ : C.PMech) :
    ((L.recordModel (C.detP π) hdet (C.outP π)).problem.adjGraph.neighborFinset μ).card ≤
      (r + 2) * max c 3 := by
  have h := (L.recordModel (C.detP π) hdet (C.outP π)).problem.degree_adjGraph_le
    (r := r + 1 + 2) (c := max c (2 + 1)) (fun k => ?_) (fun i => ?_) μ
  · simpa [show r + 1 + 2 - 1 = r + 2 by omega] using h
  · rcases k with d | d
    · rw [row_inl, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, add_zero]
      exact C.xSector.hammingNorm_row_le (a := 2) (by norm_num) hrowZ
        (fun n => (C.layers n).xMat_rowWeightLe) d
    · rw [row_inr, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, zero_add]
      exact C.zSector.hammingNorm_row_le (a := 2) (by norm_num) hrowX
        (fun n => (C.layers n).zMat_rowWeightLe) d
  · rcases i with ν | ν
    · rw [col_inl, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, add_zero]
      exact C.xSector.hammingNorm_col_le (a := 2) (by norm_num) hcolZ
        (fun n => (C.layers n).xMat_colWeightLe) ν
    · rw [col_inr, F2.hammingNorm_sumElim]
      simp only [hammingNorm_zero, zero_add]
      exact C.zSector.hammingNorm_col_le (a := 2) (by norm_num) hcolX
        (fun n => (C.layers n).zMat_colWeightLe) ν

end RecordModel

end CNOTCircuit

end AFT
