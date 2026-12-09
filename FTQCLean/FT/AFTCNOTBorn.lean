/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTLabelledGates
import FTQCLean.FT.AFTCNOTLayer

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
* `AFT.CNOTCircuit.hdet`: the detectors of the two sectors are deterministic parities of the
  Born-rule records.
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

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
      · subst hb0; simp [hb, Ne.symm hb]; decide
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

theorem partner_of_tgt (L : TransversalCSSLayer B) {b c : Fin B} (h : L.gate b = .cnotTgt c) :
    L.partner b = c := by
  unfold partner; rw [h]

theorem partner_of_ctrl (L : TransversalCSSLayer B) {b t : Fin B} (h : L.gate b = .cnotCtrl t) :
    L.partner b = t := by
  unfold partner; rw [h]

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
      | cnotTgt c => simp [partner_of_tgt L hg]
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
        · simp [partner_of_tgt L ht]
        · rintro ⟨b, q⟩ hb hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          obtain ⟨c, hc⟩ := hb
          rw [partner_of_tgt L hc, ite_eq_right_iff]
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
        rw [partner_of_tgt L hc, ite_eq_right_iff]
        rintro h
        have := (L.tgt_pair _ _ hc).2
        rw [show c = i.1 from congrArg Prod.fst h, hg] at this
        cases this
      | hadamard => exact absurd hg (hL _)
      | cnotTgt c' =>
        refine (add_eq_left.2 (Finset.sum_eq_zero fun p hp => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨c, hc⟩ := hp
        rw [partner_of_tgt L hc, ite_eq_right_iff]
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
    rw [partner_of_tgt L hc] at h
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
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] (C : CNOTCircuit B ι κX κZ LX LZ)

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

theorem fwdS_zRound (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (C.zRound π n) s = s := by
  unfold zRound; split_ifs
  · exact LOp.fwdS_trips _ _ _ _
  · rfl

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
    · have : m.val ≠ n := fun hm => h (hm ▸ m.2)
      simp [LOp.lflip, zRoundFlip, this]
    · rfl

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
    · have : m.val ≠ n := fun hm => h (hm ▸ m.2)
      simp [LOp.lflip, xRoundFlip, this]
    · rfl

theorem blockSymp_zero : blockSymp (0 : Matrix (Fin B) ι F2) 0 = 0 := by
  funext i; rcases i with p | p <;> rfl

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

theorem lflip_layerOps (e : C.PMech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (C.layerOps n) s = 0 := by
  unfold layerOps
  split_ifs
  · exact LOp.lflip_gates _ _ _
  · rfl

theorem fwdS_prep_zero (e : C.PMech → F2) : LOp.fwdS e C.prep 0 = 0 := by
  rw [prep, show (0 : Symp (Fin B × ι) F2) = (1 : Pauli (Fin B × ι)).toSymp from
    (GenPauli.toSymp_one).symm, LOp.fwdS_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
  funext i; rcases i with p | p <;> simp [GenPauli.toSymp]

theorem lflip_prep (e : C.PMech → F2) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e C.prep s = 0 :=
  LOp.lflip_gates _ _ _

/-- The record flips of the final measurements on the frame with parts `X`, `Z`. -/
def finalFlip (X Z : Matrix (Fin B) ι F2) : C.Lbl → F2 :=
  Sum.elim 0 (Sum.elim 0 fun p => if C.xMeasBlk p.1 then Z p.1 p.2 else X p.1 p.2)

theorem fwdS_final (e : C.PMech → F2) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e C.final s = s :=
  LOp.fwdS_meass _ _ _ _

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

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] (C : CNOTCircuit B ι κX κZ LX LZ) (π : C.Pivots)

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
    · intro hm; exact absurd (Finset.mem_range.2 m.2) hm
  · simp only [Pi.add_apply, Finset.sum_apply, zRoundFlip, xRoundFlip, finalFlip, Sum.elim_inr,
      Sum.elim_inl, Pi.zero_apply, zero_add, add_zero]
    rw [Finset.sum_eq_single m.val]
    · simp only [ite_true]
      rfl
    · intro n _ hn; simp [Ne.symm hn]
    · intro hm; exact absurd (Finset.mem_range.2 m.2) hm
  · simp only [Pi.add_apply, Finset.sum_apply, zRoundFlip, xRoundFlip, finalFlip, Sum.elim_inr,
      Pi.zero_apply, Finset.sum_const_zero, zero_add, add_zero]
    simp only [physFlip, Sum.elim_inr, SectorCircuit.faultFun, Sum.elim_inr]
    rfl

end CNOTCircuit

end AFT
