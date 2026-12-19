/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Star

/-!
# Lemma 15.7: the \*-decoder after a change of basis of the cells of the preparations

In the model of `QCoh` a preparation records in its cell the value that the qubit had before, in
the basis of the preparation. The gadget of a preparation of `|0̄⟩` prepares the seven qubits of
the block, three of them in the basis `X`; when the block was used before, the seven cells hold
the old block, four positions in the basis `Z` and three in the basis `X`. The ideal decoder
`𝒟` of Gottesman's Lemma 15.7, eq. (15.67), reads the old logical value from all seven
positions in one basis, so it is not a function of the configuration: it is such a function
after a Hadamard transform of the three cells (`QHam.cellHad`).

**The form `QHam.StarShift` is too narrow for the circuits that prepare a used qubit.** Take
three qubits in the state `|000⟩ + |111⟩`, a measurement `m` of the first, a measurement `m₂`
of the third and then a preparation `l` of the second. The spacetime stabilizers `(-1)^(l + m₂)`
and `(-1)^(m + l)` avoid `m` and `m₂` respectively. In the simulation, the run `A` with a
logical flip of the first block inside the extended rectangle of `m` and one fault at the
preparation of the position `2` of the gadget of `l` flipping its cell, and the run `B` with a
logical flip of the third block inside the extended rectangle of `m₂`, have a common
configuration `p` of nonzero amplitude (the cells of the positions `0`, `1`, `3` take all
values in both; the two runs differ there by signs). The field `fix` asks `dC p l = dC p m₂`
for `A` and `dC p l = dC p m` for `B`, and the decoded records of `m` and `m₂` at `p` differ.
So no `QHam.StarShift` exists for this circuit, while the decoder that first applies the
Hadamard transform separates `A` and `B`. This file states the data of the \*-decoder in a
changed basis (`QHam.StarShiftB`) and derives the decoder for all sets of locations from it.

## Main definitions

* `QHam.cellHad`: the Hadamard transform of a set of cells.
* `QHam.prepCells`: the cells that the decoder transforms.
* `QHam.StarShiftB`: the data of `QHam.StarShift` for the fault runs in a changed basis.

## Main statements

* `QHam.StarShiftB.exists_uniformDecoder`: the data give a decoder for all sets of locations.
* `QHam.cellHad_inner`, `QHam.cellHad_single_ne_zero`: the transform is an isometry and
  changes only its cells.
* `QHam.decR_eq_of_forall_meas`: the decoded record depends on the cells of the measurements.
* `QHam.decR_of_cellHad_prepCells_ne_zero`: the transform of the cells of the preparations of the
  data blocks keeps the decoded record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The Hadamard transform of a set of cells -/

section CellHad

variable {L Q : Type} [Fintype L] [DecidableEq L]

/-- The sign of two registers on the cells of `C`: `-1` to the number of the cells of `C` where
both are `1`. -/
def cellSign (C : Finset L) (s s' : L → Bool) : ℂ :=
  ∏ l ∈ C, if s l && s' l then -1 else 1

/-- **The Hadamard transform of the cells of `C`**: the amplitude at a configuration is the
sum, over the registers that agree with it outside `C`, of the amplitudes with the sign of the
two registers on `C`, divided by `√2` for every cell of `C`. -/
noncomputable def cellHad (C : Finset L) : (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ) where
  toFun ξ p := ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card *
    ∑ s : L → Bool, if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 * ξ (s, p.2) else 0
  map_add' ξ ξ' := by
    funext p
    simp only [Pi.add_apply]
    rw [← mul_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    split_ifs
    · ring
    · simp
  map_smul' c ξ := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · ring
    · simp

theorem cellHad_apply (C : Finset L) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C ξ p = ((Real.sqrt 2 : ℂ)⁻¹) ^ C.card *
      ∑ s : L → Bool,
        if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 * ξ (s, p.2) else 0 :=
  rfl

-- SKEL unit=g15.ls_basis size=M route=induction on C: one cell is the 2x2 Hadamard matrix
/-- **The Hadamard transform of a set of cells preserves the inner product.** -/
theorem cellHad_inner [Fintype Q] [DecidableEq Q] (C : Finset L) (ξ ξ' : Cfg L Q → ℂ) :
    ∑ p, star (cellHad C ξ p) * cellHad C ξ' p = ∑ p, star (ξ p) * ξ' p :=
  sorry

-- SKEL unit=g15.ls_basis size=S route=the sum has one term, which vanishes unless the two agree
/-- **The Hadamard transform of a set of cells changes only these cells**: the transform of a
configuration is supported on the configurations with the same qubits and the same cells
outside the set. -/
theorem cellHad_single_ne_zero [Fintype Q] (C : Finset L) {p p' : Cfg L Q}
    (h : cellHad C (Pi.single p 1) p' ≠ 0) : p'.2 = p.2 ∧ ∀ l, l ∉ C → p'.1 l = p.1 l :=
  sorry

-- SKEL unit=g15.ls_basis size=M route=apply twice; the sum of the signs over the middle register
/-- **The Hadamard transform of a set of cells is an involution.** -/
theorem cellHad_comp_self (C : Finset L) :
    cellHad (Q := Q) C ∘ₗ cellHad C = LinearMap.id :=
  sorry

end CellHad

/-! ### The decoded record reads the cells of the measurements -/

/-- **The record read from a register depends on the cells of the measurements only.** -/
theorem regRec_congr_meas {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ x ∈ P, ∀ q, x.2 = .meas q → s x.1 = s' x.1) : regRec P s = regRec P s' := by
  unfold regRec
  generalize (0 : L → Bool) = r
  induction P generalizing r with
  | nil => rfl
  | cons x P ih =>
    simp only [List.foldl_cons]
    have e : qupd x.1 x.2 (s x.1) r = qupd x.1 x.2 (s' x.1) r := by
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q => rw [h (l, .meas q) List.mem_cons_self q rfl]
      | _ => rfl
    rw [e]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- **The decoded record depends on the cells of the measurements only**: two configurations of
the simulation whose registers agree on the cells of the measurements have the same decoded
record. -/
theorem decR_eq_of_forall_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : ∀ x ∈ (ftW E σ).prog, ∀ q, x.2 = .meas q → p.1 x.1 = p'.1 x.1) :
    decR E σ p = decR E σ p' := by
  unfold decR decP
  rw [regRec_congr_meas (ftW E σ).prog h]

/-! ### The cells of the preparations of the data blocks -/

/-- **The cells transformed by the decoder**: the cells of the preparations of the positions
`0`, `1`, `3` of the data block in the gadget of every preparation of `E` (after its waits on
unprepared qubits are turned into preparations). The gadget prepares these three positions in
the other basis than the four others; after the Hadamard transform of their cells the seven
cells of the data block hold the old block in the basis of the preparation. -/
noncomputable def prepCells (E : STower.Circuit Out) (σ : E.L → ℕ) : Finset (ftW E σ).L :=
  open Classical in
  univ.filter fun c => ∃ x ∈ E.fixC.prog, (∃ q, x.2 = Op.prep q) ∧
    ∃ i : Fin 7, (i = 0 ∨ i = 1 ∨ i = 3) ∧
      c = Sum.inl (gs E.fixC.prog x.1 (Sum.inl (Sum.inl (0, Sum.inl i))))

-- SKEL unit=g15.ls_basis size=M route=cellHad_single_ne_zero; these cells are preparations
/-- **The Hadamard transform of the cells of the preparations keeps the decoded record**: it
sends a configuration of the simulation to configurations with the same decoded record. -/
theorem decR_of_cellHad_prepCells_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : cellHad (prepCells E σ) (Pi.single p 1) p' ≠ 0) : decR E σ p' = decR E σ p :=
  sorry

/-! ### The \*-decoder in a changed basis -/

/-- **The \*-decoder of one level in Heisenberg form, in a changed basis** (Section 14.4.2;
Lemma 15.7, eq. (15.67)): an isometry `B` of the amplitude vectors of the simulation that
keeps the decoded record, and the data of `QHam.StarShift` (decoded configurations in a
subgroup `T`, logical shifts) for which the images under `B` of the fault runs with bad
locations in `Ω` are fixed by the logical image of every spacetime stabilizer of `E` avoiding
`Ω`. With `B` the identity this is `QHam.StarShift`. -/
structure StarShiftB (E : STower.Circuit Out) (σ : E.L → ℕ) where
  /-- The change of basis. -/
  B : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
  B_inner : ∀ ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ,
    ∑ p, star (B ξ p) * B ξ' p = ∑ p, star (ξ p) * ξ' p
  /-- The change of basis keeps the decoded record. -/
  B_rec : ∀ p p', B (Pi.single p 1) p' ≠ 0 → decR E σ p' = decR E σ p
  /-- The subgroup of the decoded configurations. -/
  T : AddSubgroup (Cfg E.L E.Q)
  /-- The decoded configuration. -/
  dC : Cfg (ftW E σ).L (ftW E σ).Q → Cfg E.L E.Q
  /-- The logical shifts. -/
  sh : Cfg E.L E.Q →
    (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
  dC_mem : ∀ p, dC p ∈ T
  sh_add : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t'
  sh_inner : ∀ t ∈ T, ∀ ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ,
    ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p
  sh_fibre : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → dC p' + t = dC p
  /-- The decoded configuration carries the decoded record. -/
  rec_dC : ∀ p, regRec E.prog (dC p).1 = decR E σ p
  /-- The shifts of the spacetime stabilizers are decoded shifts. -/
  stab_mem : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V → (V.flip, V.pauli.x) ∈ T
  /-- The fault runs with bad locations in `Ω`, in the changed basis, are fixed by the logical
  stabilizers avoiding `Ω` (Lemma 15.7, eq. (15.63), in Heisenberg form). -/
  fix : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V →
    ∀ Φ : Finset (ftW E σ).L, badW E σ Φ ⊆ Ω → ∀ M ∈ Frames (ftW E σ) Φ,
      (fun p => V.mono (dC p) * sh (V.flip, V.pauli.x) (B (runC (ftW E σ).prog M)) p) =
        B (runC (ftW E σ).prog M)

/-- The \*-decoder data in the given basis are data in a changed basis, with the identity. -/
def StarShift.toB {E : STower.Circuit Out} {σ : E.L → ℕ} (S : StarShift E σ) :
    StarShiftB E σ where
  B := LinearMap.id
  B_inner _ _ := rfl
  B_rec p p' h := by
    classical
    have hp : p' = p := by
      by_contra hne
      exact h (by simp [hne])
    rw [hp]
  T := S.T
  dC := S.dC
  sh := S.sh
  dC_mem := S.dC_mem
  sh_add := S.sh_add
  sh_inner := S.sh_inner
  sh_fibre := S.sh_fibre
  rec_dC := S.rec_dC
  stab_mem := S.stab_mem
  fix := S.fix

/-- A vector is the combination of the configurations with its amplitudes. -/
theorem eq_sum_single {X : Type} [Fintype X] [DecidableEq X] (ξ : X → ℂ) :
    ξ = ∑ p, ξ p • (Pi.single p 1 : X → ℂ) := by
  funext q
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The \*-decoder data in a changed basis give a decoder for all sets of locations**
(Lemma 15.7, eq. (15.67)): the decoder of the data after the change of basis; the junk is the
space of the configurations of the simulation. -/
theorem StarShiftB.exists_uniformDecoder {E : STower.Circuit Out} {σ : E.L → ℕ}
    (S : StarShiftB E σ) (hE : PrepFirstH E.gates ∅ E.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec := by
  classical
  obtain ⟨Dec, hin, hsup, hsh, hmul⟩ :=
    exists_shiftDecoder S.T S.dC S.sh S.dC_mem S.sh_add S.sh_inner S.sh_fibre
  refine ⟨Cfg (ftW E σ).L (ftW E σ).Q, inferInstance, Dec ∘ₗ S.B,
    ⟨fun ξ ξ' => (hin _ _).trans (S.B_inner ξ ξ'), fun p q h => ?_⟩, fun Ω ξ hξ => ?_⟩
  · obtain ⟨p', hp', hq⟩ :
        ∃ p', S.B (Pi.single p 1) p' ≠ 0 ∧ Dec (Pi.single p' 1) q ≠ 0 := by
      by_contra! hc
      refine h ?_
      rw [LinearMap.comp_apply, eq_sum_single (S.B (Pi.single p 1)), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : S.B (Pi.single p 1) p' = 0
      · rw [h0, zero_mul]
      · rw [hc p' h0, mul_zero]
    rw [hsup p' q hq]
    exact (S.rec_dC p').trans (S.B_rec p p' hp')
  · rw [badRuns_eq_span] at hξ
    refine (Submodule.span_le (p := (slices _ (runSpanC E Ω)).comap (Dec ∘ₗ S.B))).mpr ?_ hξ
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩
    refine slices_mono _ (stabFix_le_runSpanC E hE Ω) fun j => mem_stabFix.mpr fun V hV => ?_
    rw [PFrame.act_eq_mono]
    funext y
    have e := congrArg (fun η => Dec η (y, j)) (S.fix Ω V hV Φ hΦ M hM)
    simp only [hmul (fun y => V.mono y)] at e
    rw [hsh _ (S.stab_mem Ω V hV)] at e
    exact e

end QHam
