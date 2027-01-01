/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Frames
/-!
# Lemma 15.7: the \*-decoder of the Steane gadgets

The gadget half of the decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67): one level of the
Steane simulation with its waiting steps has the data of a \*-decoder in Heisenberg form, in
the basis in which the cells of the preparations of the positions `0`, `1`, `3` of the data
block of every preparation gadget are Hadamard transformed and the measured ancillas of the
measurement gadgets are disentangled from the cells of their measurements (`QHam.StarShiftB`
with `QHam.decB E σ`). In this basis the seven cells of the preparations of a
data block hold the block that the gadget replaces, in the basis of the preparation, like the
record of a transversal measurement. The decoded configuration is: on the cell of a
measurement, the record of the tracking decoder; on the cell of a preparation, the Steane
decoding of these seven cells in the frame tracked before the gadget; on a qubit, the Steane
decoding of the seven qubits of its block at the end in the frame tracked at the end; `0` on
the cells of the gates. The logical shifts are the products of the logical shifts of these
blocks of seven bits (`QHam.blockShift`). The fault runs with bad locations in `Ω` are fixed by
the logical stabilizers avoiding `Ω` because a good extended rectangle acts on the decoded
configuration as its ideal location (Section 14.4.2, the proof of Theorem 14.4 rectangle by
rectangle).

Without the Hadamard transform the statement is false for the circuits that prepare a qubit
used before (see `FTQCLean.FT.Hamiltonian.UniformDecoder.Basis`); without the change of basis of the
measured ancillas it is false for every circuit with a measurement whose cell a spacetime
stabilizer flips (see `FTQCLean.FT.Hamiltonian.UniformDecoder.Uncopy`).

## Main statements

* `QHam.starShiftB`, `QHam.exists_starShiftB`: the \*-decoder data of one level, in the
  changed basis, from the blocks of `QHam.starFam` and the lift of
  `QHam.exists_lift_gpM`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The \*-decoder data of one level from the blocks of the decoder**: the basis of the
decoder (`QHam.decB`), the decoded configuration and the logical shifts of the blocks of
`QHam.starFam`, for a circuit whose locations, waits included, act on prepared qubits
(`hW`). -/
noncomputable def starShiftB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) : StarShiftB E σ where
  B := decB E σ
  B_inner := decB_inner E σ
  B_rec _ _ h := decB_rec E σ h
  T := cfgT (IsLive E)
  dC := (starFam E σ).dCfg (IsLive E)
  sh := (starFam E σ).shCfg (IsLive E)
  dC_mem := (starFam E σ).dCfg_mem (IsLive E)
  sh_add t _ t' _ := BlockFam.shCfg_add (IsLive E) (starFam_isOk E σ) t t'
  sh_inner t _ := BlockFam.shCfg_inner (IsLive E) (starFam_isOk E σ) t
  sh_fibre _ ht _ _ h := BlockFam.shCfg_fibre (IsLive E) (starFam_isOk E σ) ht h
  rec_dC := regRec_dCfg_starFam E σ
  stab_mem := stab_flip_mem_cfgT E
  fix Ω V hV Φ hΦ M hM := by
    let Λ : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :=
      { toFun := fun ξ p => V.mono ((starFam E σ).dCfg (IsLive E) p) *
          (starFam E σ).shCfg (IsLive E) (V.flip, V.pauli.x) (decB E σ ξ) p -
            decB E σ ξ p
        map_add' := fun ξ ξ' => by
          funext p
          simp only [map_add, Pi.add_apply]
          ring
        map_smul' := fun c ξ => by
          funext p
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hmem : runC (ftW E σ).prog M ∈ LinearMap.ker Λ := by
      refine (Submodule.span_le.mpr ?_) (runC_mem_span_gpM (ftW E σ) Φ hM)
      rintro _ ⟨G, hG, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun p => ?_)
      exact sub_eq_zero.mpr (fix_gpM E σ hW hσ hV hΦ hG p)
    funext p
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hmem) p)

/-- **The \*-decoder of one level** (Lemma 15.7, eq. (15.67); Section 14.4.2): one level of the
Steane simulation with its waiting steps has, in the basis of the decoder (`QHam.decB`),
decoded configurations and logical shifts for which the
fault runs with bad locations in `Ω` are fixed by the logical stabilizers avoiding `Ω`, for
every `Ω`. Every location of `E`, waits included, acts on prepared qubits (`hW`). -/
theorem exists_starShiftB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ S : StarShiftB E σ, S.B = decB E σ :=
  ⟨starShiftB E σ hW hσ, rfl⟩

end QHam
