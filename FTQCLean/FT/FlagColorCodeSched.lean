/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleMixed
import FTQCLean.FT.FlagTwoBlock
import FTQCLean.FT.CodeDistances
import FTQCLean.Stabilizer.ColorCodeTri61
import FTQCLean.Stabilizer.ColorCodeTri91

/-!
# Flag error correction of 2D color codes up to half the distance

Every face of a 2D color complex with between two and six vertices is measured, once as an
`X`-check and once as a `Z`-check, by a flag circuit with a schedule for its weight
(`PauliFrame.ColorFlag.sched`: no flag on two gates, one flag on three and four gates, two flags
on five gates and three flags on six gates). Every such schedule satisfies the core for one fault
less than its weight, so by `PauliFrame.mixed_flagShorEC_isFTEC` the block-restart protocol
corrects `t` faults whenever the `X`- and `Z`-distances are at least `2 t + 1`
(`PauliFrame.ColorFlag.flagShorEC_isFTEC`). The gate order inside a face is arbitrary.

This applies to the triangular `6.6.6` color codes, whose faces have four or six vertices:
`[[19, 1, 5]]` for two faults, `[[37, 1, 7]]` for three, `[[61, 1, 9]]` for four and
`[[91, 1, 11]]` for five faults.

## Main statements

* `PauliFrame.ColorFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction of 2D color
  codes with faces of two to six vertices, up to half the distance.
* `PauliFrame.ColorFlag.tri19_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri37_flagShorEC_isFTEC`,
  `PauliFrame.ColorFlag.tri61_flagShorEC_isFTEC`, `PauliFrame.ColorFlag.tri91_flagShorEC_isFTEC`:
  the triangular `6.6.6` codes of distance `5`, `7`, `9` and `11`.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace ColorFlag

/-- The number of flags of the schedule for weight `w`. -/
def schedNf : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | _ => 0

/-- The number of flag gates of the schedule for weight `w`. -/
def schedNc : ℕ → ℕ
  | 3 => 2
  | 4 => 2
  | 5 => 4
  | 6 => 6
  | _ => 0

/-- The schedule without flags. -/
def noFlag (w : ℕ) : FlagSchedule w 0 0 where
  slot := ![]
  fl := ![]
  openS := ![]
  closeS := ![]
  openC := ![]
  closeC := ![]

/-- The schedule used for a check of weight `w`. -/
def sched : (w : ℕ) → FlagSchedule w (schedNf w) (schedNc w)
  | 0 => noFlag 0
  | 1 => noFlag 1
  | 2 => noFlagTwo
  | 3 => oneFlagThree
  | 4 => oneFlagFour
  | 5 => twoFlagFive
  | 6 => threeFlagSix
  | w + 7 => noFlag (w + 7)

theorem sched_core {w : ℕ} (h2 : 2 ≤ w) (h6 : w ≤ 6) : (sched w).Core (w - 1) := by
  interval_cases w
  · exact noFlagTwo_core
  · exact oneFlagThree_core
  · exact oneFlagFour_core
  · exact twoFlagFive_core
  · exact (threeFlagSix_core_five).of_pred 5

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Nonempty F]
  (K : ColorComplex2D V F)

omit [DecidableEq F] in
/-- The face numbered `j` modulo the number of faces. -/
noncomputable def elem (j : ℕ) : F :=
  (Fintype.equivFin F).symm ⟨j % Fintype.card F, Nat.mod_lt _ Fintype.card_pos⟩

omit [DecidableEq F] in
theorem elem_index (f : F) : elem (Fintype.equivFin F f : ℕ) = f := by
  simp only [elem, Nat.mod_eq_of_lt (Fintype.equivFin F f).2, Fin.eta, Equiv.symm_apply_apply]

omit [DecidableEq F] in
/-- The face of generator `j`: face `j` for `j < |F|` (an `X`-check), otherwise face `j - |F|`
(a `Z`-check). -/
noncomputable def face (j : ℕ) : F :=
  if j < Fintype.card F then elem j else elem (j - Fintype.card F)

/-- The weight of generator `j`. -/
noncomputable def w (j : ℕ) : ℕ := (K.face (face j)).card

/-- The vertices of face `f`, in the order of an enumeration. -/
noncomputable def pos (f : F) (k : Fin (K.face f).card) : V := ((K.face f).equivFin.symm k : V)

omit [Nonempty F] in
theorem pos_injective (f : F) : Function.Injective (pos K f) := fun _ _ h =>
  (K.face f).equivFin.symm.injective (Subtype.ext h)

omit [Nonempty F] in
theorem exists_pos_eq_iff (f : F) (v : V) : (∃ k, pos K f k = v) ↔ v ∈ K.face f := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ((K.face f).equivFin.symm k).2
  · intro hv
    exact ⟨(K.face f).equivFin ⟨v, hv⟩, by simp [pos]⟩

/-- The circuit of generator `j`: the gates on the vertices of its face, controlled `X` for
`j < |F|` and controlled `Z` otherwise. -/
noncomputable def circ (j : ℕ) : FlagCircuit V (w K j) :=
  ⟨pos K (face j), pos_injective K (face j),
    if j < Fintype.card F then Symp.mk 1 0 else Symp.mk 0 1⟩

theorem circ_pauli (j : ℕ) : (circ K j).pauli =
    if j < Fintype.card F then Symp.mk (K.checkMatrix.row (face j)) 0
    else Symp.mk 0 (K.checkMatrix.row (face j)) := by
  change push (pos K (face j)) (if j < Fintype.card F then Symp.mk 1 0 else Symp.mk 0 1) = _
  split_ifs
  · refine (TwoBlockFlag.push_mk_one_zero (pos_injective K _)).trans ?_
    congr 1
    funext v
    simp only [exists_pos_eq_iff, Matrix.row, ColorComplex2D.checkMatrix_apply]
  · refine (TwoBlockFlag.push_mk_zero_one (pos_injective K _)).trans ?_
    congr 1
    funext v
    simp only [exists_pos_eq_iff, Matrix.row, ColorComplex2D.checkMatrix_apply]

theorem circ_pauli_mem (j : ℕ) : (circ K j).pauli ∈ K.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, ColorComplex2D.toCSSCode, CSSCode.mem_hat_toStabCode,
    CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, circ_pauli]
  split_ifs
  · exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-- **The measured Paulis span the stabilizer space.** -/
theorem span_pauli :
    Submodule.span F2 (Set.range fun j : Fin (2 * Fintype.card F) => (circ K j).pauli) =
      K.toStabCode.hat := by
  refine span_eq_hat_ofCheck _ _ _ _ ?_ (fun f => ⟨⟨Fintype.equivFin F f, ?_⟩, ?_⟩)
    (fun f => ⟨⟨Fintype.equivFin F f + Fintype.card F, ?_⟩, ?_⟩)
  · rintro _ ⟨j, rfl⟩
    exact circ_pauli_mem K j
  · have := (Fintype.equivFin F f).2
    omega
  · simp only [circ_pauli, face, (Fintype.equivFin F f).2, ↓reduceIte, elem_index]
  · have := (Fintype.equivFin F f).2
    omega
  · simp only [circ_pauli, face, show ¬((Fintype.equivFin F f : ℕ) + Fintype.card F <
      Fintype.card F) by omega, ↓reduceIte, Nat.add_sub_cancel, elem_index]

/-- **Flag fault-tolerant error correction of 2D color codes up to half the distance.** If every
face has two to six vertices and the `X`- and `Z`-distances are at least `2 t + 1`, measuring
every face as an `X`- and as a `Z`-check with the schedule for its weight, in blocks of
`(t + 1)²` rounds and at most `t + 1` blocks, satisfies ECRP and ECCP for `t` faults. -/
theorem flagShorEC_isFTEC (hw : ∀ f, 2 ≤ (K.face f).card ∧ (K.face f).card ≤ 6) {t : ℕ}
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ K.toCSSCode.zDistance) :
    (flagShorEC (fun j => ((circ K j).schedGadget (sched (w K j))).mapFlag extFlag)
      (2 * Fintype.card F) (fun j => (circ K j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧ h ∈ (circ K j).schedErrors (sched (w K j)) c' v})
      t ((t + 1) * (t + 1)) (t + 1)).IsFTEC K.toStabCode.hat t :=
  mixed_flagShorEC_isFTEC K.toCSSCode.toStabCode.hat_le_dual (circ K)
    (fun j => sched (w K j)) (fun _ => sched_core (hw _).1 (hw _).2) (circ_pauli_mem K)
    (span_pauli K) (CSSCode.distGE_hat_of_xDistGE_of_zDistGE (CSSCode.le_xDistance_iff.1 hx)
      (CSSCode.le_zDistance_iff.1 hz))

open ColorCode2D

/-- **The `[[19, 1, 5]]` color code corrects two faults with flag circuits.** -/
theorem tri19_flagShorEC_isFTEC :
    (flagShorEC (fun j => ((circ tri19 j).schedGadget (sched (w tri19 j))).mapFlag extFlag)
      (2 * Fintype.card (Fin 9)) (fun j => (circ tri19 j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧
        h ∈ (circ tri19 j).schedErrors (sched (w tri19 j)) c' v}) 2 9 3).IsFTEC
      tri19.toStabCode.hat 2 :=
  flagShorEC_isFTEC tri19 (by decide) (by rw [tri19_xDistance]; norm_num)
    (by rw [tri19_zDistance]; norm_num)

/-- **The `[[37, 1, 7]]` color code corrects three faults with flag circuits.** -/
theorem tri37_flagShorEC_isFTEC :
    (flagShorEC (fun j => ((circ tri37 j).schedGadget (sched (w tri37 j))).mapFlag extFlag)
      (2 * Fintype.card (Fin 18)) (fun j => (circ tri37 j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧
        h ∈ (circ tri37 j).schedErrors (sched (w tri37 j)) c' v}) 3 16 4).IsFTEC
      tri37.toStabCode.hat 3 :=
  flagShorEC_isFTEC tri37 (by decide) (by rw [Tri37Flag.xDistance_eq]; norm_num)
    (by rw [← tri37.isSelfDual.xDistance_eq_zDistance, Tri37Flag.xDistance_eq]; norm_num)

/-- **The `[[61, 1, 9]]` color code corrects four faults with flag circuits.** -/
theorem tri61_flagShorEC_isFTEC :
    (flagShorEC (fun j => ((circ tri61 j).schedGadget (sched (w tri61 j))).mapFlag extFlag)
      (2 * Fintype.card (Fin 30)) (fun j => (circ tri61 j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧
        h ∈ (circ tri61 j).schedErrors (sched (w tri61 j)) c' v}) 4 25 5).IsFTEC
      tri61.toStabCode.hat 4 :=
  flagShorEC_isFTEC tri61 (by decide) (by rw [tri61_xDistance]; norm_num)
    (by rw [tri61_zDistance]; norm_num)

/-- **The `[[91, 1, 11]]` color code corrects five faults with flag circuits.** -/
theorem tri91_flagShorEC_isFTEC :
    (flagShorEC (fun j => ((circ tri91 j).schedGadget (sched (w tri91 j))).mapFlag extFlag)
      (2 * Fintype.card (Fin 45)) (fun j => (circ tri91 j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧
        h ∈ (circ tri91 j).schedErrors (sched (w tri91 j)) c' v}) 5 36 6).IsFTEC
      tri91.toStabCode.hat 5 :=
  flagShorEC_isFTEC tri91 (by decide) (by rw [tri91_xDistance]; norm_num)
    (by rw [tri91_zDistance]; norm_num)

end ColorFlag

end PauliFrame
