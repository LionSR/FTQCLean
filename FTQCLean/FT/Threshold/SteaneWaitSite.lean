/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitHardware

/-!
# Identification with each single-site physical EC wait

The resident circuit represents a late data fault by a two-wire operator
`M ⊗ 1` before the candidate read. Contracting that joint operator gives exactly
the one-data-wire matrix after the raw branch, for either extraction basis.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.PauliHistory
open scoped Kronecker

namespace Steane713.Syndrome.WaitHistory

theorem onsite_slice {B : Type*} [Fintype B] [DecidableEq B] (i : Wire) (M : Matrix B B ℂ)
    (v : (Wire → B) → ℂ) (x : Wire → B) :
    ((piKronecker (Function.update (fun _ : Wire => 1) i M)) *ᵥ v) x =
      ∑ a : B, M (x i) a * v (Function.update x i a) := by
  have entries (y : Wire → B) : (piKronecker (Function.update (fun _ : Wire => 1) i M)) x y * v y =
      ∑ a : B, if y = Function.update x i a then M (x i) a * v y else 0 := by
    rw [sum_eq_single (y i)]
    · rw [piKronecker_update_apply]
      simp only [Matrix.one_apply, prod_ite_zero, prod_const_one, mem_compl, mem_singleton,
        mul_ite, mul_one, mul_zero]
      have iff : y = Function.update x i (y i) ↔ ∀ j ≠ i, x j = y j := by
        constructor
        · intro e j ne
          simpa [Function.update_of_ne ne] using (congrFun e j).symm
        · intro eq
          funext j
          by_cases ne : j = i <;> simp [ne, Function.update_of_ne, eq]
      by_cases pos : y = Function.update x i (y i)
      · rw [ite_eq_left (iff.mp pos), ite_eq_left pos]
      · rw [ite_eq_right (mt iff.mpr pos), ite_eq_right pos, zero_mul]
    · intro a _ ne
      have diff : y ≠ Function.update x i a := fun eq =>
        ne (by simpa using (congrFun eq i).symm)
      simp [diff]
    · simp
  change (∑ y, (piKronecker (Function.update (fun _ : Wire => 1) i M)) x y * v y) = _
  simp_rw [entries]
  rw [sum_comm]
  simp

private theorem read_data (i : Wire) (M : Matrix F2 F2 ℂ) (u : JointKet) (m : Word) :
    read m (pairAt i (M ⊗ₖ 1) u) = (onWire i M).val *ᵥ read m u := by
  funext x
  rw [show (onWire i M).val = piKronecker (Function.update (fun _ : Wire => 1) i M) from
    Qubit.onSite_eq_piKronecker i M]
  rw [onsite_slice]
  have conf (a : F2) : Function.update (config x m) i (a,m i) =
      config (Function.update x i a) m := by
    funext j
    by_cases eq : j = i <;> simp [eq, config, Function.update_of_ne]
  change (∑ t : Cell, (M ⊗ₖ (1 : Matrix F2 F2 ℂ)) (x i,m i) t *
    u (Function.update (config x m) i t)) = _
  simp only [kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun a _ => congrArg (fun z => M (x i) a * u z) (conf a)

theorem after_data (a : Axis) (m : Word) (j : Wire) (M : Matrix F2 F2 ℂ) (d v : Ket) :
    afterPair a m j (M ⊗ₖ 1) d v = (onWire j M).val *ᵥ branch a m d v := by
  simp only [afterPair, branch, measure, read_data, mulVec_sum, mulVec_smul]

def Clock.before (k : Clock) (backup : Bool) := match k with
  | .factory _ | .convert => true
  | .disabled => backup
  | .read => false

theorem counts : ∀ (k : Clock) (b : Bool), (early b).count k = (k.before b).toNat ∧
    (late b).count k = (!k.before b).toNat := by decide

theorem single_half (f : Detector) (k : Clock) (v : Label) (a : Axis) (r : HalfRaw) (d : Ket) :
    (Half.mk f (pulse k v)).branch a r d = if k.before (halfRecord r).port then
      half f a r (act (pauli v) d) else act (pauli v) (half f a r d) := by
  simp only [Half.branch, LinearMap.comp_apply, Matrix.mulVecLin_apply, accumulate_pulse,
    (counts k _).1, (counts k _).2, mul_one]
  cases pos : k.before (halfRecord r).port <;> simp [act]

def Clock.matrix (k : Clock) (j : Wire) (M : Matrix F2 F2 ℂ) : (k.site j).Error := by
  cases k <;> exact M

private theorem event_pulse (a : Axis) (r : Record) (d : Ket) (k : Clock) (j : Wire)
    (M : Matrix F2 F2 ℂ) :
    ((k.site j).event r.port (k.matrix j M)).consume a r d =
      if k.before r.port then Event.ideal.consume a r ((onWire j M).val *ᵥ d)
      else (onWire j M).val *ᵥ Event.ideal.consume a r d := by
  have pre : ∀ t : Fin 19,
      (Event.usedFault (.dataWait t j) (onWire j M)).consume a r d =
        Event.ideal.consume a r ((onWire j M).val *ᵥ d) := by
    intro t
    rw [Event.refines, Event.refines]
    rfl
  have post : (Event.usedFault (.readout false j) M).consume a r d =
      (onWire j M).val *ᵥ Event.ideal.consume a r d := by
    rw [Event.refines, Event.refines]
    change _ • (zeroKet r.used • afterPair a r.raw j (M ⊗ₖ 1) d (ancilla a)) =
      _ *ᵥ (_ • (zeroKet r.used • branch a r.raw d (ancilla a)))
    rw [after_data, mulVec_smul, mulVec_smul]
    rfl
  cases k with
  | factory t => exact pre t
  | convert => exact pre 0
  | read => exact post
  | disabled =>
    cases hp : r.port
    · exact post
    · exact pre 0

private theorem local_id : localMatrix 0 0 = 1 := by
  ext a b
  simp [localMatrix, Matrix.one_apply]

theorem single_matrix (j : Wire) (x z : F2) :
    (onWire j (localMatrix x z)).val = Pauli.toMatrix (pauli (Pi.single j x,Pi.single j z)) := by
  rw [← columns_matrix, show (onWire j (localMatrix x z)).val = _ from
    Qubit.onSite_eq_piKronecker j _]
  change piKronecker _ = piKronecker _
  congr 1
  funext i
  by_cases eq : i = j <;> simp [eq, Function.update_of_ne, Pi.single_eq_of_ne, local_id]

/-- The extension contains the previously scheduled single-fault branch at every
clock and every wire, including disabled couplings both before and after the active one. -/
theorem original_wait (a : Axis) (r : HalfRaw) (d : Ket) (k : Clock) (j : Wire) (x z : F2) :
    let v : Label := (Pi.single j x,Pi.single j z)
    let M := localMatrix x z
    (Half.mk 0 (pulse k v)).branch a r d =
      ((k.site j).event (halfRecord r).port (k.matrix j M)).consume a (halfRecord r) d := by
  dsimp only
  rw [single_half, event_pulse, single_matrix]
  split <;> rw [half_ideal]

end Steane713.Syndrome.WaitHistory
