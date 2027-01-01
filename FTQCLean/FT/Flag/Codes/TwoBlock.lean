/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.TwoFlagsDistance
import FTQCLean.FT.Flag.Schedules.ScheduleDistance
import FTQCLean.FT.Flag.Codes.SurfaceCircuits
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle

/-!
# Flag error correction of two-block codes with three-term polynomials

An abelian two-block code (`CSSCode.abelianTwoBlock`) whose two polynomials `a` and `b` have
three terms each has checks of weight six. Every check is measured with the circuit with two
interleaved flags (`FTQCLean.FT.Flag.Schedules.TwoFlags`): the `X`-check of `g` touches the qubits
`L (g - aᵢ)` and then `R (g - bᵢ)`, the `Z`-check of `g` the qubits `L (g + bᵢ)` and then
`R (g + aᵢ)`. If the code has distance at least six, the block-restart protocol corrects two
faults (`FTQCLean.FT.Flag.Schedules.TwoFlagsDistance`). This covers the bivariate bicycle codes of
Bravyi et al. with distance at least six, such as `[[72, 12, 6]]`, `[[90, 8, 10]]` and
`[[108, 8, 10]]`.

## Main statements

* `CSSCode.distGE_hat_of_xDistGE_of_zDistGE`: `X`- and `Z`-distance at least `d` give the frame
  distance `Symp.DistGE` at least `d`.
* `PauliFrame.TwoBlockFlag.span_pauli`: the measured Paulis span the stabilizer space.
* `PauliFrame.TwoBlockFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction for two
  faults on every such code of distance at least six, with two flags on every check.
* `PauliFrame.TwoBlockFlag.sched_flagShorEC_isFTEC`: flag fault-tolerant error correction for
  `t` faults on every such code of distance at least `2 t + 1`, with three flags on every check
  (`FTQCLean.FT.Flag.Schedules.ScheduleDistance`).
* `PauliFrame.TwoBlockFlag.bivariateBicycle_flagShorEC_isFTEC`,
  `PauliFrame.TwoBlockFlag.bivariateBicycle_sched_flagShorEC_isFTEC`: the same for bivariate
  bicycle codes, from their `X`- and `Z`-distances.

Sources: P. Panteleev, G. Kalachev, *Quantum LDPC codes with almost linear minimum distance*,
IEEE Trans. Inf. Theory 68, 213 (2022), for two-block codes; S. Bravyi et al., *High-threshold
and low-overhead fault-tolerant quantum memory*, Nature 627, 778 (2024), for bivariate bicycle
codes; C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, for flag circuits.
-/

open Finset

/-- `X`- and `Z`-distance at least `d` give distance at least `d` of the stabilizer space in the
Pauli-frame sense. -/
theorem CSSCode.distGE_hat_of_xDistGE_of_zDistGE {ι : Type*} [Fintype ι]
    {C : CSSCode ι} {d : ℕ} (hx : C.XDistGE d) (hz : C.ZDistGE d) :
    Symp.DistGE C.toStabCode.hat d := by
  intro v hv hw
  rw [CSSCode.mem_dual_hat_toStabCode] at hv
  rw [CSSCode.mem_hat_toStabCode]
  exact ⟨hx _ hv.1 ((PauliFrame.hammingNorm_x_le_weight v).trans_lt hw),
    hz _ hv.2 ((PauliFrame.hammingNorm_z_le_weight v).trans_lt hw)⟩

namespace PauliFrame

namespace TwoBlockFlag

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The indicator of the three terms `a 0, a 1, a 2`. -/
def poly (a : Fin 3 → G) : G → F2 := F2.indicator (univ.image a)

/-- The qubits of the `X`-check of `g`, in the order of the gates. -/
def xPos (a b : Fin 3 → G) (g : G) : Fin 6 → G ⊕ G :=
  ![.inl (g - a 0), .inl (g - a 1), .inl (g - a 2), .inr (g - b 0), .inr (g - b 1), .inr (g - b 2)]

/-- The qubits of the `Z`-check of `g`, in the order of the gates. -/
def zPos (a b : Fin 3 → G) (g : G) : Fin 6 → G ⊕ G :=
  ![.inl (g + b 0), .inl (g + b 1), .inl (g + b 2), .inr (g + a 0), .inr (g + a 1), .inr (g + a 2)]

variable {a b : Fin 3 → G}

omit [Fintype G] [DecidableEq G] in
theorem xPos_injective (ha : Function.Injective a) (hb : Function.Injective b) (g : G) :
    Function.Injective (xPos a b g) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [xPos, ha.eq_iff, hb.eq_iff, Fin.ext_iff]

omit [Fintype G] [DecidableEq G] in
theorem zPos_injective (ha : Function.Injective a) (hb : Function.Injective b) (g : G) :
    Function.Injective (zPos a b g) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [zPos, ha.eq_iff, hb.eq_iff, Fin.ext_iff]

/-- A Pauli of `X` type on all gates, transported along an injective map, is the indicator of its
range. -/
theorem push_mk_one_zero {κ ι : Type*} [Fintype κ] [DecidableEq ι] {pos : κ → ι}
    (hpos : Function.Injective pos) :
    push pos (Symp.mk 1 0) = Symp.mk (fun i => if ∃ k, pos k = i then 1 else 0) 0 := by
  apply Symp.ext_xz <;> funext i
  · rw [x_push, Symp.x_mk]
    simp only [Symp.x_mk, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      have hk : univ.filter (fun k' => pos k' = pos k) = {k} := by
        ext k'
        simp [hpos.eq_iff]
      rw [hk, card_singleton, Nat.cast_one]
    · have hk : univ.filter (fun k' => pos k' = i) = ∅ :=
        Finset.filter_false_of_mem fun k' _ hk' => h ⟨k', hk'⟩
      rw [hk, card_empty, Nat.cast_zero]
  · rw [z_push]
    simp

/-- A Pauli of `Z` type on all gates, transported along an injective map, is the indicator of its
range. -/
theorem push_mk_zero_one {κ ι : Type*} [Fintype κ] [DecidableEq ι] {pos : κ → ι}
    (hpos : Function.Injective pos) :
    push pos (Symp.mk 0 1) = Symp.mk 0 (fun i => if ∃ k, pos k = i then 1 else 0) := by
  apply Symp.ext_xz <;> funext i
  · rw [x_push]
    simp
  · rw [z_push, Symp.z_mk]
    simp only [Symp.z_mk, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      have hk : univ.filter (fun k' => pos k' = pos k) = {k} := by
        ext k'
        simp [hpos.eq_iff]
      rw [hk, card_singleton, Nat.cast_one]
    · have hk : univ.filter (fun k' => pos k' = i) = ∅ :=
        Finset.filter_false_of_mem fun k' _ hk' => h ⟨k', hk'⟩
      rw [hk, card_empty, Nat.cast_zero]

omit [Fintype G] [DecidableEq G] in
theorem exists_fin_three (p : Fin 3 → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all
  · rintro (h | h | h) <;> exact ⟨_, h⟩

omit [Fintype G] [DecidableEq G] in
theorem exists_fin_six (p : Fin 6 → Prop) :
    (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4 ∨ p 5 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all
  · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩

omit [Fintype G] [DecidableEq G] in
theorem sub_eq_iff_eq_sub' {g x h : G} : g - x = h ↔ x = g - h := by
  rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]

omit [Fintype G] [DecidableEq G] in
theorem add_eq_iff_eq_sub' {g x h : G} : g + x = h ↔ x = h - g := by
  rw [eq_sub_iff_add_eq, add_comm]

omit [Fintype G] in
theorem mem_image_iff_xPos_left (g h : G) :
    (∃ k, xPos a b g k = .inl h) ↔ g - h ∈ univ.image a := by
  rw [exists_fin_six, mem_image]
  simp only [mem_univ, true_and, exists_fin_three, xPos, Fin.isValue, Matrix.cons_val,
    Sum.inl.injEq, reduceCtorEq, or_false, sub_eq_iff_eq_sub', eq_comm (b := g - h)]

omit [Fintype G] in
theorem mem_image_iff_xPos_right (g h : G) :
    (∃ k, xPos a b g k = .inr h) ↔ g - h ∈ univ.image b := by
  rw [exists_fin_six, mem_image]
  simp only [mem_univ, true_and, exists_fin_three, xPos, Fin.isValue, Matrix.cons_val,
    Sum.inr.injEq, reduceCtorEq, false_or, sub_eq_iff_eq_sub', eq_comm (b := g - h)]

omit [Fintype G] in
theorem mem_image_iff_zPos_left (g h : G) :
    (∃ k, zPos a b g k = .inl h) ↔ h - g ∈ univ.image b := by
  rw [exists_fin_six, mem_image]
  simp only [mem_univ, true_and, exists_fin_three, zPos, Fin.isValue, Matrix.cons_val,
    Sum.inl.injEq, reduceCtorEq, or_false, add_eq_iff_eq_sub', eq_comm (b := h - g)]

omit [Fintype G] in
theorem mem_image_iff_zPos_right (g h : G) :
    (∃ k, zPos a b g k = .inr h) ↔ h - g ∈ univ.image a := by
  rw [exists_fin_six, mem_image]
  simp only [mem_univ, true_and, exists_fin_three, zPos, Fin.isValue, Matrix.cons_val,
    Sum.inr.injEq, reduceCtorEq, false_or, add_eq_iff_eq_sub', eq_comm (b := h - g)]

/-- The `X`-check matrix of the two-block code of `a` and `b`. -/
abbrev HX (a b : Fin 3 → G) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHX (circMatrix (poly a)) (circMatrix (poly b))

/-- The `Z`-check matrix of the two-block code of `a` and `b`. -/
abbrev HZ (a b : Fin 3 → G) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHZ (circMatrix (poly a)) (circMatrix (poly b))

variable (ha : Function.Injective a) (hb : Function.Injective b)

/-- The circuit of the `X`-check of `g`. -/
def xCirc (g : G) : FlagCircuit (G ⊕ G) 6 := ⟨xPos a b g, xPos_injective ha hb g, Symp.mk 1 0⟩

/-- The circuit of the `Z`-check of `g`. -/
def zCirc (g : G) : FlagCircuit (G ⊕ G) 6 := ⟨zPos a b g, zPos_injective ha hb g, Symp.mk 0 1⟩

theorem xCirc_pauli (g : G) : (xCirc ha hb g).pauli = Symp.mk ((HX a b).row g) 0 := by
  rw [FlagCircuit.pauli, xCirc, push_mk_one_zero (xPos_injective ha hb g)]
  congr 1
  funext p
  rcases p with h | h
  · simp only [Matrix.row, HX, twoBlockMatrixHX_apply_inl, circMatrix_apply, poly,
      F2.indicator_apply, mem_image_iff_xPos_left]
  · simp only [Matrix.row, HX, twoBlockMatrixHX_apply_inr, circMatrix_apply, poly,
      F2.indicator_apply, mem_image_iff_xPos_right]

theorem zCirc_pauli (g : G) : (zCirc ha hb g).pauli = Symp.mk 0 ((HZ a b).row g) := by
  rw [FlagCircuit.pauli, zCirc, push_mk_zero_one (zPos_injective ha hb g)]
  congr 1
  funext p
  rcases p with h | h
  · simp only [Matrix.row, HZ, twoBlockMatrixHZ_apply_inl,
      circMatrix_apply, poly, F2.indicator_apply, mem_image_iff_zPos_left]
  · simp only [Matrix.row, HZ, twoBlockMatrixHZ_apply_inr,
      circMatrix_apply, poly, F2.indicator_apply, mem_image_iff_zPos_right]

omit [DecidableEq G] in
theorem card_pos : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨0⟩

omit [DecidableEq G] in
/-- The group element numbered `j` modulo the order of the group. -/
noncomputable def elem (j : ℕ) : G :=
  (Fintype.equivFin G).symm ⟨j % Fintype.card G, Nat.mod_lt _ card_pos⟩

/-- The circuit of generator `j`: the `X`-check of element `j` for `j < |G|`, otherwise the
`Z`-check of element `j - |G|`. -/
noncomputable def circ (j : ℕ) : FlagCircuit (G ⊕ G) 6 :=
  if j < Fintype.card G then xCirc ha hb (elem j) else zCirc ha hb (elem (j - Fintype.card G))

/-- The two-block code of `a` and `b`. -/
abbrev code (a b : Fin 3 → G) : CSSCode (G ⊕ G) := CSSCode.abelianTwoBlock (poly a) (poly b)

theorem code_eq : code a b = CSSCode.ofCheck (HX a b) (HZ a b)
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (circMatrix_mul_comm _ _)) := rfl

theorem circ_pauli_mem (j : ℕ) : (circ ha hb j).pauli ∈ (code a b).toStabCode.hat := by
  rw [code_eq, CSSCode.mem_hat_toStabCode, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z]
  unfold circ
  split_ifs
  · rw [xCirc_pauli, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · rw [zCirc_pauli, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

omit [DecidableEq G] in
theorem elem_index (g : G) : elem (Fintype.equivFin G g : ℕ) = g := by
  simp only [elem, Nat.mod_eq_of_lt (Fintype.equivFin G g).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- **The measured Paulis span the stabilizer space.** -/
theorem span_pauli :
    Submodule.span F2 (Set.range fun j : Fin (2 * Fintype.card G) => (circ ha hb j).pauli) =
      (code a b).toStabCode.hat := by
  rw [code_eq]
  refine span_eq_hat_ofCheck _ _ _ _ ?_ (fun g => ⟨⟨Fintype.equivFin G g, ?_⟩, ?_⟩)
    (fun g => ⟨⟨Fintype.equivFin G g + Fintype.card G, ?_⟩, ?_⟩)
  · rintro _ ⟨j, rfl⟩
    rw [← code_eq]
    exact circ_pauli_mem ha hb j
  · have := (Fintype.equivFin G g).isLt
    omega
  · simp only [circ, (Fintype.equivFin G g).isLt, ↓reduceIte, elem_index, xCirc_pauli]
  · have := (Fintype.equivFin G g).isLt
    omega
  · simp only [circ, show ¬((Fintype.equivFin G g : ℕ) + Fintype.card G < Fintype.card G) by
      omega, ↓reduceIte, Nat.add_sub_cancel, elem_index, zCirc_pauli]

/-- **Flag fault-tolerant error correction of two-block codes with three-term polynomials.** If
the code has distance at least six, measuring every check with two interleaved flags, in blocks
of nine rounds and at most three blocks, satisfies ECRP and ECCP for two faults. -/
theorem flagShorEC_isFTEC (hd : DistGE (code a b).toStabCode.hat 6) :
    (flagShorEC (fun j => (circ ha hb j).twoFlagGadget) (2 * Fintype.card G)
      (fun j => (circ ha hb j).pauli) (fun j => (circ ha hb j).twoFlagErrors) 2 9 3).IsFTEC
      (code a b).toStabCode.hat 2 :=
  twoFlag_flagShorEC_isFTEC (code a b).toStabCode.hat_le_dual (circ ha hb) (Or.inr rfl)
    (circ_pauli_mem ha hb) (span_pauli ha hb) hd

/-- **Flag fault-tolerant error correction of bivariate bicycle codes** with three-term
polynomials `A` and `B` (listed by `a` and `b`) and distance at least six. -/
theorem bivariateBicycle_flagShorEC_isFTEC {ℓ m : ℕ} [NeZero ℓ] [NeZero m]
    {A B : Finset (ZMod ℓ × ZMod m)} {a b : Fin 3 → ZMod ℓ × ZMod m}
    (ha : Function.Injective a) (hb : Function.Injective b) (hA : univ.image a = A)
    (hB : univ.image b = B) (hx : 6 ≤ (CSSCode.bivariateBicycle ℓ m A B).xDistance)
    (hz : 6 ≤ (CSSCode.bivariateBicycle ℓ m A B).zDistance) :
    (flagShorEC (fun j => (circ ha hb j).twoFlagGadget) (2 * (ℓ * m))
      (fun j => (circ ha hb j).pauli) (fun j => (circ ha hb j).twoFlagErrors) 2 9 3).IsFTEC
      (CSSCode.bivariateBicycle ℓ m A B).toStabCode.hat 2 := by
  have hcode : code a b = CSSCode.bivariateBicycle ℓ m A B := by
    simp only [code, poly, hA, hB, CSSCode.bivariateBicycle, bbPoly]
  have hcard : Fintype.card (ZMod ℓ × ZMod m) = ℓ * m := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  rw [← hcode, ← hcard]
  rw [← hcode] at hx hz
  exact flagShorEC_isFTEC ha hb (CSSCode.distGE_hat_of_xDistGE_of_zDistGE
    (CSSCode.le_xDistance_iff.1 hx) (CSSCode.le_zDistance_iff.1 hz))

/-- **Flag fault-tolerant error correction of two-block codes up to half the distance.** If the
code has distance at least `2 t + 1`, measuring every check with three flags
(`threeFlagSix`), in blocks of `(t + 1)²` rounds and at most `t + 1` blocks, satisfies ECRP and
ECCP for `t` faults. -/
theorem sched_flagShorEC_isFTEC {t : ℕ} (hd : DistGE (code a b).toStabCode.hat (2 * t + 1)) :
    (flagShorEC (fun j => (circ ha hb j).schedGadget threeFlagSix) (2 * Fintype.card G)
      (fun j => (circ ha hb j).pauli) (fun j => (circ ha hb j).schedErrors threeFlagSix) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC (code a b).toStabCode.hat t :=
  PauliFrame.sched_flagShorEC_isFTEC (code a b).toStabCode.hat_le_dual (circ ha hb) threeFlagSix
    threeFlagSix_core_five (circ_pauli_mem ha hb) (span_pauli ha hb) hd

/-- **Flag fault-tolerant error correction of bivariate bicycle codes up to half the distance**,
with three-term polynomials `A` and `B` (listed by `a` and `b`), measuring every check with
three flags. -/
theorem bivariateBicycle_sched_flagShorEC_isFTEC {ℓ m : ℕ} [NeZero ℓ] [NeZero m]
    {A B : Finset (ZMod ℓ × ZMod m)} {a b : Fin 3 → ZMod ℓ × ZMod m}
    (ha : Function.Injective a) (hb : Function.Injective b) (hA : univ.image a = A)
    (hB : univ.image b = B) {t : ℕ}
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.bivariateBicycle ℓ m A B).xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.bivariateBicycle ℓ m A B).zDistance) :
    (flagShorEC (fun j => (circ ha hb j).schedGadget threeFlagSix) (2 * (ℓ * m))
      (fun j => (circ ha hb j).pauli) (fun j => (circ ha hb j).schedErrors threeFlagSix) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC (CSSCode.bivariateBicycle ℓ m A B).toStabCode.hat t := by
  have hcode : code a b = CSSCode.bivariateBicycle ℓ m A B := by
    simp only [code, poly, hA, hB, CSSCode.bivariateBicycle, bbPoly]
  have hcard : Fintype.card (ZMod ℓ × ZMod m) = ℓ * m := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  rw [← hcode, ← hcard]
  rw [← hcode] at hx hz
  exact sched_flagShorEC_isFTEC ha hb (CSSCode.distGE_hat_of_xDistGE_of_zDistGE
    (CSSCode.le_xDistance_iff.1 hx) (CSSCode.le_zDistance_iff.1 hz))

end TwoBlockFlag

end PauliFrame
