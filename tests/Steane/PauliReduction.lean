/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Reduction
/-! # Physical histories with rejected factories and bad transversal CNOTs -/

open Matrix Finset ExRecWiring Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.Wiring Steane713.Syndrome.PauliHistory

namespace PauliReductionRegression

private def flip : Word := Pi.single 0 1
private def both : Detector := fun _ => (flip,0)
private def rejected : HalfRaw := (flip,flip,0,0)

/-- Two actually faulty detector wires force the backup port even though its verifier
also rejects. The selected raw branch still has positive probability. -/
theorem both_reject : firstAccepted flip flip = none ∧ (halfRecord rejected).port = true ∧
    halfAmp both 0 rejected ≠ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  have val : verifier (flip,0) flip = scale := by
    change (Pauli.toMatrix (xz flip 0) *ᵥ (scale • css.cosetState 0)) flip = scale
    rw [show xz flip 0 = Pauli.ofX flip by simp [xz], mulVec_smul,
      css.toMatrix_ofX_mulVec_cosetState]
    simp [CSSCode.cosetState]
  have raw : report (0 : Word) = 0 := by decide
  simp [halfAmp, factor, both, rejected, raw, val, zeroKet_apply, scale_ne_zero]

theorem rejected_physical : physicalHalf both .bit rejected zeroKet ≠ 0 := by
  have hz : zeroKet ∈ code.codeSpace :=
    code.codeSpace.smul_mem _ (Gadget.steaneZeroState_mem_codeSpace css)
  have x : zeroKet ≠ 0 := fun h => scale_ne_zero (by
    simpa [zeroKet_apply] using congrFun h 0)
  rw [half_physical]
  have eq := half_shift both .bit rejected 0 hz
  simp only [show pauli 0 = 1 from rfl, act, map_one, one_mulVec] at eq
  rw [eq]
  exact smul_ne_zero both_reject.2.2 x

private def two : Label := (flip + Pi.single 1 1,0)

/-- Two gate columns really produce a nontrivial logical X on both banks. One column
may hit both banks but each residual is then trivial. -/
theorem bad_columns :
    residual two = Pauli.ofX DecoderBoundary.triple ∧
    (residual two).x ∉ S ∧ residual (flip,flip) = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [← before_mem]
  decide

/-- Extending the gate label alone to a faulty first data wait loses a logical X. -/
example : residual (Pi.single 1 1,0) = 1 ∧
    DecoderBoundary.disturbance (Pauli.X 0) (labelSector (Pi.single 1 1,0)) =
      Pauli.ofX DecoderBoundary.triple := by decide

private def splitJoin : Wiring.Schedule (Fin 8) 4 where
  wire := ![.initial 0, .initial 0, .shared 0 1 (by decide), .shared 0 2 (by decide),
    .shared 1 3 (by decide), .shared 2 3 (by decide), .terminal 3, .terminal 3]
  ports := ![.cnot 0 1 2 3 (by decide) (by decide), .hadamard 2 4, .hadamard 3 5,
    .cnot 4 5 6 7 (by decide) (by decide)]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private def placement : Resident splitJoin where
  bank := ![false,true,false,true,false,true,false,true]
  exclusive := by decide +kernel
  placement i := by fin_cases i <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | rfl

private abbrev Physical := Wiring.Site (Fin 8) 4
private def pairPath : Finset Physical := {.inr (0,0), .inr (0,1)}
private def faults : Labels (Fin 8) 4 where
  columns i _ := if i = 0 then two else 0
  detectors _ := 0

private theorem confined : faults.Confined pairPath := by
  constructor
  · decide +kernel
  · intro e p a b j hj
    change j ∈ (1 : Pauli Wire).support at hj
    simp [GenPauli.support] at hj

/-- The complete first CNOT can be bad on both banks at the same two physical
columns. Its outputs enter different H gates and reconverge at the last CNOT. -/
example : bad splitJoin.wire pairPath = {0} ∧
    (faults.normal 0 false).val = Pauli.ofX DecoderBoundary.triple ∧
    (faults.normal 0 true).val = Pauli.ofX DecoderBoundary.triple ∧
    ∀ i ≠ 0, ∀ b, faults.normal i b = 1 := by
  have marked : bad splitJoin.wire pairPath = {0} := by decide +kernel
  exact ⟨marked, bad_columns.1, bad_columns.1, fun i hi b =>
    good_normal splitJoin confined (by simpa [marked] using hi) b⟩

example (r : ECRaw) (t : Tape (intervening placement faults 0 2)) :
    Commute (CNOT.bankMap true (ec (faults.detectors 3) r))
      (runTape (intervening placement faults 0 2) t) :=
  transport placement faults (e := 3) (lt := by decide) (by decide) r t

example {R : Type*} [Fintype R] (d : Input R) :
    physicalOut decodeZ d (program splitJoin placement faults) =
      logicalOut decodeZ d (coarse splitJoin placement faults.normal) := by
  rw [output_eq, program_logical]

private def clean : Labels (Fin 8) 4 := ⟨0,0⟩
private def trajectory : Bool → Finset Physical | true => pairPath | false => ∅
private noncomputable def weight : Bool → ℝ | true => 1 / 4 | false => 3 / 4

/-- With probability 1/4 the two columns fail together, and otherwise both are clean.
Each marginal is 1/4. The two-site inclusion event saturates the bound (1/2)^2. -/
private noncomputable def correlated {R : Type*} [Fintype R] (d : Input R) :
    AdvNoise (physicalModel splitJoin placement decodeZ d) Bool where
  w := weight
  w_nonneg b := by cases b <;> norm_num [weight]
  w_sum := by norm_num [Fintype.sum_bool, weight]
  path := trajectory
  real b := by
    cases b
    · refine ⟨clean, ?_⟩
      constructor <;> intros <;> simp_all [clean, GenPauli.support, pauli, xz, Symp.support]
    · exact ⟨faults,confined⟩
  rate _ := 1 / 2
  sum_superset_le A := by
    classical
    rw [sum_filter, Fintype.sum_bool, prod_const]
    by_cases emp : A = ∅
    · subst A; norm_num [trajectory, weight]
    have pos := card_pos.mpr (nonempty_of_ne_empty emp)
    by_cases inc : A ⊆ pairPath
    · have cap := card_le_card inc
      have size : pairPath.card = 2 := by decide
      rw [size] at cap
      have cases : A.card = 1 ∨ A.card = 2 := by omega
      rcases cases with h | h <;> norm_num [trajectory, weight, inc, emp, h]
    · simp [trajectory, inc, emp]

theorem correlated_readout {R : Type*} [Fintype R] (d : Input R) :
    let ν := correlated d
    let coarseLaw := (reduction splitJoin placement decodeZ d).reduce ν
    coarseLaw.w true = 1 / 4 ∧ coarseLaw.path true = {0} ∧ coarseLaw.out = ν.out := by
  let ν := correlated d
  have h := reduce_history splitJoin placement decodeZ d ν (q := 1 / 2) (fun _ => le_rfl)
  have flagged : bad splitJoin.wire pairPath = {0} := by decide +kernel
  exact ⟨rfl, (h.2.1 true).trans flagged, h.2.2.1⟩

end PauliReductionRegression
