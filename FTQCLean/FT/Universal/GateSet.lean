/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.OutputLaw
import FTQCLean.FT.Universal.Schedule.Polylog

/-!
# Circuits over a finite gate set as Clifford + `T` words

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.1.1 (an ideal
circuit over other gates is first approximated by a circuit over the gates the protocol
implements, the errors of the approximations adding up) and Theorem 15.1 (Solovay–Kitaev, which
the book states without proof; `FTQCLean.FT.Synthesis.SolovayKitaev.Theorem` proves it for one qubit
and `FTQCLean.FT.Synthesis.Compiling.MultiQubit` extends it to registers).

A gate set is a finite family of unitaries `U g` on the qubits `κ g`; a circuit on the register
`ι` is a list of gates, each placed on distinct qubits of the register. The target of this file
is the approximation statement in the form used by the threshold theorem: a Clifford + `T` word
of length `O(n log (2 + n / ε) ^ 4)` whose measurement distribution on `|0…0⟩` is within `ε` of
that of the circuit of `n` gates, with a constant depending on the gate set only.

## Main definitions

* `FProg.wordLaw`: the measurement distribution of a Clifford + `T` word on `|0…0⟩`.
* `FProg.gateSetMat`, `FProg.gateSetLaw`: the unitary of a circuit over a gate set and its
  measurement distribution on `|0…0⟩`.

## Main statements

* `FProg.isProbDist_wordLaw`, `FProg.isProbDist_gateSetLaw`.
* `FProg.exists_word_approx`: the approximation of a circuit over a finite gate set by a
  Clifford + `T` word.
-/

open Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize CompilingBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The measurement distribution of a Clifford + `T` word**: the word, its first gate acting
first, is applied to `|0…0⟩` and every qubit is measured in the computational basis. -/
noncomputable def wordLaw (gl : List (RGate ι)) : (ι → F2) → ℝ :=
  born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))

/-- The measurement distribution of a word is a probability distribution. -/
theorem isProbDist_wordLaw (gl : List (RGate ι)) : IsProbDist (wordLaw gl) := by
  have hM : (gl.reverse.map RGate.mat).prod ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
    Submonoid.list_prod_mem _ fun g hg => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
      exact RGate.mat_mem_unitaryGroup g
  refine isProbDist_born ?_
  rw [norm_circuitOut_of_unitary hM]
  simp

variable {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]

/-- **The unitary of a circuit over a gate set**: the gate set is the family of unitaries `U g`
on the qubits `κ g`; the circuit `c` lists its gates in the order in which they act, each with
the distinct qubits of the register `ι` it is placed on. -/
noncomputable def gateSetMat (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : Matrix (ι → F2) (ι → F2) ℂ :=
  (c.reverse.map fun x =>
    ((CompilingEmbedded.embU x.snd.injective (U x.fst) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ)).prod

/-- **The measurement distribution of a circuit over a gate set**: the circuit is applied to
`|0…0⟩` and every qubit is measured in the computational basis. -/
noncomputable def gateSetLaw (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : (ι → F2) → ℝ :=
  born (circuitOut (gateSetMat U c) (EuclideanSpace.single 0 1))

/-- The measurement distribution of a circuit over a gate set is a probability distribution. -/
theorem isProbDist_gateSetLaw (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : IsProbDist (gateSetLaw U c) := by
  have hM : gateSetMat U c ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
    Submonoid.list_prod_mem _ fun M hM => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hM
      exact (CompilingEmbedded.embU x.snd.injective (U x.fst)).property
  refine isProbDist_born ?_
  rw [norm_circuitOut_of_unitary hM]
  simp

/-- The Solovay–Kitaev exponent `log 5 / log (3 / 2)` is at most `4`, since `5 ≤ (3 / 2) ^ 4`. -/
theorem skExponent_le_four : SolovayKitaev.skExponent ≤ 4 := by
  unfold SolovayKitaev.skExponent
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have h := Real.log_le_log (by norm_num) (show (5 : ℝ) ≤ (3 / 2) ^ 4 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- The logarithmic factor of the compiler at the accuracy `ε / (2 n)`:
`log (2 n / ε) ^ κ ≤ 16 log (2 + n / ε) ^ 4` for `n ≥ 1` gates, `ε < 1` and the
Solovay–Kitaev exponent `κ`. -/
theorem log_rpow_skExponent_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Real.log (2 * n / ε) ^ SolovayKitaev.skExponent ≤ 16 * Real.log (2 + n / ε) ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (n : ℝ) ≤ n / ε := le_div_self (by positivity) hε hε1.le
  set Λ := Real.log (2 + n / ε)
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hx0 : 0 ≤ Real.log (2 * n / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε]
    linarith)
  have hx : Real.log (2 * n / ε) ≤ 2 * Λ := by
    have h := Real.log_le_log (by positivity)
      (show 2 * (n : ℝ) / ε ≤ (2 + n / ε) ^ 2 by rw [mul_div_assoc]; nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  calc Real.log (2 * n / ε) ^ SolovayKitaev.skExponent
      ≤ (2 * Λ) ^ SolovayKitaev.skExponent :=
        Real.rpow_le_rpow hx0 hx SolovayKitaev.skExponent_pos.le
    _ ≤ (2 * Λ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) skExponent_le_four
    _ = 16 * Λ ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      ring

open scoped Matrix.Norms.L2Operator in
/-- **A circuit over a finite gate set is approximated by a Clifford + `T` word of
polylogarithmic length** (Gottesman, Section 15.1.1 with Theorem 15.1). For a finite family of
unitary gates, each on at least one qubit, there is a constant `K` such that for every register,
every circuit `c` of gates of the family and every `ε > 0` there is a word over `H`, `T`, `T†`
and `CNOT` of at most `K n log (2 + n / ε) ^ 4` gates, `n` the number of gates of `c`, whose
measurement distribution on `|0…0⟩` is within `ε` of that of `c`. The family need not be
universal. -/
theorem exists_word_approx [Finite G] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
      {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ polyBound K 4 c.length ε ∧
        statDist (wordLaw gl) (gateSetLaw U c) ≤ ε := by
  have := Fintype.ofFinite G
  choose Kg hK using fun g => CompilingMultiQubit.exists_cliffordT_register_approx (κ g)
  set K' : ℝ := ∑ g, max (Kg g) 0 with hK'
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun g _ => le_max_right _ _
  have hKg : ∀ g, Kg g ≤ K' := fun g =>
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun g => max (Kg g) 0)
      (fun g _ => le_max_right _ _) (Finset.mem_univ g))
  refine ⟨16 * K', by positivity, fun {ι} _ _ c {ε} hε => ?_⟩
  have hpoly : 0 ≤ polyBound (16 * K') 4 c.length ε := by
    unfold polyBound
    have : 0 ≤ Real.log (2 + c.length / ε) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ c.length / ε := by positivity
      linarith)
    positivity
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact ⟨[], by simpa using hpoly,
      (statDist_le_one (isProbDist_wordLaw _) (isProbDist_gateSetLaw _ _)).trans hε1⟩
  rcases eq_or_ne c [] with rfl | hc
  · refine ⟨[], by simpa using hpoly, ?_⟩
    simp [wordLaw, gateSetLaw, gateSetMat, statDist_self, hε.le]
  set n := c.reverse.length with hn'
  have hn : 0 < n := by
    rw [hn', List.length_reverse]
    exact List.length_pos_of_ne_nil hc
  obtain ⟨hδ, hδ2, hlog⟩ := CompilingBudget.div_two_mul_le_half hn hε hε1.le
  set F : (Σ g, κ g ↪ ι) → Matrix.unitaryGroup (ι → F2) ℂ := fun x =>
    CompilingEmbedded.embU x.snd.injective (U x.fst) with hF
  have hcomp : ∀ i : Fin n, ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
      (∀ M ∈ l, M ∈ CompilingMultiQubit.cliffordTRegisterGates ι) ∧
      ‖μ • l.prod - (F (c.reverse.get i) : Matrix (ι → F2) (ι → F2) ℂ)‖ < ε / (2 * n) ∧
      (l.length : ℝ) ≤ K' * Real.log (2 * n / ε) ^ SolovayKitaev.skExponent := by
    intro i
    set x := c.reverse.get i
    have hreg : ∀ (V : Matrix.unitaryGroup (κ x.fst → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
        ∃ (μ : ℂ) (l : List (Matrix (κ x.fst → F2) (κ x.fst → F2) ℂ)), ‖μ‖ = 1 ∧
          (∀ M ∈ l, M ∈ CompilingMultiQubit.cliffordTRegisterGates (κ x.fst)) ∧
          ‖μ • l.prod - (V : Matrix (κ x.fst → F2) (κ x.fst → F2) ℂ)‖ < δ ∧
          (l.length : ℝ) ≤ K' * Real.log (1 / δ) ^ SolovayKitaev.skExponent := by
      intro V δ hδ0 hδ1
      obtain ⟨μ, l, h1, h2, h3, h4⟩ := hK x.fst V δ hδ0 hδ1
      have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
        rw [le_div_iff₀ hδ0]
        linarith)
      exact ⟨μ, l, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right (hKg _)
        (Real.rpow_nonneg hl _))⟩
    obtain ⟨μ, l, h1, h2, h3, h4⟩ :=
      CompilingEmbedded.exists_embedded_compile hreg x.snd.injective (U x.fst) hδ hδ2
    exact ⟨μ, l, h1, h2, h3, by rwa [hlog] at h4⟩
  obtain ⟨w, hw, -, hsum, hψ⟩ :=
    CompilingRegisterBudget.compiled_budget hn (fun i => F (c.reverse.get i)) hε hcomp
  have hms : ∀ M ∈ (List.ofFn w).flatten, M ∈ CompilingMultiQubit.cliffordTRegisterGates ι := by
    intro M hM
    obtain ⟨l, hl, hMl⟩ := List.mem_flatten.mp hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hw i M hMl
  obtain ⟨gl, μ, hμ, hgl, hprod⟩ := exists_rgate_word _ hms
  refine ⟨gl, ?_, ?_⟩
  · have hgl' : (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) := by
      rw [← MagicRealize.flatten_length, hgl]
    have hlen := log_rpow_skExponent_le hn hε hε1
    have hnc : (n : ℝ) = c.length := by rw [hn', List.length_reverse]
    rw [hgl']
    refine hsum.trans ?_
    unfold polyBound
    rw [← hnc]
    calc (n : ℝ) * (K' * Real.log (2 * n / ε) ^ SolovayKitaev.skExponent)
        ≤ n * (K' * (16 * Real.log (2 + n / ε) ^ 4)) := by gcongr
      _ = _ := by ring
  · have hmat : gateSetMat U c =
        (List.ofFn fun i => (F (c.reverse.get i) : Matrix (ι → F2) (ι → F2) ℂ)).prod := by
      rw [gateSetMat]
      exact congrArg List.prod
        (List.ofFn_getElem_eq_map c.reverse fun x => (F x : Matrix (ι → F2) (ι → F2) ℂ)).symm
    have hword : wordLaw gl =
        born (circuitOut (List.ofFn fun i => (w i).prod).prod (EuclideanSpace.single 0 1)) := by
      rw [wordLaw, ← MagicRealize.flatten_prod, hprod, MagicRealize.born_circuitOut_smul hμ]
    rw [hword, gateSetLaw, hmat]
    have h0 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (ι → F2))‖ = 1 := by simp
    linarith [(hψ _ h0).1]

end FProg

end MemTower

end HilbertMB
