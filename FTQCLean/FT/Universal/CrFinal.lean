/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.CrBook
import FTQCLean.FT.Universal.CrCompSched
import FTQCLean.FT.Universal.CrCompLaw
import FTQCLean.FT.Universal.LinMeas

/-!
# The threshold theorem with classical records and classical control

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the
basic model of Definition 10.1 (L8054–8100): circuits in time steps, wait locations, measurements
at any time, and free, flawless classical computation on all earlier outcomes choosing later
gates from a finite gate set (Section 15.1.1). The size of a circuit counts its quantum
locations only: records are classical memory.

An ideal adaptive circuit (`CRec.ACircuit`) is compiled into an adaptive Clifford + `T` word in
time steps (`CRec.cword`, `CRec.csched`): its classical control is the controller of the
circuit itself, a gate of kind `k` selected through control qubits loaded from the records and
one fixed Clifford + `T` word `w k` for the controlled unitary of the kind. The word is then made
fault tolerant (`CRec.ftA`): the records are classical cells of the memory model, decoded from
the records of the blocks at every level of the tower.

## Main definitions

* `CRec.ftC`, `CRec.ftNoisyC`, `CRec.ftSizeC`: the fault-tolerant circuit of an ideal adaptive
  circuit, under noise, its size.

## Main statements

* `CRec.exists_cword`: words of the controlled unitaries giving the outcome law within `ε`, of
  polylogarithmic size.
* `CRec.threshold_adaptive`: Theorem 10.4 for ideal adaptive circuits.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

open scoped Matrix.Norms.L2Operator in
/-- **Words of the controlled unitaries** (Section 15.1.1): for every ideal adaptive circuit of
size `T` and `ε > 0` there are Clifford + `T` words of the controlled unitaries of the kinds whose
compiled word in time steps has size at most `K T log (2 + T / ε) ^ 4` and outcome law within `ε`
of the circuit, records free. -/
theorem exists_cword (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R]
      [DecidableEq R] (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
        ∃ w : ∀ k, List (RGate (κ k ⊕ A k)),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound K₂ 4 c.size ε ∧
          statDist (awLaw (cword c w).get cRd) (aLaw V c) ≤ ε := by
  choose Kk hK using fun k => CompilingMultiQubit.exists_cliffordT_register_approx (κ k ⊕ A k)
  set K' : ℝ := ∑ k, max (Kk k) 0 with hK'
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun k _ => le_max_right _ _
  have hKk : ∀ k, Kk k ≤ K' := fun k =>
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun k => max (Kk k) 0)
      (fun k _ => le_max_right _ _) (Finset.mem_univ k))
  set Aκ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ Aκ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set B : ℝ := 16 * Fintype.card K * K' + 144 with hB
  have hB144 : 144 ≤ B := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) hK'0
    rw [hB]
    linarith
  set C₀ : ℝ := ((Fintype.card (Σ k, A k) : ℝ) + 1) * ((Aκ : ℝ) + 9) with hC₀
  refine ⟨B * C₀, by positivity, fun {ι R} _ _ _ _ _ c {ε} hε => ?_⟩
  have hT : 0 < c.size := by
    have := Fintype.card_pos (α := ι)
    unfold ACircuit.size sizeT
    omega
  have hNT : c.layers.flatten.length ≤ c.size := by
    unfold ACircuit.size sizeT
    omega
  set T := c.size
  set Λ := Real.log (2 + T / ε)
  have hΛ : 1 / 2 ≤ Λ := by
    have h0 : (0 : ℝ) ≤ T / ε := by positivity
    have h2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + T / ε by linarith)
    linarith [Real.log_two_gt_d9]
  have hsize : ∀ w : ∀ k, List (RGate (κ k ⊕ A k)), (Lw w : ℝ) + 9 ≤ B * Λ ^ 4 →
      (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound (B * C₀) 4 T ε := by
    intro w hw
    have h := awsize_csched_le c w hA
    calc (awsize (cword c w).get (csched c w) : ℝ)
        ≤ ((Lw w + 9) * (Fintype.card (Σ k, A k) + 1) * (Aκ + 9) * T : ℕ) := by
          exact_mod_cast h
      _ = ((Lw w : ℝ) + 9) * C₀ * T := by
          rw [hC₀]
          push_cast
          ring
      _ ≤ (B * Λ ^ 4) * C₀ * T := by gcongr
      _ = polyBound (B * C₀) 4 T ε := by
          unfold polyBound
          ring
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨fun _ => [], hsize _ ?_, ?_⟩
    · have h4 : (1 / 2 : ℝ) ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (by norm_num) hΛ 4
      have hL : Lw (fun k => ([] : List (RGate (κ k ⊕ A k)))) = 0 := by simp [Lw]
      rw [hL, Nat.cast_zero, zero_add]
      nlinarith
    · have hw : IsProbDist (awLaw (cword c fun k => ([] : List (RGate (κ k ⊕ A k)))).get cRd) := by
        rw [awLaw, brLaw_cword]
        exact isProbDist_brLaw cRd (bUnitary_cWordB _ _)
          (by rw [filterMap_slot_cWordB]; exact c.nodup)
      have ha : IsProbDist (aLaw V c) := by
        rw [← brLaw_cIdealB V c]
        exact isProbDist_brLaw cRd (bUnitary_cIdealB V _)
          (by rw [filterMap_slot_cIdealB]; exact c.nodup)
      exact (statDist_le_one hw ha).trans hε1
  obtain ⟨hδ, hδ2, hlog⟩ := CompilingEmbedded.div_two_mul_le_half hT hε hε1.le
  set δ := ε / (2 * T) with hδdef
  choose μ l hμ hl hd hlen using fun k => hK k (ctrlU (Wsel V k)) δ hδ hδ2
  choose w μ' hμ' hwlen hprod using fun k => exists_rgate_word (l k) (hl k)
  refine ⟨w, hsize w ?_, ?_⟩
  · have hΛ1 : 1 ≤ Λ := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hTε : (T : ℝ) ≤ T / ε := le_div_self (by positivity) hε hε1.le
      linarith [Real.exp_one_lt_d9]
    have hlen' : ∀ k, ((w k).length : ℝ) ≤ K' * (16 * Λ ^ 4) := fun k => by
      have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
        rw [le_div_iff₀ hδ]
        linarith)
      rw [hwlen k]
      refine (hlen k).trans ((mul_le_mul_of_nonneg_right (hKk k)
        (Real.rpow_nonneg hl0 _)).trans ?_)
      rw [hlog]
      exact mul_le_mul_of_nonneg_left (log_rpow_skExponent_le hT hε hε1) hK'0
    have hLw : (Lw w : ℝ) ≤ Fintype.card K * (K' * (16 * Λ ^ 4)) := by
      have hsum : Lw w ≤ ∑ k, (w k).length :=
        Finset.sup_le fun k _ => Finset.single_le_sum (f := fun k => (w k).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      calc (Lw w : ℝ) ≤ ∑ k, ((w k).length : ℝ) := by exact_mod_cast hsum
        _ ≤ ∑ _k : K, K' * (16 * Λ ^ 4) := Finset.sum_le_sum fun k _ => hlen' k
        _ = _ := by simp
    have hΛ4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
    rw [hB]
    nlinarith
  · have hw : ∀ k, ∃ ν : ℂ, ‖ν‖ = 1 ∧
        ‖ν • ((w k).reverse.map RGate.mat).prod - ctrlMat (Wsel V k)‖ ≤ δ := fun k =>
      ⟨μ k * μ' k, by rw [norm_mul, hμ, hμ', one_mul], by
        rw [mul_smul, ← hprod]
        exact (hd k).le⟩
    have hTδ : (T : ℝ) * δ = ε / 2 := by
      rw [hδdef]
      field_simp
    calc statDist (awLaw (cword c w).get cRd) (aLaw V c)
        ≤ c.layers.flatten.length * δ := statDist_cword_le V c w hδ.le hw
      _ ≤ T * δ := by gcongr
      _ ≤ ε := by linarith

section FT

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **The fault-tolerant circuit of an ideal adaptive circuit** with the words `w` of the
controlled unitaries, `r` rounds of distillation and the level `l`: the fault-tolerant circuit of
its compiled word in time steps. Its classical control is the controller of the circuit. -/
noncomputable abbrev ftC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ) :=
  ftA (cword c w).get cRd (csched c w) r l

/-- **The number of locations of the fault-tolerant circuit of an ideal adaptive circuit**, wait
locations included; records are classical and cost nothing. -/
noncomputable abbrev ftSizeC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (r l : ℕ) : ℕ :=
  ftSizeA (cword c w).get cRd (csched c w) r l

variable [Fintype R]

/-- **The fault-tolerant circuit of an ideal adaptive circuit under noise**: block-local CP
faults seeing the selected gate at every location, wait locations included. -/
noncomputable abbrev ftNoisyC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (r l : ℕ) :=
  ftNoisyA (cword c w).get cRd (csched c w) r l

end FT

/-- **The threshold theorem with classical records and classical control** (Theorem 10.4 in the
basic model of Definition 10.1). Fix a finite set of gate kinds, the kind `k` a family of
unitaries `V k a` on `κ k` qubits indexed by a finite type `A k`. Below the threshold rate, every
ideal adaptive circuit in time steps of size `T` (quantum locations only; the next gate is an
arbitrary function of all earlier measurement outcomes, and records cost nothing) has a
fault-tolerant circuit in time steps, wait locations included, with no idle qubit and whose
classical control is the controller of the circuit, such that adversarial noise of rate at most
`p` at every location gives an outcome distribution, final measurements and records, within `ε`
of the circuit's, and whose size is at most `K T log (2 + T / ε) ^ 28`.

**Scope restriction** (relative to Theorem 10.4 and Definition 10.1): the code family is the
Steane code with magic-state distillation, indexed by two numbers `r` and `l` (the book indexes
its family by one); the faults are block-local CP maps that may see the gate selected by the
noiseless classical controller (Definition 10.1, item 5, classical computation is flawless); no
wait location on a qubit before its first location or after its last one; the qubits and the
kind (gate or measurement) of every location are fixed in advance, and the records choose only
the parameter `a` of the gate `V k a` (the book allows the record to choose any gate of the
set: take one kind per footprint shape with `A k` the whole finite gate set of that shape); a
preparation in the middle of the circuit is a measurement followed by a controlled `X`; the
measurements are in the `Z` basis; within one time step the instructions act in the order of
the list, so a gate may depend on a measurement listed before it in the same step. Preparations,
general channels and measurements in any basis are locations in `CRec.threshold_instrument`, and
`StabKit.threshold_stabCode_instrument` is the theorem for any stabilizer code. -/
theorem threshold_adaptive (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftC c w r l).spec.IsSched (ftC c w r l).time ∧
            (ftC c w r l).spec.IsFull (ftC c w r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyC c w r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (ftSizeC c w r l : ℝ) ≤ polyBound Kc 28 c.size ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_aword_lin
  obtain ⟨K₂, hK₂, h₂⟩ := exists_cword V
  obtain ⟨Kc, -, hK⟩ := polyBound_comp_lin hK₁ hK₂
  refine ⟨Kc, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ hp0 hp (cword c w).get cRd (csched c w)
    (slotsInj_cword c w) (awSched_csched c w) (half_pos hε)
  have hT : 0 < c.size := by
    have := Fintype.card_pos (α := ι)
    unfold ACircuit.size sizeT
    omega
  refine ⟨w, r, l, hS, hF, fun ν hν => ?_, hsize.trans (hK _ _ hT hε hsz)⟩
  have h := (statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)).trans
    (add_le_add (herr ν hν) hw)
  linarith

end CRec
