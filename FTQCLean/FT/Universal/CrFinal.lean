/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.CircuitFamily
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
* `CRec.exists_cword_family`: one sequence of words for all circuits.
* `CRec.threshold_adaptive`: Theorem 10.4 for ideal adaptive circuits, with a family of protocols
  indexed by one number.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

open scoped Matrix.Norms.L2Operator in
omit [DecidableEq K] in
/-- **Words of the controlled unitaries of a given accuracy** (Section 15.1.1): there is a constant
`K'` such that for every `0 < δ ≤ 1 / 2` there are Clifford + `T` words of the controlled unitaries
of the kinds, each within `δ` of its unitary up to a phase, of length at most
`K' log (1 / δ) ^ κ`, `κ` the Solovay–Kitaev exponent. They do not depend on a circuit. -/
theorem exists_cword_accuracy (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → ∃ w : ∀ k, List (RGate (κ k ⊕ A k)),
      (Lw w : ℝ) ≤ K' * Real.log (1 / δ) ^ SolovayKitaev.skExponent ∧
      ∀ k, ∃ ν : ℂ, ‖ν‖ = 1 ∧
        ‖ν • ((w k).reverse.map RGate.mat).prod - ctrlMat (Wsel V k)‖ ≤ δ := by
  choose Kk hK using fun k => CompilingMultiQubit.exists_cliffordT_register_approx (κ k ⊕ A k)
  refine ⟨∑ k, max (Kk k) 0, Finset.sum_nonneg fun k _ => le_max_right _ _,
    fun {δ} hδ hδ2 => ?_⟩
  choose μ l hμ hl hd hlen using fun k => hK k (ctrlU (Wsel V k)) δ hδ hδ2
  choose w μ' hμ' hwlen hprod using fun k => exists_rgate_word (l k) (hl k)
  have hl0 : 0 ≤ Real.log (1 / δ) ^ SolovayKitaev.skExponent :=
    Real.rpow_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)) _
  refine ⟨w, ?_, fun k => ⟨μ k * μ' k, by rw [norm_mul, hμ, hμ', one_mul], by
    rw [mul_smul, ← hprod]
    exact (hd k).le⟩⟩
  have hsum : Lw w ≤ ∑ k, (w k).length :=
    Finset.sup_le fun k _ => Finset.single_le_sum (f := fun k => (w k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  calc (Lw w : ℝ) ≤ ∑ k, ((w k).length : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ k, max (Kk k) 0 * Real.log (1 / δ) ^ SolovayKitaev.skExponent :=
        Finset.sum_le_sum fun k _ => by
          rw [hwlen k]
          exact (hlen k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0)
    _ = _ := (Finset.sum_mul _ _ _).symm

omit [Fintype K] [DecidableEq K] [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] in
/-- The size of an adaptive circuit on a nonempty register is positive. -/
theorem ACircuit.size_pos {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ACircuit κ A ι R) : 0 < c.size := by
  have := Fintype.card_pos (α := ι)
  unfold ACircuit.size sizeT
  omega

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] in
/-- The outcome law of an ideal adaptive circuit is a probability distribution. -/
theorem isProbDist_aLaw [Finite K] [∀ k, Finite (A k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) {ι R : Type} [Fintype ι]
    [DecidableEq ι] [Fintype R] [DecidableEq R] (c : ACircuit κ A ι R) :
    IsProbDist (aLaw V c) := by
  classical
  have := Fintype.ofFinite K
  have := fun k => Fintype.ofFinite (A k)
  rw [← brLaw_cIdealB V c]
  exact isProbDist_brLaw cRd (bUnitary_cIdealB V _)
    (by rw [filterMap_slot_cIdealB]; exact c.nodup)

/-- The size of an adaptive word is at least its length. -/
theorem length_le_awsize {ι R : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → ALetter ι R)
    (σ : Fin k → ℕ) : k ≤ awsize g σ := by
  unfold awsize
  omega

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
  obtain ⟨K', hK'0, hK⟩ := exists_cword_accuracy V
  set Aκ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ Aκ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set B : ℝ := 16 * K' + 144 with hB
  set C₀ : ℝ := ((Fintype.card (Σ k, A k) : ℝ) + 1) * ((Aκ : ℝ) + 9) with hC₀
  refine ⟨B * C₀, by positivity, fun {ι R} _ _ _ _ _ c {ε} hε => ?_⟩
  have hT : 0 < c.size := c.size_pos
  have hNT : c.layers.flatten.length ≤ c.size := by
    unfold ACircuit.size sizeT
    omega
  set T := c.size
  set Λ := Real.log (2 + T / ε)
  have hΛ : 1 / 2 ≤ Λ := by
    have h0 : (0 : ℝ) ≤ T / ε := by positivity
    have h2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + T / ε by linarith)
    linarith [Real.log_two_gt_d9]
  have h4 : (1 / 2 : ℝ) ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (by norm_num) hΛ 4
  have hsize : ∀ w : ∀ k, List (RGate (κ k ⊕ A k)), (Lw w : ℝ) ≤ K' * (16 * Λ ^ 4) →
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
      _ ≤ (B * Λ ^ 4) * C₀ * T := by
          gcongr
          rw [hB]
          linarith
      _ = polyBound (B * C₀) 4 T ε := by
          unfold polyBound
          ring
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨fun _ => [], hsize _ ?_, ?_⟩
    · have hL : Lw (fun k => ([] : List (RGate (κ k ⊕ A k)))) = 0 := by simp [Lw]
      rw [hL, Nat.cast_zero]
      positivity
    · have hw : IsProbDist (awLaw (cword c fun k => ([] : List (RGate (κ k ⊕ A k)))).get cRd) := by
        rw [awLaw, brLaw_cword]
        exact isProbDist_brLaw cRd (bUnitary_cWordB _ _)
          (by rw [filterMap_slot_cWordB]; exact c.nodup)
      exact (statDist_le_one hw (isProbDist_aLaw V c)).trans hε1
  obtain ⟨hδ, hδ2, hlog⟩ := CompilingEmbedded.div_two_mul_le_half hT hε hε1.le
  set δ := ε / (2 * T) with hδdef
  obtain ⟨w, hlen, hw⟩ := hK hδ hδ2
  refine ⟨w, hsize w (hlen.trans ?_), ?_⟩
  · rw [hlog]
    exact mul_le_mul_of_nonneg_left (log_rpow_skExponent_le hT hε hε1) hK'0
  · have hTδ : (T : ℝ) * δ = ε / 2 := by
      rw [hδdef]
      field_simp
    calc statDist (awLaw (cword c w).get cRd) (aLaw V c)
        ≤ c.layers.flatten.length * δ := statDist_cword_le V c w hδ.le hw
      _ ≤ T * δ := by gcongr
      _ ≤ ε := by linarith

/-- **One sequence of words for all circuits** (Section 15.1.1 with Theorem 10.4): there are a
constant `B` and Clifford + `T` words `w n` of the controlled unitaries of the kinds, `n = 0, 1, …`,
such that for every ideal adaptive circuit of size `T` the word compiled with `w n` has size at most
`B (n + 1) ^ 4 T` and outcome law within `T 2 ^ (-n)` of the circuit's. The words depend on `n`
only: neither on the circuit nor on an accuracy. -/
theorem exists_cword_family (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (B : ℝ) (w : ℕ → ∀ k, List (RGate (κ k ⊕ A k))), 1 ≤ B ∧ ∀ {ι R : Type} [Fintype ι]
      [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R] (c : ACircuit κ A ι R) (n : ℕ),
        (awsize (cword c (w n)).get (csched c (w n)) : ℝ) ≤ B * ((n : ℝ) + 1) ^ 4 * c.size ∧
        statDist (awLaw (cword c (w n)).get cRd) (aLaw V c) ≤ c.size * (1 / 2) ^ n := by
  obtain ⟨K', hK'0, hK⟩ := exists_cword_accuracy V
  have hδ : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n =>
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  choose w hlen hw using fun n : ℕ => hK (δ := (1 / 2) ^ (n + 1)) (by positivity) (hδ n)
  set Aκ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ Aκ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set C₀ : ℝ := ((Fintype.card (Σ k, A k) : ℝ) + 1) * ((Aκ : ℝ) + 9) with hC₀
  have hC₀1 : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
    ((by norm_num : (1 : ℝ) ≤ 9).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨(K' + 9) * C₀, w, one_le_mul_of_one_le_of_one_le (by linarith) hC₀1,
    fun {ι R} _ _ _ _ _ c n => ⟨?_, ?_⟩⟩
  · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h1 : Real.log (1 / (1 / 2) ^ (n + 1)) ≤ (n : ℝ) + 1 := by
      rw [one_div, ← inv_pow, Real.log_pow, one_div, inv_inv]
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    have h0 : 0 ≤ Real.log (1 / (1 / 2) ^ (n + 1)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_one₀ (by norm_num) (by norm_num))
    have h2 : Real.log (1 / (1 / 2) ^ (n + 1)) ^ SolovayKitaev.skExponent ≤
        ((n : ℝ) + 1) ^ 4 := by
      rw [← Real.rpow_natCast _ 4]
      exact (Real.rpow_le_rpow h0 h1 SolovayKitaev.skExponent_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le hn (by exact_mod_cast skExponent_le_four))
    have h3 : (Lw (w n) : ℝ) + 9 ≤ (K' + 9) * ((n : ℝ) + 1) ^ 4 := by
      have h4 := (hlen n).trans (mul_le_mul_of_nonneg_left h2 hK'0)
      have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ hn
      linarith
    have h := awsize_csched_le c (w n) hA
    calc (awsize (cword c (w n)).get (csched c (w n)) : ℝ)
        ≤ ((Lw (w n) + 9) * (Fintype.card (Σ k, A k) + 1) * (Aκ + 9) * c.size : ℕ) := by
          exact_mod_cast h
      _ = ((Lw (w n) : ℝ) + 9) * C₀ * c.size := by
          rw [hC₀]
          push_cast
          ring
      _ ≤ (K' + 9) * ((n : ℝ) + 1) ^ 4 * C₀ * c.size := by gcongr
      _ = _ := by ring
  · refine (statDist_cword_le V c (w n) (δ := (1 / 2) ^ (n + 1)) (by positivity) (hw n)).trans ?_
    have hNT : c.layers.flatten.length ≤ c.size := by
      unfold ACircuit.size sizeT
      omega
    exact mul_le_mul (Nat.cast_le.mpr hNT) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      n.le_succ) (by positivity) (Nat.cast_nonneg _)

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
unitaries `V k a` on `κ k` qubits indexed by a finite type `A k`. There is a family of
fault-tolerant protocols indexed by one number `l`: the fault-tolerant circuit of an ideal adaptive
circuit `c` is `F_l(c) = ftC c (w l) l l`, the level `l` of the concatenated code with `l` rounds of
distillation and with words `w l` of the gates that depend on `l` only. For every rate `p` below the
threshold, every ideal adaptive circuit `c` in time steps of size `T` (quantum locations only; the
next gate is an arbitrary function of all earlier measurement outcomes, and records cost nothing)
and every `ε > 0` there is an `l₀` such that

* for every `l ≥ l₀`, `F_l(c)` is a circuit in time steps, wait locations included, with no idle
  qubit, and adversarial noise of rate at most `p` at every location gives an outcome distribution,
  final measurements and records, within `ε` of the circuit's;
* the size of `F_(l₀)(c)` is at most `K T log (2 + T / ε) ^ 28`.

**Scope restriction** (relative to Theorem 10.4 and Definition 10.1): the code family is the
Steane code with magic-state distillation; the faults are block-local CP maps that may see the gate
selected by the noiseless classical controller (Definition 10.1, item 5, classical computation is
flawless); no wait location on a qubit before its first location or after its last one; the qubits
and the kind (gate or measurement) of every location are fixed in advance, and the records choose
only the parameter `a` of the gate `V k a` (the book allows the record to choose any gate of the
set: take one kind per footprint shape with `A k` the whole finite gate set of that shape); a
preparation in the middle of the circuit is a measurement followed by a controlled `X`; the
measurements are in the `Z` basis; within one time step the instructions act in the order of the
list, so a gate may depend on a measurement listed before it in the same step. Preparations, general
channels and measurements in any basis are locations in `CRec.threshold_instrument`, and
`StabKit.threshold_stabCode_instrument` is the theorem for any stabilizer code. -/
theorem threshold_adaptive (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (w : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (Kc : ℝ), ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
          (∀ l, l₀ ≤ l → (ftC c (w l) l l).spec.IsSched (ftC c (w l) l l).time ∧
            (ftC c (w l) l l).spec.IsFull (ftC c (w l) l l).time ∧
            ∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyC c (w l) l l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (ftSizeC c (w l₀) l₀ l₀ : ℝ) ≤ polyBound Kc 28 c.size ε := by
  obtain ⟨B, w, hB, hw⟩ := exists_cword_family V
  obtain ⟨Kc, -, hK⟩ := exists_family_level_errL hB
  refine ⟨fun l => w (2 ^ l), Kc, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨l₀, h1, h2⟩ := hK c.size_pos hε
  refine ⟨l₀, fun l hl => ⟨isSched_ftA _ _ (awSched_csched c _) l l,
    isFull_ftA _ _ (awSched_csched c _) l l, fun {I} _ ν hν => ?_⟩,
    (ftSizeA_le _ _ (awSched_csched c _) l₀ l₀).trans (h2 (hw c _).1)⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · refine le_trans ?_ (h1 l hl hε1 hp0 hp (length_le_awsize _ _) (hw c _).1)
    refine (statDist_triangle ν.out (awLaw (cword c (w (2 ^ l))).get cRd) (aLaw V c)).trans
      (add_le_add (statDist_ftNoisyA_le _ _ (slotsInj_cword c _) (awSched_csched c _) l l hp0 hp ν
        hν) ((hw c (2 ^ l)).2.trans ?_))
    gcongr
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hB
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_aLaw V c)).trans hε1.le

end CRec
