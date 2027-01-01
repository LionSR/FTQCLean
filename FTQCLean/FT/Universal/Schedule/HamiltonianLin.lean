/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Hamiltonian
import FTQCLean.FT.NearestNeighbor.Routed.SharpFill
import FTQCLean.FT.NearestNeighbor.SafeSwap.GatePlacement
import FTQCLean.FT.NearestNeighbor.SafeSwap.ParallelTower
import FTQCLean.FT.Universal.Schedule.LinMeas

/-!
# The threshold theorem for Hamiltonian noise with the size of the book

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3): there is a threshold for the strength of a Hamiltonian coupling between the
computer and a bath, with the overhead of Theorem 10.4, polylogarithmic in `T / ε`. The ideal
circuit is a circuit in time steps (Definition 10.1) of `T` locations, wait locations included, and
the fault-tolerant circuit has at most `C T log (2 + T / ε) ^ 28` locations, wait locations
included.

The fault-tolerant circuit is the one of Theorem 10.4: a level of the tower of the Steane code with
wait locations (`wtower`) over the program of the compiled Clifford + `T` word with `r` rounds of
distillation, all gates of a time step at the same time. The outcome is read from the register at
the end of the computation, so that the superpositions of the good fault paths have the outcome law
of the word (`FProg.sharpClose_wordProg`). A level of the tower squares the amplitude of the
ordinary locations and multiplies that of an injection by a constant (`TSpec.sharpClose_next`).

## Main definitions

* `MemTower.cohThreshold`: the threshold rate, `1 / (2 · 29702496 (2 · 1836) ^ 2)`.
* `FProg.wordSched`, `FProg.ftHam`: the program of a word in time steps, and the fault-tolerant
  circuit, its locations listed in the order of the time steps.

## Main statements

* `MemTower.sharpClose_wtower`: the two rates down the tower.
* `FProg.exists_sharpClose_word_lin`: the choice of the rounds and the level.
* `FProg.threshold_hamiltonian_cliffordT_lin`, `FProg.threshold_hamiltonian_gateSet_lin`: Theorem
  15.5 for Clifford + `T` words in time steps and for circuits in time steps over a finite gate set.
* `FProg.threshold_hamiltonian_lin`: **Theorem 15.5 for the ideal circuits of Definition 10.1**,
  with intermediate measurements and classically controlled gates.

The protocols use the concatenated Steane code with distilled magic states. Theorem 15.5 asserts
that a fault-tolerant simulation exists (Gottesman L15566–15569), so one code suffices.

**Scope restriction (records counted in `T`):** in the threshold theorems of this module a record
slot of an intermediate measurement counts in `T` as a qubit, from the step that writes it to the
last step that reads it; in Definition 10.1 records are classical and cost nothing. The form in
which records cost nothing, for circuits of instruments and every stabilizer code with one logical
qubit, is `StabKit.threshold_hamiltonian_instrument` (`FT/Generic/Stabilizer/AdaptInstr.lean`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.4; Sections 13.4 and 14.7.5; Section 15.8.3, Definition 15.2, Lemma 15.7 and
Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit QHam

namespace MemTower

universe w

/-! ### The two rates down the tower -/

/-- **The constant of the level reduction for coherent noise** with injections:
`29702496 (2 · 1836) ^ 2`. -/
noncomputable def cohC : ℝ := 29702496 * (2 * ((1836 : ℕ) : ℝ)) ^ 2

/-- The constant of the rate that a level adds to the rate of an injection: `5472 (2 · 1836)`. -/
noncomputable def cohN : ℝ := 5472 * (2 * ((1836 : ℕ) : ℝ))

/-- **The factor of the rate of an injection** down the tower: `2 (5472 (2 · 1836) + 1) + 1`. -/
noncomputable def cohJ : ℝ := 2 * (cohN + 1) + 1

/-- **The threshold rate for coherent noise**: `1 / (2 · 29702496 (2 · 1836) ^ 2)`. -/
noncomputable def cohThreshold : ℝ := 1 / (2 * cohC)

theorem cohC_pos : 0 < cohC := by
  unfold cohC
  positivity

theorem cohN_nonneg : 0 ≤ cohN := by
  unfold cohN
  positivity

theorem cohJ_eq : cohJ = 40186371 := by
  norm_num [cohJ, cohN]

theorem cohThreshold_pos : 0 < cohThreshold := by
  have := cohC_pos
  unfold cohThreshold
  positivity

theorem cohC_mul_cohThreshold : cohC * cohThreshold = 1 / 2 := by
  have := cohC_pos
  unfold cohThreshold
  field_simp

section Levels

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {Out : Type} [DecidableEq Out]
  {T : TSpec Q Out} {ν : Out → ℝ} {e : ℝ}

/-- **The level reduction of the tower with wait locations** (Lemma 15.7): the rates `r` of the next
level become `fragStep cohC cohN 1 r`. -/
theorem TSpec.sharpClose_next (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time)
    {r : Bool → ℝ} (hr : 0 ≤ r) (hc : cohC * r false ≤ 1 / 2) (hω : 8 * r true ≤ 1)
    (h : QSpec.SharpClose.{w} T.spec (fun j => fragStep cohC cohN 1 r (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} T.next.spec (fun y => r (T.next.spec.injKind y)) ν e :=
  QSpec.SharpClose.wfill (S := T.spec.compile) (m := 1836) (QSpec.wlen_compile_le hS hF) hr
    (QSpec.SharpClose.compile_attrStep (by norm_num) hr hc hω h)

/-- **The two rates down the tower**: below the stated bounds, the bounds for the level `0` at the
rates iterated `k` times hold for the level `k`. -/
theorem sharpClose_wtower (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (k : ℕ)
    {r : Bool → ℝ} (hr : 0 ≤ r) (hc : cohC * r false ≤ 1 / 2)
    (hω : 8 * (r true + 2 * (cohN + 1) * r false) ≤ 1)
    (h : QSpec.SharpClose.{w} T.spec
      (fun j => (fragStep cohC cohN 1)^[k] r (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (wtower T k).spec (fun y => r ((wtower T k).spec.injKind y)) ν e :=
  of_iterate_fragStep cohC_pos cohN_nonneg
    (P := fun k r => QSpec.SharpClose.{w} (wtower T k).spec
      (fun y => r ((wtower T k).spec.injKind y)) ν e)
    (fun k {r} hr hc hω h => TSpec.sharpClose_next (isSched_wtower hS k) (isFull_wtower hS hF k)
      hr hc (by
        have := mul_nonneg (mul_nonneg zero_le_two (add_nonneg cohN_nonneg zero_le_one)) (hr false)
        linarith) h) k hr hc hω h

end Levels

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist CRec

/-! ### The program of a word in time steps, read at the end -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ)
  (r : ℕ)

/-- **The time steps of the program of a word**, all gates of a step at the same time. -/
noncomputable def wordSteps : Fin (lenG gl r + 2) → ℕ :=
  progTime (gword gl r) (gLeaf gl r) (gLab gl σ r)

/-- **The program of a word in time steps**, with a wait location on every idle qubit. -/
noncomputable def wordSched : TSpec (GQ gl r) (ι → F2) where
  n := (wordProg gl r).wn (wordSteps gl σ r)
  spec := (wordProg gl r).wfill (wordSteps gl σ r)
  time := (wordProg gl r).wtime (wordSteps gl σ r)

variable {gl σ}

theorem isSched_wordSteps (hσ : WSched gl.get σ) :
    (wordProg gl r).IsSched (wordSteps gl σ r) :=
  isSched_progTime (gword gl r) (gLeaf gl r) (opSched_gLab r hσ)

theorem isSched_wordSched (hσ : WSched gl.get σ) :
    (wordSched gl σ r).spec.IsSched (wordSched gl σ r).time :=
  QSpec.isSched_wfill (isSched_wordSteps r hσ)

theorem isFull_wordSched (hσ : WSched gl.get σ) :
    (wordSched gl σ r).spec.IsFull (wordSched gl σ r).time :=
  QSpec.isFull_wfill (isSched_wordSteps r hσ)

theorem resetFirst_wordSched : (wordSched gl σ r).spec.ResetFirst :=
  QSpec.resetFirst_wfill (resetFirst_wordProg gl r) _

/-- The span of a qubit is at most its span in the circuit with final measurements. -/
theorem opSpan_gLab_le (q : (gword gl r).C.Q) :
    opSpan (gLab gl σ r) (gword gl r).C.prog q ≤
      opSpan (awLabTime (plainW gl) noRead σ r) (awCirc (plainW gl) noRead r).C.prog q :=
  opSpan_le_of_pair _ fun x hx y hy hqx hqy => by
    rw [gLab_eq, gLab_eq]
    exact sub_le_opSpan _ (mem_awCirc r hx) (mem_awCirc r hy) hqx hqy

/-- **The locations and the spans of the program**: at most `10⁴ 15 ^ r W`, `W = wsize gl σ`. -/
theorem locU_add_span_gLab_le [Nonempty ι] : locU r gl.length (Fintype.card ι) +
    (∑ q : (gword gl r).C.Q, (2 * opSpan (gLab gl σ r) (gword gl r).C.prog q + 2) +
      2 * Fintype.card (gword gl r).C.L + 2) ≤ linN r (wsize gl σ) := by
  refine le_trans ?_ (locA_add_span_le (plainW gl) noRead σ r)
  have h1 := Fintype.card_le_of_injective _ (labEmb_injective (gl := gl) r)
  have h2 := Finset.sum_le_sum fun (q : (gword gl r).C.Q) (_ : q ∈ univ) =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (opSpan_gLab_le (σ := σ) r q)) 2
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add h2 (Nat.mul_le_mul_left 2 h1)) 2) _

/-- **The program in time steps** has at most `10⁴ 15 ^ r W` locations, wait locations
included. -/
theorem wn_wordSteps_le [Nonempty ι] (hσ : WSched gl.get σ) :
    (wordSched gl σ r).n + 2 ≤ linN r (wsize gl σ) := by
  change (wordProg gl r).wn (wordSteps gl σ r) + 2 ≤ _
  rw [QSpec.wn_add_two]
  exact (wtot_prog_le _ _ (opSched_gLab r hσ)).trans
    ((Nat.add_le_add_right (lenG_add_two_le gl r) _).trans (locU_add_span_gLab_le r))

/-- **At most `10⁴ 15 ^ r W` locations are attributed to one location** of the program. -/
theorem wlen_wordSteps_le [Nonempty ι] (j : Fin (lenG gl r + 2)) :
    (wordProg gl r).wlen (wordSteps gl σ r) j ≤ linN r (wsize gl σ) :=
  (wlen_prog_le (gword gl r) (gLeaf gl r) _ j).trans
    ((Nat.add_le_add_right (by unfold locU; omega) _).trans (locU_add_span_gLab_le r))

/-! ### The fault-tolerant circuit -/

variable (gl σ)

/-- **The fault-tolerant circuit of a word in time steps**: the level `l` of the Steane tower with
wait locations over the program of the word with `r` rounds of distillation, every qubit at its own
site, the locations listed in the order of their time steps. -/
noncomputable def ftHam (l : ℕ) :
    SiteSpec (towerQ (GQ gl r) l) (towerQ (GQ gl r) l) (ι → F2) :=
  SiteSpec.listed ⟨wtower (wordSched gl σ r) l, id⟩

variable {gl σ}

/-- **The fault-tolerant circuit is a circuit in time steps**, listed in their order, without idle
qubits, and every qubit starts with a preparation. -/
theorem isSched_ftHam (hσ : WSched gl.get σ) (l : ℕ) : Monotone (ftHam gl σ r l).time ∧
    (ftHam gl σ r l).spec.IsSched (ftHam gl σ r l).time ∧
    (ftHam gl σ r l).spec.IsFull (ftHam gl σ r l).time ∧ (ftHam gl σ r l).spec.ResetFirst := by
  have h1 := isSched_wtower (isSched_wordSched r hσ) l
  exact ⟨SiteSpec.monotone_listed _, SiteSpec.isSched_listed h1,
    SiteSpec.isFull_listed h1 (isFull_wtower (isSched_wordSched r hσ) (isFull_wordSched r hσ) l),
    (resetFirst_wtower (resetFirst_wordSched r) l).relist h1 (Tuple.monotone_sort _)⟩

/-- **The size at `r` rounds and the level `l`**: at most `(1836 · 459) ^ l 10⁴ 15 ^ r W`. -/
theorem ftHam_size_le [Nonempty ι] (hσ : WSched gl.get σ) (l : ℕ) :
    (((ftHam gl σ r l).n + 2 : ℕ) : ℝ) ≤ (1836 * 459) ^ l * (linN r (wsize gl σ) : ℝ) := by
  have h1 := wtower_card_le (isSched_wordSched r hσ) (isFull_wordSched r hσ) l
  exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (wn_wordSteps_le r hσ))

/-- **The fault-tolerant circuit under coherent faults** at `r` rounds and the level `l`, for the
rate `p` of every location: if `N ^ 2 (C p) ^ (2 ^ l) / C` and the amplitude of the distilled magic
states are together at most `δ ≤ 1`, `N = 10⁴ 15 ^ r W` and `C = cohC`, the good fault paths have
the outcome law of the word and the bad ones the total amplitude `2 δ`. -/
theorem sharpClose_ftHam [Nonempty ι] (hσ : WSched gl.get σ) (l : ℕ) {p δ : ℝ} (hp : 0 ≤ p)
    (hc : cohC * p ≤ 1 / 2)
    (h : (linN r (wsize gl σ) : ℝ) ^ 2 * (1 / cohC * (cohC * p) ^ 2 ^ l) +
      gl.length * malCost r (cohJ * p) ≤ δ) (hδ : δ ≤ 1) :
    QSpec.SharpClose.{w} (wtower (wordSched gl σ r) l).spec (fun _ => p) (wordLaw gl)
      (2 * δ) := by
  have hC := cohC_pos
  have hN := cohN_nonneg
  have hp' : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp
  have hJ : 8 * (p + 2 * (cohN + 1) * p) ≤ 1 := by
    have h1 : 8 * (p + 2 * (cohN + 1) * p) = 8 * (cohJ * p) := by
      unfold cohJ
      ring
    rw [h1, cohJ_eq]
    norm_num [cohC] at hc
    linarith
  have hJp : 0 ≤ cohJ * p := mul_nonneg (by rw [cohJ_eq]; norm_num) hp
  set M := linN r (wsize gl σ) with hM
  set y := 1 / cohC * (cohC * p) ^ 2 ^ l with hy
  have hy0 : 0 ≤ y := by positivity
  have hc0 : 0 ≤ (1 + y) ^ M - 1 := by linarith [one_le_pow₀ (n := M) (by linarith : 1 ≤ 1 + y)]
  have h0 := sharpClose_wordProg.{w} gl r hc0 hJp
  rw [add_sub_cancel, ← pow_mul] at h0
  have hY0 := malCost_nonneg r hJp
  have h1 : (1 + y) ^ (M * (lenG gl r + 2)) * (1 + malCost r (cohJ * p)) ^ gl.length - 1 ≤
      2 * δ := by
    refine one_add_pow_mul_sub_one_le hy0 hY0 (le_trans ?_ h) hδ
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hy0) _
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left M ((lenG_add_two_le gl r).trans
      ((Nat.le_add_right _ _).trans (locU_add_span_gLab_le r)))
  have hit := (mapsTo_fragStep (N := cohN) hC.le hN 1).iterate l hp'
  refine sharpClose_wtower (isSched_wordSched r hσ) (isFull_wordSched r hσ) l (r := fun _ => p)
    hp' hc hJ (QSpec.SharpClose.wfill (S := wordProg gl r) (m := M) (wlen_wordSteps_le r) hit
      ((h0.mono_right h1).anti (fun j => attrStep_nonneg _ hit _) fun j => ?_))
  cases (wordProg gl r).injKind j with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    simp only [attrStep]
    rw [iterate_fragStep_false hC.ne']
  | true =>
    rw [ite_eq_left rfl]
    refine (iterate_fragStep_true_le hC hN hp' hc l).trans (le_of_eq ?_)
    unfold cohJ
    ring

end Word

/-! ### The threshold theorem -/

/-- **The choice of the rounds and the level** (Section 14.7.2 for coherent noise): there is a
constant `C` such that for every word in time steps of size `W = wsize gl σ` on at least one qubit
and every `ε > 0` there are `r` and `l` for which the fault-tolerant circuit has at most
`C W log (2 + W / ε) ^ 24` locations and, when `ε < 1`, its good fault paths have the outcome law
of the word and its bad ones the total amplitude `ε / 5` at the rate `cohThreshold` of every
location. -/
theorem exists_sharpClose_word_lin : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {gl : List (RGate ι)}
      {σ : Fin gl.length → ℕ}, WSched gl.get σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → QSpec.SharpClose.{w} (wtower (wordSched gl σ r) l).spec (fun _ => cohThreshold)
          (wordLaw gl) (ε / 5)) ∧
        (((ftHam gl σ r l).n + 2 : ℕ) : ℝ) ≤ polyBound C 24 (wsize gl σ) ε := by
  have hCe : cohC = 400496099825664 := by norm_num [cohC]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_rl_powBound (C := cohC) (J := 2 * cohJ) (B := 10000)
    (F := 1836 * 459) (a := 20) (e := 1) (by norm_num [cohJ_eq]) (by norm_num [hCe])
    (by norm_num) (by norm_num) (by norm_num [cohJ_eq, hCe]) (by norm_num)
  obtain ⟨C, hC0, h₂⟩ := exists_polyBound_div hC₁ (by norm_num : (1 : ℝ) ≤ 10) 24
  refine ⟨C, hC0, fun {ι} _ _ _ {gl σ} hσ {ε} hε => ?_⟩
  have hp0 := cohThreshold_pos
  have hq := Fintype.card_pos (α := ι)
  obtain ⟨r, l, herr, hsize⟩ := h₁ hp0.le cohC_mul_cohThreshold.le gl.length (wsize gl σ)
    (by unfold wsize; omega) (show 0 < ε / 10 by positivity)
  have hX : (10000 * (15 ^ r) ^ 1 * (wsize gl σ : ℝ)) = (linN r (wsize gl σ) : ℝ) := by
    rw [linN]
    push_cast
    ring
  rw [hX] at herr hsize
  refine ⟨r, l, fun h1 => ?_, (ftHam_size_le r hσ l).trans (hsize.trans (h₂ _ hε))⟩
  have hJp : 210 * (cohJ * cohThreshold) ≤ 1 := by
    norm_num [cohJ_eq, cohThreshold, hCe]
  have hJ0 : 0 ≤ cohJ * cohThreshold := mul_nonneg (by norm_num [cohJ_eq]) hp0.le
  have h2 := sharpClose_ftHam.{w} r hσ l hp0.le cohC_mul_cohThreshold.le (δ := ε / 10)
    (le_trans (add_le_add_right ((mul_malCost_le r gl.length hJ0 hJp).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))) _) (herr (by linarith))) (by linarith)
  rwa [show 2 * (ε / 10) = ε / 5 by ring] at h2

/-- **Theorem 15.5 for Clifford + `T` words in time steps, with the size of the book**: there is a
constant `C` such that for every coupling strength `η` with `m η ≤ cohThreshold`, every word `gl`
over `H`, `T`, `T†`, `CNOT` in time steps `σ` on at least one qubit and `0 < ε ≤ 1` there are `r`
and `l` for which the fault-tolerant circuit is a circuit in time steps without idle qubits that
starts with a preparation of every qubit, for every Hamiltonian model of the circuit with coupling
terms of norm at most `η` and at most `m` of them at each location, wait locations included, and
every mixed state of the bath, the outcome distribution is within `ε` of the measurement
distribution of the word on `|0…0⟩`, and the circuit has at most `C W log (2 + W / ε) ^ 24`
locations, `W = wsize gl σ`. -/
theorem threshold_hamiltonian_cliffordT_lin : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η →
    ∀ {m : ℕ}, m * η ≤ cohThreshold → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}, WSched gl.get σ → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ r l : ℕ, (Monotone (ftHam gl σ r l).time ∧
          (ftHam gl σ r l).spec.IsSched (ftHam gl σ r l).time ∧
          (ftHam gl σ r l).spec.IsFull (ftHam gl σ r l).time ∧
          (ftHam gl σ r l).spec.ResetFirst) ∧
          SiteSpec.HamClose.{w} (u := True) (ftHam gl σ r l) (fun _ => injOK_true _) η m
            (wordLaw gl) ε ∧
          (((ftHam gl σ r l).n + 2 : ℕ) : ℝ) ≤ polyBound C 24 (wsize gl σ) ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sharpClose_word_lin.{w}
  obtain ⟨C, hC0, h₂⟩ := exists_polyBound_div hC₁ (by norm_num : (1 : ℝ) ≤ 2) 24
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ {gl σ} hσ {ε} hε hε1 => ?_⟩
  obtain ⟨r, l, h3, h4⟩ := h₁ hσ (half_pos hε)
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  refine ⟨r, l, isSched_ftHam r hσ l, ?_, h4.trans (h₂ _ hε)⟩
  have h5 := cohClose_relist (isSched_wtower (isSched_wordSched r hσ) l)
    (Tuple.monotone_sort (wtower (wordSched gl σ r) l).time)
    (fun _ => injOK_true _) (fun _ => injOK_true _) hp (QSpec.SharpClose.cohClose
      (fun _ => injOK_true _) ((h3 (by linarith)).anti (fun _ => hp) fun _ => hlt)
        (isProbDist_wordLaw _))
  refine fun H _ _ _ _ _ _ hM hη hm _ ρ => (h5.statDist_of_isRegular hM hη hm ρ).trans ?_
  have h7 : ε * ε ≤ ε := mul_le_of_le_one_left hε.le hε1
  calc ε / 2 / 5 * (2 + 3 * (ε / 2 / 5)) = 1 / 5 * ε + 3 / 100 * (ε * ε) := by ring
    _ ≤ ε := by linarith

/-- **Theorem 15.5 for circuits in time steps over a finite gate set, with the size of the book**
(with Section 15.1.1). As `threshold_hamiltonian_cliffordT_lin`, for every circuit in time steps `c`
of gates of a finite family applied to `|0…0⟩` and followed by the measurement of every qubit, with
at most `C T log (2 + T / ε) ^ 28` locations, `T = sizeT gFoot c` the number of locations of `c`,
wait locations included. The ideal circuit has no intermediate measurements, which
`threshold_hamiltonian_lin` has. -/
theorem threshold_hamiltonian_gateSet_lin {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η →
    ∀ {m : ℕ}, m * η ≤ cohThreshold → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (c : List (List (Σ g, κ g ↪ ι))), LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ),
          (Monotone (ftHam gl σ r l).time ∧
            (ftHam gl σ r l).spec.IsSched (ftHam gl σ r l).time ∧
            (ftHam gl σ r l).spec.IsFull (ftHam gl σ r l).time ∧
            (ftHam gl σ r l).spec.ResetFirst) ∧
          SiteSpec.HamClose.{w} (u := True) (ftHam gl σ r l) (fun _ => injOK_true _) η m
            (gateSetLaw U c.flatten) ε ∧
          (((ftHam gl σ r l).n + 2 : ℕ) : ℝ) ≤ polyBound C 28 (sizeT gFoot c) ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := threshold_hamiltonian_cliffordT_lin.{w}
  obtain ⟨C₂, hC₂, h₂⟩ := exists_word_sched U
  obtain ⟨C, hC0, hC⟩ := polyBound_comp_lin hC₁ hC₂
  refine ⟨C, hC0, fun {η} hη {m} hlt ι _ _ _ c hc ε hε hε1 => ?_⟩
  obtain ⟨gl, σ, hσ, hlen, hgl⟩ := h₂ c hc (half_pos hε)
  obtain ⟨r, l, hS, hH, hsize⟩ := h₁ hη hlt hσ (half_pos hε) (by linarith)
  have hT : 0 < sizeT gFoot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  exact ⟨gl, σ, r, l, hS, add_halves ε ▸ hH.trans hgl, hsize.trans (hC _ _ hT hε hlen)⟩

/-- **The threshold theorem for Hamiltonian noise, with the size of the book** (Gottesman,
Theorem 15.5), for the ideal circuits of Definition 10.1.

For a finite family of gates `V g b`, the gate `g` acting on at least one qubit and chosen by the
bits `b` of finitely many records, there is a constant `C` such that for every coupling strength
`η` and number `m` of coupling terms per location with `m η ≤ cohThreshold`, every ideal circuit in
time steps `c` of the family on a nonempty register `ι` with record slots `R` (gates controlled by
records, measurements of qubits into records, started on `|0…0⟩`, every qubit measured at the end)
and `0 < ε ≤ 1`, there are a Clifford + `T` word `gl` on `ι ⊕ R` with time steps `σ`, a number `r`
of rounds of distillation and a level `l` such that the fault-tolerant circuit `ftHam gl σ r l`

* is a circuit in time steps in which every qubit starts with a preparation and carries a location,
  a wait location when nothing else acts on it, at every step between two of its locations;
* under every Hamiltonian model with coupling terms of norm at most `η`, at most `m` of them at
  each location, preparations and wait locations included, and every mixed state of the bath, gives
  an outcome distribution within `ε` of the outcome law of `c` (final measurement and records);
* has at most `C T log (2 + T / ε) ^ 28` locations, wait locations included, where `T = c.size` is
  the number of locations of `c`, wait locations included. -/
theorem threshold_hamiltonian_lin {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ cohThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : LCircuit κ lam ι R) {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ (gl : List (RGate (ι ⊕ R))) (σ : Fin gl.length → ℕ) (r l : ℕ),
            (Monotone (ftHam gl σ r l).time ∧
              (ftHam gl σ r l).spec.IsSched (ftHam gl σ r l).time ∧
              (ftHam gl σ r l).spec.IsFull (ftHam gl σ r l).time ∧
              (ftHam gl σ r l).spec.ResetFirst) ∧
            SiteSpec.HamClose.{w} (u := True) (ftHam gl σ r l) (fun _ => injOK_true _) η m
              (mLaw V c.toM.instrs) ε ∧
            (((ftHam gl σ r l).n + 2 : ℕ) : ℝ) ≤ polyBound C 28 c.size ε := by
  classical
  obtain ⟨C, hC0, hC⟩ := threshold_hamiltonian_gateSet_lin.{w} (deferU V)
  refine ⟨C, hC0, fun {η} hη {m} hlt ι R _ _ _ _ _ c ε hε hε1 => ?_⟩
  have hf : (MInstr.foot : MInstr κ lam ι R → Finset (ι ⊕ R)) = gFoot ∘ defer :=
    funext fun a => (gFoot_defer a).symm
  have hc : LayersDisj gFoot (c.layers.map (List.map defer)) :=
    (layersDisj_map defer gFoot c.layers).mpr (hf ▸ c.disj)
  obtain ⟨gl, σ, r, l, hS, hH, hsize⟩ := hC hη hlt _ hc hε hε1
  refine ⟨gl, σ, r, l, hS, ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw, LCircuit.toM, List.map_flatten]
    exact hH
  · rwa [sizeT_map, ← hf] at hsize

end FProg

end MemTower

end HilbertMB
