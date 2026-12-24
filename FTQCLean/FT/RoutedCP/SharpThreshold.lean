/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.Hamiltonian
import FTQCLean.FT.RoutedCP.SharpTower
import FTQCLean.FT.Universal.SharpWord

/-!
# Hamiltonian noise on a local architecture, for Clifford + `T` words

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2, whose `CNOT`s act on
neighbouring sites, with a universal set of gates: the `T` gates are done by injection of magic
states, which are distilled from raw ones prepared on the physical qubits (Section 13.4). The noise
is given by a Hamiltonian (`HamNoise.HamModel`, `SiteSpec.HamClose`).

The circuit is a level of a tower (`LevelLayout.tower`) over the program of the word
(`FProg.wordProg`) with `r` rounds of distillation. Down the tower the amplitude of the ordinary
locations is suppressed doubly exponentially, that of an injection grows by a constant factor
(`SteaneKit.cohClose_tower_of_sharpClose`); at the level `0` the injections are suppressed by the
distillation (`FProg.sharpClose_wordProg`).

## Main statements

* `SteaneKit.threshold_hamiltonian_tower_word`: the threshold theorem for a layout of the levels,
  with the size.
* `SiteSpec.HamClose.trans`: the triangle inequality for the ideal law.

The instances are `threshold_hamiltonian_cliffordT_local` (two lines, `FT.LocalCP.Hamiltonian`) and
`threshold_hamiltonian_cliffordT_grid` (the square grid, `FT.GridCP.Hamiltonian`).

**Scope restriction:** the ideal circuit is a word applied to `|0…0⟩` and followed by the
measurement of every qubit; the terms of the model are continuous during each time step. The
threshold rate is not optimized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Sections 13.2, 13.4, 15.2.2, 15.2.3; Section 15.8.3, Definition 15.2, Lemma 15.7
and Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianModel

universe w

namespace MemTower

open SteaneKit

/-- **The triangle inequality for the ideal law** of `SiteSpec.HamClose`. -/
theorem SiteSpec.HamClose.trans {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [Fintype Out]
    [DecidableEq Out] {u : Prop} {T : SiteSpec S Q Out} {h : ∀ j, InjOK u (T.spec.kind j).op}
    {η : ℝ} {m : ℕ} {ν ν' : Out → ℝ} {ε ε' : ℝ} (hT : SiteSpec.HamClose.{w} T h η m ν ε)
    (hν : statDist ν ν' ≤ ε') : SiteSpec.HamClose.{w} T h η m ν' (ε + ε') :=
  fun H _ _ _ _ b M hs hη hm _ ρ =>
    (statDist_triangle _ ν _).trans (add_le_add (hT H b M hs hη hm ρ) hν)

/-- **The factor of the rate of an injection is small** compared with the constant of the level
reduction. -/
theorem sJ_le_sC (K G : ℕ) : 149 * (105 * (2 * sJ K G)) ≤ 2 * sC K G := by
  have hM : (5 : ℝ) ≤ ((7 * K + 1) * rD K G : ℕ) := by
    refine Nat.cast_le.2 (?_ : 5 ≤ _)
    unfold rD
    nlinarith [Nat.zero_le (K * G), Nat.zero_le K, Nat.zero_le G]
  unfold sJ sN sC
  nlinarith

namespace FProg

/-- **The size bound at a tenth of the error.** -/
theorem routedBound_div_ten {K : ℝ} (hK : 0 ≤ K) (d A T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    routedBound K d A T (ε / 10) ≤ routedBound (K * 5 ^ A) d A T ε := by
  have ht : 0 ≤ (T : ℝ) / ε := by positivity
  have h1 : Real.log (2 + T / (ε / 10)) ≤ 5 * Real.log (2 + T / ε) := by
    rw [show (T : ℝ) / (ε / 10) = 10 * (T / ε) by field_simp,
      show 5 * Real.log (2 + T / ε) = Real.log ((2 + T / ε) ^ 5) by
        rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    generalize (T : ℝ) / ε = t at ht
    have h2 : 0 ≤ t ^ 2 := by positivity
    have h3 : 0 ≤ t ^ 3 := by positivity
    have h4 : 0 ≤ t ^ 4 := by positivity
    have h5 : 0 ≤ t ^ 5 := by positivity
    nlinarith
  have h0 : 0 ≤ Real.log (2 + T / (ε / 10)) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ (T : ℝ) / (ε / 10) := by positivity
    linarith
  unfold routedBound
  calc K * T ^ d * Real.log (2 + T / (ε / 10)) ^ A
      ≤ K * T ^ d * (5 * Real.log (2 + T / ε)) ^ A := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `(1 + y) ^ M (1 + Y) ^ k - 1 ≤ 2 δ` if `M y + k Y ≤ δ ≤ 1`. -/
theorem one_add_pow_mul_sub_one_le {y Y δ : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) {M k : ℕ}
    (h : M * y + k * Y ≤ δ) (hδ : δ ≤ 1) : (1 + y) ^ M * (1 + Y) ^ k - 1 ≤ 2 * δ := by
  have h0 : 0 ≤ M * y + k * Y := by positivity
  have h1 : (1 + y) ^ M ≤ Real.exp (M * y) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) M
  have h2 : (1 + Y) ^ k ≤ Real.exp (k * Y) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp Y]) k
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, h.trans hδ⟩))).2
  rw [abs_of_nonneg h0] at h3
  have h4 : (1 + y) ^ M * (1 + Y) ^ k ≤ Real.exp (M * y + k * Y) := by
    rw [Real.exp_add]
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  linarith

/-- **The amplitude of the magic states in the error bound** `errRouted` with twice the rate. -/
theorem mul_malCost_le (r k : ℕ) {J p : ℝ} (hJ : 0 ≤ J * p) (h : 210 * (J * p) ≤ 1) :
    k * malCost r (J * p) ≤ k * (105 ^ (2 ^ r - 1) * (2 * J * p) ^ 2 ^ r) / 2 := by
  have h1 : (105 : ℝ) ^ (2 ^ r - 1) * (2 * J * p) ^ 2 ^ r = (210 * (J * p)) ^ 2 ^ r / 105 := by
    rw [show 210 * (J * p) = 105 * (2 * J * p) by ring, mul_pow 105,
      ← Nat.sub_add_cancel (Nat.one_le_two_pow (n := r)), pow_succ (105 : ℝ)]
    simp only [Nat.sub_add_cancel (Nat.one_le_two_pow (n := r))]
    field_simp
  rw [h1]
  calc k * malCost r (J * p) ≤ k * ((210 * (J * p)) ^ 2 ^ r / 210) :=
        mul_le_mul_of_nonneg_left (malCost_le r hJ h) k.cast_nonneg
    _ = _ := by ring

end FProg

end MemTower

namespace SteaneKit

open MemTower ACircuit FProg CDist MagicRealize

variable {S : Type} {R K G : ℕ}

/-- **The threshold theorem for Hamiltonian noise on a local architecture, for Clifford + `T` words,
with the size** (Gottesman, Theorem 15.5 with Sections 13.4, 15.2.2, 15.2.3). Let the layout `E` of
the levels fit the adjacency `Adj` of the sites. There is a constant `C` with the following
property. For `sC K G m η ≤ 1 / 2`, every word of `k` gates over `H`, `T`, `T†`, `CNOT` on
`q ≥ 1` qubits and `0 < ε ≤ 1` there are `r` and `l` such that, for every routing of the program of
the word with `r` rounds of distillation whose level `0` is placed on the sites and has at most
`B (locU r k q) ^ d` locations and qubits, the circuit of the level `l`, listed in the order of its
time steps, is a circuit in time steps without idle qubits, every `CNOT` acts on neighbours, a site
holds one qubit in use at a time, for every Hamiltonian model of the circuit with coupling terms of
norm at most `η` and at most `m` of them at each location, wait locations included, and every mixed
state of the bath, the outcome distribution is within `ε` of the measurement distribution of the
word on `|0…0⟩`, and the circuit has at most `C T ^ d log (2 + T / ε) ^ A` locations,
`T = k + 2 q`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_tower_word (E : LevelLayout S R K G) {Adj : S → S → Prop}
    (hE : E.Fits Adj) {a d A : ℕ} (ha : (rF R K G : ℝ) ≤ 2 ^ a) (hd : 1 ≤ d) (hA : a + 4 * d ≤ A)
    {B : ℕ} (hB : 1 ≤ B) (hCB : 20 * (B : ℝ) * 840 ^ d ≤ sC K G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, sC K G * (m * η) ≤ 1 / 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ, ∀ {R₀ K₀ : ℕ} (rt : Routes (GQ gl r) R₀ K₀)
        (site : LQ (GQ gl r) R₀ → S),
        ((wordProg gl r).routed rt (fun j => j.val) site).Placed Adj →
        (4 * R₀ + 1) * Fintype.card (GQ gl r) +
          (lenG gl r + 2) * ((7 * K₀ + 1) * rD K₀ (lenG gl r + 1)) ≤
            B * locU r gl.length (Fintype.card ι) ^ d →
        Monotone (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.time ∧
        (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.spec.IsSched
          (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.time ∧
        (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.spec.IsFull
          (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.time ∧
        (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.Placed Adj ∧
        SiteSpec.HamClose.{w} (u := True)
          (E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed
          (fun _ => injOK_true _) η m (wordLaw gl) ε ∧
        (((E.tower ((wordProg gl r).routed rt (fun j => j.val) site) l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C d A (gl.length + 2 * Fintype.card ι) ε := by
  have hB1 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hB
  have hF1 : (1 : ℝ) ≤ rF R K G := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by simp [rF]))
  have hJ0 : 0 < sJ K G := by
    have := sN_nonneg K G
    unfold sJ
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_rl_routedBound (C := sC K G) (J := 2 * sJ K G) (B := 10 * B)
    (by linarith) (by linarith) hF1 hd (sJ_le_sC K G) (by linarith) ha hA
  refine ⟨C * 5 ^ A, by positivity, fun {η} hη {m} hlt ι _ _ _ gl ε hε hε1 => ?_⟩
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  obtain ⟨r, l, herr, hsize⟩ := hC hp hlt gl.length (Fintype.card ι) Fintype.card_pos
    (show 0 < ε / 10 by linarith)
  refine ⟨r, l, fun {R₀ K₀} rt site hPl hX => ?_⟩
  have hS := (wordProg gl r).isSched_val
  have hG : ∀ j q, q ∈ (wordProg gl r).blk j → (wordProg gl r).gap (fun j => j.val) j q ≤
      lenG gl r + 1 := fun j q _ =>
    ((wordProg gl r).gap_le _ j q).trans (Nat.lt_succ_iff.1 j.isLt)
  have hS₀ := QSpec.isSched_routed hS rt site
  have hF₀ := QSpec.isFull_routed hS rt site
  have hSl := E.isSched_tower hS₀
  have hCp : sC K G * (m * η) ≤ 1 / 2 := hlt
  have hJC := sJ_le_sC K G
  have hJp0 : 0 ≤ sJ K G * (m * η) := mul_nonneg hJ0.le hp
  have hJp : 15645 * (sJ K G * (m * η)) ≤ 1 / 2 := by
    refine le_trans ?_ hCp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hp
  refine ⟨SiteSpec.monotone_listed _, SiteSpec.isSched_listed (hSl l),
    SiteSpec.isFull_listed (hSl l) (E.isFull_tower hS₀ hF₀ l),
    SiteSpec.placed_listed (hSl l) (LevelLayout.placed_tower hE hS₀ hPl l), ?_, ?_⟩
  · set D := (7 * K₀ + 1) * rD K₀ (lenG gl r + 1) with hD
    set y := 1 / sC K G * (sC K G * (m * η)) ^ 2 ^ l with hy
    have hy0 : 0 ≤ y := by
      have := sC_pos K G
      positivity
    have hc0 : 0 ≤ (1 + y) ^ D - 1 := by linarith [one_le_pow₀ (n := D) (by linarith : 1 ≤ 1 + y)]
    have hsharp := sharpClose_wordProg.{w} gl r hc0 hJp0
    rw [add_sub_cancel, ← pow_mul] at hsharp
    set e := (1 + y) ^ (D * (lenG gl r + 2)) *
      (1 + malCost r (sJ K G * (m * η))) ^ gl.length - 1 with he
    have hY0 := malCost_nonneg r hJp0
    have he0 : 0 ≤ e := by
      have h1 := one_le_pow₀ (n := D * (lenG gl r + 2)) (by linarith : 1 ≤ 1 + y)
      have h2 := one_le_pow₀ (n := gl.length) (by linarith :
        1 ≤ 1 + malCost r (sJ K G * (m * η)))
      linarith [one_le_mul_of_one_le_of_one_le h1 h2]
    have he1 : e ≤ 2 * (ε / 10) := by
      refine one_add_pow_mul_sub_one_le hy0 hY0 (le_trans ?_ (herr (by linarith))) (by linarith)
      unfold errRouted
      refine add_le_add ?_ ((mul_malCost_le r gl.length hJp0 (by linarith)).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
      refine mul_le_mul_of_nonneg_right ?_ hy0
      have h1 : ((D * (lenG gl r + 2) : ℕ) : ℝ) ≤
          B * (locU r gl.length (Fintype.card ι) : ℝ) ^ d := by
        rw [mul_comm D]
        exact_mod_cast (Nat.le_add_left _ _).trans hX
      refine h1.trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    refine fun H _ _ _ _ _ _ hM hη hm _ ρ => ((cohClose_tower_of_sharpClose E hS hG rt site hp hCp
      (by linarith) (isProbDist_wordLaw gl) l hsharp).statDist_of_hamNoise hM hη hm ρ).trans ?_
    nlinarith
  · have h1 := (Nat.le_add_right _ _).trans ((E.tower_card_le hS₀ hF₀ l).trans
      (Nat.mul_le_mul_left _ ((QSpec.routed_card_le hS hG rt site).trans hX)))
    refine (Nat.cast_le.2 h1).trans (le_trans ?_
      (hsize.trans (routedBound_div_ten hC0 d A _ hε)))
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end SteaneKit

end HilbertMB
