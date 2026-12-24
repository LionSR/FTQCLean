/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParBook
import FTQCLean.FT.RoutedCP.Tower
import FTQCLean.FT.RoutedCP.Rates

/-!
# The program of a word on a tower of routed circuits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355) and Section 15.2.3 with Theorem 10.4: the fault-tolerant circuit of a
Clifford + `T` word when only gates between neighbouring sites are allowed, for the noise of
Definitions 10.2, 10.3 and the circuit model of Definition 10.1.

The circuit `FProg.routedW E gl r rt site l` is the level `l` of the tower of a layout `E` over the
program `uProg gl r` of the word with `r` rounds of distillation, run one location at a time, its
`CNOT`s routed along the paths `rt`. If the level `0` costs at most `B U ^ d` locations and qubits,
`U = locU r k m`, its error is at most `errRouted` and its size at most `rF R K G ^ l · B U ^ d`.

## Main definitions

* `FProg.lenW`: the program has the locations `0, …, lenW gl r + 1`.
* `FProg.routedW`, `FProg.routedNoisyW`: the fault-tolerant circuit, and under noise.

## Main statements

* `FProg.isSched_routedW`, `FProg.isFull_routedW`: a circuit in time steps without idle qubits.
* `FProg.statDist_routedNoisyW_le`, `FProg.routedW_size_le`: the error and the size.
* `FProg.exists_rl_routedW`: the threshold theorem for any layout and any routing of the program.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The program has at least as many locations as qubits. -/
theorem card_WQ_add_two_le (gl : List (RGate ι)) (r : ℕ) :
    Fintype.card (WQ gl r) + 2 ≤ locU r gl.length (Fintype.card ι) := by
  refine le_trans ?_ (length_uProg_le gl r)
  rw [progKs, List.length_append, length_resetKs]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) 2

/-- The program of a word has the locations `0, …, lenW gl r + 1`. -/
noncomputable abbrev lenW (gl : List (RGate ι)) (r : ℕ) : ℕ :=
  (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length

variable {S : Type} {R K G R₀ K₀ : ℕ} (E : LevelLayout S R K G) (gl : List (RGate ι)) (r : ℕ)
  (rt : Routes (WQ gl r) R₀ K₀) (site : LQ (WQ gl r) R₀ → S)

/-- **The fault-tolerant circuit of a word with routed gates**: the level `l` of the tower over the
program of the word with `r` rounds of distillation, run one location at a time, its `CNOT`s routed
along the paths `rt`. -/
noncomputable def routedW (l : ℕ) : SiteSpec S (rtowerQ R (LQ (WQ gl r) R₀) l) (ι → F2) :=
  E.tower ((uProg gl r).routed rt (fun j => j.val) site) l

/-- **The fault-tolerant circuit is a circuit in time steps** (Definition 10.1). -/
theorem isSched_routedW (l : ℕ) :
    (routedW E gl r rt site l).spec.IsSched (routedW E gl r rt site l).time :=
  E.isSched_tower (QSpec.isSched_routed (uProg gl r).isSched_val _ _) l

/-- **No qubit of the fault-tolerant circuit is idle** (Definition 10.1, item 3). -/
theorem isFull_routedW (l : ℕ) :
    (routedW E gl r rt site l).spec.IsFull (routedW E gl r rt site l).time :=
  E.isFull_tower (QSpec.isSched_routed (uProg gl r).isSched_val _ _)
    (QSpec.isFull_routed (uProg gl r).isSched_val _ _) l

/-- The fault-tolerant circuit resets every qubit before using it. -/
theorem resetFirst_routedW (l : ℕ) : (routedW E gl r rt site l).spec.ResetFirst :=
  E.resetFirst_tower (QSpec.resetFirst_routed (resetFirst_prog _ _ : (uProg gl r).ResetFirst)
    _ _ _) l

/-- **The fault-tolerant circuit under noise**: block-local CP faults seeing the selected gate at
every location, wait locations and routed gates included, its qubits, the environments and a
reference starting in an arbitrary joint state. -/
noncomputable def routedNoisyW (l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((routedW E gl r rt site l).n + 2)) (ι → F2) :=
  (routedW E gl r rt site l).spec.noisyJoint (resetFirst_routedW E gl r rt site l)

/-- A location of the program runs at most `lenW gl r + 1` steps after the previous location on a
qubit. -/
theorem gap_uProg_le (j : Fin (lenW gl r + 2)) (q : WQ gl r) (_ : q ∈ (uProg gl r).blk j) :
    (uProg gl r).gap (fun j => j.val) j q ≤ lenW gl r + 1 :=
  ((uProg gl r).gap_le _ j q).trans (by have := j.isLt; omega)

variable {B d : ℕ}

/-- **The size at `r` rounds and the level `l`**: at most `rF R K G ^ l · B U ^ d` locations,
`U = locU r k m`, if the level `0` has at most `B U ^ d` locations and qubits. -/
theorem routedW_size_le
    (hB : (4 * R₀ + 1) * Fintype.card (WQ gl r) +
      (lenW gl r + 2) * ((7 * K₀ + 1) * rD K₀ (lenW gl r + 1)) ≤
        B * locU r gl.length (Fintype.card ι) ^ d) (l : ℕ) :
    (((routedW E gl r rt site l).n + 2 : ℕ) : ℝ) ≤
      (rF R K G : ℝ) ^ l * (B * (locU r gl.length (Fintype.card ι) : ℝ) ^ d) := by
  have h1 := E.tower_card_le (QSpec.isSched_routed (uProg gl r).isSched_val rt site)
    (QSpec.isFull_routed (uProg gl r).isSched_val rt site) l
  have h2 := QSpec.routed_card_le (uProg gl r).isSched_val (gap_uProg_le gl r) rt site
  exact_mod_cast (Nat.le_of_add_right_le h1).trans (Nat.mul_le_mul_left _ (h2.trans hB))

/-- **The error at `r` rounds and the level `l`**: for `C p ≤ 1 / 2`, `C = rC K G`, adversarial
noise of rate at most `p` on the fault-tolerant circuit, started in an arbitrary joint state, gives
the measurement distribution of the word on `|0…0⟩` within `errRouted`, if the level `0` has at most
`B U ^ d` locations and qubits. -/
theorem statDist_routedNoisyW_le
    (hB : (4 * R₀ + 1) * Fintype.card (WQ gl r) +
      (lenW gl r + 2) * ((7 * K₀ + 1) * rD K₀ (lenW gl r + 1)) ≤
        B * locU r gl.length (Fintype.card ι) ^ d) (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (rC K G : ℝ) * p ≤ 1 / 2) {I : Type} [Fintype I]
    (ν : AdvNoise (routedNoisyW E gl r rt site l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤
      errRouted (rC K G) (rInj K G) B p d r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_routedW E gl r rt site l) ν
  have hC := rC_pos K G
  obtain ⟨ν₀, ho₀, hr₀⟩ := E.exists_advNoise_tower
    (QSpec.isSched_routed (uProg gl r).isSched_val rt site)
    (QSpec.isFull_routed (uProg gl r).isSched_val rt site) hp0 hp l ν' fun L => by
      rw [hr]; exact hν L
  set U := locU r gl.length (Fintype.card ι) with hU
  set q : ℝ := (rInj K G : ℝ) * p with hq
  set δ : ℝ := 1 / (rC K G : ℝ) * ((rC K G : ℝ) * p) ^ 2 ^ l with hδ
  set M := (7 * K₀ + 1) * rD K₀ (lenW gl r + 1) with hM
  have hq0 : 0 ≤ q := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_routed (uProg gl r).isSched_val (gap_uProg_le gl r)
    rt site I hrr ν₀ hr₀
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r) (plain_wordCirc gl r)
    hq0 (by positivity : (0 : ℝ) ≤ (M : ℝ) * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (if (uProg gl r).injKind L then _ else _) =
        if (uProg gl r).injKind L = true then q else (M : ℝ) * δ
      simp only [ite_true, Bool.false_eq_true, ite_false, hM]
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₁.trans (ho₀.trans ho)).symm) (h.trans ?_)
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hcoef : ((lenW gl r + 2 : ℕ) : ℝ) * M ≤ B * (U : ℝ) ^ d := by
    exact_mod_cast (Nat.le_add_left _ _).trans hB
  unfold errRouted
  refine add_le_add ?_ (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef hδ0

/-- **The threshold theorem for a tower of routed circuits** (Theorem 10.4 with routed gates): there
is a constant `K'` such that, for `C p ≤ 1 / 2`, `C = rC K G`, every word of `k` gates on `m ≥ 1`
qubits and every `ε > 0`, there are `r` and `l` such that, for any routing of the program with a
level `0` of at most `B U ^ d` locations and qubits, adversarial noise of rate at most `p` gives the
measurement distribution of the word within `ε`, and the fault-tolerant circuit has at most
`K' T ^ d log (2 + T / ε) ^ A` locations, `T = k + 2 m`. -/
theorem exists_rl_routedW {a A : ℕ} (hB1 : (1 : ℝ) ≤ B) (hd : 1 ≤ d)
    (hCJ : 149 * (105 * (rInj K G : ℝ)) ≤ 2 * rC K G) (hCB : 2 * (B : ℝ) * 840 ^ d ≤ rC K G)
    (hF : (rF R K G : ℝ) ≤ 2 ^ a) (hA : a + 4 * d ≤ A) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ {p : ℝ}, 0 ≤ p → (rC K G : ℝ) * p ≤ 1 / 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ, ∀ {R₀ K₀ : ℕ} (rt : Routes (WQ gl r) R₀ K₀)
          (site : LQ (WQ gl r) R₀ → S),
          (4 * R₀ + 1) * Fintype.card (WQ gl r) +
            (lenW gl r + 2) * ((7 * K₀ + 1) * rD K₀ (lenW gl r + 1)) ≤
              B * locU r gl.length (Fintype.card ι) ^ d →
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (routedNoisyW E gl r rt site l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (((routedW E gl r rt site l).n + 2 : ℕ) : ℝ) ≤
            routedBound K' d A (gl.length + 2 * Fintype.card ι) ε := by
  have hJ : (0 : ℝ) < rInj K G := Nat.cast_pos.2 (Nat.succ_pos _)
  have hF1 : (1 : ℝ) ≤ rF R K G := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by simp [rF]))
  obtain ⟨K', hK0, hK⟩ := exists_rl_routedBound hJ hB1 hF1 hd hCJ hCB hF hA
  refine ⟨K', hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, fun {R₀ K₀} rt site hB =>
    ⟨fun ν hν => ?_, (routedW_size_le E gl r rt site hB l).trans hs⟩⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_routedNoisyW_le E gl r rt site hB l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

end FProg

end MemTower

end HilbertMB
