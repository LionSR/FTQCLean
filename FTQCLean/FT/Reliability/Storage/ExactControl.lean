/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.GaugeSupport
import FTQCLean.Quantum.Code.Subsystem.RecoveryCost

/-!
# Exact storage through a sequence of noise channels

A register X undergoes a prescribed sequence of noise channels. After
each channel a controller returns the noisy output to X, discarding a
system of bounded dimension. Only X persists. The input is an isometric
encoding of a logical system A and an arbitrary gauge. An unrestricted
decoder acts once at the end.

`Stores` asks for exact transmission with a bound on the final support.
The definition places no correction requirement at intermediate times.
`Path` is a condition on integers. Each step uses just one noise channel
and the ranks of the images of its correctable code projectors.

`stores_iff_path` proves that these give the same answer. In particular
one can optimize over the gauge dimension at a cut without keeping track
of the gauge state or the orientation of the code across the cut.
-/

open Matrix OperatorQEC
open scoped ComplexOrder

namespace Reliability.ExactMemory

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A noise channel followed by a control with at most `budget` Kraus
operators. The noisy output space may vary from round to round. -/
structure Round (X : Type) [DecidableEq X] where
  Y : Type
  [fintype : Fintype Y]
  [decEq : DecidableEq Y]
  noise : KrausFamily X Y
  tp : noise.IsTP
  budget : ℕ

attribute [instance] Round.fintype Round.decEq

/-- All composite channels attainable with the prescribed bounds.
The trace preservation conditions hold on the entire registers. -/
inductive Run : List (Round X) → KrausFamily X X → Prop where
  | nil : Run [] (KrausFamily.single (1 : Matrix X X ℂ))
  | cons {r : Round X} {rs : List (Round X)} {D : KrausFamily r.Y X}
      {R : KrausFamily X X} (hd : D.IsTP) (hk : Fintype.card D.Index ≤ r.budget)
      (tail : Run rs R) : Run (r :: rs) (R.comp (D.comp r.noise))

theorem Run.tp {rs : List (Round X)} {R : KrausFamily X X} (h : Run rs R) :
    R.IsTP := by
  induction h with
  | nil => exact single_tp (by simp)
  | @cons r _ _ _ hd _ _ ih => exact ih.comp (hd.comp r.tp)

variable (A : Type) [Fintype A] [DecidableEq A]

/-- Positive gauge dimensions that fit in the register. -/
def Fits (X : Type) [Fintype X] (g : ℕ) : Prop :=
  0 < g ∧ Fintype.card A * g ≤ Fintype.card X

/-- Operational storage. An arbitrary final decoder must return A for
all input operators, with final support dimension at most |A| b before
decoding. Taking b = |X| leaves the support unrestricted. -/
def Stores (g : ℕ) (rs : List (Round X)) (b : ℕ) : Prop :=
  0 < g ∧ ∃ (W : Matrix X (A × Fin g) ℂ) (R : KrausFamily X X),
    Wᴴ * W = 1 ∧ Run rs R ∧ Correctable R W ∧ outputRank W R ≤ Fintype.card A * b

/-- A scalar transition. The middle inequality is the dimension bound
on the whole noisy output. The last inequality concerns only the code.
There is no control channel in this definition. -/
def Step (g : ℕ) (r : Round X) (m : ℕ) : Prop :=
  0 < g ∧ Fits A X m ∧ Fintype.card r.Y ≤ Fintype.card X * r.budget ∧
    ∃ W : Matrix X (A × Fin g) ℂ, Wᴴ * W = 1 ∧ Correctable r.noise W ∧
      outputRank W r.noise ≤ Fintype.card A * m * r.budget

/-- Existence of a path in the finite set of gauge dimensions. -/
def Path : ℕ → List (Round X) → ℕ → Prop
  | g, [], b => Fits A X g ∧ g ≤ b
  | g, r :: rs, b => ∃ m, Step A g r m ∧ Path m rs b

variable {A} [Nonempty A] {g b : ℕ} {r : Round X} {rs : List (Round X)}

omit [Nonempty A] [DecidableEq X] in
theorem fits_of_embedding (hg : 0 < g) {W : Matrix X (A × Fin g) ℂ}
    (hw : Wᴴ * W = 1) : Fits A X g :=
  ⟨hg, by simpa using IsIsometry.card_le _ hw⟩

omit [Nonempty A] in
theorem Stores.fits (h : Stores A g rs b) : Fits A X g := by
  obtain ⟨hg, _, _, hw, _⟩ := h
  exact fits_of_embedding hg hw

omit [Nonempty A] in
theorem Step.fits (h : Step A g r b) : Fits A X g := by
  obtain ⟨hg, _, _, _, hw, _⟩ := h
  exact fits_of_embedding hg hw

theorem stores_nil :
    Stores A g ([] : List (Round X)) b ↔ Fits A X g ∧ g ≤ b := by
  constructor
  · rintro ⟨hg, W, R, hw, run, _, hb⟩
    cases run
    have hr : outputRank W (KrausFamily.single (1 : Matrix X X ℂ)) = Fintype.card A * g := by
      simp only [outputRank, KrausFamily.map_single, Matrix.one_mul, conjTranspose_one,
        Matrix.mul_one]
      rw [rank_self_mul_conjTranspose, IsIsometry.rank_eq_card W hw,
        Fintype.card_prod, Fintype.card_fin]
    rw [hr] at hb
    exact ⟨fits_of_embedding hg hw, Nat.le_of_mul_le_mul_left hb Fintype.card_pos⟩
  · rintro ⟨⟨hg, h⟩, hb⟩
    let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (A × Fin g) ≤ Fintype.card X by simpa)
    have hw := basisInclusion_isIsometry e
    obtain ⟨D, hd, he⟩ := decode_embedding hw
    refine ⟨hg, basisInclusion e, _, hw, .nil, ⟨D, hd, fun ρ ↦ ?_⟩, ?_⟩
    · simpa [KrausFamily.map_single] using he ρ
    · simp only [outputRank, KrausFamily.map_single, Matrix.one_mul, conjTranspose_one,
        Matrix.mul_one]
      exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans
        (by simpa using Nat.mul_le_mul_left (Fintype.card A) hb))

/-- The cut after one round. The converse chooses the full support of
the actual controlled output. For sufficiency the control places this
support inside any code chosen by the remaining rounds. -/
theorem stores_cons :
    Stores A g (r :: rs) b ↔ ∃ m, Step A g r m ∧ Stores A m rs b := by
  constructor
  · rintro ⟨hg, W, _, hw, run, hc, hb⟩
    let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    cases run with
    | @cons _ _ D R hd hk tail =>
      have hn := hd.comp r.tp
      have hp := hc.before tail.tp
      obtain ⟨m, V, hm, hv, he, _, h⟩ := hp.continuation hw hn
      obtain ⟨hc', hr⟩ := h X R tail.tp
      refine ⟨m, ⟨hg, fits_of_embedding hm hv, hd.card_le_mul.trans (Nat.mul_le_mul_left _ hk),
        W, hw, hp.before hd, ?_⟩, hm, V, R, hv, tail, hc'.mp hc, hr.ge.trans hb⟩
      exact (outputRank_le_mul hd).trans (Nat.mul_le_mul he.le hk)
  · rintro ⟨m, ⟨hg, _, hy, W, hw, hc, hr⟩, _, V, R, hv, tail, ht, hb⟩
    let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    obtain ⟨D, hd, hk, hs⟩ := (canRestore_iff (k := r.budget) hw r.tp hv).mpr
      ⟨hc, hy, by simpa using hr⟩
    exact ⟨hg, W, _, hw, .cons hd hk tail, hs.comp_correctable ht,
      (hs.outputRank_comp_le R).trans hb⟩

/-- Exact reduction of unrestricted sequential control to integer paths. -/
theorem stores_iff_path : Stores A g rs b ↔ Path A g rs b := by
  induction rs generalizing g with
  | nil => exact stores_nil
  | cons r rs ih => simp only [stores_cons, Path, ih]

end Reliability.ExactMemory
