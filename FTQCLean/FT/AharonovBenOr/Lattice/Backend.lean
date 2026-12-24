/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Threshold
import FTQCLean.FT.AharonovBenOr.Lattice.CodeBook
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Threshold

/-!
# Approximation of the source gates and the hardware on the lattice

A valid gate set approximates every gate of bounded size. With SWAP gates the approximating circuits
run in the cells of the gates. This is used twice: for the gates of the simulated circuit, with
polylogarithmic precision, and for the gates of the code, with constant precision, on the
physical gates.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

theorem Implementation.expand_length {Q A B : Ports} {G H : Alphabet Q} {J : Type} {s n : ℕ}
    (L : Implementation G H s) (h : ∀ g, (L.body g).events.length ≤ n) (u : Net G J A B) :
    (L.expand u).events.length ≤ u.events.length * n := by
  induction u with
  | gate j g =>
    rw [Implementation.expand, Net.events_index, List.length_map, Net.events,
      List.length_singleton, one_mul]
    exact h g
  | thenDo u v hu hv =>
    rw [Implementation.expand, Net.events, List.length_append, Net.events, List.length_append,
      add_mul]
    exact Nat.add_le_add hu hv
  | both u v hu hv =>
    rw [Implementation.expand, Net.events, List.length_append, Net.events, List.length_append,
      add_mul]
    exact Nat.add_le_add hu hv
  | wires u _ _ hu => exact hu

namespace Lattice

open Target Program

variable {Q X T A B E F S : Ports} {W : SetUp Q} {d M n b s t k m : ℕ}

theorem Lines.bounded {K : Alphabet X} {ℓ : Lines K d}
    (hb : ∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) : K.Bounded b := fun g =>
  ⟨card_pos ℓ (hb g).1, (card_le_len ℓ g).trans (hb g).2⟩

/-- Every set of gates on at most `b` sites of a line has implementations of polylogarithmic size
that are laid out on tiles. The side of the tiles and the exponent do not depend on the gates. -/
theorem exists_library (hW : W.Valid)
    (hR : ∀ M, spread W ≤ M → ∀ n, 0 < n → ∀ μ, CellRouting W d n M μ) (E : Ports) [Nonempty E]
    (b c : ℕ) :
    ∃ (M : ℕ) (hM : 0 < M) (e : E ↪ Fin M) (w k : ℕ), 0 < w ∧
      ∀ {X : Ports} (a : Adapter X (words E Q)) (K : Alphabet X) (ℓ : Lines K d),
      (∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ N : Implementation (a.gates K) (latticeAlphabet W d) (Script.slots w (budget w k ε)),
        N.Fits (budget w k ε) w ∧ N.Approximates ε ∧
        (∀ g, c * (N.body g).events.length ≤ Script.slots w (budget w k ε)) ∧
        N.LaidOn (tiles M hM e) ℓ.shape (lines W d).shape := by
  obtain ⟨w₀, k, hw₀, hl⟩ :=
    (ComputationCode.clocked_complete hW).libraries (b * Fintype.card E)
  let M := spread W + Fintype.card E * w₀ + Fintype.card E
  have hs : 0 < spread W := lt_max_of_lt_right two_pos
  have hM : 0 < M := by omega
  let e : E ↪ Fin M := (Fintype.equivFin E).toEmbedding.trans (Fin.castLEEmb (by omega))
  obtain ⟨C, hC⟩ := exists_implementation (hR M (by omega)) b hM
  obtain ⟨w, hw, hw₁, hw₂, hw₃⟩ : ∃ w, 0 < w ∧ C * (w₀ + w₀ * w₀ + 1) ≤ w ∧ b * M ≤ w ∧
      c * (b * M) ≤ w :=
    ⟨C * (w₀ + w₀ * w₀ + 1) + b * M + c * (b * M) + 1, by omega, by omega, by omega, by omega⟩
  refine ⟨M, hM, e, w, k, hw, fun {X} a K ℓ hb ε hε hε' => ?_⟩
  obtain ⟨L, hf, ha⟩ := hl _ (a.bounded (Lines.bounded hb)) ε hε hε'
  have hB : 1 ≤ bits ε ^ k := Nat.one_le_pow _ _ (bits_pos ε)
  obtain ⟨N, hf', hn, hi, hN⟩ := hC hb a (by omega) e L hf (budget w k ε) (by
      change C * (w₀ * bits ε ^ k + w₀ * bits ε ^ k * w₀ + 1) ≤ w * bits ε ^ k
      calc
        _ ≤ C * ((w₀ + w₀ * w₀ + 1) * bits ε ^ k) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = C * (w₀ + w₀ * w₀ + 1) * bits ε ^ k := (mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hw₁)
    (Script.slots w (budget w k ε)) ((Nat.mul_le_mul_left _ hw₂).trans
      (Nat.le_add_left _ _))
  refine ⟨N, ⟨hf'.once, hf'.timed, hf'.ticks, fun g => (hf'.space g).trans
    (Nat.mul_le_mul_left _ hw₂)⟩, fun g => ?_, fun g => ?_, hN⟩
  · rw [hi]
    exact ha g
  · calc
      _ ≤ c * (budget w k ε * (b * M)) := Nat.mul_le_mul_left _ (hn g)
      _ = budget w k ε * (c * (b * M)) := by ring
      _ ≤ budget w k ε * w := Nat.mul_le_mul_left _ hw₃
      _ ≤ _ := Nat.le_add_left _ _

/-- The hardware for gates on lines, with circuits laid out on tiles. -/
theorem exists_backend {V : SetUp T} (hV : V.Valid)
    (hR : ∀ M, spread V ≤ M → ∀ n, 0 < n → ∀ μ, CellRouting V d n M μ) [Nonempty F]
    (g : Adapter Q (words F T)) {G : Alphabet Q} {ℓ : Lines G d}
    (hb : ∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) (m : ℕ) :
    ∃ (M : ℕ) (hM : 0 < M) (e : F ↪ Fin M) (Y : JointBackend (g.gates G) (latticeAlphabet V d) m),
      Y.compiler.LaidOn (tiles M hM e) ℓ.shape (lines V d).shape := by
  let : Nonempty T := ⟨V.blank⟩
  have hp := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨s, t, w, L, hf, ⟨ha⟩⟩ := Calibrate.install (ComputationCode.clocked_complete hV)
    (g.bounded (Lines.bounded hb)) (by positivity : 0 < jointLimit m / 4) (by linarith)
  let M := spread V + Fintype.card F * w + Fintype.card F
  have hs : 0 < spread V := lt_max_of_lt_right two_pos
  have hM : 0 < M := by omega
  let e : F ↪ Fin M := (Fintype.equivFin F).toEmbedding.trans (Fin.castLEEmb (by omega))
  obtain ⟨C, hC⟩ := exists_implementation (hR M (by omega)) b hM
  obtain ⟨N, hf', -, hi, hN⟩ := hC hb g (by omega) e L hf _ le_rfl _ le_rfl
  exact ⟨M, hM, e, ⟨V.blank, _, _, _, N, hf',
    ⟨ha.residual, ha.complete, fun g => (hi g).trans (ha.identity g)⟩⟩, hN⟩

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
