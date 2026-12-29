/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LocalPull
import FTQCLean.Machine.Transport.Tiling

/-!
# Moving backward light cones

Radius is measured between the actual initial and final positions. Combining two
time intervals adds their radii, even for a path through many different carriers.
At separation strictly greater than twice the total radius the pulled observables
have disjoint supports and their product pulls back multiplicatively.
-/

open Finset Matrix LocalCode

namespace AtomArray.Transport

theorem span_refl (p : Point) : span (p, p) = 0 := by simp [span]

theorem span_comm (p q : Point) : span (p, q) = span (q, p) := by
  simp only [span]
  omega

theorem span_triangle (p q s : Point) : span (p, s) ≤ span (p, q) + span (q, s) := by
  simp only [span]
  omega

variable {A : Type} [Fintype A] {p q s : A → Point}
  {R L : ℕ} {U V : Finset A} {i : A} {m n : FlatCircuit A}

/-- Potential input carriers for observables on the output set `U`. -/
def cone (p q : A → Point) (R : ℕ) (U : Finset A) : Finset A :=
  univ.filter fun i => ∃ j ∈ U, span (p i, q j) ≤ R

theorem mem_cone : i ∈ cone p q R U ↔ ∃ j ∈ U, span (p i, q j) ≤ R := by simp [cone]

theorem cone_trans : cone p q R (cone q s L U) ⊆ cone p s (R + L) U := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := mem_cone.mp hi
  obtain ⟨k, hk, hjk⟩ := mem_cone.mp hj
  exact mem_cone.mpr ⟨k, hk, (span_triangle _ _ _).trans (Nat.add_le_add hij hjk)⟩

theorem cone_separated (h : IsSeparated (spacing q) (2 * (R + L) + 1) U V) :
    IsSeparated (spacing p) (2 * R + 1) (cone p q L U) (cone p q L V) := by
  intro i hi j hj
  obtain ⟨a, ha, hia⟩ := mem_cone.mp hi
  obtain ⟨b, hb, hjb⟩ := mem_cone.mp hj
  have he := h a ha b hb
  rw [span_comm] at hia
  have h₁ := span_triangle (q a) (p i) (q b)
  have h₂ := span_triangle (p i) (p j) (q b)
  unfold spacing at he ⊢
  omega

theorem cone_disjoint (p : A → Point) (h : IsSeparated (spacing q) (2 * R + 1) U V) :
    Disjoint (cone p q R U) (cone p q R V) := by
  have hs := cone_separated (p := p) (R := 0) (L := R) (by simpa using h :
    IsSeparated (spacing q) (2 * (0 + R) + 1) U V)
  exact disjoint_left.mpr fun i hi hj => by simpa [spacing_self] using hs i hi i hj

variable [DecidableEq A]

/-- A displacement bound and two locality requirements, on single observables
and on products. Preserving support alone can still correlate distant regions. -/
structure Causal (m : FlatCircuit A) (p q : A → Point) (R : ℕ) : Prop where
  travel : ∀ i, span (p i, q i) ≤ R
  hermitian : m.MeasHermitian
  support : ∀ ⦃U : Finset A⦄ ⦃P : Matrix (A → F2) (A → F2) ℂ⦄,
    P.IsSupportedOn U → (m.pull P).IsSupportedOn (cone p q R U)
  product : ∀ ⦃U V : Finset A⦄, IsSeparated (spacing q) (2 * R + 1) U V →
    ∀ ⦃P Q : Matrix (A → F2) (A → F2) ℂ⦄, P.IsSupportedOn U → Q.IsSupportedOn V →
      m.pull (P * Q) = m.pull P * m.pull Q

theorem Causal.append (h : Causal m p q R) (h' : Causal n q s L) :
    Causal (m ++ n) p s (R + L) where
  travel i := (span_triangle _ _ _).trans (Nat.add_le_add (h.travel i) (h'.travel i))
  hermitian := (FlatCircuit.measHermitian_append_iff _ _).mpr ⟨h.hermitian, h'.hermitian⟩
  support U P hp := by
    rw [FlatCircuit.pull_append]
    exact (h.support (h'.support hp)).mono cone_trans
  product U V he P Q hp hq := by
    have hs : IsSeparated (spacing s) (2 * L + 1) U V := fun i hi j hj =>
      le_trans (by omega : 2 * L + 1 ≤ 2 * (R + L) + 1) (he i hi j hj)
    rw [FlatCircuit.pull_append, FlatCircuit.pull_append, FlatCircuit.pull_append,
      h'.product hs hp hq]
    exact h.product (cone_separated he) (h'.support hp) (h'.support hq)

/-- One moment, allowing simultaneous displacement. For a gate, compare each
input carrier with each output carrier of that gate. -/
theorem Causal.layer (hd : Moment.IsDisjoint m) (hh : m.MeasHermitian)
    (hm : ∀ i, span (p i, q i) ≤ R)
    (hg : ∀ g ∈ m, ∀ i ∈ g.support, ∀ j ∈ g.support, span (p i, q j) ≤ R) :
    Causal m p q R where
  travel := hm
  hermitian := hh
  support U P hp := by
    refine FlatCircuit.pull_supported hd hh hp (fun i hi => mem_cone.mpr ⟨i, hi, hm i⟩) ?_
    intro g h
    by_cases h' : Disjoint g.support U
    · exact Or.inl h'
    obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.mp h'
    exact Or.inr fun i hi => mem_cone.mpr ⟨j, hj', hg g h i hi j hj⟩
  product U V he P Q hp hq := by
    refine FlatCircuit.pull_mul hd hh hp hq ?_
    intro g h
    by_cases h' : Disjoint g.support U
    · exact Or.inl h'
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h'
    refine Or.inr (disjoint_left.mpr fun j hj hj' => ?_)
    have h₁ := hg g h i hi j hj
    have h₂ := hm i
    rw [span_comm] at h₂
    have h₃ := span_triangle (q i) (p i) (q j)
    have h₄ := he i hi' j hj'
    unfold spacing at h₄
    omega

end AtomArray.Transport
