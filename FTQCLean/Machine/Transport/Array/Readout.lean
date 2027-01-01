/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Matching

/-!
# Parallel Raman gates and selective readout

Only the measured atoms enter the readout zone. Move them one unit right into empty columns,
then down into the square directly below the entangling square. Undo both translations after
fluorescence readout. This construction uses the machine's ideal nondestructive measurement.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {t u : ℕ} {F ticks : ℕ → ℕ}
  {W : Finset Point} {params : Params} {qs : List A}

/-- The array occupies two vertically adjacent squares. -/
def footprint (t : ℕ) : Finset Point :=
  let L := 3 * 2 ^ (t + 1)
  square 0 L ∪ square (0, -(L : ℤ)) L

theorem card_footprint (t : ℕ) : (footprint t).card ≤ 72 * 4 ^ t := by
  refine (card_union_le _ _).trans ?_
  rw [card_square, card_square, mul_pow, ← pow_mul, Nat.mul_comm (t + 1) 2,
    pow_mul, pow_succ (2 ^ 2) t, show 2 ^ 2 = (4 : ℕ) by rfl]
  omega

theorem square_subset_footprint (t : ℕ) : square 0 (3 * 2 ^ (t + 1)) ⊆ footprint t :=
  subset_union_left

/-- The readout zone is disjoint from the entangling square. The clock also covers the
longest translation, by the full side of the entangling square. -/
structure ArraySpec (params : Params) (t u : ℕ) (F ticks : ℕ → ℕ) : Prop
    extends GridSpec params t u F ticks where
  readout : ∀ p ∈ square (0, -((3 * 2 ^ (t + 1) : ℕ) : ℤ)) (3 * 2 ^ (t + 1)),
    params.zoneOf p = .readout
  travel : params.tMove ≤ ticks (t + 1) ∧ 2 * u * (3 * 2 ^ (t + 1)) ≤ F (ticks (t + 1))

/-- A parallel layer of Hadamard gates. -/
def hadamards (qs : List A) : FlatCircuit A :=
  qs.map fun i ↦ .gate (.H i)

/-- A parallel layer of measurements in the computational basis. -/
def readoutLayer (qs : List A) : FlatCircuit A :=
  qs.map fun i ↦ .mpp (Pauli.Z i)

theorem Implements.hadamards {p : A → Point} (hp : ∀ i, p i ∈ W) (hd : qs.Nodup) :
    Implements params u F W p p (Transport.hadamards qs) 1 params.tRaman := by
  have hv : (Machine params A).valid (layout params p) (.raman (qs.map CliffordGate.H)) =
      true := by
    change (_ && isDisjointB _) = true
    rw [Bool.and_eq_true, isDisjointB_iff]
    constructor
    · simp [isSingleQubitRaman]
    · simp only [Moment.IsDisjoint, List.pairwise_map, CircuitInstr.support_gate,
        CliffordGate.support, disjoint_singleton]
      exact hd
  have hr := Implements.single (u := u) (F := F) hp hp hv rfl trivial trivial
  change Implements params u F W p p ((qs.map CliffordGate.H).map CircuitInstr.gate)
    1 params.tRaman at hr
  rwa [List.map_map] at hr

/-- The travel and return add no emitted moments. -/
theorem ArraySpec.pulsed_readout (h : ArraySpec params t u F ticks) (p : A ↪ Slot (t + 1))
    (hd : qs.Nodup) :
    Pulsed params u F (footprint t) (centre p) (centre p) (Transport.readoutLayer qs)
      5 (2 * ticks 0 + 2 * ticks (t + 1) + params.tMeasure) 1 := by
  let L := 3 * 2 ^ (t + 1)
  let b (i : A) : ℤ := if i ∈ qs then 1 else 0
  let q (i : A) : Point := ((centre p i).1 + b i, (centre p i).2)
  let z (i : A) : Point := ((q i).1, (q i).2 - if i ∈ qs then (L : ℤ) else 0)
  have hb (i : A) : b i = 0 ∨ b i = 1 := by by_cases hi : i ∈ qs <;> simp [b, hi]
  have hp (i : A) := square_subset_footprint t (centre_mem p i)
  have hq (i : A) : q i ∈ footprint t := by
    apply square_subset_footprint
    have := hb i
    have := (p i).1.isLt
    have := (p i).2.isLt
    simp only [square, mem_product, mem_Ico, Prod.fst_zero, Prod.snd_zero, q, centre]
    omega
  have hr (i : A) (hi : i ∈ qs) : z i ∈ square (0, -(L : ℤ)) L := by
    have := (p i).1.isLt
    have := (p i).2.isLt
    simp only [square, mem_product, mem_Ico, z, q, b, centre, hi, ite_true, L]
    omega
  have hz (i : A) : z i ∈ footprint t := by
    by_cases hi : i ∈ qs
    · exact mem_union_right _ (hr i hi)
    · simpa [z, hi] using hq i
  have hc := h.clock 0 (Nat.zero_lt_succ _)
  obtain ⟨out₁, back₁⟩ := Implements.move_pair (u := u) (F := F) hp hq hc.1
    (by
      intro i j hij
      have hne : centre p i ≠ centre p j := fun he ↦ hij (centre_injective p he)
      have := hb i
      have := hb j
      simp only [nonCrossingPairB, h.minSep, q, centre, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      simp only [Ne, centre, Prod.mk.injEq] at hne
      omega)
    (by
      intro i
      refine (Nat.mul_le_mul_left _ ?_).trans hc.2
      have := hb i
      simp only [span, q, pow_zero]
      omega)
    (by
      refine ⟨(1, 0), Or.inr rfl, fun i ↦ ?_⟩
      rcases hb i with hi | hi <;> simp [q, hi, Prod.ext_iff])
  obtain ⟨out₂, back₂⟩ := Implements.move_pair (u := u) (F := F) hq hz h.travel.1
    (by
      intro i j hij
      have hne : centre p i ≠ centre p j := fun he ↦ hij (centre_injective p he)
      simp only [Ne, centre, Prod.mk.injEq] at hne
      simp only [nonCrossingPairB, h.minSep, z, q, b, centre, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> omega)
    (by
      intro i
      refine (Nat.mul_le_mul_left _ ?_).trans h.travel.2
      simp only [span, z, L]
      split_ifs <;> omega)
    (by
      refine ⟨(0, -(L : ℤ)), Or.inl rfl, fun i ↦ ?_⟩
      by_cases hi : i ∈ qs <;> simp [z, hi, sub_eq_add_neg, Prod.ext_iff])
  have meas : Implements params u F (footprint t) z z (Transport.readoutLayer qs)
      1 params.tMeasure := by
    refine Implements.single (op := .measure qs) hz hz ?_ rfl trivial trivial
    change (nodupB qs && qs.all _) = true
    rw [Bool.and_eq_true, nodupB_iff, List.all_eq_true]
    exact ⟨hd, fun i hi ↦ decide_eq_true (h.readout _ (hr i hi))⟩
  have result := (((out₁.silent.append out₂.silent).append meas.pulsed).append
    back₂.silent).append back₁.silent
  simp only [List.nil_append, List.append_nil] at result
  exact result.mono le_rfl (by omega) le_rfl

theorem ArraySpec.readoutLayer (h : ArraySpec params t u F ticks) (p : A ↪ Slot (t + 1))
    (hd : qs.Nodup) :
    Implements params u F (footprint t) (centre p) (centre p) (Transport.readoutLayer qs)
      5 (2 * ticks 0 + 2 * ticks (t + 1) + params.tMeasure) :=
  (h.pulsed_readout p hd).implements

end AtomArray.Transport
