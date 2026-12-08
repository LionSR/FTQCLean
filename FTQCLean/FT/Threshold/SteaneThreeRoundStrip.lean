/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ExRecStripContraction
import FTQCLean.FT.Threshold.SteaneThreeRoundGoodPair

/-!
# Contraction for finite strips of scheduled Steane Hadamards

Each boundary is the six-extraction, three-round EC; each gate is the
seven-location transversal Hadamard. Only the flags are contracted throughout
the strip. At an interface to a flagged successor the actual good predecessor
also admits a fixed-transcript physical replacement before an arbitrary continuation.
-/

open Finset Matrix Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard.Strip

variable {n : ℕ}

abbrev Site (n : ℕ) := ExRecStrip.Site Address Wire n

instance : DecidableEq (Site n) := by
  letI : DecidableEq (Fin (n + 1) × Address) := inferInstance
  exact inferInstanceAs (DecidableEq ((Fin (n + 1) × Address) ⊕ (Fin n × Wire)))

theorem physical_count (n : ℕ) : Fintype.card (Site n) = (n + 1) * 4152 + n * 7 := by
  rw [ExRecStrip.site_count, ThreeRound.location_count.1]
  rfl

theorem rectangle_counts (i : Fin n) :
    (ExRecStrip.region (E := Address) (G := Wire) i false).card = 8311 ∧
    (ExRecStrip.region (E := Address) (G := Wire) i true).card = 4159 := by
  simp [ExRecStrip.region_card, ThreeRound.location_count.1]

/-- Contract the path law of the physical strip for all lengths. The quadratic
coefficient is exactly the number of physical pairs in a full rectangle. -/
theorem flag_noise {w : Finset (Site n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (ExRecStrip.flagWeight w) (fun _ => 34532205 * q ^ 2) := by
  have count : (8311 : ℕ).choose 2 = 34532205 := by norm_num [Nat.choose_two_right]
  simpa [ThreeRound.location_count.1, count] using ExRecStrip.uniform_flag_noise h

/-- Strict improvement of the flag rate in one step, independent of strip length. -/
theorem rate_contracts {q : ℝ} (hq : 0 < q) (hsmall : q < 1 / 34532205) :
    34532205 * q ^ 2 < q := by
  have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 34532205)).mp hsmall
  nlinarith [mul_lt_mul_of_pos_right h hq]

/-- Interiors of requested runs use only 4,159 addresses. Isolated flags and the
right end of each run use the full 8,311. The bound holds for every subset. -/
theorem run_bound {w : Finset (Site n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) (T : Finset (Fin n)) :
    ∑ Φ with T ⊆ ExRecStrip.bad Φ, w Φ ≤
      ∏ i ∈ T, (if ExRecStrip.nextIn T i then 8646561 else 34532205) * q ^ 2 := by
  apply (ExRecStrip.uniform_runs h T).trans_eq
  apply prod_congr rfl
  intro i _
  cases ExRecStrip.nextIn T i <;> simp only [ThreeRound.location_count.1, Wire,
    Fintype.card_fin, ite_true, Bool.false_eq_true, ite_false] <;> norm_num [Nat.choose_two_right]

/-- The same law on adversarial hidden-variable paths using the project's
`AdvNoise` representation and its actual physical rate function. -/
theorem adversarial_flag_noise {Out I : Type*} [Fintype Out] [Fintype I]
    {N : NoisyCircuit (Site n) Out} (ν : AdvNoise N I) {q : ℝ} (hq : ∀ a, ν.rate a ≤ q) :
    IsLocalStochastic (ExRecStrip.flagWeight ν.pathWeight) (fun _ => 34532205 * q ^ 2) :=
  flag_noise (ν.isLocalStochastic_pathWeight.mono hq)

/-- Physical embedding of the retained EC/H prefix into the whole layout. -/
def armAt (i : Fin n) : ArmSite ↪ Site n where
  toFun
    | .inl a => .inl (i.castSucc, a)
    | .inr j => .inr (i, j)
  inj' := by rintro (a | j) (b | k) h <;> simp_all

@[simp] theorem armAt_ec (i : Fin n) (a : Address) :
    armAt i (.inl a) = .inl (i.castSucc, a) := rfl

@[simp] theorem armAt_gate (i : Fin n) (j : Wire) :
    armAt i (.inr j) = .inr (i, j) := rfl

theorem prefix_addresses (i : Fin n) :
    univ.map (armAt i) = ExRecStrip.region i true := by
  ext x
  rcases x with ⟨k, e⟩ | ⟨j, g⟩
  · simp only [ExRecStrip.ec_mem, Bool.true_eq_false, false_and, or_false, mem_map,
      mem_univ, true_and]
    constructor
    · rintro ⟨a | g, h⟩ <;> simp_all [Fin.ext_iff]
    · intro h
      exact ⟨.inl e, by simp [Fin.ext_iff, h]⟩
  · simp only [ExRecStrip.gate_mem, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨a | w, h⟩ <;> simp_all
    · rintro rfl
      exact ⟨.inr g, rfl⟩

def prefixFaults (Φ : Finset (Site n)) (i : Fin n) : Finset ArmSite :=
  univ.filter fun a => armAt i a ∈ Φ

theorem prefix_support (Φ : Finset (Site n)) (i : Fin n) :
    (prefixFaults Φ i).map (armAt i) = Φ ∩ ExRecStrip.region i true := by
  rw [← prefix_addresses]
  ext a
  simp only [prefixFaults, mem_inter, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨h, x, rfl⟩
  · rintro ⟨h, x, rfl⟩
    exact ⟨x, h, rfl⟩

def Error : Site n → Type
  | .inl (_, a) => a.2.2.Error
  | .inr _ => Matrix F2 F2 ℂ

def armErrors (F : (a : Site n) → Error a) (i : Fin n) : (a : ArmSite) → a.Error
  | .inl a => F (.inl (i.castSucc, a))
  | .inr j => F (.inr (i, j))

/-- At any good-to-bad interface, the classified physical support specifies the
unique optional fault in the predecessor's retained arm. Its coherent residual
on encoded input enters any linear continuation with the full transcript amplitude. -/
theorem split_replacement {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : Finset (Site n)) {i j : Fin n} (adj : j.val = i.val + 1)
    (hi : i ∉ ExRecStrip.bad Φ) (hj : j ∈ ExRecStrip.bad Φ) :
    ∃ o : Option ArmSite, o.toFinset = prefixFaults Φ i ∧
      ∀ (F : (a : Site n) → Error a) (l : Transcript), ∃ c : Shift → ℂ,
        ∀ (next : Ket →ₗ[ℂ] V) ψ, ψ ∈ code.codeSpace →
          next ((selectedArm (armErrors F i) o).prefix l ψ) =
            ∑ e, c e • next (act e.pauli (H *ᵥ ψ)) := by
  have cut : ExRecStrip.nextIn (ExRecStrip.bad Φ) i = true := by
    simp [ExRecStrip.nextIn_at _ adj, hj]
  have safe := mt (ExRecStrip.flag_rule Φ i).mpr hi
  rw [cut, ← prefix_support, card_map] at safe
  suffices ∃ o : Option ArmSite, o.toFinset = prefixFaults Φ i by
    obtain ⟨o, ho⟩ := this
    exact ⟨o, ho, fun F l => truncate_before (selectedArm (armErrors F i) o) l⟩
  by_cases empty : prefixFaults Φ i = ∅
  · exact ⟨none, empty.symm⟩
  · obtain ⟨a, ha⟩ := card_eq_one.mp (show (prefixFaults Φ i).card = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      omega)
    exact ⟨some a, ha.symm⟩

end Steane713.Syndrome.Layout.ThreeRound.Hadamard.Strip
