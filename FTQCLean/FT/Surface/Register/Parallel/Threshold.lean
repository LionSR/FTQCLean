/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Adaptive

/-!
# Output threshold for adaptive surface-code parity programs

The bound counts reserved physical regions, including alternatives.
It is uniform over local-stochastic laws, over allowed Pauli and readout
labels depending on earlier detailed records, and over encoded inputs.
It concerns ZZ and XX measurements on selected pairs with ideal duality,
ideal classical control, projective merged X checks and two perfect
terminal syndrome reads. It excludes factory and injection operations.
-/

open Finset SurfaceComputation

namespace LatticeSurgery.Seam.Parallel

variable {Loc Ω Y : Type} {n d k s : ℕ} {p : ℝ}

/-- Physical locations in one reserved region, including the supplementary
phase and report slots. Joint terminal Pauli faults share a slot. -/
theorem card_operations (hd : 1 ≤ d) :
    Fintype.card (Operation (d - 1) (d - 1)) ≤ 102 * d ^ 3 := by
  have h := card_places_le (d - 1) (d - 1)
  conv_rhs at h => rw [Nat.sub_add_cancel hd]
  have hz : Fintype.card (SplitSlot (d - 1) (d - 1)) ≤ 12 * d ^ 3 := by
    exact_mod_cast card_splitSlot_le d hd
  unfold Operation
  rw [Fintype.card_sum]
  exact (Nat.add_le_add h hz).trans (by ring_nf; exact le_rfl)

section LayoutBound

variable [Fintype Loc] [DecidableEq Loc] [Fintype Ω] {path : Ω → Finset Loc}
  {μ : Ω → ℝ}

theorem prob_seed (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) : IsProbDist μ := by
  have eq : ∑ Φ, fiberWeight path μ Φ = ∑ ω, μ ω := by
    simpa using sum_fiberWeight_filter path μ (fun _ => True)
  exact ⟨hμ, eq.symm.trans noise.sum_eq_one⟩

open scoped Classical in
/-- Charge all possible regions before running the controller. The law
need only bound the global support. No independence between regions is used. -/
theorem prob_unsafe (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold)
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p))
    (D : Layout Ω (d - 1) k s)
    (emb : Fin k → Fin s → Operation (d - 1) (d - 1) ↪ Loc)
    (fits : ∀ i c ω, ((D i c).loc ω).map (emb i c) ⊆ path ω) :
    ∑ ω with Unsafe D ω, μ ω ≤ (k : ℝ) * s * uniformBound 36 10 (effectiveRate p) d := by
  have each (i : Fin k) (c : Fin s) :=
    witnessed_uncorrectable (path := path) hd (emb i c) hp small (D i c).loc (fits i c)
  have rows (i : Fin k) := Witnessed.composite (fun _ => hp) (each i)
  rw [mul_assoc]
  exact Witnessed.prob_le hμ noise (Witnessed.composite (fun _ => hp) rows)

/-- A finite-distance guarantee on the actual normalized classical output law. -/
theorem adaptive_bound [Fintype Y] [DecidableEq Y] (hd : 1 ≤ d)
    (hp : 0 ≤ p) (small : p < threshold) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p))
    (P : Program n s Y k) (D : Layout Ω (d - 1) k s)
    (emb : Fin k → Fin s → Operation (d - 1) (d - 1) ↪ Loc)
    (fits : ∀ i c ω, ((D i c).loc ω).map (emb i c) ⊆ path ω)
    {ψ : SurfReg n (d - 1) → ℂ} (enc : ψ ∈ surfRegCode n (d - 1)) (unit : mass ψ = 1) :
    IsProbDist (P.physical D μ ψ) ∧ IsProbDist (P.ideal ψ) ∧
      statDist (P.physical D μ ψ) (P.ideal ψ) ≤
        (k : ℝ) * s * uniformBound 36 10 (effectiveRate p) d := by
  have seed := prob_seed hμ noise
  exact ⟨P.physical_dist D seed unit, P.ideal_dist unit,
    (P.statDist_le D seed unit enc).trans (prob_unsafe hd hp small hμ noise D emb fits)⟩

end LayoutBound

private theorem budget (hp : 0 ≤ p) (small : p < threshold) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        N * uniformBound 36 10 (effectiveRate p) d ≤ ε := by
  rcases hp.eq_or_lt with zero | pos
  · subst p
    refine ⟨0, 1, fun N ε _ hε _ => ⟨1, le_rfl, by simp, ?_⟩⟩
    simpa [uniformBound, effectiveRate] using hε.le
  set ρ : ℝ := 2 * Real.exp 1 * (↑(10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p)
  have hρ : 0 < ρ := by unfold ρ effectiveRate; positivity
  have lt : ρ < 1 := by exact_mod_cast rate_lt_one hp small
  set c := 36 / (Real.exp 1 * (↑(10 : ℕ) : ℝ) * (1 - ρ))
  have hc : 0 < c := by unfold c; have := sub_pos.mpr lt; positivity
  set t := Real.log ρ⁻¹
  have ht : 0 < t := Real.log_pos ((one_lt_inv₀ hρ).mpr lt)
  set x := 48 * c / t ^ 3
  have hx : 0 < x := by unfold x; positivity
  refine ⟨2 / t, 2 / t * |Real.log x| + 1, fun N ε hN hε hε1 => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log (N / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  obtain ⟨d, hd, cost, size⟩ := exists_distance_le_log hc.le hρ lt
    (show 0 < ε / N by positivity)
  have eq : 48 * c / (Real.log ρ⁻¹ ^ 3 * (ε / N)) = x * (N / ε) := by
    unfold x t
    field_simp
  refine ⟨d, hd, size.trans (max_le ?_ ?_), ?_⟩
  · have ha : 0 ≤ 2 / t * Real.log (N / ε) := by positivity
    have hb : 0 ≤ 2 / t * |Real.log x| := by positivity
    linarith
  · rw [eq, Real.log_mul hx.ne' (by positivity)]
    change 2 / t * _ + 1 ≤ _
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log x))
      (show 0 ≤ 2 / t by positivity)]
  · rw [mul_comm, ← le_div_iff₀ hN0, uniformBound_eq _ (by decide) d lt]
    exact cost

/-- At a fixed physical rate below a positive threshold one logarithmic
distance works for all adaptive parity programs with at most `N` reserved
regions. The location count covers the scans and the outgoing corrections.
Classical computation and routing between chosen patch pairs are ideal. -/
theorem adaptive_threshold (hp : 0 ≤ p) (small : p < threshold) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        Fintype.card (Operation (d - 1) (d - 1)) ≤ 102 * d ^ 3 ∧
        ∀ {n s k : ℕ} {Loc Ω Y : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          [Fintype Y] [DecidableEq Y] (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
          ∀ (P : Program n s Y k) (D : Layout Ω (d - 1) k s)
            (emb : Fin k → Fin s → Operation (d - 1) (d - 1) ↪ Loc),
            k * s ≤ N → (∀ i c ω, ((D i c).loc ω).map (emb i c) ⊆ path ω) →
            ∀ ψ ∈ surfRegCode n (d - 1), mass ψ = 1 →
              IsProbDist (P.physical D μ ψ) ∧ IsProbDist (P.ideal ψ) ∧
                statDist (P.physical D μ ψ) (P.ideal ψ) ≤ ε := by
  obtain ⟨a, b, size⟩ := budget hp small
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, log, cost⟩ := size N ε hN hε hε1
  refine ⟨d, hd, log, card_operations hd, ?_⟩
  intro n s k Loc Ω Y _ _ _ _ _ path μ hμ noise P D emb hn fits ψ enc unit
  obtain ⟨actual, ideal, dist⟩ := adaptive_bound hd hp small hμ noise P D emb fits enc unit
  refine ⟨actual, ideal, dist.trans (le_trans ?_ cost)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by
    unfold uniformBound
    have h1 : 0 < 1 - 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p) :=
      sub_pos.2 (by exact_mod_cast rate_lt_one hp small)
    positivity)

/-- A concrete layout with distinct locations for every step and every
alternative, including unselected alternatives. -/
abbrev CircuitSlot (m k s : ℕ) := (Fin k × Fin s) × Operation m m

namespace CircuitSlot

variable {m : ℕ}

def address (i : Fin k) (c : Fin s) : Operation m m ↪ CircuitSlot m k s :=
  ⟨fun u => ((i, c), u), fun _ _ h => congrArg Prod.snd h⟩

theorem volume (hd : 1 ≤ d) :
    Fintype.card (CircuitSlot (d - 1) k s) ≤ k * s * (102 * d ^ 3) := by
  simp only [CircuitSlot, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_operations hd)

open scoped Classical in
noncomputable def localPath (i : Fin k) (c : Fin s) (Φ : Finset (CircuitSlot m k s)) :=
  univ.filter fun u => address i c u ∈ Φ

@[simp] theorem mem_localPath {i : Fin k} {c : Fin s} {Φ : Finset (CircuitSlot m k s)}
    {u : Operation m m} : u ∈ localPath i c Φ ↔ address i c u ∈ Φ := by
  classical
  simp [localPath]

/-- Labels for the canonical layout. A mark may be selected from earlier
records and the entire path. Its address must be in the chosen region. -/
structure Marks (m k s : ℕ) where
  atStep : Fin k → Fin s → List (Record m m) → Finset (CircuitSlot m k s) → Faults m m
  legal : ∀ i c h Φ, (atStep i c h Φ).On (localPath i c Φ)

noncomputable def Marks.layout (f : Marks m k s) : Layout (Finset (CircuitSlot m k s)) m k s :=
  fun i c => ⟨localPath i c, f.atStep i c, f.legal i c⟩

/-- Direct application with no embedding or auxiliary probability space.
The local-stochastic law is on the slots of the reserved computation. -/
theorem output_bound [Fintype Y] [DecidableEq Y] [DecidableEq (CircuitSlot (d - 1) k s)]
    (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold)
    (P : Program n s Y k) (f : Marks (d - 1) k s)
    {w : Finset (CircuitSlot (d - 1) k s) → ℝ}
    (noise : IsLocalStochastic w (fun _ => p))
    {ψ : SurfReg n (d - 1) → ℂ} (enc : ψ ∈ surfRegCode n (d - 1)) (unit : mass ψ = 1) :
    IsProbDist (P.physical f.layout w ψ) ∧ IsProbDist (P.ideal ψ) ∧
      statDist (P.physical f.layout w ψ) (P.ideal ψ) ≤
        (k : ℝ) * s * uniformBound 36 10 (effectiveRate p) d := by
  classical
  have law : fiberWeight id w = w := fiberWeight_id w
  refine adaptive_bound (path := id) hd hp small noise.nonneg (by rwa [law])
    P f.layout address ?_ enc unit
  intro i c Φ u hu
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
  exact mem_localPath.mp hv

end CircuitSlot

end LatticeSurgery.Seam.Parallel
