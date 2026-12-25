/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericDistance

/-!
# Full circuit distance from a column structure

Let the data qubits carry a column label `col q`, let every bit-flip pattern that commutes with the
`Z`-checks and has odd overlap with an observable meet each of the columns `0, …, D - 1`, and let
every upper interval `{k' ≥ j}` of the slots of an `X`-check, possibly after adding the check
itself, meet at most one column (qubits with label `≥ D` lie in no column). A fault mechanism
flips the final readouts of such an interval of one `X`-check, or of at most one data qubit
(`finFlip_shape`); up to an `X`-check it therefore meets at most one column (`finFlip_col`). An
undetectable fault set that flips an observable has data flips that, up to the `X`-checks, form a
logical meeting all `D` columns, so it has at least `D` mechanisms (`distGE_col`): the circuit
distance is the full `D`, with no loss from hooks.

This abstracts the argument for the surface code with hook-aligned schedules (the hooks of the
`X`-checks run along the columns of the `Z`-logical) to every CSS code and schedule.

## Main results

* `TVExtraction.finFlip_col`: up to an `X`-check, a fault mechanism touches one column.
* `TVExtraction.distGE_col`: the circuit distance is `D`.
* `TVExtraction.ofSched_rounds_col`: the sharp threshold with exponent `⌈D/2⌉` and the matching
  rounds lower bound for every fixed schedule with a column structure.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- A vector meets at most one of the columns `0, …, D - 1`: qubits with label `≥ D` lie in no
column. -/
def OneCol (col : V → ℕ) (D : ℕ) (v : V → F2) : Prop := ∃ c, ∀ q, v q ≠ 0 → col q < D → col q = c

omit [DecidableEq V] [Fintype V] in
theorem oneCol_of_card_le_one (col : V → ℕ) (D : ℕ) {A : Finset V} (hA : A.card ≤ 1)
    {v : V → F2} (h0 : ∀ q ∉ A, v q = 0) : OneCol col D v := by
  rcases A.eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
  · exact ⟨0, fun q hq _ => absurd (h0 q (by rw [he]; exact notMem_empty q)) hq⟩
  · refine ⟨col q₀, fun q hq _ => ?_⟩
    have hqA : q ∈ A := by
      by_contra h
      exact hq (h0 q h)
    rw [card_le_one.1 hA q hqA q₀ hq₀]

/-- **Up to an `X`-check, a fault mechanism touches one column**, when every upper interval of
the slots of an `X`-check lies in one column up to the check. -/
theorem finFlip_col (col : V → ℕ) (D : ℕ)
    (hhook : ∀ r a j, OneCol col D (slotVec S r a (upSlots S.sh.W j)) ∨
      OneCol col D (slotVec S r a (upSlots S.sh.W j) + S.hX r a))
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ∃ s : V → F2, (s = 0 ∨ ∃ r a, s = S.hX r a) ∧ OneCol col D (finFlip μ + s) := by
  rcases finFlip_shape μ with ⟨r, a, j, h⟩ | ⟨A, hA, h0⟩
  · rcases hhook r a j with hc | hc
    · exact ⟨0, Or.inl rfl, by rw [add_zero, h]; exact hc⟩
    · exact ⟨S.hX r a, Or.inr ⟨r, a, rfl⟩, by rw [h]; exact hc⟩
  · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact oneCol_of_card_le_one col D hA h0⟩

variable {O : Type} [Fintype O]

/-- **The full circuit distance from a column structure.** Let every comparison of the checks
`b ∈ Zs` be kept, let the `X`-checks commute with the last-round supports of these checks and with
the observable supports, let every bit-flip pattern that commutes with these checks and has odd
overlap with an observable support meet each of the columns `0, …, D - 1`, and let every upper
interval of the slots of an `X`-check lie in one column up to the check. Then the detector error
model has distance at least `D`. -/
theorem distGE_col (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (Zs : Finset (Fin S.sh.nZ))
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) (col : V → ℕ) {D : ℕ}
    (hW : ∀ o, ∃ z : V → F2, W o = obsRow z ∧ (∀ r a, z ⬝ᵥ S.hX r a = 0) ∧ ∀ x : V → F2,
      (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0) → z ⬝ᵥ x ≠ 0 →
        ∀ c < D, ∃ q, col q = c ∧ x q ≠ 0)
    (hXZ : ∀ r a, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ S.hX r a = 0)
    (hhook : ∀ r a j, OneCol col D (slotVec S r a (upSlots S.sh.W j)) ∨
      OneCol col D (slotVec S r a (upSlots S.sh.W j) + S.hX r a)) :
    (memDemTM S E W).DistGE D := by
  intro f hf
  choose s hs c hc using finFlip_col (S := S) col D hhook
  obtain ⟨o, ho⟩ := exists_reduced_logical E W Zs hZs hf s fun μ b hb =>
    dotProduct_eq_zero_of_check (hs μ) fun r a => hXZ r a b hb
  obtain ⟨z, hzW, hzX, hz⟩ := hW o
  obtain ⟨x, hx, hxz, hxq⟩ := ho z hzW fun μ => dotProduct_eq_zero_of_check (hs μ) hzX
  have hcover : range D ⊆ (univ.filter fun μ => f μ ≠ 0).image c := by
    intro i hi
    obtain ⟨q, hqc, hq⟩ := hz x hx hxz i (mem_range.1 hi)
    rw [hxq] at hq
    obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero hq
    refine mem_image.2 ⟨μ, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hμ⟩, ?_⟩
    rw [← hqc]
    exact (hc μ q (right_ne_zero_of_mul hμ) (hqc ▸ mem_range.1 hi)).symm
  calc D = (range D).card := (card_range D).symm
    _ ≤ ((univ.filter fun μ => f μ ≠ 0).image c).card := card_le_card hcover
    _ ≤ (univ.filter fun μ => f μ ≠ 0).card := card_image_le
    _ = hammingNorm f := rfl

/-- The data qubits of a set `P` of slots of `X`-check `a` of a fixed schedule, counted mod 2. -/
def sSlotVec (sh : Sched V) (a : Fin sh.nX) (P : Finset (Fin sh.W)) : V → F2 :=
  fun q => ∑ k ∈ P, if sh.sX a k = some q then 1 else 0

/-- **The sharp threshold for every fixed schedule with a column structure.** As
`ofSched_rounds`, when every bit-flip pattern commuting with the `Z`-checks and with odd overlap
with `zL` meets each of the columns `0, …, D - 1` and every upper interval of the slots of an
`X`-check lies in one column up to the check: the cluster bound has the exponent `⌈D/2⌉` of the
full distance, matching the rounds lower bound. -/
theorem ofSched_rounds_col (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD1 : 1 ≤ D) (col : V → ℕ)
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → ∀ c < D, ∃ q, col q = c ∧ x q ≠ 0)
    (hhook : ∀ a j, OneCol col D (sSlotVec sh a (upSlots sh.W j)) ∨
      OneCol col D (sSlotVec sh a (upSlots sh.W j) + sh.hX a))
    {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL))
        {X : Finset V}, (∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) →
        zL ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            statDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
                (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                  (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
                (depolWeight sh T p))
              (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  have hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D :=
    distGE_col ∅ _ univ (fun _ _ _ => Finset.notMem_empty _) col
      (fun _ => ⟨zL, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL a,
        fun x hx hz => hD x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b)
      (fun _ a j => hhook a j)
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) _ (fun _ => zSupp_obsRow _)
    (fun _ _ a => by rw [dReg_obsRow]; exact hzL a) hX hZ hD1
    hdist hmin
  simp only [dReg_obsRow] at hup hlow
  exact ⟨d₀, fun hψ => hup hψ, fun dec' X hXZ hXo =>
    hlow dec' (X := X) (fun _ b => hXZ b) (fun _ _ => trivial) (o₁ := ()) hXo⟩

end TVExtraction
