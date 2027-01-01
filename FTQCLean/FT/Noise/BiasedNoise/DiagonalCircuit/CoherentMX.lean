/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.CoherentMem

/-!
# The good part of the logical `X̄` measurement extended rectangle under coherent dephasing faults

The coherent form of `DiagCirc.MXQ.mx_decode`, as `DiagCirc.MemQ.coherent_mem` is that of
`DiagCirc.MemQ.mem_decode`: the locations of `PhaseCodeThreshold.ExRec.measX` are placed before
the steps of `DiagCirc.MXQ.steps` (`MXQ.toF2_Z_eq_sum`), and `DiagCirc.exists_rho_of_placement`
reduces a good fault path to phase faults.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
  {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

/-- **The phase faults of repeated rounds are the sums of the `Z` strings of their
locations.** -/
theorem toF2_repZ_eq_sum {N : ℕ} (dq : β × Fin n → Q) (anc : ℕ → Q)
    (ρ : Fin N → RoundLoc β n → Pat) (k : ℕ) (q : Q) :
    F2.ofBool (repZ dq anc (fun r l => if h : r < N then ρ ⟨r, h⟩ l else 0) k q) =
      ∑ r : Fin N, ∑ rl, if r * rlen β n + roff rl = k then
        F2.ofBool (zcOf (rq₁ dq (anc r)) (fun _ => anc r) rtwo rl (ρ r rl) q) else 0 := by
  have hkey : ∀ (r : ℕ) (rl : RoundLoc β n), r * rlen β n + roff rl = k ↔
      r = k / rlen β n ∧ roff rl = k % rlen β n := by
    intro r rl
    have hR0 : 0 < rlen β n := Nat.succ_pos _
    have ho := roff_lt rl
    constructor
    · rintro rfl
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR0, Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, zero_add]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Nat.mul_comm]
      exact Nat.div_add_mod _ _
  by_cases hk : k / rlen β n < N
  · rw [sum_eq_single ⟨_, hk⟩ (fun r _ hr => sum_eq_zero fun rl _ => by
        rw [ite_eq_right fun h => hr (Fin.ext ((hkey r rl).mp h).1)])
        (fun h => absurd (mem_univ _) h)]
    rw [repZ, toF2_roundZ_eq_sum]
    refine sum_congr rfl fun rl _ => ?_
    have hc : (k / rlen β n) * rlen β n + roff rl = k ↔ roff rl = k % rlen β n := by
      rw [hkey]; simp
    by_cases h : roff rl = k % rlen β n
    · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
      simp [hk]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.mp h')]
  · have h0 : (fun l => if h : k / rlen β n < N then ρ ⟨k / rlen β n, h⟩ l else 0) =
        fun _ => 0 := by
      funext l; simp [hk]
    rw [repZ, h0, ECQ.roundZ_zero_pat]
    symm
    refine sum_eq_zero fun r _ => sum_eq_zero fun rl _ => ?_
    rw [ite_eq_right fun h => hk (((hkey r rl).mp h).1 ▸ r.isLt)]

namespace MXQ

variable [Fintype Q] {t : ℕ} (M : MXQ Q t)

/-- The step before which a location of the extended rectangle acts. -/
noncomputable def pos : Loc t → ℕ :=
  Sum.elim ECQ.lpos (Sum.elim
    (fun l => M.E₁.steps.length + (l.1 * rlen (Fin 1) (2 * t + 1) + roff l.2))
    fun l => M.E₁.steps.length + (nX t + ECQ.lpos l))

/-- The first qubit of a location. -/
def q₁ : Loc t → Q :=
  Sum.elim M.E₁.lq₁ (Sum.elim (fun l => rq₁ M.dqX (M.ancX l.1) l.2) M.E₂.lq₁)

/-- The second qubit of a location. -/
def q₂ : Loc t → Q := Sum.elim M.E₁.lq₂ (Sum.elim (fun l => M.ancX l.1) M.E₂.lq₂)

/-- The locations on two qubits. -/
def two (t : ℕ) : Loc t → Bool := Sum.elim ECQ.ltwo (Sum.elim (fun l => rtwo l.2) ECQ.ltwo)

omit [Fintype Q] in
theorem roundX_lt (r : Fin (2 * t + 1)) (rl : RoundLoc (Fin 1) (2 * t + 1)) :
    r * rlen (Fin 1) (2 * t + 1) + roff rl < nX t := by
  have h1 := roff_lt rl
  have h2 : (r + 1) * rlen (Fin 1) (2 * t + 1) ≤ nX t := Nat.mul_le_mul_right _ r.isLt
  nlinarith

omit [Fintype Q] in
theorem toF2_Z_eq_sum (ρ : Loc t → Pat) (k : ℕ) (q : Q) :
    F2.ofBool (M.Z ρ k q) = ∑ l, if M.pos l = k then
      F2.ofBool (zcOf M.q₁ M.q₂ (two t) l (ρ l) q) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := MeasLoc (Fin 1) (2 * t + 1) t),
    Fintype.sum_prod_type]
  simp only [pos, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ l, zcOf M.q₁ M.q₂ (two t) (.inl l) = zcOf M.E₁.lq₁ M.E₁.lq₂ ECQ.ltwo l :=
    fun _ => rfl
  have h2 : ∀ r rl, zcOf M.q₁ M.q₂ (two t) (.inr (.inl (r, rl))) =
      zcOf (rq₁ M.dqX (M.ancX r)) (fun _ => M.ancX r) rtwo rl := fun _ _ => rfl
  have h3 : ∀ l, zcOf M.q₁ M.q₂ (two t) (.inr (.inr l)) = zcOf M.E₂.lq₁ M.E₂.lq₂ ECQ.ltwo l :=
    fun _ => rfl
  simp only [h1, h2, h3]
  set ℓ := M.E₁.steps.length
  by_cases hk1 : k < ℓ
  · have hX : ∀ (r : Fin (2 * t + 1)) (rl : RoundLoc (Fin 1) (2 * t + 1)),
        ¬ (ℓ + (r * rlen (Fin 1) (2 * t + 1) + roff rl) = k) := fun _ _ => by omega
    have h2' : ∀ l : ECLoc t, ¬ (ℓ + (nX t + ECQ.lpos l) = k) := fun _ => by omega
    simp only [hX, h2', ↓reduceIte, sum_const_zero, add_zero]
    rw [← M.E₁.toF2_Z_eq_sum]
    simp [Z, hk1, ℓ]
  · have h1' : ∀ l : ECLoc t, ¬ (ECQ.lpos l = k) := fun l => by
      have := M.E₁.lpos_lt l; omega
    simp only [h1', ↓reduceIte, sum_const_zero, zero_add]
    by_cases hk2 : k < ℓ + nX t
    · have h2' : ∀ l : ECLoc t, ¬ (ℓ + (nX t + ECQ.lpos l) = k) := fun _ => by omega
      simp only [h2', ↓reduceIte, sum_const_zero, add_zero]
      have hc : ∀ (r : Fin (2 * t + 1)) (rl : RoundLoc (Fin 1) (2 * t + 1)),
          (ℓ + (r * rlen (Fin 1) (2 * t + 1) + roff rl) = k ↔
            r * rlen (Fin 1) (2 * t + 1) + roff rl = k - ℓ) := fun r rl => by omega
      simp only [hc]
      rw [← toF2_repZ_eq_sum M.dqX M.ancX (fun r rl => ρ (.inr (.inl (r, rl)))) (k - ℓ) q]
      simp only [Z, hk1, hk2, ↓reduceIte, ℓ]
      rfl
    · have hX : ∀ (r : Fin (2 * t + 1)) (rl : RoundLoc (Fin 1) (2 * t + 1)),
          ¬ (ℓ + (r * rlen (Fin 1) (2 * t + 1) + roff rl) = k) := fun r rl => by
        have := roundX_lt r rl; omega
      simp only [hX, ↓reduceIte, sum_const_zero, zero_add]
      have hc : ∀ l : ECLoc t, (ℓ + (nX t + ECQ.lpos l) = k ↔ ECQ.lpos l = k - ℓ - nX t) :=
        fun l => by omega
      simp only [hc]
      rw [← M.E₂.toF2_Z_eq_sum]
      simp [Z, hk1, hk2, ℓ]

omit [Fintype Q] [DecidableEq Q] in
theorem lq_ne (l : Loc t) (h : two t l = true) : M.q₁ l ≠ M.q₂ l := by
  rcases l with l | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | l
  · exact M.E₁.lq_ne l h
  · simp [two, rtwo] at h
  · exact M.dqX_ne r p
  · simp [two, rtwo] at h
  · exact M.E₂.lq_ne l h

omit [Fintype Q] [DecidableEq Q] in
theorem lq_eq (l : Loc t) (h : two t l = false) : M.q₂ l = M.q₁ l := by
  rcases l with l | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | l
  · exact M.E₁.lq_eq l h
  · rfl
  · simp [two, rtwo] at h
  · rfl
  · exact M.E₂.lq_eq l h

/-- **The good part of the logical `X̄` measurement extended rectangle under coherent dephasing
faults** (part (c2) of `docs/research/baths/biased-hamiltonian-plan.md`; the support form of
Aliferis–Preskill, arXiv:0710.1301, Lemma 2, for the records of `PhaseCodeThreshold.ExRec.measX`).

Let the input `Ψ` of qubits and bath have the logical value `x` (be supported on `par_{D₁} = x`)
and be otherwise arbitrary, with `A₁` and all ancillas fresh. Let the faults of the locations be
as in `DiagCirc.MemQ.coherent_mem`: diagonal on their qubits, acting on the bath only outside a
set `Φ` of at most `t` locations, in any order among the locations before the same step. If the
run does not vanish on the record `m`, then the majority of the rounds of the `X̄` measurement is
`x` plus the majority of the rounds of the leading error correction, and for some linear
functional `h` of the bath there is an ideal record `m₀`, whose fault-free run on `h ∘ Ψ` does not
vanish, whose common outcomes are the majorities of the rounds and the data outcomes of the
trailing error correction.

**Linearity.** The run is linear in `Ψ`: for a superposed input `∑ α_x Ψ^{(x)}` the run is the sum
of the runs, and the statement applies to each logical value `x` separately (the good part
`∑ α_x Ψ_good^{(x)}`).

**Scope.** As for `DiagCirc.MemQ.coherent_mem`: faults at the `|+⟩` preparations and the `X`
measurements enter as faults diagonal on the ancilla, justified by
`BiasedHam.exists_mul_plusProj` and `BiasedHam.exists_plusProj_mul`, cited, not composed; records
only, not the output state (part (c3)); the bound on the bad part (part (c1)) is not composed. -/
theorem coherent_mx (ls : ℕ → List (Loc t)) (hnd : ∀ k, (ls k).Nodup)
    (hmem : ∀ l k, l ∈ ls k ↔ M.pos l = k) (T : Loc t → (Q → Bool) → H →ₗ[ℂ] H)
    (hloc : ∀ l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → T l x = T l y)
    (Φ : Finset (Loc t)) (hΦ : Φ.card ≤ t) (hid : ∀ l ∉ Φ, ∀ x y, T l x = T l y)
    {Ψ : HVec Q H} {x : Bool} (hx : ∀ y, Ψ y ≠ 0 → par (univ.image M.E₁.D) y = x)
    (hA₁ : ∀ i, FreshH (M.E₁.A i) Ψ) (hanc₁ : ∀ k, FreshH (M.E₁.anc k) Ψ)
    (hancX : ∀ k, FreshH (M.ancX k) Ψ) (hanc₂ : ∀ k, FreshH (M.E₂.anc k) Ψ) (m : ℕ → Bool)
    (hne : evolveH M.steps (fun k => prodL T (ls k)) m Ψ ≠ 0) :
    PhaseRepetition.majority t
        (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + ridxX t k))) =
      F2.ofBool x + PhaseRepetition.majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k)))
        ∧
    ∃ h : H →ₗ[ℂ] ℂ, ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ (fun x => h (Ψ x)) ≠ 0 ∧
      PhaseRepetition.majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) =
        F2.ofBool (m₀ (ridx t 0)) ∧
      PhaseRepetition.majority t
        (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + (nX t + ridx t k)))) =
          F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ridx t 0))) ∧
      PhaseRepetition.majority t
        (fun i : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + (nX t + (ECQ.nR t + i))))) =
          F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ECQ.nR t))) := by
  have hpos : ∀ l, M.pos l < M.steps.length := by
    intro l
    rw [steps, List.length_append, List.length_append, length_repsX]
    rcases l with l | ⟨r, rl⟩ | l
    · have := M.E₁.lpos_lt l; simp only [pos, Sum.elim_inl]; omega
    · have := roundX_lt r rl; simp only [pos, Sum.elim_inl, Sum.elim_inr]; omega
    · have := M.E₂.lpos_lt l; simp only [pos, Sum.elim_inr]; omega
  obtain ⟨ρ, -, hc, h, hp⟩ := exists_rho_of_placement M.steps M.pos ls hnd hmem hpos M.q₁ M.q₂
    (two t) M.lq_ne M.lq_eq M.Z M.toF2_Z_eq_sum T hloc Φ hid m Ψ hne
  have hxh : SuppPar (univ.image M.E₁.D) x fun y => h (Ψ y) :=
    fun y hy => hx y fun h0 => hy (by simp only [h0, map_zero])
  obtain ⟨m₀, h0, hX, h1, h2, h3⟩ := M.mx_decode ρ (hc.trans hΦ) hxh
    (fun i => (hA₁ i).comp h) (fun k => (hanc₁ k).comp h) (fun k => (hancX k).comp h)
    (fun k => (hanc₂ k).comp h) m hp
  exact ⟨hX, h, m₀, h0, h1, h2, h3⟩

end MXQ

end DiagCirc
