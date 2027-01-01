/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Relist
import FTQCLean.FT.Generic.Locality.StripSpec

/-!
# The time steps of the simulation by several levels

Gottesman, Definition 10.1, Definition 15.2, Section 15.8.3. The simulation by `L` levels of a
circuit in time steps runs in time steps (`Kit.inTimeSteps_levSeq`). This file chooses one schedule
of the simulation for all cuts at once: the gadgets of a time step of the circuit run in `T`
consecutive time steps of the simulation, so that a time that separates the locations of the
circuit before a position from the others separates the locations of the simulation before the
corresponding position from the others.

A Hamiltonian model of the simulation (Definition 15.2) runs its time steps one after the other.
Its locations are listed in the order of their time steps, and the model performs each location in
its time step of the simulation. The comparison of one block of measurements under Hamiltonian noise
then holds at every time step of the circuit (`Kit.sum_abs_step_levSeq_sched`).

## Main statements

* `Kit.InTimeSteps.exists_sched_cut`: one level.
* `Kit.exists_sched_levSeq`: **one schedule of the simulation for all time steps of the circuit.**
* `Kit.sum_abs_step_levSeq_sched`: one block of measurements under Hamiltonian noise, for a model
  in the time steps of the simulation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Definition 15.2, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix
open scoped Kronecker

universe w

namespace HilbertMB

namespace Kit

open HilbertStrip QHam

section OneLevel

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type}

/-- **The simulation of a circuit in time steps by one level keeps its time steps** (Definitions
10.1, 10.6): it runs in time steps in which a time `c` that separates the first `k` locations of the
circuit from the others becomes the time `c T`, which separates the locations of their gadgets and
error corrections from the others. -/
theorem InTimeSteps.exists_sched_cut {K : Kit A' A W Sc Rb} (hK : K.InTimeSteps id)
    {s : KSpec A' Out} {τ : Fin (s.n + 2) → ℕ} (hs : s.circ.prog.IsSched id τ)
    (hf : s.circ.prog.IsFull τ) :
    ∃ τ' T, (K.ftSpec s).circ.prog.IsSched id τ' ∧ (K.ftSpec s).circ.prog.IsFull τ' ∧ 0 < T ∧
      ∀ k c, (∀ i : Fin (s.n + 2), i.val < k ↔ τ i < c) →
        ∀ x, x.val < K.cutPos s.circ k ↔ τ' x < c * T := by
  obtain ⟨τ', T, h1, h2, ⟨hT, -⟩, h3⟩ := hK.compile hs hf
  refine ⟨τ', T, h1, h2, hT, fun k c h x => (lt_cutPos_iff (k := k) s.circ x).trans ?_⟩
  exact (h _).trans ((iff_of_eq (congrArg (· < c) (h3 x).symm)).trans (Nat.div_lt_iff_lt_mul hT))

end OneLevel

section Seq

open QCoh CoherentTower NonMarkovianModel HamNoise CausalLaw

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] {Out : Type}
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {fr : ∀ m, (A m).Sh → Bool} {t : ℕ}

omit [∀ m, Inhabited (Lb m)] in
/-- **One schedule of the simulation by `L` levels for all time steps of the circuit** (Definitions
10.1, 10.6): if the gadgets run in time steps, the simulation of a circuit in time steps runs in
time steps in which a time `c` that separates the first `k` locations of the circuit from the others
becomes the time `c T`, which separates the first `cutSeq K L s k` locations of the simulation from
the others. -/
theorem exists_sched_levSeq (hK : ∀ m, (K m).InTimeSteps id) :
    ∀ L {s : KSpec (A L) Out} {τ : Fin (s.n + 2) → ℕ}, s.circ.prog.IsSched id τ →
      s.circ.prog.IsFull τ → ∃ τ₀ T, (levSeq K L s).circ.prog.IsSched id τ₀ ∧
        (levSeq K L s).circ.prog.IsFull τ₀ ∧ 0 < T ∧
        ∀ k c, (∀ i : Fin (s.n + 2), i.val < k ↔ τ i < c) →
          ∀ x, x.val < cutSeq K L s k ↔ τ₀ x < c * T
  | 0, _, τ, hs, hf => ⟨τ, 1, hs, hf, one_pos, fun _ c h x => by
      rw [Nat.mul_one]
      exact h x⟩
  | L + 1, s, _, hs, hf => by
    obtain ⟨τ', T, h1, h2, hT, h3⟩ := (hK L).exists_sched_cut hs hf
    obtain ⟨τ₀, T', h4, h5, hT', h6⟩ := exists_sched_levSeq hK L h1 h2
    refine ⟨τ₀, T * T', h4, h5, Nat.mul_pos hT hT', fun k c h x => ?_⟩
    rw [← Nat.mul_assoc]
    exact h6 _ _ (h3 k c h) x

/-- **One block of measurements of a circuit simulated by `L` levels, under Hamiltonian noise in the
time steps of the simulation** (Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2, Lemmas 15.6
and 15.7 and Section 15.8.3). The hypotheses on the kits, on the circuit `s` and on the projections
`E v r'` and weights `κ v r'` of the block are those of `Kit.sum_abs_step_levSeq`. The simulation
runs in the time steps `τ₀`, its locations are listed in the order `π` of these steps, and the time
`c ≥ 1` separates its first `cutSeq K L s k` locations from the others. Then for every Hamiltonian
model of the list that performs each location in its time step, with coupling terms of norm at most
`η` and at most `m` of them at each location, the law of the class `cls'` of the decoded final
record is within `8 e + 3 e ^ 2` of the law of the class `cls` times `κ`, from every initial state
of the physical systems and the bath. -/
theorem sum_abs_step_levSeq_sched (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hsz : ∀ m σ, fr (m + 1) σ = true → t + 1 ≤ (K m).ng σ + 2) {Q : ∀ m, (A m).Sh → Prop}
    (hQ : ∀ m σ, Q (m + 1) σ → (K m).Idle (Q m) σ) {L : ℕ} {s : KSpec (A L) Out} {k : ℕ}
    (hk : k ≤ s.n + 2) (hf : s.circ.FirstIn (Q L) 0) (hf' : s.circ.FirstIn (Q L) k)
    {η : ℝ} {m : ℕ} {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq K L s).n + 2)) → E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF K fr t L s Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {R R' : Type} [Finite R] [DecidableEq R] [Fintype R'] [DecidableEq R']
    {cls : s.circ.Rec → R} {cls' : s.circ.Rec → R'} {tr : R' → R} (htr : ∀ o, cls o = tr (cls' o))
    (hcls : ∀ o o' : s.circ.Rec, (∀ j : Fin (s.n + 2), j.val < k → o j = o' j) → cls o = cls o')
    {E : R → R' → Matrix (s.B → Lb L) (s.B → Lb L) ℂ} (hE1 : ∀ v, ∑ r', E v r' = 1)
    (hEm : ∀ v r' r'', (E v r')ᴴ * E v r'' = if r' = r'' then E v r' else 0)
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    (hsupp : ∀ Ω ∈ 𝒢, ∀ v r', ∀ ξ ∈ s.circ.cutSpan (E v r') k Ω,
      ∀ y : s.circ.Rec × (s.B → Lb L), cls y.1 = v → cls' y.1 ≠ r' → ξ y = 0)
    (hpure : ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ s.circ.prefSpan k Ω, ∀ ξ' ∈ s.circ.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix s.circ.Rec s.circ.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')))
    {τ₀ : Fin ((levSeq K L s).n + 2) → ℕ} (hτ₀ : (levSeq K L s).circ.prog.IsSched id τ₀)
    {c : ℕ} (hc1 : 1 ≤ c) (hcut : ∀ x, x.val < cutSeq K L s k ↔ τ₀ x < c)
    {π : Equiv.Perm (Fin ((levSeq K L s).n + 2))} (hπ : Monotone (τ₀ ∘ π))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    {b : ((levSeq K L s).circ.relist π).Rec}
    {M : HamNoise.HamModel (kitData ((levSeq K L s).circ.relist π) b) H r}
    (hM : M.IsStepwise) (htime : ∀ i, M.time i = τ₀ (π i))
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {h₀ : StateSp ((levSeq K L s).B → Lb 0) H}
    (h1 : ‖h₀‖ = 1) :
    ∑ r', |outDistQ (fun p => cls' (decRSeq K L s ((levSeq K L s).circ.relistRec π p.1)))
        (M.evolution (blankI b H h₀)) r' -
      κ (tr r') r' * outDistQ (fun p => cls (decRSeq K L s ((levSeq K L s).circ.relistRec π p.1)))
        (M.evolution (blankI b H h₀)) (tr r')| ≤ 8 * e + 3 * e ^ 2 := by
  have hk' := val_lt_card_filter_iff hπ c
  refine sum_abs_step_levSeq_relist hK hsz hQ hk hf hf' hq he htr hcls hE1 hEm hκ0 hκ1 hsupp hpure
    ((levSeq K L s).circ.swapsOn_of_isSched hτ₀ hπ)
    (fun j => (hk' j).trans (hcut (π j)).symm) hM (c := min c M.steps) (fun i => ?_)
    (min_le_right _ _) (le_min hc1 M.one_le_steps) hη hm h1
  rw [lt_min_iff, and_iff_left (M.time_lt i), htime]
  exact (hk' i).symm

end Seq

end Kit

end HilbertMB
