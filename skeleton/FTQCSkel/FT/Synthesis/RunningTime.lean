/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Synthesis.Statement

/-!
# Theorem 15.2: the running-time clause in an oracle cost model

Gottesman's Theorem 15.2 (Section 15.1.2) also asserts that the circuit of size `O(log 1/δ)`
"can be found classically in time `O(polylog (1/δ))`". This file states that clause for the
search algorithm of Ross–Selinger (`arXiv:1403.2975`), in a cost model in the style of
`SolovayKitaev.skRun`, under an explicit hypothesis on the search.

**The algorithm.** Write the target as `R_z(α) R_y(β) R_z(γ)` (oracle `euler`, cost `ce`) and
`R_y(β) = W R_z(-β) W⁻¹`. For each of the three `z`-rotations run through the exponents
`k = 0, …, kmax` and, for each, through the first `N` candidates `cand θ ε k j` (oracle, cost
`cc` each: the enumeration of the solutions of a grid problem); for each candidate `u` ask the
oracle `solve` for a solution `t` of `|t|² = 2^k - |u|²` (cost `cs`: a primality test and the
solution of the norm equation for a prime) and check the answer (cost `1`). The first success
gives the exact unitary `(1/√2^k) [[u, -t†], [t, u†]]`, which exact synthesis turns into a word
(cost: its length).

**The hypothesis.** `SearchHyp A B C κ cand solve`: the enumeration returns candidates only,
and for every angle and accuracy a success occurs at some `k ≤ A log (1/ε) + B` among the first
`C log^κ (1/ε)` candidates. With `solve` complete on prime norms
(`exists_solve_of_norm_prime`) this is a hypothesis on the density of primes of `ℤ[√2]` among
the values `2^k - |u|²`; it is not proved.

**The result.** `cliffordT_synthesis_runningTime`: under `SearchHyp`, the parameters `kmax`,
`N` can be chosen from `ε` alone so that for every `U ∈ SU(2)` the run outputs a word over
`{H', H'†, R_{π/8}, R_{π/8}†}` within `ε` of `U`, of length `O(log 1/ε)`, with
`O(log^{κ+1} (1/ε))` charged operations.
-/

open Matrix Universality SolovayKitaev
open scoped Matrix.Norms.L2Operator

namespace CliffordTExact

open ZOmega GridProblem

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### The search for one `z`-rotation -/

/-- One attempt at exponent `k` on the candidate `u`: ask the oracle for a solution `t` of the
norm equation and check `|u|² + |t|² = 2^k`. -/
def tryCandidate (solve : ZOmega → Option ZOmega) (k : ℕ) (u : ZOmega) :
    Option (ZOmega × ZOmega) :=
  (solve (2 ^ k - normSq u)).bind fun t =>
    if normSq u + normSq t = 2 ^ k then some (u, t) else none

/-- The order of the search: the pairs `(k, j)`, `k ≤ kmax`, `j < N`, exponents first. -/
def schedule (kmax N : ℕ) : List (ℕ × ℕ) :=
  (List.range (kmax + 1)).flatMap fun k => (List.range N).map fun j => (k, j)

/-- The attempt at the pair `(k, j)`: the `j`-th candidate at exponent `k`, if there is one. -/
def attempt (cand : ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega) (p : ℕ × ℕ) :
    Option (ℕ × ZOmega × ZOmega) :=
  (cand p.1 p.2).bind fun u => (tryCandidate solve p.1 u).map fun x => (p.1, x)

/-- The search: the first successful attempt of the schedule, as `(k, u, t)`. -/
def rzSearch (cand : ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega) (kmax N : ℕ) :
    Option (ℕ × ZOmega × ZOmega) :=
  (schedule kmax N).findSome? (attempt cand solve)

/-- The number of attempts made by the search: up to and including the first success. -/
def rzAttempts (cand : ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega)
    (kmax N : ℕ) : ℕ :=
  min (((schedule kmax N).takeWhile fun p => (attempt cand solve p).isNone).length + 1)
    (schedule kmax N).length

theorem length_schedule (kmax N : ℕ) : (schedule kmax N).length = (kmax + 1) * N := by
  simp [schedule, List.length_flatMap]

theorem rzAttempts_le (cand : ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega)
    (kmax N : ℕ) : rzAttempts cand solve kmax N ≤ (kmax + 1) * N := by
  rw [← length_schedule]
  exact min_le_right _ _

/-- **Soundness of the search**: a result `(k, u, t)` solves `|u|² + |t|² = 2^k` with
`k ≤ kmax` and `u` one of the first `N` candidates at exponent `k`. -/
theorem rzSearch_sound {cand : ℕ → ℕ → Option ZOmega} {solve : ZOmega → Option ZOmega}
    {kmax N k : ℕ} {u t : ZOmega} (h : rzSearch cand solve kmax N = some (k, u, t)) :
    normSq u + normSq t = 2 ^ k ∧ k ≤ kmax ∧ ∃ j < N, cand k j = some u := by
  obtain ⟨⟨k', j⟩, hp, hap⟩ := List.exists_of_findSome?_eq_some h
  simp only [schedule, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp
  obtain ⟨k'', hk'', j', hj', rfl, rfl⟩ := hp
  simp only [attempt, tryCandidate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hap
  obtain ⟨u', hu', ⟨u'', t'⟩, ⟨t'', ht'', hif⟩, heq⟩ := hap
  split_ifs at hif with hn
  simp only [Option.some.injEq, Prod.mk.injEq] at hif heq
  obtain ⟨rfl, rfl⟩ := hif
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact ⟨hn, Nat.lt_succ_iff.mp hk'', j', hj', hu'⟩

/-- **Completeness of the search**: if some scheduled candidate has a norm equation that the
oracle solves, the search succeeds. -/
theorem rzSearch_isSome {cand : ℕ → ℕ → Option ZOmega} {solve : ZOmega → Option ZOmega}
    {kmax N k j : ℕ} {u t : ZOmega} (hk : k ≤ kmax) (hj : j < N) (hu : cand k j = some u)
    (ht : solve (2 ^ k - normSq u) = some t) (h : normSq u + normSq t = 2 ^ k) :
    (rzSearch cand solve kmax N).isSome := by
  rw [rzSearch, List.findSome?_isSome_iff]
  refine ⟨(k, j), ?_, ?_⟩
  · simp only [schedule, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨k, Nat.lt_succ_of_le hk, j, hj, rfl, rfl⟩
  · simp [attempt, tryCandidate, hu, ht, h]

/-! ### Words -/

/-- The word that exact synthesis returns for the exact unitary of `u, t` at exponent `k`
(empty if `|u|² + |t|² ≠ 2^k`). -/
noncomputable def exactWord (k : ℕ) (u t : ZOmega) : List SU[F2] :=
  if h : normSq u + normSq t = 2 ^ k then
    Classical.choose (exists_su2Word_of_hasDenom (hasDenom_exactSU h))
  else []

theorem exactWord_spec {k : ℕ} {u t : ZOmega} (h : normSq u + normSq t = 2 ^ k) :
    IsWord cliffordTGateSet (exactWord k u t) ∧ (exactWord k u t).length ≤ 216 * k + 353 ∧
      (exactWord k u t).prod = exactSU h := by
  simp only [exactWord, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_su2Word_of_hasDenom (hasDenom_exactSU h))

/-- A word for the Clifford element `W = (1 - iX)/√2`. -/
noncomputable def wWord : List SU[F2] :=
  Classical.choose (exists_su2Word_of_hasDenom hasDenom_wSU)

/-- A word for `W⁻¹`. -/
noncomputable def wInvWord : List SU[F2] :=
  Classical.choose (exists_su2Word_of_hasDenom hasDenom_wSU_inv)

theorem wWord_spec : IsWord cliffordTGateSet wWord ∧ wWord.prod = wSU :=
  let h := Classical.choose_spec (exists_su2Word_of_hasDenom hasDenom_wSU)
  ⟨h.1, h.2.2⟩

theorem wInvWord_spec : IsWord cliffordTGateSet wInvWord ∧ wInvWord.prod = wSU⁻¹ :=
  let h := Classical.choose_spec (exists_su2Word_of_hasDenom hasDenom_wSU_inv)
  ⟨h.1, h.2.2⟩

/-! ### The instrumented algorithm -/

/-- The output of the instrumented synthesis: the word and the number of charged operations. -/
structure SynthRun where
  /-- The output word. -/
  word : List (Matrix.specialUnitaryGroup F2 ℂ)
  /-- The number of charged operations. -/
  ops : ℕ

/-- **The search for one `z`-rotation, instrumented.** Every attempt costs `cc + cs + 1`
(candidate, norm equation, check); writing the word costs its length. A failed search returns
the empty word. -/
noncomputable def rzRun (cand : ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega)
    (cc cs kmax N : ℕ) : SynthRun :=
  let w : List SU[F2] :=
    match rzSearch cand solve kmax N with
    | some (k, u, t) => exactWord k u t
    | none => []
  ⟨w, rzAttempts cand solve kmax N * (cc + cs + 1) + w.length⟩

/-- **The instrumented synthesis of `U ∈ SU(2)`** at accuracy `ε` per rotation: Euler angles
`(α, β, γ) = euler U` (cost `ce`), then the searches for `R_z(α)`, `R_z(-β)`, `R_z(γ)`, and
the word `w_α W w_{-β} W⁻¹ w_γ`. -/
noncomputable def synthRun (euler : SU[F2] → ℝ × ℝ × ℝ)
    (cand : ℝ → ℝ → ℕ → ℕ → Option ZOmega) (solve : ZOmega → Option ZOmega)
    (cc cs ce kmax N : ℕ) (ε : ℝ) (U : SU[F2]) : SynthRun :=
  let r₁ := rzRun (cand (euler U).1 ε) solve cc cs kmax N
  let r₂ := rzRun (cand (-(euler U).2.1) ε) solve cc cs kmax N
  let r₃ := rzRun (cand (euler U).2.2 ε) solve cc cs kmax N
  ⟨r₁.word ++ wWord ++ r₂.word ++ wInvWord ++ r₃.word,
    ce + r₁.ops + r₂.ops + r₃.ops + wWord.length + wInvWord.length⟩

/-- **The search hypothesis** for a candidate enumeration `cand θ ε k j` and a norm-equation
oracle `solve`: the enumeration returns candidates for `R_z(θ)` within `ε` only, and for every
`θ` and `0 < ε ≤ 1/2` some exponent `k ≤ A log (1/ε) + B` and some index
`j < C log^κ (1/ε)` give a candidate whose norm equation the oracle solves. -/
structure SearchHyp (A B C : ℝ) (κ : ℕ) (cand : ℝ → ℝ → ℕ → ℕ → Option ZOmega)
    (solve : ZOmega → Option ZOmega) : Prop where
  /-- The enumeration returns candidates only. -/
  sound : ∀ (θ ε : ℝ) (k j : ℕ) (u : ZOmega), cand θ ε k j = some u →
    IsRzCandidate (rzPhase θ) ε k u
  /-- A success occurs at logarithmic exponent among polylogarithmically many candidates. -/
  complete : ∀ θ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k j : ℕ,
    (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧ (j : ℝ) < C * Real.log (1 / ε) ^ κ ∧
    ∃ u t : ZOmega, cand θ ε k j = some u ∧ solve (2 ^ k - normSq u) = some t ∧
      normSq u + normSq t = 2 ^ k

/-- A norm-equation oracle that is sound and succeeds on every totally positive element of
`ℤ[√2]` of prime norm `p ≡ 1 (mod 8)` exists. -/
theorem exists_solve_of_norm_prime :
    ∃ solve : ZOmega → Option ZOmega, (∀ ξ t, solve ξ = some t → normSq t = ξ) ∧
      ∀ (a b : ℤ) (p : ℕ), p.Prime → p % 8 = 1 → a ^ 2 - 2 * b ^ 2 = p → 0 < a →
        (solve (ofRI a b 0 0)).isSome := by
  classical
  refine ⟨fun ξ => if h : ∃ t, normSq t = ξ then some (Classical.choose h) else none, ?_, ?_⟩
  · intro ξ t h
    dsimp only at h
    split_ifs at h with hξ
    rw [← Option.some.inj h]
    exact Classical.choose_spec hξ
  · intro a b p hp h8 hN ha
    simp [exists_normSq_eq_of_norm_prime hp h8 hN ha]

/-- **One `z`-rotation.** Under the search hypothesis, if `kmax` and `N` exceed the bounds of
`SearchHyp.complete` at `ε`, the run for `R_z(θ)` outputs a word within `ε` of `R_z(θ)`, of
length at most `216 kmax + 353`, with at most
`(kmax + 1) N (cc + cs + 1) + 216 kmax + 353` charged operations. -/
theorem rzRun_spec {A B C : ℝ} {κ : ℕ} {cand : ℝ → ℝ → ℕ → ℕ → Option ZOmega}
    {solve : ZOmega → Option ZOmega} (h : SearchHyp A B C κ cand solve) (cc cs : ℕ)
    {θ ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {kmax N : ℕ}
    (hk : A * Real.log (1 / ε) + B < kmax + 1) (hN : C * Real.log (1 / ε) ^ κ ≤ N) :
    IsWord cliffordTGateSet (rzRun (cand θ ε) solve cc cs kmax N).word ∧
      ‖(((rzRun (cand θ ε) solve cc cs kmax N).word.prod : SU[F2]) : Matrix F2 F2 ℂ) -
        rotAxis ez θ‖ ≤ ε ∧
      (rzRun (cand θ ε) solve cc cs kmax N).word.length ≤ 216 * kmax + 353 ∧
      (rzRun (cand θ ε) solve cc cs kmax N).ops ≤
        (kmax + 1) * N * (cc + cs + 1) + (216 * kmax + 353) := by
  obtain ⟨k, j, hkA, hjC, u, t, hu, ht, hut⟩ := h.complete θ ε hε hε2
  have hk' : k ≤ kmax := by
    have : (k : ℝ) < kmax + 1 := hkA.trans_lt hk
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hj' : j < N := by exact_mod_cast hjC.trans_le hN
  obtain ⟨⟨k', u', t'⟩, hs⟩ := Option.isSome_iff_exists.mp (rzSearch_isSome hk' hj' hu ht hut)
  obtain ⟨h', hk'', j', -, hu'⟩ := rzSearch_sound hs
  obtain ⟨hw, hl, hp⟩ := exactWord_spec h'
  have hl' : (exactWord k' u' t').length ≤ 216 * kmax + 353 := hl.trans (by omega)
  simp only [rzRun, hs]
  refine ⟨hw, ?_, hl', ?_⟩
  · rw [hp]
    exact norm_exactSU_sub_rz_le h' hε.le (h.sound θ ε k' j' u' hu')
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (rzAttempts_le _ _ _ _)) hl'

-- SKEL unit=g15.sy_runtime size=L route=rzRun_spec at ε / 4 thrice, as in isExactNet_of_rz
/-- **Theorem 15.2 with its running time, under the search hypothesis.** Let `euler` return
Euler angles, and let `cand`, `solve` satisfy `SearchHyp A B C κ`. For all oracle costs
`cc`, `cs`, `ce` there is a constant `K` such that for every `0 < ε ≤ 1/2` there are
parameters `kmax`, `N` (depending on `ε` only) for which, for every `U ∈ SU(2)`, the run
`synthRun euler cand solve cc cs ce kmax N (ε / 4) U` outputs a word over
`{H', H'†, R_{π/8}, R_{π/8}†}` within `ε` of `U`, of length at most `K log (1/ε)`, with at most
`K log^{κ+1} (1/ε)` charged operations. -/
theorem cliffordT_synthesis_runningTime {A B C : ℝ} {κ : ℕ}
    {cand : ℝ → ℝ → ℕ → ℕ → Option ZOmega} {solve : ZOmega → Option ZOmega}
    (h : SearchHyp A B C κ cand solve) {euler : SU[F2] → ℝ × ℝ × ℝ}
    (heuler : ∀ U : SU[F2], U = rotAxisSU ez normSq3_ez (euler U).1 *
      rotAxisSU ey normSq3_ey (euler U).2.1 * rotAxisSU ez normSq3_ez (euler U).2.2)
    (cc cs ce : ℕ) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ kmax N : ℕ, ∀ U : SU[F2],
      IsWord cliffordTGateSet (synthRun euler cand solve cc cs ce kmax N (ε / 4) U).word ∧
      ‖(((synthRun euler cand solve cc cs ce kmax N (ε / 4) U).word.prod : SU[F2]) :
        Matrix F2 F2 ℂ) - U‖ < ε ∧
      ((synthRun euler cand solve cc cs ce kmax N (ε / 4) U).word.length : ℝ) ≤
        K * Real.log (1 / ε) ∧
      ((synthRun euler cand solve cc cs ce kmax N (ε / 4) U).ops : ℝ) ≤
        K * Real.log (1 / ε) ^ (κ + 1) := by
  sorry

-- SKEL unit=g15.sy_runtime size=S route=cliffordT_synthesis_runningTime, su2EulerZYZ
/-- Under the search hypothesis, clause (i) of Theorem 15.2 holds. -/
theorem cliffordTLogApprox_of_searchHyp {A B C : ℝ} {κ : ℕ}
    {cand : ℝ → ℝ → ℕ → ℕ → Option ZOmega} {solve : ZOmega → Option ZOmega}
    (h : SearchHyp A B C κ cand solve) : CliffordTLogApprox := by
  sorry

end CliffordTExact
