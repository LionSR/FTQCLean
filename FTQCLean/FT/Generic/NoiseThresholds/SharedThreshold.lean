/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Frag
import FTQCLean.FT.Generic.Kit.SeqThreshold
import FTQCLean.FT.Generic.Kit.Top

/-!
# Theorem 14.7 with an environment shared by the gadgets of all levels, for every tower of kits

The noise of `FTQCLean.FT.ExRec.SharedEnvironment.Tower` has environment blocks: one environment
shared by all the locations of a tower of simulations that lie in no gadget of error correction of
any level, while the gadgets of error correction reach the environments of their own block only.
Theorem 14.6 for this noise, with fragile shapes, is `Kit.profileReducesF_env`. This file applies it
at every level, for the three kinds of towers for which the block-local theorem is proved: a
sequence of gadget tables with an alphabet for every level (`Kit.levSeq`), one table at all levels
(`Kit.towerF`), and one level of a table above the tower of another one. The levels map the rates
as for block-local noise, so that the thresholds and the bounds are the same.

A circuit is given with a set `X` of environment blocks in any state and any set `T` of locations
that reach them (`Kit.ESpec`); the thresholds, the numbers of levels and the bounds do not depend on
them. At the highest level all locations may reach the environment, so that the circuit has to
tolerate its fragile faults with one environment shared by all its locations (`KSpec.SharedTol`).

## Main definitions

* `Kit.elevSeq`: the simulation of a circuit with environment blocks by a sequence of tables.

## Main statements

* `Kit.exists_advNoise_elevSeq`, `Kit.exists_advNoise_zero_elevel`: the level reductions.
* `Kit.statDist_elevSeq_le`, `Kit.statDist_elevSeq_le_of_isFT`: **Theorem 14.7 for a sequence of
  gadget tables with a shared environment**.
* `Kit.statDist_elevel_le`, `Kit.exists_level_statDist_elevel_le`: the same for one table, below
  `Kit.fragThreshold`.
* `Kit.statDist_etop_le`, `Kit.exists_level_statDist_etop_le`: the same for one level of a table
  above another one.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 14.1, Section 13.5, Theorems 14.6, 14.7, eq. (14.61).
-/

open Finset

namespace HilbertMB

open MalignantEnumerator

namespace Kit

/-! ### A sequence of gadget tables -/

section Seq

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)]
  [∀ m, DecidableEq (Sc m)] [∀ m, Inhabited (Lb m)] {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The simulation of a circuit with environment blocks** over the alphabet `A L` (Gottesman,
Section 14.1) by the gadget tables `K (L - 1), …, K 0`: at every level the environment blocks of the
simulation are the physical systems of the environment blocks, reached by the locations of the
gadgets of the locations that reach the latter. -/
noncomputable def elevSeq (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)) :
    ∀ L, ESpec (A L) Out → ESpec (A 0) Out
  | 0, e => e
  | L + 1, e => elevSeq K L ((K L).eft e)

omit [∀ m, Inhabited (Lb m)] [Fintype Out] [DecidableEq Out] in
/-- **Without the environment blocks it is the simulation of the circuit.** -/
theorem elevSeq_spec (K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)) :
    ∀ L (e : ESpec (A L) Out), (elevSeq K L e).spec = levSeq K L e.spec
  | 0, _ => rfl
  | L + 1, e => elevSeq_spec K L ((K L).eft e)

variable {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {t : ℕ} {fr : ∀ m, (A m).Sh → Bool}

/-- **Theorem 14.7 for a sequence of gadget tables with a shared environment, the level reductions**
(Gottesman, Theorem 14.7 with Definition 14.1 and Section 13.5): noise of rate at most `p` on the
simulation of a circuit with environment blocks is such noise on the circuit with the rates
`Kit.fragSeq` at the ordinary and at the fragile locations. -/
theorem exists_advNoise_elevSeq (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) {I : Type} [Fintype I] {p : ℝ} (hp : 0 ≤ p) :
    ∀ L (e : ESpec (A L) Out) (ν : AdvNoise (elevSeq K L e).noisy I), (∀ l, ν.rate l ≤ p) →
      ∃ ν₀ : AdvNoise e.noisy I, ν₀.out = ν.out ∧
        ∀ l, ν₀.rate l ≤ fragSeq K t p L (fr L (e.spec.circ.prog.sh l))
  | 0, _, ν, hν => ⟨ν, rfl, hν⟩
  | L + 1, e, ν, hν => by
    obtain ⟨ν₀, ho, hr⟩ := exists_advNoise_elevSeq hK hF hp L ((K L).eft e) ν hν
    obtain ⟨ν₁, ho₁, hr₁⟩ := (K L).profileReducesF_env (hK L) (hF L) e I
      (fragSeq_nonneg K t hp L) ν₀ hr
    exact ⟨ν₁, ho₁.trans ho, hr₁⟩

/-- **Theorem 14.7 for a sequence of gadget tables with a shared environment** (Gottesman,
Theorem 14.7 with Definition 14.1 and Section 13.5): under the hypotheses of
`Kit.statDist_levSeq_le`, let the circuit with environment blocks over the alphabet `A L` tolerate
fragile faults of a rate `x ≥ 4 a p` up to the error `η` for `τ` with one shared environment. Then
noise of rate `p ≤ Kit.seqThreshold a g t` on the simulation, in which the locations in no gadget
of error correction share the environment of the environment blocks, gives an outcome distribution
within `N p / 2 ^ L + η` of `τ`, `N` the number of locations of the circuit. -/
theorem statDist_elevSeq_le (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) (ht : 1 ≤ t) {a g p : ℝ} (ha : 1 ≤ a)
    (hg : 1 ≤ g) (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p)
    (hp : p ≤ seqThreshold a g t) {L : ℕ} {e : ESpec (A L) Out} {x η : ℝ} {τ : Out → ℝ}
    (hs : e.spec.SharedTol (fr L) x η τ) (hx : 4 * a * p ≤ x) {I : Type} [Fintype I]
    (ν : AdvNoise (elevSeq K L e).noisy I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out τ ≤ ((e.spec.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) + η := by
  obtain ⟨ν₀, ho, hr⟩ := exists_advNoise_elevSeq hK hF hp0 L e ν hν
  rw [← ho]
  exact statDist_le_of_fragSeq ht ha hg hsz hp0 hp (ESpec.kindTol_of_sharedTol hs) hx ν₀ hr

/-- **Theorem 14.7 for a sequence of fault-tolerant gadget tables with a shared environment**
(Gottesman, Theorem 14.7 with Definition 14.1): the outcome distribution of the simulation by `L`
levels of a circuit with `N` locations and environment blocks is within `N p / 2 ^ L` of the ideal
one. -/
theorem statDist_elevSeq_le_of_isFT (hK : ∀ m, (K m).IsFT t) (ht : 1 ≤ t) {a g p : ℝ} (ha : 1 ≤ a)
    (hg : 1 ≤ g) (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p)
    (hp : p ≤ seqThreshold a g t) {L : ℕ} (e : ESpec (A L) Out) {I : Type} [Fintype I]
    (ν : AdvNoise (elevSeq K L e).noisy I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out e.spec.noisy.ideal ≤ ((e.spec.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) := by
  simpa using statDist_elevSeq_le (fr := fun _ _ => false)
    (fun m => IsFT.isFTF (K m) (hK m) fun _ => false) (fun m => (K m).fragLocal_false) ht ha hg hsz
    hp0 hp (e.spec.sharedTol_ideal (fun _ => rfl) (4 * a * p)) le_rfl ν hν

end Seq

/-! ### One gadget table at all levels -/

section One

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W]
  [Fintype Sc] [DecidableEq Sc] (K : Kit A A W Sc Rb) {Out : Type} [Fintype Out] [DecidableEq Out]
  {t : ℕ} {fr : A.Sh → Bool} {p : ℝ}

/-- **Theorem 14.7 for a kit with fragile shapes and a shared environment, the level reductions**
(Gottesman, Theorem 14.7 with Definition 14.1 and Section 13.5): noise of rate at most `p` below the
threshold of the kit on the level `l` of the tower of a circuit with environment blocks is such
noise on the circuit with the rates of `Kit.exists_advNoise_zero_towerF`. -/
theorem exists_advNoise_zero_elevel (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t)
    (e : ESpec A Out) {I : Type*} [Fintype I] (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (l : ℕ)
    (ν : AdvNoise (K.elevel e l).noisy I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise e.noisy I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
      if fr (e.spec.circ.prog.sh L) = true then K.injRate t p
      else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j :=
  exists_advNoise_zero_twoStep (Nc := fun k => (K.elevel e k).noisy)
    (kind := fun k L => fr ((K.elevel e k).spec.circ.prog.sh L)) (fun _ => K.exC_nonneg t) ht
    (Nat.cast_nonneg _) (fun k _ hr => by
      rw [← fragStep_eq_twoStep]
      exact K.profileReducesF_env hK hF (K.elevel e k) I hr) hp0 hp l ν hν

/-- **The error of the level `l` of a tower with a shared environment** (Gottesman, Theorem 14.7
with Definition 14.1 and Section 13.5): the bound of `Kit.statDist_towerF_le` for a circuit with
environment blocks that tolerates fragile faults of the rate `Kit.injRate` with one shared
environment. -/
theorem statDist_elevel_le (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t)
    {e : ESpec A Out} {η : ℝ} {τ : Out → ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t)
    (hs : e.spec.SharedTol fr (K.injRate t p) η τ) (l : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (K.elevel e l).noisy I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤
      ((e.spec.n + 2 : ℕ) : ℝ) * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) + η := by
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_elevel hK hF ht e hp0 hp l ν hν
  rw [← ho]
  exact ESpec.kindTol_of_sharedTol hs I _
    (mul_nonneg hp0 (pow_nonneg (K.fragRatio_nonneg t hp0) _)) ν₀ hr

/-- **Theorem 14.7 for a kit with fragile shapes and a shared environment** (Gottesman, Theorem 14.7
with Definition 14.1 and Section 13.5): let the circuit `s` tolerate fragile faults of the rate
`Kit.injRate` up to the error `η` for `τ` with one shared environment. Below the threshold of the
kit, for every `ε > 0` there is a level from which on the tower of `s` with any environment blocks
has an outcome distribution within `η + ε` of `τ`. -/
theorem exists_level_statDist_elevel_le (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t)
    {s : KSpec A Out} {η : ℝ} {τ : Out → ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t)
    (hs : s.SharedTol fr (K.injRate t p) η τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ e : ESpec A Out, e.spec = s → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.elevel e l).noisy I), (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ η + ε := by
  obtain ⟨l₀, h⟩ := K.exists_level_of_kindTol (Out := Out) ht hp0 hp (s.n + 2) hε
  refine ⟨l₀, fun l hl e he I _ ν hν => ?_⟩
  subst he
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_elevel hK hF ht e hp0 hp l ν hν
  rw [← ho]
  exact h l hl _ _ (ESpec.kindTol_of_sharedTol hs) I ν₀ hr

/-- **The error with registers at the top level and a shared environment** (Gottesman, Theorem 14.7
with Definition 14.1 and Section 13.5): the bound of `Kit.statDist_top_le_mul` for a circuit with
environment blocks that tolerates fragile faults with one shared environment. -/
theorem statDist_etop_le {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'}
    {W₁ Sc₁ Rb₁ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype Rb₁] [DecidableEq Rb₁] [Nonempty W₁]
    [Fintype Sc₁] [DecidableEq Sc₁] (K₁ : Kit A' A W₁ Sc₁ Rb₁) {t₁ : ℕ} {fr' : A'.Sh → Bool}
    (hK₁ : K₁.IsFTF t₁ fr') (hF₁ : K₁.FragLocal fr' fr) (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {x : ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t)
    {l : ℕ} (hx : K.injRate t p + K₁.glen * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
      K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1) ≤ x)
    {e : ESpec A' Out} {η : ℝ} {τ : Out → ℝ} (hs : e.spec.SharedTol fr' x η τ) (I : Type)
    [Fintype I] (ν : AdvNoise (K.elevel (K₁.eft e) l).noisy I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤ η + ((e.spec.n + 2 : ℕ) : ℝ) *
      (K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1)) := by
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_elevel hK hF ht (K₁.eft e) hp0 hp l ν hν
  rw [← ho]
  exact statDist_top_le_of_kindTol K₁ K t₁ ht hp0 hp hx _ _ (ESpec.kindTol_of_sharedTol hs) _ _ I
    (fun r hr => K₁.profileReducesF_env hK₁ hF₁ e I hr) ν₀ hr

/-- **Theorem 14.7 with registers at the top level and a shared environment** (Gottesman,
Theorem 14.7 with Definition 14.1 and Section 13.5): `Kit.exists_level_statDist_top_le` for a
circuit `s` over the alphabet of the top level with any environment blocks that tolerates fragile
faults of a rate `x` above the bound `Kit.injRate` of `K` up to the error `η` for `τ` with one
shared environment. -/
theorem exists_level_statDist_etop_le {Lb' : Type} [Fintype Lb'] [DecidableEq Lb']
    {A' : Alphabet Lb'} {W₁ Sc₁ Rb₁ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype Rb₁]
    [DecidableEq Rb₁] [Nonempty W₁] [Fintype Sc₁] [DecidableEq Sc₁] (K₁ : Kit A' A W₁ Sc₁ Rb₁)
    {t₁ : ℕ} {fr' : A'.Sh → Bool} (hK₁ : K₁.IsFTF t₁ fr') (hF₁ : K₁.FragLocal fr' fr)
    (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A' Out} {x η : ℝ}
    {τ : Out → ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.SharedTol fr' x η τ)
    (hx : K.injRate t p < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ e : ESpec A' Out, e.spec = s → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.elevel (K₁.eft e) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ η + ε := by
  obtain ⟨l₀, h⟩ := exists_level_top_of_kindTol (Out := Out) K₁ K t₁ ht hp0 hp hx (s.n + 2) hε
  refine ⟨l₀, fun l hl e he I _ ν hν => ?_⟩
  subst he
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_elevel hK hF ht (K₁.eft e) hp0 hp l ν hν
  rw [← ho]
  exact h l hl _ _ (ESpec.kindTol_of_sharedTol hs) _ _ I
    (fun r hr => K₁.profileReducesF_env hK₁ hF₁ e I hr) ν₀ hr

end One

end Kit

end HilbertMB
