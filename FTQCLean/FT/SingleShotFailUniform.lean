/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadTowerNoise

/-!
# Failure bounds of the single-shot engine against a worst-case adversary

Gottesman's noise model (`arXiv:1310.2984v3`, Section 2, lines 95–125) chooses the set of faulty
locations at random and lets an adversary pick the faulty operations, with any dependence on the
rest of the computation. The failure bounds of the single-shot engine are stated for an adversary
that picks the fault values with a probability kernel given the fault set. This file shows that
they bound the worst case:

* the faulty sets on which **some** choice of the fault values makes the engine fail have total
  weight at most the bound (`SingleShotCirc.CompositeFailBound.sum_exists_fail_le`), so the bound
  holds for fault values that are arbitrary functions of a sample of any probability space whose
  faulty set is local stochastic, such as functions of the records of the engine
  (`SingleShotCirc.CompositeFailBound.sum_fail_le_of_isLocalStochasticSet`);
* for the teleportation circuits with tower-prepared pairs, the fault values of the engine and of
  the towers may be arbitrary functions of a sample of any probability space with a local
  stochastic fault path, the ideal records of the towers being independent of that sample
  (`SingleShotCSS.TeleTowerBound.sum_fail_le_of_isLocalStochasticSet`).

The second statement does not let the fault values depend on the ideal records of the towers: the
failure event of `SingleShotCSS.TeleTowerBound` involves the ideal records through the residual
errors of the towers, and its adversary sees only the fault path. For the engine with ancillas from
towers, `SingleShotCirc.CompositeFailBound.sum_exists_engine_fail_le` bounds the samples on which
some engine values fail, under a kernel that sees the ideal records.

## Main statements

* `SingleShotCirc.CompositeFailBound.sum_exists_fail_le`
* `SingleShotCirc.CompositeFailBound.sum_fail_le_of_isLocalStochasticSet`
* `SingleShotCSS.sum_fun_le_of_forall_kernel`
* `SingleShotCSS.TeleTowerBound.sum_fail_le_of_isLocalStochasticSet`
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip

open FTQCLean.Tower (OutCirc)

namespace SingleShotCirc

variable {β Q C C' : Type} [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C']
  [Fintype β] [Fintype Q] [Fintype C] [Fintype C'] {S T : ℕ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **A composite failure bound bounds the worst case over the fault values** (Gottesman
`arXiv:1310.2984v3`, Section 2, lines 95–125: the adversary chooses the faulty operations). Under
`CompositeFailBound Fail s K' p ε`, for every physical circuit as in the bound and every law `w`
of the faulty locations local stochastic of rate `p`, the faulty sets `ω` for which some error
vectors of the two sectors, restricted to the spread of `ω` and its faulty read-out locations,
satisfy `Fail` have total weight at most `ε`. -/
theorem CompositeFailBound.sum_exists_fail_le
    {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {p ε : ℝ} (h : CompositeFailBound Fail s K' p ε)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset (Λ ⊕ RLoc β Q T) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ ω with ∃ x : SectorErr β Q C S T × SectorErr β Q C' S T,
        Fail (restrictTo (ω.toLeft.biUnion effX) x.1.1, readFlip ω x.1.2)
          (restrictTo (ω.toLeft.biUnion effZ) x.2.1, readFlip ω x.2.2), w ω ≤ ε := by
  set P : Finset (Λ ⊕ RLoc β Q T) → SectorErr β Q C S T × SectorErr β Q C' S T → Prop :=
    fun ω x => Fail (restrictTo (ω.toLeft.biUnion effX) x.1.1, readFlip ω x.1.2)
      (restrictTo (ω.toLeft.biUnion effZ) x.2.1, readFlip ω x.2.2) with hP
  -- the worst choice: a failing one if there is one
  set f : Finset (Λ ⊕ RLoc β Q T) → SectorErr β Q C S T × SectorErr β Q C' S T :=
    fun ω => if hω : ∃ x, P ω x then hω.choose else 0 with hf
  have hfP : ∀ ω, P ω (f ω) ↔ ∃ x, P ω x := fun ω => by
    refine ⟨fun hx => ⟨_, hx⟩, fun hω => ?_⟩
    simp only [hf, hω, ↓reduceDIte]
    exact hω.choose_spec
  have hb := h Λ effX effZ hsX hsZ hKX hKZ w hw (fun ω x => if x = f ω then 1 else 0)
    (fun _ _ => by positivity) (fun ω => by simp)
  refine le_trans (le_of_eq ?_) hb
  rw [sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (f ω) fun y hy => by simp [hy]]
  simp only [↓reduceIte, mul_one]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hfP ω).2 h1) h2
  · exact absurd ((hfP ω).1 h2) h1
  · rfl

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **A composite failure bound holds for fault values that are any functions of the sample**
(Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125: the adversary may choose the faulty
operations with any dependence on the computation, such as the measured syndromes). On a finite
probability space `(Ω, μ)` let `Φ ω` be the faulty locations of the circuit and of the read-out,
local stochastic of rate `p`, and let `x ω` be any error vectors of the two sectors, a function of
the whole sample. Then `Fail` of the realized error vectors (`x ω` restricted to the spread of
`Φ ω` and to its faulty read-out locations) has probability at most `ε`. -/
theorem CompositeFailBound.sum_fail_le_of_isLocalStochasticSet
    {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {p ε : ℝ} (h : CompositeFailBound Fail s K' p ε)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (Φ : Ω → Finset (Λ ⊕ RLoc β Q T)) (hΦ : IsLocalStochasticSet μ Φ p)
    (x : Ω → SectorErr β Q C S T × SectorErr β Q C' S T) :
    ∑ ω with Fail (restrictTo ((Φ ω).toLeft.biUnion effX) (x ω).1.1, readFlip (Φ ω) (x ω).1.2)
        (restrictTo ((Φ ω).toLeft.biUnion effZ) (x ω).2.1, readFlip (Φ ω) (x ω).2.2),
      μ ω ≤ ε := by
  set w : Finset (Λ ⊕ RLoc β Q T) → ℝ := fun ω' => ∑ ω with Φ ω = ω', μ ω with hw_def
  have hw : IsLocalStochastic w fun _ => p := by
    refine isLocalStochastic_const_iff.2 ⟨fun ω' => sum_nonneg fun ω _ => hμ0 ω, ?_, ?_⟩
    · rw [hw_def, Finset.sum_fiberwise univ Φ μ, hμ1]
    · exact (IsLocalStochasticSet.pushforward_iff μ Φ id p).2 hΦ
  refine le_trans ?_ (h.sum_exists_fail_le effX effZ hsX hsZ hKX hKZ hw)
  rw [hw_def, IsLocalStochasticSet.sum_filter_pushforward μ Φ]
  refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hμ0 ω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, x ω, hω.2⟩

end SingleShotCirc

namespace SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **A bound for every kernel of choices given the fault path is a bound for choices that are
functions of a sample** (Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125). Let an event
`Ev` of a fault path, a choice and an independent record have probability at most `ε` under the
law `w Ψ · κ Ψ y · rec r` for every kernel `κ`. On a finite space with weights `μ ≥ 0` whose
pushforward along the fault path `Φ` is `w`, let the choice `x a` be any function of the sample
`a`, and the record be independent of `a` with law `rec`. Then `Ev` has probability at most
`ε`: each fault path is charged at the worst choice. -/
theorem sum_fun_le_of_forall_kernel {L Y R Ω : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    [Nonempty Y] [Fintype R] [Fintype Ω] {w : Finset L → ℝ} {rec : R → ℝ}
    (Ev : (Finset L × Y) × R → Prop) [DecidablePred Ev] {ε : ℝ}
    (hb : ∀ κ' : Finset L → Y → ℝ, (∀ Ψ y, 0 ≤ κ' Ψ y) → (∀ Ψ, ∑ y, κ' Ψ y = 1) →
      ∑ ω with Ev ω, w ω.1.1 * κ' ω.1.1 ω.1.2 * rec ω.2 ≤ ε)
    {μ : Ω → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (Φ : Ω → Finset L)
    (hw : ∀ Ψ, w Ψ = ∑ a with Φ a = Ψ, μ a) (x : Ω → Y) :
    ∑ a, ∑ r with Ev ((Φ a, x a), r), μ a * rec r ≤ ε := by
  classical
  set g : Finset L → Y → ℝ := fun Ψ y => ∑ r with Ev ((Ψ, y), r), rec r with hg
  have hf : ∀ Ψ, ∃ y, ∀ y', g Ψ y' ≤ g Ψ y := fun Ψ => by
    obtain ⟨y, -, hy⟩ := exists_max_image univ (g Ψ) univ_nonempty
    exact ⟨y, fun y' => hy y' (mem_univ _)⟩
  choose f hf using hf
  have h1 := hb (fun Ψ y => if y = f Ψ then 1 else 0) (fun _ _ => by positivity)
    (fun Ψ => by simp)
  have hL : ∑ ω with Ev ω, w ω.1.1 * (if ω.1.2 = f ω.1.1 then (1 : ℝ) else 0) * rec ω.2 =
      ∑ Ψ, w Ψ * g Ψ (f Ψ) := by
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun Ψ _ => ?_
    rw [Fintype.sum_eq_single (f Ψ) fun y hy => sum_eq_zero fun r _ => by simp [hy]]
    simp only [hg, sum_filter, mul_sum]
    exact sum_congr rfl fun r _ => by split_ifs <;> simp
  calc ∑ a, ∑ r with Ev ((Φ a, x a), r), μ a * rec r = ∑ a, μ a * g (Φ a) (x a) := by
        simp only [hg, mul_sum]
    _ ≤ ∑ a, μ a * g (Φ a) (f (Φ a)) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf _ _) (hμ0 a)
    _ = ∑ Ψ, w Ψ * g Ψ (f Ψ) := by
        rw [← Finset.sum_fiberwise univ Φ]
        refine sum_congr rfl fun Ψ _ => ?_
        rw [hw, sum_mul]
        exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
    _ ≤ ε := hL ▸ h1

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The tower-and-extraction bound holds for fault values that are functions of a sample
independent of the ideal tower records** (Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125,
and Theorem `thm:main`). Under `TeleTowerBound H S T B s K' Vd ℓ Nt p ε`, fix the data of the bound
as in its statement. On a finite probability space `(Ω, μ)` let `Φ a` be the fault path of all
locations (engine, read-out and towers), local stochastic of rate `p`, and let `x a` be the error
vectors of the engine and the Pauli faults of the towers, any function of the sample `a`; the
ideal records `r` of the towers are drawn independently of `a` with their law `recWeight`. Then
the probability that some tower fails or the block circuit fails on the run with some injected
errors supported in the placed bad regions of the towers is at most `ε`.

The choices `x a` may not depend on the ideal records `r`: the failure event involves `r`
through the residual errors of the towers, and the adversary of `TeleTowerBound` sees only the
fault path. -/
theorem TeleTowerBound.sum_fail_le_of_isLocalStochasticSet {H : Matrix κ ι F2}
    {S T B s K' Vd ℓ Nt : ℕ} {p ε : ℝ} (h : TeleTowerBound H S T B s K' Vd ℓ Nt p ε)
    (Ms : ℕ → Matrix (Fin B) (Fin B) F2) (hMs : ∀ s, TeleStep (Ms s))
    (Meas : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (X : Fin Nt → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ k, (X k).IsTowerPrep)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (h0 : ∀ k, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Sp k)
    (plX : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T)
    (plZ : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)
    (hVX : ∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plX ko.1 ko.2 = e) ≤ Vd)
    (hVZ : ∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plZ ko.1 ko.2 = e) ≤ Vd)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (Φ : Ω → Finset (JointLoc (steaneTowers X fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)))
    (hΦ : IsLocalStochasticSet μ Φ p)
    (x : Ω → (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
      TowerChoice (steaneTowers X fun _ => ℓ)) :
    ∑ a, ∑ r : TowerRec (steaneTowers X fun _ => ℓ) with
        (let ω : JointSampleOf (steaneTowers X fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) :=
          ((Φ a, x a), r)
        (∃ k, ¬ IsSupportedMod (Sp k) (towerAnc X (fun _ => ℓ) ω k)
            (pairRegion (towerReg X (fun _ => ℓ) ω k))) ∨
          ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X (fun _ => ℓ) ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X (fun _ => ℓ) ω)) ∧
            BlockCircFail H τX τZ Ms Meas decS decS₁
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
                readFlip ω.1.1.toLeft ω.1.2.1.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
                readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
      μ a * recWeight r ≤ ε := by
  set w : Finset (JointLoc (steaneTowers X fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ :=
    fun Ψ => ∑ a with Φ a = Ψ, μ a with hw_def
  have hw : IsLocalStochastic w fun _ => p := by
    refine isLocalStochastic_const_iff.2 ⟨fun Ψ => sum_nonneg fun a _ => hμ0 a, ?_, ?_⟩
    · rw [hw_def, Finset.sum_fiberwise univ Φ μ, hμ1]
    · exact (IsLocalStochasticSet.pushforward_iff μ Φ id p).2 hΦ
  have : Nonempty ((SectorErr (Fin B) (Qb κ ι) (κ × ι) S T ×
      SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) × TowerChoice (steaneTowers X fun _ => ℓ)) :=
    ⟨(0, fun _ _ => ⟨0, by simp [Symp.support]⟩)⟩
  exact sum_fun_le_of_forall_kernel _
    (fun κ' hκ0 hκ1 => h Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ
      X hX Sp w hw κ' hκ0 hκ1 h0 plX plZ hVX hVZ) hμ0 Φ (fun _ => rfl) x

end SingleShotCSS
