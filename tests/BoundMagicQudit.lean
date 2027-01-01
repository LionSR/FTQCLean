import FTQCLean.Quantum.BoundMagicQudit.CompositeOdd

/-! Regression checks for multi-qudit bound magic, discrete Wigner theory, Gross's discrete
Hudson theorem, forward VFGE Theorem 2, the qutrit Wigner-positivity barrier, and the composite
odd squarefree dichotomy (`BoundMagicQudit/MultiQudit.lean`, `DiscreteWigner.lean`,
and `CompositeOdd.lean`). -/

open BoundMagicQudit Matrix
open scoped ComplexOrder

-- 1. Sharp `1 / d^n` PPT Weyl channel weight bound (all `d ≥ 1`, all finite registers)
example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Lab d ι → ℝ} (hp : IsPPTWeyl p) (v : Lab d ι) :
    p v ≤ ((d : ℝ) ^ Fintype.card ι)⁻¹ :=
  hp.le_inv_pow v

-- 2. Gross's Clifford covariance & discrete Hudson theorem (forward for all odd `d`,
--    complete iff for all odd primes `d` and all finite registers `κ`)
example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hodd : Odd d) {ρ : Op d ι} (hρ : ρ ∈ stabSet d ι) (u : Lab d ι) :
    0 ≤ wigner ρ u :=
  wigner_nonneg_of_mem_stabSet hodd hρ u

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hp : d.Prime) (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  pureProj_mem_pureStab_iff_wigner_nonneg hp hodd hψ

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hp : d.Prime) (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ (wigner (pureProj ψ) u).re :=
  pureProj_mem_pureStab_iff_wigner_re_nonneg hp hodd hψ

-- 3. Universal qutrit Wigner-positivity barrier (`B_n^{(3)} ⊆ W_+^{(3, n)}`) for every `n ≥ 0`
example {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Op 3 ι}
    (hρ : ρ ∈ boundSet 3 ι) (u : Lab 3 ι) : 0 ≤ wigner ρ u :=
  wigner_nonneg_of_mem_boundSet_three hρ u

example {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op 3 ι₀}
    (h₀ : ρ₀ ∈ boundSet 3 ι₀) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op 3 κ} (hX : Reach ρ₀ κ X) (u : Lab 3 κ) : 0 ≤ wigner X u :=
  wigner_nonneg_of_reach_three h₀ hX u

-- 4. Sharp odd-dimension Wigner-negativity dichotomy (`↔ 5 ≤ d`, every nonempty register)
example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hodd : Odd d) (h3 : 3 ≤ d) [Nonempty ι] :
    (∃ ρ ∈ boundSet d ι, ∃ u : Lab d ι, (wigner ρ u).re < 0) ↔ 5 ≤ d :=
  exists_wigner_neg_mem_boundSet_iff hodd h3

-- 5. Partial-trace stability of `STAB` onto one qudit (all odd primes `d`)
example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0) {Q : Op d (Unit ⊕ κ)}
    (hQ : Q ∈ stabSet d (Unit ⊕ κ)) :
    partialTrace Q ∈ stabSet d Unit :=
  partialTrace_mem_stabSet_unit hp h2 hQ

-- 6. Single-qutrit, all-`n` qutrit, and all-odd-`d` strict inclusions `STAB_n ⊊ B_n`
example : stabSet 3 Unit ⊂ boundSet 3 Unit :=
  stabSet_ssubset_boundSet_qutrit

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    stabSet 3 ι ⊂ boundSet 3 ι :=
  stabSet_ssubset_boundSet_qutrit_all

example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hodd : Odd d) (h3 : 3 ≤ d) :
    stabSet d ι ⊂ boundSet d ι :=
  stabSet_ssubset_boundSet_odd_all hodd h3

example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsState (rhoQutritBoundAll ι) ∧
      rhoQutritBoundAll ι ∉ stabSet 3 ι ∧
      (∀ u : Lab 3 ι, 0 ≤ wigner (rhoQutritBoundAll ι) u) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod 3) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab 3 κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op 3 κ, Reach (rhoQutritBoundAll ι) κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  qutrit_bound_magic_every_n

example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsState (rhoQutritBoundAll ι) ∧
      rhoQutritBoundAll ι ∉ stabSet 3 ι ∧
      (∀ u : Lab 3 ι, 0 ≤ wigner (rhoQutritBoundAll ι) u) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op 3 κ),
        Reach (rhoQutritBoundAll ι) κ X →
        ∀ ψ : (κ → ZMod 3) → ℂ, star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab 3 κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ :=
  qutrit_bound_magic_exact_every_n

-- 7. Forward VFGE Theorem 2: Wigner-positivity preservation & quantitative fidelity gap
example {d : ℕ} [NeZero d] (hodd : Odd d) {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op d ι₀} (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u)
    {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ} (hX : Reach ρ₀ κ X) (u : Lab d κ) :
    0 ≤ wigner X u :=
  hX.wigner_nonneg hodd h₀ u

example {d : ℕ} [NeZero d] (hp : d.Prime) (hodd : Odd d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg hp hodd hρ₀ h₀ hψ hns

example {d : ℕ} [NeZero d] (hp : d.Prime) (hodd : Odd d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op d κ} (hX : Reach ρ₀ κ X) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : pureProj ψ ∉ pureStab d κ) {c : ℝ} (hc : 0 < c) :
    X ≠ (c : ℂ) • pureProj ψ :=
  hX.exact_not_distillable_of_wigner_nonneg hp hodd hρ₀ h₀ hψ hns hc

-- 8. Multi-qudit VFGE converse (`MultiQudit.lean`, odd primes `d ≥ 5`)
example {d : ℕ} [NeZero d] (hp : d.Prime) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab d κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  wigner_negative_not_distillable_prime_all hp h5

-- 9. Composite odd Wigner-positivity of pure bound states & exact squarefree dichotomies
--    (`CompositeOdd.lean`)
example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hodd : Odd d) {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hB : pureProj ψ ∈ boundSet d ι) (u : Lab d ι) :
    0 ≤ wigner (pureProj ψ) u :=
  wigner_nonneg_of_pureProj_mem_boundSet hodd hψ hB u

example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hodd : Odd d) (hnsq : ¬ Squarefree d) :
    ∃ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ pureProj ψ ∈ boundSet d ι ∧
      (∀ u : Lab d ι, 0 ≤ wigner (pureProj ψ) u) ∧ pureProj ψ ∉ pureStab d ι :=
  exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree hodd hnsq

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hodd : Odd d) (hsq : Squarefree d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree hodd hsq hψ

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hodd : Odd d) (hsq : Squarefree d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ boundSet d κ ↔ pureProj ψ ∈ pureStab d κ :=
  pureProj_mem_boundSet_iff_pureStab_of_squarefree hodd hsq hψ

example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hodd : Odd d) :
    (∀ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        (pureProj ψ ∈ pureStab d ι ↔ ∀ u : Lab d ι, 0 ≤ wigner (pureProj ψ) u)) ↔
      Squarefree d :=
  discrete_hudson_pureStab_iff_squarefree hodd

example {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hodd : Odd d) :
    (∀ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        (pureProj ψ ∈ boundSet d ι ↔ pureProj ψ ∈ pureStab d ι)) ↔
      Squarefree d :=
  pureProj_mem_boundSet_iff_pureStab_iff_squarefree hodd

example {d : ℕ} [NeZero d] (hodd : Odd d) (hsq : Squarefree d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree hodd hsq hρ₀ h₀ hψ hns

example {d : ℕ} [NeZero d] (hodd : Odd d) (hsq : Squarefree d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op d κ} (hX : Reach ρ₀ κ X) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : pureProj ψ ∉ pureStab d κ) {c : ℝ} (hc : 0 < c) :
    X ≠ (c : ℂ) • pureProj ψ :=
  hX.exact_not_distillable_of_wigner_nonneg_of_squarefree hodd hsq hρ₀ h₀ hψ hns hc

-- 10. Compactness of `pptOutputs` and full multi-qudit VFGE converse for every squarefree odd
-- `d ≥ 5`
example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ] :
    IsCompact (pptOutputs d κ) :=
  isCompact_pptOutputs

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hnot : pureProj ψ ∉ boundSet d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_of_pureProj_not_mem_boundSet hψ hnot

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hodd : Odd d) (hsq : Squarefree d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_mem_boundSet_of_squarefree hodd hsq hψ hns

example {d : ℕ} [NeZero d] (hodd : Odd d) (hsq : Squarefree d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab d κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  wigner_negative_not_distillable_squarefree_all hodd hsq h5

example {d : ℕ} [NeZero d] (hodd : Odd d) (hsq : Squarefree d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab d κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ :=
  wigner_negative_exact_not_distillable_squarefree_all hodd hsq h5

-- 11. All-odd-`d` pure-state characterization of `B_n^{(d)}` & all-odd-`d` Wigner-negative VFGE
--     converse (no primeness or squarefreeness hypothesis!)
example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) ↔
      ∃ G : Finset (Lab d κ), G.card = d ^ Fintype.card κ ∧
        ∀ v ∈ G, ∃ c : ℂ, weyl v *ᵥ ψ = c • ψ :=
  wigner_nonneg_iff_exists_lagrangian_stabilizers hodd hψ

example {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ boundSet d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  pureProj_mem_boundSet_iff_wigner_nonneg hodd hψ

example {d : ℕ} [NeZero d] (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → (∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  wigner_negative_not_distillable_of_wigner_neg_all hodd h5

example {d : ℕ} [NeZero d] (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
          (∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0) →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ :=
  wigner_negative_exact_not_distillable_of_wigner_neg_all hodd h5
