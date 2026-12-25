/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.ExchangeAndRouting
import FTQCLean.FT.CompilingMultiQubit
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Mean fields from fresh ancillas under power-law couplings

**The model of Aharonov, Kitaev and Preskill** (arXiv:quant-ph/0510231v1, PRL 96, 050504
(2006); quotes from the arXiv HTML). Eq. (1): `H = H_S + H_B + H_SB`, "where H_S is the
time-dependent Hamiltonian of the system that realizes the ideal quantum circuit". Eq. (4):
`H_SB = ∑_<ij> H_ij`, "where the sum is over all pairs of system qubits; H_ij acts collectively
on the pair of qubits <ij> and on the bath". The norm is "the sup operator norm". Their threshold
holds "provided that for each qubit i and at each time" (eq. (5))
`∑_j ‖H_ij‖ t_0 < η_0`, and with eq. (6), `‖H_ij‖ < δ/|i−j|^z`, "the sum in eq. (5) converges in
the limit of an infinite D-dimensional system provided that z>D". Nothing is said for `z ≤ D`.

**In AKP's literal class the question is trivial.** `H_ij = J_ij X_i ⊗ 1` is admissible, and these
terms add up to a one-body field `(∑_j J_ij) X_i`, unbounded for `z ≤ D`. This is folklore,
implicit in (5); see also Fellous-Asiani et al., arXiv:2007.01966.

**This file: genuinely two-body couplings.** Here every term is `J_ij σ_i ⊗ P_j`, with `σ_i` and
`P_j` traceless Hermitian involutions on the two qubits, no one-body part and no bath. The field
must then come from the other qubits. Fault-tolerant schemes keep fresh ancillas in known pure
states (Preskill, arXiv:1207.6131: "'pretty good' fresh ancillas can be prepared at any time").
For an ancilla in `|a_j⟩`, `P_j = 2|a_j⟩⟨a_j| − 1` fixes its state, and the sum over many ancillas
acts on the data as a coherent field.

* `exp_twoBody_mulVec`: on every vector fixed by all `P_j`, `exp(c ∑_{ij} J_ij σ_i P_j)` acts as
  the one-body `exp(c ∑_i h_i σ_i)`, with `h_i = ∑_j J_ij`. The ancillas are untouched.
* `log_le_sum_couplings`: if every shell at sup-norm distance `1 ≤ k ≤ R` around `i` contains at
  least `ρ k^{D−1}` ancillas (a fraction `ρ` of a lattice shell, which has at least `k^{D−1}`
  sites), then for `z ≤ D` the available coupling is `∑_j δ d_ij^{−z} ≥ δ ρ log (R + 1)`.
* `exists_meanField_rotation` (**new**): for `z ≤ D`, any `δ > 0` and any angle `θ ≥ 0`, if
  `θ ≤ t_0 δ ρ log (R + 1)`, i.e. `R ≥ exp(θ / (t_0 δ ρ)) − 1`, there are couplings
  `0 ≤ J_ij` with `‖J_ij σ_i ⊗ P_j‖ ≤ δ d_ij^{−z}` such that the evolution over one step of length
  `t_0` rotates every data qubit `i ∈ S` by exactly `exp(−iθ σ_i)` on every state in which the
  ancillas are in their states. At `θ = π/2` this is `(−i)^{|S|} ∏ σ_i`
  (`exp_pi_div_two_onSite`), a logical Pauli whenever `⊗_{i∈S} σ_i` is one.

**What it shows, and what not.** The condition `z > D` cannot be dropped in AKP's worst-case
class even if one-body terms are excluded. The system size enters only through `R`: the balls of
radius `R ≈ exp(θ/(t_0 δ ρ))` around the data must lie inside the system. For `z < D` a radius
polynomial in `1/(δρ t_0)` suffices; that sharper bound is not formalized. It is **not** a no-go
for fault tolerance with `z ≤ D` in general:

* it uses noise chosen after the circuit (the adversary knows the ancilla states and a logical
  support);
* it does not cover noise fixed in advance, or noise without coherent mean fields;
* it needs the data of `S` and the ancillas to be idle during the step (other qubits may evolve
  under any Hamiltonian commuting with the construction);
* it covers pure ancilla states only.
-/

open NormedSpace Matrix

namespace LongRangeMeanField

section Abstract

open scoped Matrix.Norms.L2Operator

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- If `M` kills `w`, then `exp M` fixes `w`. -/
theorem exp_mulVec_of_mulVec_eq_zero {M : Matrix N N ℂ} {w : N → ℂ} (h : M *ᵥ w = 0) :
    exp M *ᵥ w = w := by
  have hs := exp_series_hasSum_exp' (𝕂 := ℂ) M
  let L : Matrix N N ℂ →L[ℂ] (N → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X *ᵥ w
        map_add' := fun X Y => Matrix.add_mulVec X Y w
        map_smul' := fun c X => Matrix.smul_mulVec c X w }
  have hL := hs.map L L.continuous
  have hterm : ∀ n, L ((n.factorial⁻¹ : ℂ) • M ^ n) = if n = 0 then w else 0 := by
    intro n
    change ((n.factorial⁻¹ : ℂ) • M ^ n) *ᵥ w = _
    rcases n with _ | n
    · simp
    · rw [Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, smul_zero]
      simp
  simp only [Function.comp_def, hterm] at hL
  exact hL.unique (hasSum_ite_eq 0 w)

variable {ι κ : Type*}

/-- **The exact mean field.** Let `A i` (`i ∈ s`) commute with each other and with every `B j`
(`j ∈ t`), and let `w` be fixed by every `B j`. Then the evolution under
`H = ∑ᵢ ∑ⱼ J i j • (A i * B j)` acts on `w` as the evolution under the one-body field
`∑ᵢ hᵢ • A i`, with `hᵢ = ∑ⱼ J i j`. -/
theorem exp_twoBody_mulVec (s : Finset ι) (t : Finset κ) (A : ι → Matrix N N ℂ)
    (B : κ → Matrix N N ℂ) (J : ι → κ → ℝ)
    (hAA : ∀ i ∈ s, ∀ i' ∈ s, Commute (A i) (A i'))
    (hAB : ∀ i ∈ s, ∀ j ∈ t, Commute (A i) (B j))
    {w : N → ℂ} (hw : ∀ j ∈ t, B j *ᵥ w = w) (c : ℂ) :
    exp (c • ∑ i ∈ s, ∑ j ∈ t, (J i j : ℂ) • (A i * B j)) *ᵥ w =
      exp (c • ∑ i ∈ s, (∑ j ∈ t, (J i j : ℂ)) • A i) *ᵥ w := by
  set F := ∑ i ∈ s, (∑ j ∈ t, (J i j : ℂ)) • A i
  set R := ∑ i ∈ s, ∑ j ∈ t, (J i j : ℂ) • (A i * (B j - 1))
  have hsplit : ∑ i ∈ s, ∑ j ∈ t, (J i j : ℂ) • (A i * B j) = F + R := by
    simp only [F, R, Finset.sum_smul, ← Finset.sum_add_distrib, mul_sub, mul_one, smul_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by abel
  have hcomm : Commute F R := by
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun i' hi' => ?_
    refine Commute.smul_left (Commute.sum_right _ _ _ fun j hj => ?_) _
    refine Commute.smul_right ?_ _
    exact (hAA i hi i' hi').mul_right ((hAB i hi j hj).sub_right (Commute.one_right _))
  have hR : R *ᵥ w = 0 := by
    simp only [R, Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    rw [hw j hj, sub_self, Matrix.mulVec_zero, smul_zero]
  rw [hsplit, smul_add, Matrix.exp_add_of_commute _ _ ((hcomm.smul_left c).smul_right c),
    ← Matrix.mulVec_mulVec, exp_mulVec_of_mulVec_eq_zero (M := c • R)
      (by rw [Matrix.smul_mulVec, hR, smul_zero])]

/-- A uniform field `θ • ∑ᵢ A i` of commuting involutions acts at `θ = π/2` as
`(-i)^{|s|} ∏ᵢ A i`, ordered along any list of the elements of `s`. -/
theorem exp_pi_div_two (l : List ι) (hl : l.Nodup) (A : ι → Matrix N N ℂ)
    (hA : ∀ i ∈ l, A i * A i = 1) (hAA : ∀ i ∈ l, ∀ i' ∈ l, Commute (A i) (A i')) :
    exp ((-(Complex.I * (Real.pi / 2 : ℝ))) • (l.map A).sum) =
      (-Complex.I) ^ l.length • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : Commute (A a) (l.map A).sum :=
      Commute.list_sum_right _ _ fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hAA a (by simp) i (by simp [hi])
    rw [List.map_cons, List.sum_cons, smul_add,
      Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _),
      ih (List.nodup_cons.mp hl).2 (fun i hi => hA i (by simp [hi]))
        (fun i hi i' hi' => hAA i (by simp [hi]) i' (by simp [hi'])),
      ExchangeUniversality.exp_neg_I_mul_smul_of_mul_self_eq_one (hA a (by simp)),
      Real.cos_pi_div_two,
      Real.sin_pi_div_two, List.prod_cons, List.length_cons, pow_succ]
    simp only [Complex.ofReal_zero, zero_smul, zero_sub, Complex.ofReal_one, mul_one,
      neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← neg_smul]
    congr 1
    ring

end Abstract

section Qubits

open scoped Matrix.Norms.L2Operator

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem onSite_commute {i j : Q} (hij : i ≠ j) (K L : Matrix F2 F2 ℂ) :
    Commute (Qubit.onSite i K) (Qubit.onSite j L) := by
  unfold Commute SemiconjBy Qubit.onSite
  rw [Matrix.piKron_mul, Matrix.piKron_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- A Hermitian involution has operator norm at most `1`. -/
theorem norm_le_one_of_involution {K : Matrix F2 F2 ℂ} (hH : K.IsHermitian) (hK : K * K = 1) :
    ‖K‖ ≤ 1 := by
  have hu : K ∈ unitary (Matrix F2 F2 ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hH.eq, hK]; exact ⟨rfl, rfl⟩
  rw [CStarRing.norm_of_mem_unitary hu]

/-- **A genuinely two-body term** `J • (K on i) (L on j)`, with `K`, `L` traceless Hermitian
involutions, has norm at most `|J|`. -/
theorem norm_twoBody_le (i j : Q) {K L : Matrix F2 F2 ℂ} (hK : K.IsHermitian) (hK2 : K * K = 1)
    (hL : L.IsHermitian) (hL2 : L * L = 1) (J : ℝ) :
    ‖(J : ℂ) • (Qubit.onSite i K * Qubit.onSite j L)‖ ≤ |J| := by
  calc ‖(J : ℂ) • (Qubit.onSite i K * Qubit.onSite j L)‖
      ≤ ‖(J : ℂ)‖ * (‖Qubit.onSite i K‖ * ‖Qubit.onSite j L‖) :=
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |J| * (1 * 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        gcongr
        · exact (CompilingMultiQubit.norm_onSite_le i K).trans (norm_le_one_of_involution hK hK2)
        · exact (CompilingMultiQubit.norm_onSite_le j L).trans (norm_le_one_of_involution hL hL2)
    _ = |J| := by ring

/-! ### Distances on `ℤ^D` and the divergent sum -/

variable {D : ℕ}

/-- The sup-norm distance of the sites of two qubits. -/
def dist (pos : Q → (Fin D → ℤ)) (i j : Q) : ℕ :=
  Finset.univ.sup fun c => (pos i c - pos j c).natAbs

/-- **A lattice shell is large**: the sites of `ℤ^{D'+1}` at sup-norm distance exactly `k ≥ 1`
from the origin number at least `k^{D'}`. So a fraction `ρ` of every shell is at least
`ρ k^{D-1}` sites, the hypothesis of `log_le_sum_couplings`. -/
theorem pow_le_card_shell (D' k : ℕ) (hk : 1 ≤ k) :
    k ^ D' ≤ ((Fintype.piFinset fun _ : Fin (D' + 1) => Finset.Icc (-(k : ℤ)) k).filter
      fun x => Finset.univ.sup (fun c => (x c).natAbs) = k).card := by
  let f : (Fin D' → Fin k) → (Fin (D' + 1) → ℤ) := fun y => Fin.cons (k : ℤ) fun m => (y m : ℤ)
  have hf : Function.Injective f := by
    intro y y' h
    funext m
    have := congrFun h m.succ
    simp only [f, Fin.cons_succ] at this
    exact Fin.ext (by exact_mod_cast this)
  calc k ^ D' = (Finset.univ : Finset (Fin D' → Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ _ := Finset.card_le_card fun x hx => by
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        have hy : ∀ m, ((y m : ℕ) : ℤ).natAbs < k := fun m => by simp
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => ?_, ?_⟩
        · refine Fin.cases ?_ (fun m => ?_) c
          · simp [f]
          · simp only [f, Fin.cons_succ, Finset.mem_Icc]; constructor <;> omega
        · refine le_antisymm (Finset.sup_le fun c _ => ?_) ?_
          · refine Fin.cases ?_ (fun m => ?_) c
            · simp [f]
            · simp only [f, Fin.cons_succ]; exact (hy m).le
          · exact le_trans (by simp [f]) (Finset.le_sup (f := fun c => (f y c).natAbs)
              (Finset.mem_univ 0))

omit [Fintype Q] [DecidableEq Q] in
/-- **The sum of the couplings diverges for `z ≤ D`.** If, around `i`, at least `ρ k^{D-1}`
qubits of `A` lie at distance exactly `k` for every `1 ≤ k ≤ R`, then
`∑ δ d^{-z} ≥ δ ρ log (R + 1)` over those qubits. -/
theorem log_le_sum_couplings (pos : Q → (Fin D → ℤ)) (i : Q) (A : Finset Q) (R : ℕ)
    {δ ρ z : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hz : z ≤ D)
    (hdens : ∀ k ∈ Finset.Icc 1 R,
      ρ * (k : ℝ) ^ ((D : ℝ) - 1) ≤ ((A.filter fun j => dist pos i j = k).card : ℝ)) :
    δ * ρ * Real.log (R + 1) ≤
      ∑ j ∈ A.filter (fun j => 1 ≤ dist pos i j ∧ dist pos i j ≤ R),
        δ * ((dist pos i j : ℝ) ^ (-z)) := by
  have hfib : ∑ j ∈ A.filter (fun j => 1 ≤ dist pos i j ∧ dist pos i j ≤ R),
      δ * ((dist pos i j : ℝ) ^ (-z)) =
      ∑ k ∈ Finset.Icc 1 R, ((A.filter fun j => dist pos i j = k).card : ℝ) *
        (δ * (k : ℝ) ^ (-z)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => dist pos i j) (t := Finset.Icc 1 R)
      (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.filter_filter]
    have hk' := Finset.mem_Icc.mp hk
    rw [show (A.filter fun j => (1 ≤ dist pos i j ∧ dist pos i j ≤ R) ∧ dist pos i j = k) =
        A.filter fun j => dist pos i j = k from Finset.filter_congr fun j _ => by
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨⟨h ▸ hk'.1, h ▸ hk'.2⟩, h⟩]
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hfib]
  have hterm : ∀ k ∈ Finset.Icc 1 R, δ * ρ * (k : ℝ)⁻¹ ≤
      ((A.filter fun j => dist pos i j = k).card : ℝ) * (δ * (k : ℝ) ^ (-z)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by linarith
    have hpow : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ ((D : ℝ) - 1) * (k : ℝ) ^ (-z) := by
      rw [← Real.rpow_add hkpos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    calc δ * ρ * (k : ℝ)⁻¹ ≤ δ * ρ * ((k : ℝ) ^ ((D : ℝ) - 1) * (k : ℝ) ^ (-z)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hδ hρ)
      _ = (ρ * (k : ℝ) ^ ((D : ℝ) - 1)) * (δ * (k : ℝ) ^ (-z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdens k hk)
          (mul_nonneg hδ (Real.rpow_nonneg hkpos.le _))
  calc δ * ρ * Real.log (R + 1)
      ≤ δ * ρ * ∑ k ∈ Finset.Icc 1 R, (k : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ hρ)
        have h := log_add_one_le_harmonic R
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        simpa using h
    _ = ∑ k ∈ Finset.Icc 1 R, δ * ρ * (k : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- The ancillas of `A` that couple to `i`: those at distance between `1` and `R`. -/
def near (pos : Q → (Fin D → ℤ)) (A : Finset Q) (R : ℕ) (i : Q) : Finset Q :=
  A.filter fun j => 1 ≤ dist pos i j ∧ dist pos i j ≤ R

/-- The total available coupling of `i` to its ancillas. -/
noncomputable def avail (pos : Q → (Fin D → ℤ)) (A : Finset Q) (R : ℕ) (δ z : ℝ) (i : Q) : ℝ :=
  ∑ j ∈ near pos A R i, δ * ((dist pos i j : ℝ) ^ (-z))

/-- The couplings of the construction: the available ones, scaled so that the field on every
`i ∈ S` is `θ / t₀`. -/
noncomputable def coupling (pos : Q → (Fin D → ℤ)) (S A : Finset Q) (R : ℕ) (δ z t₀ θ : ℝ)
    (i j : Q) : ℝ :=
  if i ∈ S ∧ j ∈ near pos A R i then
    θ / (t₀ * avail pos A R δ z i) * (δ * ((dist pos i j : ℝ) ^ (-z)))
  else 0

omit [Fintype Q] in
theorem sum_coupling (pos : Q → (Fin D → ℤ)) {S A : Finset Q} {R : ℕ} {δ z t₀ θ : ℝ}
    (ht₀ : 0 < t₀) {i : Q} (hi : i ∈ S) (hav : 0 < avail pos A R δ z i) :
    ∑ j ∈ A, coupling pos S A R δ z t₀ θ i j = θ / t₀ := by
  have hsub : near pos A R i ⊆ A := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub fun j _ hj => by simp [coupling, hj]]
  rw [Finset.sum_congr rfl (g := fun j => θ / (t₀ * avail pos A R δ z i) *
      (δ * ((dist pos i j : ℝ) ^ (-z)))) fun j hj => by simp [coupling, hi, hj],
    ← Finset.mul_sum]
  change θ / (t₀ * avail pos A R δ z i) * avail pos A R δ z i = θ / t₀
  field_simp

omit [Fintype Q] in
theorem coupling_le (pos : Q → (Fin D → ℤ)) {S A : Finset Q} {R : ℕ} {δ z t₀ θ : ℝ}
    (hδ : 0 ≤ δ) (ht₀ : 0 < t₀) (hθ : 0 ≤ θ) (i j : Q)
    (hav : θ ≤ t₀ * avail pos A R δ z i) :
    0 ≤ coupling pos S A R δ z t₀ θ i j ∧
      (coupling pos S A R δ z t₀ θ i j ≠ 0 →
        i ∈ S ∧ j ∈ A ∧ 1 ≤ dist pos i j ∧
          coupling pos S A R δ z t₀ θ i j ≤ δ * ((dist pos i j : ℝ) ^ (-z))) := by
  unfold coupling
  split_ifs with h
  · have hw : 0 ≤ δ * ((dist pos i j : ℝ) ^ (-z)) := mul_nonneg hδ (Real.rpow_nonneg (by simp) _)
    have hf : θ / (t₀ * avail pos A R δ z i) ≤ 1 := div_le_one_of_le₀ hav (by
      have : 0 ≤ avail pos A R δ z i := Finset.sum_nonneg fun j _ =>
        mul_nonneg hδ (Real.rpow_nonneg (by simp) _)
      positivity)
    refine ⟨mul_nonneg (div_nonneg hθ (by
      have : 0 ≤ avail pos A R δ z i := Finset.sum_nonneg fun j _ =>
        mul_nonneg hδ (Real.rpow_nonneg (by simp) _)
      positivity)) hw, fun _ => ⟨h.1, (Finset.mem_filter.mp h.2).1,
        (Finset.mem_filter.mp h.2).2.1, ?_⟩⟩
    calc _ ≤ 1 * (δ * ((dist pos i j : ℝ) ^ (-z))) := mul_le_mul_of_nonneg_right hf hw
      _ = _ := one_mul _
  · exact ⟨le_rfl, fun h' => absurd rfl h'⟩

/-- The Hamiltonian of the construction: `H = ∑_{i ∈ S} ∑_{j ∈ A} J_{ij} σ_i ⊗ P_j`. -/
noncomputable def meanFieldHam (S A : Finset Q) (J : Q → Q → ℝ) (σ P : Q → Matrix F2 F2 ℂ) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  ∑ i ∈ S, ∑ j ∈ A, (J i j : ℂ) • (Qubit.onSite i (σ i) * Qubit.onSite j (P j))

/-- **Genuinely two-body couplings of power-law strength rotate the data by any prescribed
angle, exactly** (new). See the module docstring for the model and its relation to AKP. -/
theorem exists_meanField_rotation (pos : Q → (Fin D → ℤ)) {S A : Finset Q}
    (hSA : Disjoint S A) (σ P : Q → Matrix F2 F2 ℂ)
    (hσ : ∀ i, (σ i).IsHermitian ∧ σ i * σ i = 1) (hP : ∀ j, (P j).IsHermitian ∧ P j * P j = 1)
    {δ ρ z t₀ θ : ℝ} {R : ℕ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hz : z ≤ D) (ht₀ : 0 < t₀)
    (hθ : 0 ≤ θ)
    (hdens : ∀ i ∈ S, ∀ k ∈ Finset.Icc 1 R,
      ρ * (k : ℝ) ^ ((D : ℝ) - 1) ≤ ((A.filter fun j => dist pos i j = k).card : ℝ))
    (hR : θ ≤ t₀ * δ * ρ * Real.log (R + 1)) :
    ∃ J : Q → Q → ℝ,
      (∀ i j, 0 ≤ J i j ∧ (J i j ≠ 0 → i ∈ S ∧ j ∈ A ∧ 1 ≤ dist pos i j ∧
        ‖(J i j : ℂ) • (Qubit.onSite i (σ i) * Qubit.onSite j (P j))‖ ≤
          δ * ((dist pos i j : ℝ) ^ (-z)))) ∧
      ∀ w : (Q → F2) → ℂ, (∀ j ∈ A, Qubit.onSite j (P j) *ᵥ w = w) →
        exp ((-(Complex.I * t₀)) • meanFieldHam S A J σ P) *ᵥ w =
          exp ((-(Complex.I * θ)) • ∑ i ∈ S, Qubit.onSite i (σ i)) *ᵥ w := by
  have hav : ∀ i ∈ S, θ ≤ t₀ * avail pos A R δ z i := by
    intro i hi
    calc θ ≤ t₀ * (δ * ρ * Real.log (R + 1)) := by linarith
      _ ≤ t₀ * avail pos A R δ z i :=
        mul_le_mul_of_nonneg_left (log_le_sum_couplings pos i A R hδ.le hρ hz (hdens i hi))
          ht₀.le
  refine ⟨coupling pos S A R δ z t₀ θ, fun i j => ?_, fun w hw => ?_⟩
  · by_cases hi : i ∈ S
    · obtain ⟨h0, h1⟩ := coupling_le pos (S := S) hδ.le ht₀ hθ i j (hav i hi)
      refine ⟨h0, fun hne => ?_⟩
      obtain ⟨a, b, c, d⟩ := h1 hne
      refine ⟨a, b, c, (norm_twoBody_le i j (hσ i).1 (hσ i).2 (hP j).1 (hP j).2 _).trans ?_⟩
      rwa [abs_of_nonneg h0]
    · have : coupling pos S A R δ z t₀ θ i j = 0 := by simp [coupling, hi]
      exact ⟨this.ge, fun h => absurd this h⟩
  · rw [meanFieldHam, exp_twoBody_mulVec S A _ _ _
      (fun i hi i' hi' => by
        by_cases h : i = i'
        · subst h; exact Commute.refl _
        · exact onSite_commute h _ _)
      (fun i hi j hj => onSite_commute (fun e : i = j =>
        Finset.disjoint_left.mp hSA hi (e ▸ hj)) _ _) hw]
    congr 2
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hav0 : avail pos A R δ z i = 0
    · have hθ0 : θ = 0 := le_antisymm (by simpa [hav0] using hav i hi) hθ
      subst hθ0
      have : ∀ j, coupling pos S A R δ z t₀ 0 i j = 0 := fun j => by simp [coupling]
      simp [this]
    · have hpos : 0 < avail pos A R δ z i := lt_of_le_of_ne (Finset.sum_nonneg fun j _ =>
        mul_nonneg hδ.le (Real.rpow_nonneg (by simp) _)) (Ne.symm hav0)
      have hsum := sum_coupling pos (S := S) (θ := θ) ht₀ hi hpos
      rw [smul_smul, ← Complex.ofReal_sum, hsum]
      congr 1
      push_cast
      field_simp

/-- **The logical Pauli, exactly.** At `θ = π/2` the rotation of `exists_meanField_rotation` is
`(-i)^{|S|} ∏_{i ∈ S} σ_i`, a logical Pauli up to a global phase when `⊗_{i∈S} σ_i` is one. -/
theorem exp_pi_div_two_onSite (S : Finset Q) (σ : Q → Matrix F2 F2 ℂ)
    (hσ : ∀ i, σ i * σ i = 1) :
    exp ((-(Complex.I * (Real.pi / 2 : ℝ))) • ∑ i ∈ S, Qubit.onSite i (σ i)) =
      (-Complex.I) ^ S.card • (S.toList.map fun i => Qubit.onSite i (σ i)).prod := by
  rw [← Finset.sum_map_toList, ← Finset.length_toList]
  refine exp_pi_div_two S.toList (Finset.nodup_toList S) _ (fun i _ => ?_) (fun i _ i' _ => ?_)
  · rw [Qubit.onSite_mul, hσ, Qubit.onSite_one]
  · by_cases h : i = i'
    · subst h; exact Commute.refl _
    · exact onSite_commute h _ _

end Qubits

end LongRangeMeanField
