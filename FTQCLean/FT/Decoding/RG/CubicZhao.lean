/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicBarrier
import FTQCLean.Classical.EnergyBarrier.HGP3CSS

/-!
# The cubic code in the language of `EnergyBarrier`

The library's `EnergyBarrier.pauliBarrier HX HZ` (Zhao, arXiv:2506.19219, Definition 1) is the
energy barrier of the `Z` logical operators of a CSS code given by the supports of its checks.
Here the checks of the cubic code are given this way (`xChecks`, `zChecks`), the energies agree
with the syndromes `HZ` and `H` (`energy_xChecks`, `energy_zChecks`), the `Z` stabilizers `SZ`
are sums of `Z` checks (`isZStabilizer_of_mem`), and so the barrier of `cubic_barrier` bounds
`pauliBarrier` (`le_of_pauliBarrierLE`, `logb_lt_pauliBarrier`).

The computation behind the identification of the stabilizers is the pairing of an error with an
`X` generator: `∑ i, y i * stab n i = HZ y n` (`sum_mul_stab`).
-/

open Finset CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ} [NeZero L]

/-! ### The pairing with the `X` generators -/

theorem sum_mul_monomial (hL : 2 ≤ L) (y : V L → F2) (n : V L) {m : Fin 3 →₀ ℕ}
    (hm : ∀ j, m j ≤ 1) :
    ∑ v, y v * (MvPolynomial.monomial m (1 : ZMod 2) : B).coeff (rel n v) = y (n + toV m) := by
  have hrel : ∀ v : V L, m = rel n v ↔ v = n + toV m := fun v =>
    ⟨fun h => by rw [h, add_toV_rel], fun h => by
      rw [h]; exact (rel_add_toV fun j => by have := hm j; omega).symm⟩
  simp only [MvPolynomial.coeff_monomial, hrel, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem single_le_one (j : Fin 3) : ∀ t, (Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 := fun t => by
  rw [Finsupp.single_apply]; split_ifs <;> omega

theorem pair_le_one (i j : Fin 3) (h : i ≠ j) :
    ∀ t, (Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 := fun t => by
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- **The pairing of an error with an `X` generator is its `Z`-type syndrome.** -/
theorem sum_mul_stab (hL : 2 ≤ L) (y : Q L → F2) (n : V L) :
    ∑ i, y i * stab n i = HZ y n := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [stab, Y0, Y1]
  have hg : ∀ v : V L, g3.coeff (rel n v) =
      (MvPolynomial.monomial 0 (1 : ZMod 2) : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 : B).coeff (rel n v) := by
    intro v
    simp only [g3, XX_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rfl
  have hf : ∀ v : V L, f3.coeff (rel n v) =
      (MvPolynomial.monomial 0 (1 : ZMod 2) : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 0 1) 1 : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 1 1) 1 : B).coeff (rel n v) +
      (MvPolynomial.monomial (Finsupp.single 2 1) 1 : B).coeff (rel n v) := by
    intro v
    simp only [f3, X_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rfl
  simp only [hg, hf, mul_add, Finset.sum_add_distrib]
  have h0 : ∀ t, (0 : Fin 3 →₀ ℕ) t ≤ 1 := fun t => by simp
  rw [sum_mul_monomial hL _ n h0, sum_mul_monomial hL _ n (pair_le_one 0 1 (by decide)),
    sum_mul_monomial hL _ n (pair_le_one 1 2 (by decide)),
    sum_mul_monomial hL _ n (pair_le_one 0 2 (by decide)), sum_mul_monomial hL _ n h0,
    sum_mul_monomial hL _ n (single_le_one 0), sum_mul_monomial hL _ n (single_le_one 1),
    sum_mul_monomial hL _ n (single_le_one 2)]
  simp only [HZ, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, toV_add, ← ee_eq]
  have h0' : (toV 0 : V L) = 0 := by funext t; simp [toV]
  have e1 : (n + 1 - ee 0 : V L) = n + (ee 1 + ee 2) := by rw [one_eq]; abel
  have e2 : (n + 1 - ee 1 : V L) = n + (ee 0 + ee 2) := by rw [one_eq]; abel
  have e3 : (n + 1 - ee 2 : V L) = n + (ee 0 + ee 1) := by rw [one_eq]; abel
  simp only [h0', add_zero, e1, e2, e3, Fin.isValue]
  ring

omit [NeZero L] in
theorem mir_pi_single (i : Q L) : mir (Pi.single i (1 : F2)) = Pi.single (i.1.rev, -i.2) 1 := by
  funext k
  rw [mir_apply]
  simp only [Pi.single_apply, Prod.ext_iff]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← h1, Fin.rev_rev], by rw [← h2, neg_neg]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, Fin.rev_rev], by rw [h2, neg_neg]⟩

/-- The `Z` generator at `c`, as a vector: the qubits read by the check `c` of `H`. -/
noncomputable def col (c : V L) : Q L → F2 := fun i => H (Pi.single i 1) c

/-- **The mirror image of an `X` generator is a `Z` generator.** -/
theorem mir_stab (hL : 2 ≤ L) (n : V L) : mir (stab n) = col (-n) := by
  funext i
  have := sum_mul_stab hL (mir (Pi.single i 1)) n
  rw [HZ_eq, mir_mir, mir_pi_single] at this
  rw [col, ← this, mir_apply]
  rw [Finset.sum_eq_single (i.1.rev, -i.2)]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-! ### The checks as sets of qubits -/

/-- The `X` check at `n`: the qubits on which a `Z` error flips it. -/
noncomputable def xChecks (n : V L) : Finset (Q L) := univ.filter fun i => HZ (Pi.single i 1) n ≠ 0

/-- The `Z` check at `c`: the qubits on which an `X` error flips it. -/
noncomputable def zChecks (c : V L) : Finset (Q L) := univ.filter fun i => H (Pi.single i 1) c ≠ 0

/-- The indicator of a set of qubits. -/
noncomputable def indQ (T : Finset (Q L)) : Q L → F2 := ∑ i ∈ T, Pi.single i 1

omit [NeZero L] in
theorem indQ_apply (T : Finset (Q L)) (i : Q L) : indQ T i = if i ∈ T then 1 else 0 := by
  rw [indQ, Finset.sum_apply]
  simp [Pi.single_apply]

/-- The value of a linear map on the indicator of `T` counts the qubits of `T` it sees. -/
theorem map_indQ (M : (Q L → F2) →ₗ[F2] (V L → F2)) (T : Finset (Q L)) (c : V L) :
    (M (indQ T) c ≠ 0) ↔ Odd ((univ.filter fun i => M (Pi.single i 1) c ≠ 0) ∩ T).card := by
  have hval : ∀ i, M (Pi.single i 1) c = if M (Pi.single i 1) c ≠ 0 then 1 else 0 := fun i => by
    split_ifs with h
    · exact F2.eq_one_of_ne_zero h
    · simpa using h
  rw [indQ, map_sum, Finset.sum_apply]
  conv_lhs => rw [Finset.sum_congr rfl fun i _ => hval i]
  rw [Finset.sum_boole, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
  have : T.filter (fun i => M (Pi.single i 1) c ≠ 0) =
      (univ.filter fun i => M (Pi.single i 1) c ≠ 0) ∩ T := by
    ext i; simp [and_comm]
  rw [this]

theorem energy_xChecks (T : Finset (Q L)) :
    EnergyBarrier.energy xChecks T = (univ.filter fun n => HZ (indQ T) n ≠ 0).card := by
  unfold EnergyBarrier.energy
  congr 1
  ext n
  simp only [mem_filter, mem_univ, true_and]
  rw [map_indQ]
  rfl

theorem energy_zChecks (T : Finset (Q L)) :
    EnergyBarrier.energy zChecks T = (univ.filter fun c => H (indQ T) c ≠ 0).card := by
  unfold EnergyBarrier.energy
  congr 1
  ext n
  simp only [mem_filter, mem_univ, true_and]
  rw [map_indQ]
  rfl

theorem isCodeword_iff (T : Finset (Q L)) :
    EnergyBarrier.IsCodeword xChecks T ↔ HZ (indQ T) = 0 := by
  constructor
  · intro h
    funext n
    by_contra hn
    exact Nat.not_even_iff_odd.2 (((map_indQ HZ T n).1 hn)) (h n)
  · intro h n
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    exact ((map_indQ HZ T n).2 hn) (by rw [h]; rfl)

/-- **The `Z` stabilizers are sums of `Z` checks.** -/
theorem isZStabilizer_of_mem (hL : 2 ≤ L) {T : Finset (Q L)} (h : indQ T ∈ SZ) :
    EnergyBarrier.IsZStabilizer zChecks T := by
  classical
  have hle : (SZ : Submodule F2 (Q L → F2)) ≤ Submodule.span F2 (Set.range col) := by
    rw [SZ, S, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨-n, (mir_stab hL n).symm⟩
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 (hle h)
  refine ⟨univ.filter fun c => f c ≠ 0, fun q => ?_⟩
  have hq := congrFun hf q
  rw [indQ_apply, Finset.sum_apply] at hq
  have hval : ∀ c, (f c • col c) q =
      if c ∈ (univ.filter fun c => f c ≠ 0).filter fun c => q ∈ zChecks c then 1 else 0 := by
    intro c
    simp only [Pi.smul_apply, smul_eq_mul, col, mem_filter, mem_univ, true_and, zChecks]
    by_cases h1 : f c = 0
    · simp [h1]
    · rw [F2.eq_one_of_ne_zero h1, one_mul]
      by_cases h2 : H (Pi.single q 1) c = 0
      · simp [h2]
      · simp [F2.eq_one_of_ne_zero h2]
  simp only [hval] at hq
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hq
  split_ifs at hq with hT
  · simp only [hT, true_iff]
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rw [(ZMod.natCast_eq_zero_iff_even).2 hev] at hq
    exact zero_ne_one hq
  · simp only [hT, false_iff, Nat.not_odd_iff_even]
    exact (ZMod.natCast_eq_zero_iff_even).1 hq

/-! ### The barrier of `Z` logical operators -/

/-- **Zhao's energy barrier of the cubic code** (`EnergyBarrier.pauliBarrier`, arXiv:2506.19219,
Definition 1) satisfies the bound of `cubic_barrier`: every walk of Pauli errors from the identity
to a nontrivial `Z` logical operator passes through energy `P + 2` if
`27 · 20 ^ P + 4 ≤ L / 3 - 1`. -/
theorem le_of_pauliBarrierLE {P : ℕ} (hP : 27 * 20 ^ P + 4 ≤ L / 3 - 1) {e : ℕ}
    (h : EnergyBarrier.PauliBarrierLE (xChecks (L := L)) zChecks e) : P + 2 ≤ e := by
  classical
  have hL : 2 ≤ L := by have := Nat.one_le_pow P 20 (by norm_num); omega
  obtain ⟨p, N, hp0, hw, hN1, hcw, hns, hen⟩ := h
  have hstep : ∀ t < N, ∃ i, ∀ j, j ≠ i → indQ (p (t + 1)).1 j = indQ (p t).1 j ∧
      indQ (p (t + 1)).2 j = indQ (p t).2 j := by
    intro t ht
    obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.1 (hw t ht)
    refine ⟨i, fun j hj => ?_⟩
    have hjU : j ∉ symmDiff (p t).1 (p (t + 1)).1 ∪ symmDiff (p t).2 (p (t + 1)).2 :=
      fun hm => hj (mem_singleton.1 (hi hm))
    simp only [mem_union, Finset.mem_symmDiff, not_or, not_and, not_not] at hjU
    simp only [indQ_apply]
    constructor
    · by_cases h1 : j ∈ (p t).1
      · rw [ite_eq_left (hjU.1.1 h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hjU.1.2 h)), ite_eq_right h1]
    · by_cases h1 : j ∈ (p t).2
      · rw [ite_eq_left (hjU.2.1 h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hjU.2.2 h)), ite_eq_right h1]
  obtain ⟨t, ht, hc⟩ := cubic_barrier (x := fun t => indQ (p t).1) (z := fun t => indQ (p t).2)
    (T := N) (by simp [hp0, indQ]) (by simp [hp0, indQ]) hstep
    (by simp [hN1, indQ]) ((isCodeword_iff _).1 hcw)
    (Or.inr fun hm => hns (isZStabilizer_of_mem hL hm)) hP
  refine hc.trans (le_of_eq_of_le ?_ (hen t ht))
  simp only [energy, EnergyBarrier.pauliEnergy, energy_xChecks, energy_zChecks]
  ring

/-- **Zhao's energy barrier of the cubic code is more than `log₂₀ L - 1`**, for `L ≥ 100`, if some
nontrivial `Z` logical operator is reachable. -/
theorem logb_lt_pauliBarrier (hL : 100 ≤ L)
    (hne : ∃ e, EnergyBarrier.PauliBarrierLE (xChecks (L := L)) zChecks e) :
    Real.logb 20 L - 1 < EnergyBarrier.pauliBarrier (xChecks (L := L)) zChecks := by
  set P := Nat.log 20 (L / 100) with hPdef
  have h1 : 20 ^ P ≤ L / 100 := Nat.pow_log_le_self 20 (by omega)
  have h2 : L / 100 < 20 ^ (P + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hmem := Nat.sInf_mem (s := {e | EnergyBarrier.PauliBarrierLE (xChecks (L := L)) zChecks e})
    hne
  have hc : P + 2 ≤ EnergyBarrier.pauliBarrier (xChecks (L := L)) zChecks :=
    le_of_pauliBarrierLE (P := P) (by omega) hmem
  have h3 : L < 20 ^ (P + 3) := by
    rw [pow_add]
    omega
  have h4 : Real.logb 20 L < P + 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast (show 0 < L by omega))]
    rw [show ((P : ℝ) + 3) = ((P + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h3
  have h5 : ((P + 2 : ℕ) : ℝ) ≤ EnergyBarrier.pauliBarrier (xChecks (L := L)) zChecks := by
    exact_mod_cast hc
  push_cast at h5
  linarith

end Cubic

end RGDecoder
