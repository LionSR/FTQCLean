/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoolingReuse
import FTQCLean.Clifford.HierarchyLevels

/-!
# Reusing used qubits by waiting, without randomization: the correlation costs a union bound

Gottesman's Section 15.4.3 (p. 294): "The used ancillas will contain a lot of entropy, so we let
them sit for a while. They eventually relax back to the ground state, making them once more
suitable for use." `FTQCLean.FT.Tower.CoolingReuse` adds a random Pauli before the waiting, which
makes the reused qubit an exactly independent stochastic preparation error. This file analyses
the literal protocol without it, after a dephasing of the used qubit (an unrecorded `Z`
measurement, `RCool.deph`; it is redundant when the qubit was just measured in `Z`,
`RCool.deph_measZ_conj`), and shows what the correlation of a used qubit costs.

**Measuring and waiting** (`RCool.mwMap`): in place of a preparation of `q`, dephase `q`, wait `k`
steps of untwirled generalized amplitude damping (`RCool.coolMap`), apply a Hadamard gate for
`|+⟩`, and the Pauli fault of the location. On a qubit with a definite bit `e`, waiting gives the
thermal state with weight `1 - (1 - γ) ^ k` and keeps `|e⟩⟨e|` with weight `(1 - γ) ^ k`
(`RCool.coolMap_single`), so `mwMap = (1 - (1 - γ) ^ k) thMap + (1 - γ) ^ k keepMap`
(`RCool.mwMap_eq`): the preparation of `B` with a flip of probability `1 - η` (`RCool.thMap`), or
the used qubit kept as the computation left it (`RCool.keepMap`), whose bit is correlated with
the rest of the computation and with the record — not a Pauli fault chosen independently of the
quantum state, so not an adversarial local stochastic fault of the library's noise model.

## Main statements

* `RCool.mwRec_eq`: the record distribution of the circuit whose every preparation measures and
  waits is the mixture, over independent coins at the preparations (`true` with probability
  `(1 - γ) ^ k`), of the circuits with the kept qubits at the coins `true`
  (`RCool.coinRec`); `RCool.coinRec_zero`: without kept qubits it is `B` with independent flips
  of probability `1 - η`; `RCool.isProbDist_coinRec`: every branch is a probability distribution
  (positivity, `RCool.evo_posSemidef`, and trace preservation, `RCool.sum_evo_reTr`).
* `RCool.statDist_mwOut_le` (**the union bound**): the outcome distribution is within
  `|L| (1 - γ) ^ k` of that with stochastic preparation errors of rate `1 - η`
  (`RCool.sum_bad_le`).
* `RCool.towerS_mw_statDist_le`, `RCool.towerS_mw_threshold`: on the Clifford tower, the
  distance to the ideal distribution is at most `T p_th ((p + (1 - η)) / p_th) ^ (2 ^ l) +
  |L_l| (1 - γ) ^ k`; for amplitude damping and `p < p_th`, every accuracy is reached at every
  high enough level `l` with a waiting time `k` depending on `l` (logarithmic in `|L_l|`), while
  with the random Pauli (`RCool.towerS_reuse_threshold`) one waiting time serves all levels.

## Restrictions

* The used qubit is dephased (an unrecorded `Z` measurement, or a `Z` measurement just before).
  Without any dephasing, the coherences of the used qubit survive the waiting with weight
  `√(1 - γ) ^ k` (`WaitingAncillas.IsDamping.pow_eq`) and the bound would be in diamond norm
  (`WaitingAncillas.diamondNorm_sem_wait_sub_le`, on abstract circuits); that is not done on the
  tower.
* Whether the kept qubits could be treated as local faults (an adaptive local stochastic noise
  model, whose faults may depend on the quantum branch) is not addressed: the threshold machinery
  of the library takes the faults independent of the branch.
* As in `FTQCLean.FT.Tower.CoolingReuse`: Pauli noise on the locations, no untwirled damping
  during the gates, waiting as one location of a sequential program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294-295; Theorem 14.7.
-/

open Matrix Finset

open scoped ComplexOrder

namespace RCool

open CSSTower HTower STower QCoh NonUnital WaitingAncillas

/-! ### A qubit with a definite bit, replaced -/

section Rep1

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The qubit `q` set to `e` and replaced by `σ`**: `σ ⊗ ⟨e|_q S |e⟩_q`. -/
noncomputable def rep1 (q : Q) (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) : RM Q :=
  Matrix.of fun x y => σ (x q) (y q) * S (Function.update x q e) (Function.update y q e)

theorem rep1_apply (q : Q) (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) (x y : Q → F2) :
    rep1 q σ e S x y = σ (x q) (y q) * S (Function.update x q e) (Function.update y q e) := rfl

theorem rep_eq_sum_rep1 (q : Q) (σ : Matrix F2 F2 ℂ) (S : RM Q) :
    rep q σ S = ∑ e, rep1 q σ e S := by
  ext x y
  simp [rep_apply, rep1_apply, Matrix.sum_apply, Finset.mul_sum]

theorem rep1_add_left (q : Q) (σ τ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) :
    rep1 q (σ + τ) e S = rep1 q σ e S + rep1 q τ e S := by
  ext x y
  simp only [rep1_apply, Matrix.add_apply, add_mul]

theorem rep1_smul_left (q : Q) (c : ℂ) (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) :
    rep1 q (c • σ) e S = c • rep1 q σ e S := by
  ext x y
  simp only [rep1_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- An operator on `q` conjugating `rep1` acts on the one-qubit operator only. -/
theorem local_conj_rep1 {q : Q} {A B : RM Q} (hA : IsLocalMat {q} A) (hB : IsLocalMat {q} B)
    (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) :
    A * rep1 q σ e S * Bᴴ = rep1 q (loc1 q A * σ * (loc1 q B)ᴴ) e S := by
  ext x y
  rw [local_conj_apply hA hB, rep1_apply]
  simp only [rep1_apply, Function.update_self, Function.update_idem, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- A one-qubit map on `q` acts on `rep1` through the one-qubit operator. -/
theorem onSite_rep1 (q : Q) (Φ : Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ) (σ : Matrix F2 F2 ℂ)
    (e : F2) (S : RM Q) : WaitingAncillas.onSite q Φ (rep1 q σ e S) = rep1 q (Φ σ) e S := by
  ext x' y'
  have hK : ∀ x y : Q → F2, Matrix.piKronecker (fun i => (Function.update (fun _ => LinearMap.id) q
      Φ :
      ∀ _ : Q, Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ) i (Matrix.single (x i) (y i) 1)) x' y' =
      Φ (Matrix.single (x q) (y q) 1) (x' q) (y' q) *
        ∏ j ∈ ({q} : Finset Q)ᶜ, Matrix.single (x j) (y j) (1 : ℂ) (x' j) (y' j) := by
    intro x y
    rw [Matrix.piKronecker_apply, Fintype.prod_eq_mul_prod_compl q]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (by simpa using hj)]
      rfl
  have hz : ∀ x y : Q → F2, (∃ j, j ≠ q ∧ (x j ≠ x' j ∨ y j ≠ y' j)) →
      ∏ j ∈ ({q} : Finset Q)ᶜ, Matrix.single (x j) (y j) (1 : ℂ) (x' j) (y' j) = 0 := by
    rintro x y ⟨j, hj, hne⟩
    refine Finset.prod_eq_zero (by simpa using hj) (Matrix.single_apply_of_ne _ _ _ _ _ ?_)
    tauto
  have h1 : ∀ a b : F2, ∏ j ∈ ({q} : Finset Q)ᶜ, Matrix.single (Function.update x' q a j)
      (Function.update y' q b j) (1 : ℂ) (x' j) (y' j) = 1 := by
    intro a b
    refine Finset.prod_eq_one fun j hj => ?_
    have hjq : j ≠ q := by simpa using hj
    rw [Function.update_of_ne hjq, Function.update_of_ne hjq]
    exact Matrix.single_apply_same _ _ _
  change (∑ x, ∑ y, rep1 q σ e S x y • Matrix.piKronecker fun i => (Function.update
    (fun _ => LinearMap.id) q Φ : ∀ _ : Q, Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ) i
      (Matrix.single (x i) (y i) 1)) x' y' = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hK]
  rw [sum_update_eq x' q _ fun x hx => Finset.sum_eq_zero fun y _ => by
    obtain ⟨j, hj, hne⟩ := hx
    rw [hz x y ⟨j, hj, Or.inl hne⟩, mul_zero, mul_zero]]
  refine (Finset.sum_congr rfl fun a _ => sum_update_eq y' q _ fun y hy => ?_).trans ?_
  · obtain ⟨j, hj, hne⟩ := hy
    rw [hz _ y ⟨j, hj, Or.inr hne⟩, mul_zero, mul_zero]
  simp only [h1, mul_one, rep1_apply, Function.update_self, Function.update_idem]
  have hσ : σ = ∑ a : F2, ∑ b : F2, σ a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hΦ : Φ σ (x' q) (y' q) =
      ∑ a : F2, ∑ b : F2, σ a b * Φ (Matrix.single a b 1) (x' q) (y' q) := by
    conv_lhs => rw [hσ]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hΦ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **An unrecorded measurement of `Z` on `q`** (complete dephasing of `q`). -/
noncomputable def deph (q : Q) (S : RM Q) : RM Q :=
  ∑ c : Bool, Pauli.measProj (Pauli.Z q) (bf c) * S * (Pauli.measProj (Pauli.Z q) (bf c))ᴴ

theorem measZ_conj (q : Q) (c : F2) (S : RM Q) :
    Pauli.measProj (Pauli.Z q) c * S * (Pauli.measProj (Pauli.Z q) c)ᴴ =
      rep1 q (Matrix.single c c 1) c S := by
  ext x y
  rw [local_conj_apply (isLocalMat_measProjZ q c) (isLocalMat_measProjZ q c), rep1_apply,
    loc1_measProjZ]
  have hP : ∀ i a : F2, ((1 / 2 : ℂ) • (1 + sg c • pm1 0 1)) i a =
      if i = c ∧ a = c then 1 else 0 := by
    intro i a
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp [pm1] <;> norm_num
  simp only [hP, sum_f2]
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;>
    rcases F2.eq_zero_or_eq_one (y q) with h' | h' <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [h, h']

theorem deph_eq (q : Q) (S : RM Q) :
    deph q S = ∑ e : F2, rep1 q (Matrix.single e e 1) e S := by
  rw [deph, Fintype.sum_bool, sum_f2]
  simp only [measZ_conj, bf_true, bf_false]
  rw [add_comm]

/-- **Dephasing is redundant after a `Z` measurement**: a qubit just projected on `|c⟩` is
unchanged by the unrecorded `Z` measurement. -/
theorem deph_measZ_conj (q : Q) (c : F2) (S : RM Q) :
    deph q (Pauli.measProj (Pauli.Z q) c * S * (Pauli.measProj (Pauli.Z q) c)ᴴ) =
      Pauli.measProj (Pauli.Z q) c * S * (Pauli.measProj (Pauli.Z q) c)ᴴ := by
  rw [deph_eq, measZ_conj, sum_f2]
  have h : ∀ e : F2, rep1 q (Matrix.single e e 1) e (rep1 q (Matrix.single c c 1) c S) =
      if e = c then rep1 q (Matrix.single c c 1) c S else 0 := by
    intro e
    ext x y
    simp only [rep1_apply, Function.update_self, Function.update_idem]
    by_cases he : e = c
    · subst he
      simp only [↓reduceIte, rep1_apply]
      by_cases hx : x q = e <;> by_cases hy : y q = e <;>
        simp [Matrix.single_apply, hx, hy]
    · simp [he, Matrix.single_apply, Ne.symm he]
  rw [h, h]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp

end Rep1

/-! ### Waiting after an unrecorded measurement -/

section MeasureWait

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Waiting on a qubit with a definite bit `e`**: `k` steps of generalized amplitude damping
give the thermal state with weight `1 - (1 - γ) ^ k` and keep `|e⟩⟨e|` with weight `(1 - γ) ^ k`
(`HCool.gad_pow_thermal`). -/
theorem coolMap_single {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (e : F2) : coolMap γ η k (Matrix.single e e 1) =
      ((1 - (1 - γ) ^ k : ℝ) : ℂ) • thermal η + (((1 - γ) ^ k : ℝ) : ℂ) • Matrix.single e e 1 := by
  have hs : Matrix.single e e (1 : ℂ) = thermal (if e = 0 then 1 else 0) := by
    ext i j
    rcases F2.eq_zero_or_eq_one e with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> simp [thermal]
  rw [hs, coolMap, HCool.gad_pow_thermal hγ hγ1 hη hη1]
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one e with rfl | rfl <;> simp [thermal] <;> ring

/-- **The literal protocol: an unrecorded `Z` measurement, then waiting** (Gottesman, Section
15.4.3, p. 294: "The used ancillas will contain a lot of entropy, so we let them sit for a
while"), in place of the preparation of `q` with basis `β` and Pauli fault `f`: the qubit is
dephased (`deph`; redundant when its last location measured `Z`), left to sit for `k` steps of
generalized amplitude damping, rotated by a Hadamard gate for `|+⟩`, and suffers the fault. No
random Pauli. -/
noncomputable def mwMap (γ η : ℝ) (k : ℕ) (β : Bool) (q : Q) (f : Fault) (S : RM Q) : RM Q :=
  prepP q f * (hgate q β * WaitingAncillas.onSite q (coolMap γ η k) (deph q S) * (hgate q β)ᴴ) *
    (prepP q f)ᴴ

/-- **The used qubit kept**: dephased, with the gate and the fault of the location, but not
reset. Its bit is the one the computation left: correlated with the rest. -/
noncomputable def keepMap (β : Bool) (q : Q) (f : Fault) (S : RM Q) : RM Q :=
  prepP q f * (hgate q β * deph q S * (hgate q β)ᴴ) * (prepP q f)ᴴ

/-- **The preparation from the bath**: the preparation of `B` with its fault `f`, followed by a
flip with probability `1 - η`. -/
noncomputable def thMap (η : ℝ) (β h p d : Bool) (q : Q) (f : Fault) (S : RM Q) : RM Q :=
  η • ∑ c, skraus β h p d (.prep q) f c * S * (skraus β h p d (.prep q) f c)ᴴ +
    (1 - η) • ∑ c, skraus β h p d (.prep q) (f + Hoist.tau β true) c * S *
      (skraus β h p d (.prep q) (f + Hoist.tau β true) c)ᴴ

theorem thMap_eq_rep (η : ℝ) (β h p d : Bool) (q : Q) (f : Fault) (S : RM Q) :
    thMap η β h p d q f S = rep q (pm1 (bf f.1.1.1) (bf f.2.1.1) *
      (h1 β * thermal η * (h1 β)ᴴ) * (pm1 (bf f.1.1.1) (bf f.2.1.1))ᴴ) S := by
  rw [thMap, sum_skraus_prep, sum_skraus_prep, ← ofReal_smul_rm, ← ofReal_smul_rm,
    ← rep_smul_left, ← rep_smul_left, ← rep_add_left, mix_one]
  cases β <;> simp [Hoist.tau, bf_add]

theorem conj_add_smul (A X Y : RM Q) (a b : ℂ) :
    A * (a • X + b • Y) * Aᴴ = a • (A * X * Aᴴ) + b • (A * Y * Aᴴ) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Waiting after a measurement is a mixture of the preparation from the bath and of the kept
qubit**: `mwMap = (1 - (1 - γ) ^ k) thMap + (1 - γ) ^ k keepMap`. -/
theorem mwMap_eq {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (β h p d : Bool) (q : Q) (f : Fault) (S : RM Q) :
    mwMap γ η k β q f S = (1 - (1 - γ) ^ k) • thMap η β h p d q f S +
      (1 - γ) ^ k • keepMap β q f S := by
  have hon : WaitingAncillas.onSite q (coolMap γ η k) (deph q S) =
      ((1 - (1 - γ) ^ k : ℝ) : ℂ) • rep q (thermal η) S + (((1 - γ) ^ k : ℝ) : ℂ) • deph q S := by
    rw [deph_eq, map_sum]
    simp only [onSite_rep1, coolMap_single hγ hγ1 hη hη1, rep1_add_left, rep1_smul_left,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← rep_eq_sum_rep1]
  rw [mwMap, hon, conj_add_smul, conj_add_smul, keepMap, thMap_eq_rep,
    local_conj_rep (isLocalMat_hgate q β) (isLocalMat_hgate q β), loc1_hgate,
    local_conj_rep (isLocalMat_prepP q f) (isLocalMat_prepP q f), prepP, loc1_pq,
    ofReal_smul_rm, ofReal_smul_rm]

end MeasureWait

/-! ### Positivity and trace preservation -/

section PosTrace

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A real-linear map preserving positive semidefiniteness. -/
def PosPres (Φ : RM Q →ₗ[ℝ] RM Q) : Prop :=
  ∀ S : RM Q, S.PosSemidef → (Φ S).PosSemidef

theorem posPres_conjL (K : RM Q) : PosPres (conjL K) := fun _ hS =>
  hS.mul_mul_conjTranspose_same K

theorem posPres_zero : PosPres (0 : RM Q →ₗ[ℝ] RM Q) := fun _ _ => PosSemidef.zero

theorem posSemidef_real_smul {S : RM Q} (hS : S.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • S).PosSemidef := by
  rw [← ofReal_smul_rm]
  exact hS.smul (Complex.zero_le_real.mpr ha)

theorem PosPres.add {Φ Ψ : RM Q →ₗ[ℝ] RM Q} (hΦ : PosPres Φ) (hΨ : PosPres Ψ) :
    PosPres (Φ + Ψ) := fun S hS => (hΦ S hS).add (hΨ S hS)

theorem PosPres.smul {Φ : RM Q →ₗ[ℝ] RM Q} (hΦ : PosPres Φ) {a : ℝ} (ha : 0 ≤ a) :
    PosPres (a • Φ) := fun S hS => posSemidef_real_smul (hΦ S hS) ha

theorem PosPres.comp {Φ Ψ : RM Q →ₗ[ℝ] RM Q} (hΦ : PosPres Φ) (hΨ : PosPres Ψ) :
    PosPres (Φ ∘ₗ Ψ) := fun S hS => hΦ _ (hΨ S hS)

theorem posPres_sum_bool (Φ : Bool → RM Q →ₗ[ℝ] RM Q) (h : ∀ c, PosPres (Φ c)) :
    PosPres (∑ c, Φ c) := by
  rw [Fintype.sum_bool]
  exact (h true).add (h false)

/-- **An evolution by positive maps keeps the state positive.** -/
theorem evo_posSemidef {L α : Type} (st : L × α → Bool → RM Q →ₗ[ℝ] RM Q) (m : L → Bool) :
    ∀ (P : List (L × α)), (∀ x ∈ P, ∀ c, PosPres (st x c)) → ∀ S : RM Q, S.PosSemidef →
      (evo st P m S).PosSemidef
  | [], _, _, hS => hS
  | x :: P, h, S, hS => by
    rw [evo_cons]
    exact evo_posSemidef st m P (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
      (h x List.mem_cons_self _ S hS)

theorem reTr_nonneg {S : RM Q} (hS : S.PosSemidef) : 0 ≤ reTr S :=
  (Complex.nonneg_iff.mp hS.trace_nonneg).1

theorem reTr_apply (S : RM Q) : reTr S = (trace S).re := rfl

/-- **A unitary conjugation keeps the trace.** -/
theorem trace_conj_unitary {U : RM Q} (hU : Uᴴ * U = 1) (S : RM Q) :
    trace (U * S * Uᴴ) = trace S := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **An instrument keeps the trace**: `∑_c tr (K_c S K_c†) = tr S` if `∑_c K_c† K_c = 1`. -/
theorem sum_trace_conj {ι : Type*} [Fintype ι] (K : ι → RM Q) (hK : ∑ c, (K c)ᴴ * K c = 1)
    (S : RM Q) : ∑ c, trace (K c * S * (K c)ᴴ) = trace S := by
  simp only [fun c => Matrix.trace_mul_comm (K c * S) (K c)ᴴ, ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- **Summed over all branches, an evolution by instruments keeps the trace**
(`2 ^ |P| ∑_m tr (evo P m S) = 2 ^ |L| tr S`: the labels outside the program are free). -/
theorem sum_evo_reTr {L α : Type} [Fintype L] [DecidableEq L]
    (st : L × α → Bool → RM Q →ₗ[ℝ] RM Q) (P : List (L × α)) (hP : (P.map Prod.fst).Nodup)
    (hst : ∀ x ∈ P, ∀ S, ∑ c, reTr (st x c S) = reTr S) (S : RM Q) :
    2 ^ P.length * ∑ m, reTr (evo st P m S) = 2 ^ Fintype.card L * reTr S := by
  induction P using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    change ∑ _m : L → Bool, reTr S = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  | append_singleton P x ih =>
    have hl := not_mem_of_nodup_append hP
    have hE : ∀ (m : L → Bool) (b : Bool), evo st P (Function.update m x.1 b) S = evo st P m S :=
      fun m b => evo_congr (fun y hy => by rw [update_ne_of_mem hl m b y hy]) S
    have h1 : ∑ m, reTr (evo st (P ++ [x]) m S) =
        ∑ m, if m x.1 = true then 0 else reTr (evo st P m S) := by
      simp only [evo_append_single]
      rw [sum_split x.1]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m x.1 = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Function.update_self, hE]
        have hm' : m x.1 = false := by simpa using hm
        rw [← hst x (by simp) (evo st P m S), Fintype.sum_bool, add_comm]
    have h2 : ∑ m, reTr (evo st P m S) =
        2 * ∑ m, if m x.1 = true then 0 else reTr (evo st P m S) := by
      rw [sum_split x.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m x.1 = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hE]
        ring
    rw [List.length_append, List.length_singleton, h1, ← ih (nodup_of_nodup_append hP)
      (fun y hy => hst y (by simp [hy])), h2, pow_succ]
    ring

/-- **The marginal of one coin.** -/
theorem sum_coin_true {L : Type} [Fintype L] [DecidableEq L] (μ : L → Bool → ℝ)
    (hμ : ∀ l, μ l false + μ l true = 1) (l : L) :
    ∑ d : L → Bool, (if d l = true then ∏ l', μ l' (d l') else 0) = μ l true := by
  set μ' : L → Bool → ℝ := fun l' b => if l' = l then (if b then μ l true else 0) else μ l' b
  have e : ∀ d : L → Bool, (if d l = true then ∏ l', μ l' (d l') else 0) = ∏ l', μ' l' (d l') := by
    intro d
    rw [Fintype.prod_eq_mul_prod_compl l, Fintype.prod_eq_mul_prod_compl l (fun l' => μ' l' (d l'))]
    have hc : ∏ l' ∈ ({l} : Finset L)ᶜ, μ' l' (d l') = ∏ l' ∈ ({l} : Finset L)ᶜ, μ l' (d l') :=
      Finset.prod_congr rfl fun l' hl' => by simp [μ', show l' ≠ l by simpa using hl']
    rw [hc]
    by_cases hd : d l = true <;> simp [μ', hd]
  simp only [e]
  rw [← Fintype.prod_sum (fun l' b => μ' l' b), Fintype.prod_eq_mul_prod_compl l]
  rw [Finset.prod_eq_one fun l' hl' => by
    simp only [μ', show l' ≠ l by simpa using hl', ↓reduceIte, Fintype.sum_bool, add_comm, hμ]]
  simp [μ']

/-- **The union bound over coins**: the probability that some coin of `S` is `true` is at most the
sum of their probabilities. -/
theorem sum_bad_le {L : Type} [Fintype L] [DecidableEq L] (μ : L → Bool → ℝ)
    (hμ0 : ∀ l b, 0 ≤ μ l b) (hμ : ∀ l, μ l false + μ l true = 1) (S : Finset L) :
    ∑ d ∈ Finset.univ.filter (fun d : L → Bool => ∃ l ∈ S, d l = true), ∏ l, μ l (d l) ≤
      ∑ l ∈ S, μ l true := by
  calc ∑ d ∈ Finset.univ.filter (fun d : L → Bool => ∃ l ∈ S, d l = true), ∏ l, μ l (d l)
      ≤ ∑ d : L → Bool, ∑ l ∈ S, (if d l = true then ∏ l', μ l' (d l') else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun d _ => ?_
        split_ifs with h
        · obtain ⟨l, hl, hd⟩ := h
          rw [← Finset.add_sum_erase S _ hl]
          simp only [hd, ↓reduceIte]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun l' _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => hμ0 _ _
            · exact le_rfl)
        · exact Finset.sum_nonneg fun l' _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => hμ0 _ _
            · exact le_rfl
    _ = ∑ l ∈ S, μ l true := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => sum_coin_true μ hμ l

end PosTrace

/-! ### The circuit with every preparation measured and left to sit -/

section Circuit

variable {Out : Type} (B : STower.Circuit Out)

/-- The unrecorded `Z` measurement, as a real-linear map. -/
noncomputable def dephL (q : B.Q) : RM B.Q →ₗ[ℝ] RM B.Q :=
  ∑ c : Bool, conjL (Pauli.measProj (Pauli.Z q) (bf c))

theorem dephL_apply (q : B.Q) (S : RM B.Q) : dephL B q S = deph q S := by
  simp [dephL, deph, conjL_apply]

/-- The kept qubit, as a real-linear map. -/
noncomputable def keepL (β : Bool) (q : B.Q) (f : Fault) : RM B.Q →ₗ[ℝ] RM B.Q :=
  conjL (prepP q f * hgate q β) ∘ₗ dephL B q

theorem keepL_apply (β : Bool) (q : B.Q) (f : Fault) (S : RM B.Q) :
    keepL B β q f S = keepMap β q f S := by
  simp [keepL, keepMap, conjL_apply, dephL_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- The preparation from the bath, as a real-linear map. -/
noncomputable def thL (η : ℝ) (β h p d : Bool) (q : B.Q) (f : Fault) : RM B.Q →ₗ[ℝ] RM B.Q :=
  η • ∑ c, conjL (skraus β h p d (.prep q) f c) +
    (1 - η) • ∑ c, conjL (skraus β h p d (.prep q) (f + Hoist.tau β true) c)

theorem thL_apply (η : ℝ) (β h p d : Bool) (q : B.Q) (f : Fault) (S : RM B.Q) :
    thL B η β h p d q f S = thMap η β h p d q f S := by
  simp [thL, thMap, conjL_apply]

/-- Measuring and waiting, as a real-linear map. -/
noncomputable def mwL (γ η : ℝ) (k : ℕ) (β : Bool) (q : B.Q) (f : Fault) : RM B.Q →ₗ[ℝ] RM B.Q :=
  conjL (prepP q f * hgate q β) ∘ₗ
    (WaitingAncillas.onSite q (coolMap γ η k)).restrictScalars ℝ ∘ₗ dephL B q

theorem mwL_apply (γ η : ℝ) (k : ℕ) (β : Bool) (q : B.Q) (f : Fault) (S : RM B.Q) :
    mwL B γ η k β q f S = mwMap γ η k β q f S := by
  simp [mwL, mwMap, conjL_apply, dephL_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- **The step of the circuit whose preparations measure and wait** (no random Pauli). -/
noncomputable def mstep (γ η : ℝ) (k : ℕ) (F : B.L → Fault) :
    B.L × CSSTower.Op B.Q → Bool → RM B.Q →ₗ[ℝ] RM B.Q :=
  gstep B F fun l q => mwL B γ η k (B.basis l) q (F l)

/-- **The record distribution of the circuit whose preparations measure and wait**, on the input
`ρ` of all its qubits, with the Pauli faults `F`. -/
noncomputable def mwRec (γ η : ℝ) (k : ℕ) (ρ : RM B.Q) (F : B.L → Fault) (r : B.L → Bool) : ℝ :=
  ∑ m, if B.qrecord F m = r then (trace (evo (mstep B γ η k F) B.prog m ρ)).re else 0

/-- The step of a branch of coins: the kept qubit (`true`) or the preparation from the bath
(`false`) at the preparations. -/
noncomputable def cstep (η : ℝ) (F : B.L → Fault) (b : Bool) :
    B.L × CSSTower.Op B.Q → Bool → RM B.Q →ₗ[ℝ] RM B.Q :=
  gstep B F fun l q => if b then keepL B (B.basis l) q (F l)
    else thL B η (B.basis l) (B.had l) (B.ph l) (B.dg l) q (F l)

/-- The record distribution of the branch of coins `d`. -/
noncomputable def coinRec (η : ℝ) (F : B.L → Fault) (d : B.L → Bool) (ρ : RM B.Q)
    (r : B.L → Bool) : ℝ :=
  ∑ m, indTr B r m (recRun (recU B F) B.prog m 0)
    (evo (fun x c => cstep B η F (d x.1) x c) B.prog m ρ)

/-- The coin of a location: kept with probability `c` at the preparations, never elsewhere. -/
noncomputable def keepCoin (c : ℝ) (l : B.L) (b : Bool) : ℝ :=
  if Hoist.prepAt B.prog l = true then (if b then c else 1 - c) else (if b then 0 else 1)

theorem keepCoin_sum (c : ℝ) (l : B.L) : keepCoin B c l false + keepCoin B c l true = 1 := by
  unfold keepCoin
  by_cases h : Hoist.prepAt B.prog l = true <;> simp [h]

theorem keepCoin_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (l : B.L) (b : Bool) :
    0 ≤ keepCoin B c l b := by
  unfold keepCoin
  by_cases h : Hoist.prepAt B.prog l = true <;> cases b <;> simp [h] <;> linarith

/-- **Measuring and waiting is a mixture over independent coins** (Gottesman, Section 15.4.3,
p. 294): at every preparation, independently, the qubit is prepared from the bath with
probability `1 - (1 - γ) ^ k`, and kept as the computation left it (dephased) with probability
`(1 - γ) ^ k`. -/
theorem mwRec_eq {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (ρ : RM B.Q) (F : B.L → Fault) (r : B.L → Bool) :
    mwRec B γ η k ρ F r = ∑ d : B.L → Bool, (∏ l, keepCoin B ((1 - γ) ^ k) l (d l)) *
      coinRec B η F d ρ r := by
  have hlhs : mwRec B γ η k ρ F r =
      ∑ m, indTr B r m (recRun (recU B F) B.prog m 0) (evo (mstep B γ η k F) B.prog m ρ) := by
    unfold mwRec
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [indTr_apply, qrecord_eq]
  rw [hlhs]
  unfold coinRec
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ∀ (Ψ : RM B.Q →ₗ[ℝ] ℝ) (E : (B.L → Bool) → RM B.Q),
      ∑ d : B.L → Bool, (∏ l, keepCoin B ((1 - γ) ^ k) l (d l)) * Ψ (E d) =
        Ψ (∑ d : B.L → Bool, (∏ l, keepCoin B ((1 - γ) ^ k) l (d l)) • E d) from fun Ψ E => by
      rw [map_sum]; simp only [map_smul, smul_eq_mul]]
  congr 1
  rw [sum_coins (fun x c b => cstep B η F b x c) (keepCoin B ((1 - γ) ^ k)) (keepCoin_sum B _) m
    B.prog B.nodup ρ]
  refine evo_congr (fun x hx => ?_) ρ
  obtain ⟨l, op⟩ := x
  by_cases hp : Hoist.isPrep op = true
  · have hq : ∃ q, op = .prep q := by
      cases op with
      | prep q => exact ⟨q, rfl⟩
      | _ => simp [Hoist.isPrep] at hp
    obtain ⟨q, rfl⟩ := hq
    have hpa : Hoist.prepAt B.prog l = true := by
      rw [Hoist.prepAt_of_mem B.nodup hx]; rfl
    simp only [mstep, cstep, gstep, keepCoin, hpa, ↓reduceIte, Bool.false_eq_true]
    split_ifs
    · simp
    · ext S : 1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mwL_apply, thL_apply, keepL_apply]
      rw [mwMap_eq hγ hγ1 hη hη1 k (B.basis l) (B.had l) (B.ph l) (B.dg l)]
  · have hp' : Hoist.isPrep op = false := by simpa using hp
    have hpa : Hoist.prepAt B.prog l = false := by
      rw [Hoist.prepAt_of_mem B.nodup hx]; exact hp'
    simp only [mstep, cstep, gstep_of_not_prep B F _ (l, op) hp', keepCoin, hpa,
      Bool.false_eq_true, ↓reduceIte]
    simp

/-- **The branch without kept qubits is the circuit with stochastic preparation faults**: flips
of probability `1 - η` at the preparations (the entropy of the bath). -/
theorem coinRec_zero (η : ℝ) (F : B.L → Fault) (ρ : RM B.Q) (r : B.L → Bool) :
    coinRec B η F (fun _ => false) ρ r = ∑ b, HCool.wB (fun _ => 1 - η) b *
      MTower.recDistI B ρ (F + fun l => HCool.coolFault B l (b l)) r := by
  rw [← prepMix_eq B F (fun l q => thL B η (B.basis l) (B.had l) (B.ph l) (B.dg l) q (F l))
    (fun l q _ S => by rw [thL_apply, thMap, sub_sub_cancel]) ρ r]
  rfl

/-- The branches whose coins are `false` at all the preparations are the branch without kept
qubits. -/
theorem coinRec_good (η : ℝ) (F : B.L → Fault) (d : B.L → Bool)
    (hd : ∀ l, Hoist.prepAt B.prog l = true → d l = false) (ρ : RM B.Q) (r : B.L → Bool) :
    coinRec B η F d ρ r = coinRec B η F (fun _ => false) ρ r := by
  unfold coinRec
  refine Finset.sum_congr rfl fun m _ => congrArg _ (evo_congr (fun x hx => ?_) ρ)
  obtain ⟨l, op⟩ := x
  by_cases hp : Hoist.isPrep op = true
  · have hpa : Hoist.prepAt B.prog l = true := by
      rw [Hoist.prepAt_of_mem B.nodup hx]; exact hp
    simp only [hd l hpa]
  · have hp' : Hoist.isPrep op = false := by simpa using hp
    simp only [cstep, gstep_of_not_prep B F _ (l, op) hp']

theorem posPres_cstep {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (F : B.L → Fault) (b : Bool)
    (x : B.L × CSSTower.Op B.Q) (c : Bool) : PosPres (cstep B η F b x c) := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    simp only [cstep, gstep]
    split_ifs
    · exact posPres_zero
    · exact (posPres_conjL _).comp (posPres_sum_bool _ fun _ => posPres_conjL _)
    · exact ((posPres_sum_bool _ fun _ => posPres_conjL _).smul hη).add
        ((posPres_sum_bool _ fun _ => posPres_conjL _).smul (by linarith))
  | _ => exact posPres_conjL _

theorem trace_keepMap (β : Bool) (q : B.Q) (f : Fault) (S : RM B.Q) :
    trace (keepMap β q f S) = trace S := by
  have hU : (prepP q f * hgate q β)ᴴ * (prepP q f * hgate q β) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (prepP q f)ᴴ, prepP, pq,
      pmat_conjTranspose_mul_self, Matrix.one_mul]
    unfold hgate
    split_ifs
    · rw [Clifford.hadamard_conjTranspose, Clifford.hadamard_mul_self]
    · simp
  rw [← keepL_apply B, keepL, LinearMap.comp_apply, conjL_apply, trace_conj_unitary hU,
    dephL_apply, deph, Matrix.trace_sum]
  exact sum_trace_conj _ (sum_measProjZ q) S

theorem sum_reTr_cstep (η : ℝ) (F : B.L → Fault) (b : Bool) (x : B.L × CSSTower.Op B.Q)
    (S : RM B.Q) : ∑ c, reTr (cstep B η F b x c S) = reTr S := by
  obtain ⟨l, op⟩ := x
  have hk : ∀ op' : CSSTower.Op B.Q, ∑ c, reTr (kstep B F (l, op') c S) = reTr S := by
    intro op'
    have h := sum_trace_conj (fun c => skraus (B.basis l) (B.had l) (B.ph l) (B.dg l) op' (F l) c)
      (ATower.sum_skraus_conj _ _ _ _ _ _) S
    simp only [reTr_apply, kstep, conjL_apply, ← Complex.re_sum, h]
  cases op with
  | prep q =>
    simp only [cstep, gstep, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      LinearMap.zero_apply, map_zero, zero_add]
    split_ifs
    · rw [keepL_apply, reTr_apply, trace_keepMap, reTr_apply]
    · rw [thL_apply, thMap, reTr_apply, trace_add, ← ofReal_smul_rm, ← ofReal_smul_rm,
        trace_smul, trace_smul, Matrix.trace_sum, Matrix.trace_sum,
        sum_trace_conj _ (ATower.sum_skraus_conj _ _ _ _ _ _),
        sum_trace_conj _ (ATower.sum_skraus_conj _ _ _ _ _ _), reTr_apply]
      simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      ring
  | cnot a c h => exact hk _
  | meas q => exact hk _
  | wait q => exact hk _

/-- **Every branch of coins is a probability distribution of records** (on a density matrix). -/
theorem isProbDist_coinRec {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (F : B.L → Fault)
    (d : B.L → Bool) {ρ : RM B.Q} (hρ : MTower.IsDensity ρ) :
    IsProbDist (coinRec B η F d ρ) where
  nonneg r := Finset.sum_nonneg fun m _ => by
    rw [indTr_apply]
    split_ifs
    · exact reTr_nonneg (evo_posSemidef _ m B.prog (fun x _ c => posPres_cstep B hη hη1 F _ x c)
        ρ hρ.psd)
    · exact le_rfl
  sum_eq_one := by
    unfold coinRec
    rw [Finset.sum_comm]
    have h := sum_evo_reTr (fun x c => cstep B η F (d x.1) x c) B.prog B.nodup
      (fun x _ S => sum_reTr_cstep B η F (d x.1) x S) ρ
    rw [ATower.length_prog_eq_card, reTr_apply, hρ.trace_eq, Complex.one_re, mul_one] at h
    have h2 : ∑ m, reTr (evo (fun x c => cstep B η F (d x.1) x c) B.prog m ρ) = 1 := by
      have hpos : (0 : ℝ) < 2 ^ Fintype.card B.L := by positivity
      exact mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [indTr_apply]
    rw [Finset.sum_ite_eq]
    simp [reTr_apply]

end Circuit

/-! ### Thresholds for the literal protocol -/

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- The outcome distribution of the circuit whose preparations measure and wait. -/
noncomputable def mwLaw (B : STower.Circuit Out) (γ η : ℝ) (k : ℕ) (ρ : RM B.Q)
    (F : B.L → Fault) (o : Out) : ℝ :=
  ∑ r, if B.readout r = o then mwRec B γ η k ρ F r else 0

/-- **The outcome distribution of the circuit whose preparations measure and wait**, under an
adversarial local stochastic Pauli noise `ν` of the locations of `B`. -/
noncomputable def mwOut (B : STower.Circuit Out) (γ η : ℝ) (k : ℕ) (ρ : RM B.Q)
    (ν : AdvNoise (snoisy B) I) (o : Out) : ℝ :=
  ∑ i, ν.w i * mwLaw B γ η k ρ (ν.real i).val o

/-- The outcome distribution of the branch of coins `d`, under the noise `ν`. -/
noncomputable def coinOut (B : STower.Circuit Out) (η : ℝ) (ρ : RM B.Q)
    (ν : AdvNoise (snoisy B) I) (d : B.L → Bool) (o : Out) : ℝ :=
  ∑ i, ν.w i * ∑ r, if B.readout r = o then coinRec B η (ν.real i).val d ρ r else 0

omit [Fintype Out] in
theorem mwLaw_eq (B : STower.Circuit Out) {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (k : ℕ) (ρ : RM B.Q) (F : B.L → Fault) (o : Out) :
    mwLaw B γ η k ρ F o = ∑ d : B.L → Bool, (∏ l, keepCoin B ((1 - γ) ^ k) l (d l)) *
      ∑ r, (if B.readout r = o then coinRec B η F d ρ r else 0) := by
  unfold mwLaw
  simp_rw [mwRec_eq B hγ hγ1 hη hη1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem mwOut_eq (B : STower.Circuit Out) {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (k : ℕ) (ρ : RM B.Q) (ν : AdvNoise (snoisy B) I) :
    mwOut B γ η k ρ ν = fun o => ∑ d : B.L → Bool,
      (∏ l, keepCoin B ((1 - γ) ^ k) l (d l)) * coinOut B η ρ ν d o := by
  funext o
  unfold mwOut coinOut
  simp_rw [mwLaw_eq B hγ hγ1 hη hη1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun r _ => ?_
  ring

theorem isProbDist_coinOut (B : STower.Circuit Out) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ : RM B.Q} (hρ : MTower.IsDensity ρ) (ν : AdvNoise (snoisy B) I) (d : B.L → Bool) :
    IsProbDist (coinOut B η ρ ν d) where
  nonneg o := Finset.sum_nonneg fun i _ => mul_nonneg (ν.w_nonneg i)
    (Finset.sum_nonneg fun r _ => by
      split_ifs
      · exact (isProbDist_coinRec B hη hη1 _ d hρ).nonneg r
      · exact le_rfl)
  sum_eq_one := by
    unfold coinOut
    rw [Finset.sum_comm]
    calc ∑ i, ∑ o, ν.w i * ∑ r, (if B.readout r = o then coinRec B η (ν.real i).val d ρ r else 0)
        = ∑ i, ν.w i * 1 := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [(isProbDist_coinRec B hη hη1 _ d hρ).sum_eq_one]
      _ = 1 := by simp [ν.w_sum]

/-- **The branch without kept qubits is an adversarial local stochastic noise** of rates
`ν.rate + (1 - η)`. -/
theorem exists_advNoise_bath (B : STower.Circuit Out) (hB : PrepFirstH B.gates ∅ B.prog)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {ρ : RM B.Q} (hρ : trace ρ = 1)
    (ν : AdvNoise (snoisy B) I) :
    ∃ ν' : AdvNoise (snoisy B) (I × (B.L → Bool)),
      (∀ x, ν'.rate x = ν.rate x + (1 - η)) ∧ ν'.out = coinOut B η ρ ν (fun _ => false) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins B ν (fun _ => HCool.coolCoin (1 - η))
    (fun _ c => by cases c <;> simp [HCool.coolCoin] <;> linarith)
    (fun _ => by simp [HCool.coolCoin])
    (HCool.coolFault B) (fun _ => 1 - η) (fun x => HCool.sum_coolFault_le B (by linarith) x)
  refine ⟨ν', hrate, ?_⟩
  rw [advNoise_coins_out B ν _ _ ν' hw hr]
  funext o
  unfold coinOut
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ∀ r, coinRec B η (ν.real i).val (fun _ => false) ρ r =
      ∑ b, HCool.wB (fun _ => 1 - η) b * MTower.recDistI B (MTower.vac B.Q)
        ((ν.real i).val + fun l => HCool.coolFault B l (b l)) r :=
    fun r => by rw [coinRec_zero]; simp_rw [recDistI_eq_vac B hB hρ]
  simp only [hc]
  have hsum : (∑ r, if B.readout r = o then ∑ b, HCool.wB (fun _ => 1 - η) b *
      MTower.recDistI B (MTower.vac B.Q) ((ν.real i).val + fun l => HCool.coolFault B l (b l)) r
        else 0) = ∑ b, HCool.wB (fun _ => 1 - η) b *
      MTower.bornLawI B (MTower.vac B.Q)
        ((ν.real i).val + fun l => HCool.coolFault B l (b l)) o := by
    unfold MTower.bornLawI
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [HCool.bornLawI_vac, mul_assoc]
  rfl

/-- **Measuring and waiting is within a union bound of the preparation from the bath**: the
outcome distribution of the circuit whose preparations measure and wait differs from that of the
circuit with stochastic preparation faults of rate `1 - η` by at most `N_P (1 - γ) ^ k`, `N_P` the
number of preparations: the kept qubits are correlated with the computation, so they are bounded
globally, not as local faults. -/
theorem statDist_mwOut_le (B : STower.Circuit Out) {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) {ρ : RM B.Q} (hρ : MTower.IsDensity ρ)
    (ν : AdvNoise (snoisy B) I) :
    totalVariationDistance (mwOut B γ η k ρ ν) (coinOut B η ρ ν (fun _ => false)) ≤
      Fintype.card B.L * (1 - γ) ^ k := by
  have hc0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  have hc1 : (1 - γ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  let P : Finset B.L := Finset.univ.filter fun l => Hoist.prepAt B.prog l = true
  let W : (B.L → Bool) → ℝ := fun d => ∏ l, keepCoin B ((1 - γ) ^ k) l (d l)
  have hW0 : ∀ d, 0 ≤ W d := fun d => Finset.prod_nonneg fun l _ => keepCoin_nonneg B hc0 hc1 l _
  have hW1 : ∑ d, W d = 1 := by
    rw [← Fintype.prod_sum (fun l b => keepCoin B ((1 - γ) ^ k) l b)]
    exact Finset.prod_eq_one fun l _ => by rw [Fintype.sum_bool, add_comm, keepCoin_sum]
  have hgood : ∀ d : B.L → Bool, ¬ (∃ l ∈ P, d l = true) →
      coinOut B η ρ ν d = coinOut B η ρ ν (fun _ => false) := by
    intro d hd
    funext o
    unfold coinOut
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [coinRec_good B η _ d (fun l hl => by
      by_contra h
      exact hd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by simpa using h⟩)]
  have hmix := totalVariationDistance_mixture_le (α := Out) hW0 hW1
    (fun d => isProbDist_coinOut B hη hη1 hρ ν d) (isProbDist_coinOut B hη hη1 hρ ν _)
    (fun d => ∃ l ∈ P, d l = true) hgood
  rw [mwOut_eq B hγ hγ1 hη hη1]
  refine hmix.trans ((sum_bad_le _ (fun l b => keepCoin_nonneg B hc0 hc1 l b)
    (keepCoin_sum B _) P).trans ?_)
  calc ∑ l ∈ P, keepCoin B ((1 - γ) ^ k) l true = ∑ _l ∈ P, (1 - γ) ^ k :=
        Finset.sum_congr rfl fun l hl => by
          simp [keepCoin, (Finset.mem_filter.mp hl).2]
    _ ≤ ∑ _l : B.L, (1 - γ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hc0
    _ = Fintype.card B.L * (1 - γ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The literal protocol on the Clifford tower** (Gottesman, Section 15.4.3, p. 294: "let them
sit for a while"): the level `l` of the tower, started in any state `ρ`, every preparation
measuring `Z` (unrecorded) and waiting `k` steps of generalized amplitude damping, under any
adversarial local stochastic Pauli noise of rate `p` with `p + (1 - η) ≤ p_th`: the outcome
distribution is within `T p_th ((p + (1 - η)) / p_th) ^ (2 ^ l) + |L_l| (1 - γ) ^ k` of the ideal
one (`|L_l| ≤ 450 ^ l T`, `STower.card_towerS_le`). The fixed point of the bath acts as a local
stochastic preparation error; the transient of the cooling, correlated with the computation,
costs a union bound over the preparations, so the waiting time must grow like
`log |L_l| / γ`. -/
theorem towerS_mw_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + (1 - η) ≤ towerThreshold) (l : ℕ) {ρ : RM (towerS C l).Q}
    (hρ : MTower.IsDensity ρ) (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (mwOut (towerS C l) γ η k ρ ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + (1 - η)) / towerThreshold) ^ (2 ^ l)) +
        Fintype.card (towerS C l).L * (1 - γ) ^ k := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_bath (towerS C l) (prepFirstH_towerS C hC l) hη
    hη1 hρ.trace_eq ν
  have h1 := statDist_mwOut_le (towerS C l) hγ hγ1 hη hη1 k hρ ν
  have h2 : totalVariationDistance (coinOut (towerS C l) η ρ ν (fun _ => false)) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + (1 - η)) / towerThreshold) ^ (2 ^ l)) := by
    rw [← hout]
    exact towerS_born_statDist_le C hC (by linarith) hth l ν' fun L => by
      rw [hrate]; linarith [hν L]
  linarith [totalVariationDistance_triangle (mwOut (towerS C l) γ η k ρ ν)
    (coinOut (towerS C l) η ρ ν (fun _ => false)) (snoisy C).ideal]

/-- **A threshold for amplitude damping with the literal protocol**: under amplitude damping
`γ > 0` and gate noise `p < p_th`, every accuracy `ε > 0` is reached at every high enough level
`l`, with a waiting time `k` depending on the level (logarithmic in its size), whatever the state
the qubits start in. -/
theorem towerS_mw_threshold (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ ρ : RM (towerS C l).Q,
      MTower.IsDensity ρ → ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (towerS C l)) J),
        (∀ L, ν.rate L ≤ p) → totalVariationDistance (mwOut (towerS C l) γ 1 k ρ ν) (snoisy C).ideal
            ≤ ε := by
  obtain ⟨l₀, hl₀⟩ := WaitReset.exists_level_le 1 one_ne_zero (th := towerThreshold)
    (Nat.cast_nonneg (Fintype.card C.L)) (by rw [towerThreshold_eq]; norm_num) hp0 hp
    (half_pos hε)
  refine ⟨l₀, fun l hl => ?_⟩
  set N : ℝ := (Fintype.card (towerS C l).L : ℝ)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) (by positivity : 0 < N + 1))
    (by linarith : 1 - γ < 1)
  refine ⟨k₀, fun k hk ρ hρ J _ ν hν => ?_⟩
  have h := towerS_mw_statDist_le C hC hp0 hγ.le hγ1 zero_le_one le_rfl k (by linarith) l hρ ν hν
  have hk' : (1 - γ) ^ k ≤ (1 - γ) ^ k₀ := pow_le_pow_of_le_one (by linarith) (by linarith) hk
  have hN : N * (1 - γ) ^ k ≤ ε / 2 := by
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    calc N * (1 - γ) ^ k ≤ (N + 1) * (ε / 2 / (N + 1)) := by
          gcongr
          · linarith
          · exact hk'.trans hk₀.le
      _ = ε / 2 := by field_simp
  have hT := hl₀ l hl
  simp only [Nat.reduceAdd, sub_self, add_zero] at hT h
  linarith

end Threshold

end RCool
