/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoolingTower
import FTQCLean.FT.Tower.QuantumLocalTower
import FTQCLean.FT.Tower.CoherentCliffordLocal

/-!
# Reusing used qubits by cooling: no fresh qubit, ever

Gottesman's Section 15.4.3 (p. 294) on amplitude damping without fresh ancillas: "we can subvert
the noise process to provide fresh ancillas. We prepare ancillas at the beginning of the
computation, then use them for error correction. The used ancillas will contain a lot of entropy,
so we let them sit for a while. They eventually relax back to the ground state, making them once
more suitable for use. For a weak enough amplitude damping channel, a threshold theorem is once
again possible", and (p. 295) "used ancillas also relax to the fixed point ... the entropy in a
qubit at the fixed point just acts like a small preparation error rate `p_P`".
`FTQCLean.FT.Tower.CoolingTower` cools stored qubits that start in hot *diagonal* states, one
stored qubit per preparation, before they are first used. This file reuses **used** qubits: every
preparation of a Clifford circuit acts on the qubit as the computation left it — entangled with
other qubits, correlated with the record, with coherences — and there is no fresh qubit at all.

**The reuse of a qubit** (`RCool.reuseMap`). In place of the preparation of `q` (with basis `β`
and Pauli fault `f`): a uniformly random Pauli on `q` (`RCool.twirl`), `k` steps of untwirled
generalized amplitude damping `γ` towards the ground population `η` (`RCool.coolMap`, acting on
`q` by `WaitingAncillas.onSite`), a Hadamard gate if `β` (a preparation of `|+⟩`), and the fault
`f`. Only unitary control with classical randomness is used: no reset, no measurement, no
feed-forward. The random Pauli makes the used qubit maximally mixed **and uncorrelated** with the
rest (`RCool.twirl_eq`: `(1/2) I ⊗ tr_q S`, whatever `S`), so the damping (`HCool.gad_pow_thermal`)
cools a product state: the reused qubit is `|0⟩` (or `|+⟩`) with a bit flip of probability
`e = RCool.reusePop γ η k ≤ (1 - η) + (1 - γ) ^ k / 2` (`RCool.reusePop_le`), independently of
everything else (`RCool.reuseMap_eq_mix`).

**The circuit without fresh qubits** (`RCool.reuseRec`, `RCool.reuseLaw`). For a Clifford circuit
`B` (`STower.Circuit`, whose preparations act on used qubits as resets), on any input `ρ` of all
its qubits: the Schrödinger evolution along the program (`RCool.evo`), each location by its Kraus
operator of the branch (`RCool.kstep`), each preparation by the reuse of its qubit (no outcome,
`RCool.rstep`), summed over the branches of a record.

## Main statements

* `RCool.reuseRec_eq` (**exact**): the record distribution of the circuit without fresh qubits is
  that of `B` with, independently at every preparation, a flip of probability `e` (the form of
  `HCool.recDistI_bodyC_coolIn`). The proof sums the evolution over independent coins
  (`RCool.sum_coins`) and over the outcomes of the preparations (`RCool.sum_silent`).
* `RCool.recDistI_eq_vac`: on a circuit preparing every qubit before use, the input does not
  matter (any trace-one `ρ`).
* `RCool.exists_advNoise_reuse`: under an adversarial local stochastic Pauli noise of rate `p`,
  the circuit without fresh qubits is an adversarial local stochastic noise of rate `p + e`.
* `RCool.towerS_reuse_statDist_le`, `RCool.towerS_reuse_threshold`: the Clifford tower, started
  in any state, every preparation reusing its qubit; for amplitude damping and `p < p_th` there is
  a waiting time `k` after which every accuracy is reached.
* `RCool.card_qtower_Q_le`, `RCool.qtower_reuse_statDist_le`, `RCool.localize_reuse_statDist_le`,
  `RCool.localize_reuse_threshold` (**a bounded pool of qubits, no fresh qubit ever**): the local
  tower of `FTQCLean.FT.Tower.QuantumLocalTower` reuses its sites (`QLocal.slot`) and has at most
  `140 ^ l (2 N)` qubits at level `l` (`N` the sites of the logical circuit, independent of its
  length); with every preparation reusing its site, every Clifford circuit tolerates amplitude
  damping `γ > 0` with gate noise `p < p_loc = 1 / 708971684445`.
* `RCool.reusePhysLaw_eq`, `RCool.magic_reuse_statDist_le`: the same for the Clifford + `T` tower
  `MTower` with encoded magic states (the encoded magic input itself is given, as in
  `FTQCLean.FT.Tower.MagicTower`).
* Non-vacuity: `RCool.phaseMinus_reuse`, `RCool.phaseMinus_localize_reuse`,
  `RCool.tInj_reuse_statDist_le`.

## Restrictions

* The random Pauli is part of the protocol. Without it (the book's literal "let them sit"), the
  reused qubit keeps, with weight `(1 - γ) ^ k`, its correlation with the rest of the computation,
  which is not a local stochastic Pauli fault; `FTQCLean.FT.Tower.CoolingReuseUntwirled` bounds
  that case (for a dephased used qubit) by a union bound over the preparations.
* The damping acts on the reused qubit only while it waits; the locations of the circuit have
  adversarial local stochastic Pauli noise (twirled amplitude damping of the gates is of this
  kind, `FTQCLean.FT.Tower.TwirledNoise`). Untwirled amplitude damping during the gates is not
  covered. Waiting is one location of the sequential program (the `k` time steps and the noise of
  the other qubits meanwhile are not modelled as separate locations).
* Clifford circuits (`STower`), and Clifford + `T` circuits whose encoded magic input is given
  (`MTower`); algorithmic cooling for hot baths (p. 295) is not formalized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294-295; Sections 15.2.2-15.2.3; Theorem 14.7.
-/

open Matrix Finset

namespace RCool

open CSSTower HTower STower

/-! ### Replacing one qubit of a register by a one-qubit state -/

section Rep

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Operators on the register of the qubits `Q`. -/
abbrev RM (Q : Type) [Fintype Q] [DecidableEq Q] : Type := Matrix (Q → F2) (Q → F2) ℂ

/-- **The qubit `q` discarded and replaced by the one-qubit operator `σ`**: `σ ⊗ tr_q S`, the
partial trace over `q` of `S` with `σ` on `q`. -/
noncomputable def rep (q : Q) (σ : Matrix F2 F2 ℂ) (S : RM Q) : RM Q :=
  Matrix.of fun x y => σ (x q) (y q) * ∑ e : F2, S (Function.update x q e) (Function.update y q e)

theorem rep_apply (q : Q) (σ : Matrix F2 F2 ℂ) (S : RM Q) (x y : Q → F2) :
    rep q σ S x y = σ (x q) (y q) * ∑ e : F2, S (Function.update x q e) (Function.update y q e) :=
  rfl

/-- **The qubit `q` set to `e` and replaced by `σ`**: `σ ⊗ ⟨e|_q S |e⟩_q`. -/
noncomputable def rep1 (q : Q) (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) : RM Q :=
  Matrix.of fun x y => σ (x q) (y q) * S (Function.update x q e) (Function.update y q e)

theorem rep1_apply (q : Q) (σ : Matrix F2 F2 ℂ) (e : F2) (S : RM Q) (x y : Q → F2) :
    rep1 q σ e S x y = σ (x q) (y q) * S (Function.update x q e) (Function.update y q e) := rfl

theorem rep_eq_sum_rep1 (q : Q) (σ : Matrix F2 F2 ℂ) (S : RM Q) :
    rep q σ S = ∑ e, rep1 q σ e S := by
  ext x y
  simp [rep_apply, rep1_apply, Matrix.sum_apply, Finset.mul_sum]

theorem rep_add_left (q : Q) (σ τ : Matrix F2 F2 ℂ) (S : RM Q) :
    rep q (σ + τ) S = rep q σ S + rep q τ S := by
  ext x y
  simp only [rep_apply, Matrix.add_apply, add_mul]

theorem rep_smul_left (q : Q) (c : ℂ) (σ : Matrix F2 F2 ℂ) (S : RM Q) :
    rep q (c • σ) S = c • rep q σ S := by
  ext x y
  simp only [rep_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype Q] in
theorem add_single_eq_update (x : Q → F2) (q : Q) (a : F2) :
    x + Pi.single q a = Function.update x q (x q + a) := by
  funext i
  by_cases h : i = q
  · subst h; simp
  · simp [h]

omit [Fintype Q] in
theorem update_add_single (x : Q → F2) (q : Q) (a e : F2) :
    Function.update (x + Pi.single q a) q e = Function.update x q e := by
  rw [add_single_eq_update, Function.update_idem]

/-- **A Pauli operator, by conjugation, in entries**. -/
theorem pmat_conj_apply (a b : Q → F2) (S : RM Q) (x y : Q → F2) :
    (pmat a b * S * (pmat a b)ᴴ) x y = sg (b ⬝ᵥ (x + a)) * S (x + a) (y + a) * sg (b ⬝ᵥ (y + a)) :=
  by rw [mul_pmat_conjTranspose_apply, pmat_mul_apply]

theorem sum_f2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ c, f c = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- `∑_b (-1)^(b u) (-1)^(b v)` is `2` if `u = v` and `0` otherwise. -/
theorem sum_sg_mul (u v : F2) : ∑ b : F2, sg (b * u) * sg (b * v) = if u = v then 2 else 0 := by
  rw [sum_f2]
  rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    simp <;> norm_num

/-- The Pauli `X^a Z^b` on the qubit `q`. -/
noncomputable def pq (q : Q) (a b : F2) : RM Q :=
  pmat (Pi.single q a) (Pi.single q b)

/-- **The uniformly random Pauli on the qubit `q`** (the Pauli twirl of one qubit):
`S ↦ (1/4) ∑_{a,b} X^a Z^b S (X^a Z^b)†`. -/
noncomputable def twirl (q : Q) (S : RM Q) : RM Q :=
  (1 / 4 : ℂ) • ∑ a : F2, ∑ b : F2, pq q a b * S * (pq q a b)ᴴ

theorem pq_conj_apply (q : Q) (a b : F2) (S : RM Q) (x y : Q → F2) :
    (pq q a b * S * (pq q a b)ᴴ) x y = sg (b * (x q + a)) *
      S (Function.update x q (x q + a)) (Function.update y q (y q + a)) * sg (b * (y q + a)) := by
  rw [pq, pmat_conj_apply, single_dotProduct, single_dotProduct, add_single_eq_update,
    add_single_eq_update]
  simp

/-- **The random Pauli makes the qubit maximally mixed and uncorrelated**: the twirl of `q` is
`(1/2) I ⊗ tr_q S`, whatever `S` (entangled, coherent or correlated with other qubits). -/
theorem twirl_eq (q : Q) (S : RM Q) : twirl q S = rep q ((1 / 2 : ℂ) • 1) S := by
  ext x y
  rw [twirl, Matrix.smul_apply, Matrix.sum_apply, rep_apply]
  simp only [Matrix.sum_apply, pq_conj_apply]
  have e : ∀ a : F2, ∑ b : F2, sg (b * (x q + a)) *
      S (Function.update x q (x q + a)) (Function.update y q (y q + a)) * sg (b * (y q + a)) =
      (if x q = y q then 2 else 0) *
        S (Function.update x q (x q + a)) (Function.update y q (y q + a)) := by
    intro a
    have h := sum_sg_mul (x q + a) (y q + a)
    have hiff : (x q + a = y q + a) ↔ x q = y q := add_left_inj a
    rw [show (if x q + a = y q + a then (2 : ℂ) else 0) = if x q = y q then 2 else 0 from
      if_congr hiff rfl rfl] at h
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x q = y q
  · simp only [hxy, ↓reduceIte]
    rw [← Finset.mul_sum]
    have hr : ∑ a : F2, S (Function.update x q (y q + a)) (Function.update y q (y q + a)) =
        ∑ e : F2, S (Function.update x q e) (Function.update y q e) :=
      Fintype.sum_equiv (Equiv.addLeft (y q)) _ _ fun a => rfl
    rw [hr]
    ring
  · simp [hxy]

end Rep

/-! ### Operations on one qubit -/

section Local

open QCoh

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A sum over configurations vanishing away from `x` outside `q`** is a sum over the bit of
`q`. -/
theorem sum_update_eq {M : Type*} [AddCommMonoid M] (x : Q → F2) (q : Q) (f : (Q → F2) → M)
    (hf : ∀ u, (∃ j, j ≠ q ∧ u j ≠ x j) → f u = 0) :
    ∑ u, f u = ∑ a : F2, f (Function.update x q a) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a => Function.update x q a))
    (fun u _ hu => ?_), Finset.sum_image (fun a _ b _ h => by simpa using congrFun h q)]
  apply hf
  by_contra hne
  push Not at hne
  refine hu (Finset.mem_image.mpr ⟨u q, mem_univ _, ?_⟩)
  funext j
  by_cases h : j = q
  · subst h; simp
  · simp [h, hne j h]

/-- The one-qubit matrix of an operator acting on the qubit `q` only. -/
noncomputable def loc1 (q : Q) (A : RM Q) : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => A (Pi.single q i) (Pi.single q j)

theorem loc1_apply (q : Q) (A : RM Q) (i j : F2) :
    loc1 q A i j = A (Pi.single q i) (Pi.single q j) := rfl

omit [Fintype Q] in
theorem eq_single_add_update (x : Q → F2) (q : Q) :
    x = Pi.single q (x q) + Function.update x q 0 := by
  funext j
  by_cases h : j = q
  · subst h; simp
  · simp [h]

omit [Fintype Q] in
theorem update_eq_single_add (x : Q → F2) (q : Q) (a : F2) :
    Function.update x q a = Pi.single q a + Function.update x q 0 := by
  funext j
  by_cases h : j = q
  · subst h; simp
  · simp [h]

theorem loc1_apply_update {q : Q} {A : RM Q} (hA : IsLocalMat {q} A) (x : Q → F2) (a : F2) :
    A x (Function.update x q a) = loc1 q A (x q) a := by
  have hz : ∀ j ∈ ({q} : Finset Q), (Function.update x q 0) j = 0 := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp
  calc A x (Function.update x q a)
      = A (Pi.single q (x q) + Function.update x q 0) (Pi.single q a + Function.update x q 0) := by
        rw [← eq_single_add_update, ← update_eq_single_add]
    _ = loc1 q A (x q) a := hA.2 _ _ _ hz

theorem local_zero_of_ne {q : Q} {A : RM Q} (hA : IsLocalMat {q} A) {x u : Q → F2}
    (h : ∃ j, j ≠ q ∧ u j ≠ x j) : A x u = 0 := by
  obtain ⟨j, hj, hne⟩ := h
  exact hA.1 x u ⟨j, by simpa using hj, fun h' => hne h'.symm⟩

/-- **A product of operators on `q` with an operator in the middle, in entries**:
`(A M B†)_{xy} = ∑_{a,b} A₁(x_q, a) M(x[q:=a], y[q:=b]) conj B₁(y_q, b)`. -/
theorem local_conj_apply {q : Q} {A B : RM Q} (hA : IsLocalMat {q} A) (hB : IsLocalMat {q} B)
    (M : RM Q) (x y : Q → F2) :
    (A * M * Bᴴ) x y = ∑ a : F2, ∑ b : F2, loc1 q A (x q) a *
      M (Function.update x q a) (Function.update y q b) * star (loc1 q B (y q) b) := by
  rw [Matrix.mul_apply, sum_update_eq y q _ fun v hv => by
    rw [conjTranspose_apply, local_zero_of_ne hB hv, star_zero, mul_zero]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, loc1_apply_update hB, Matrix.mul_apply, Finset.sum_mul,
    sum_update_eq x q _ fun u hu => by rw [local_zero_of_ne hA hu, zero_mul, zero_mul]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [loc1_apply_update hA]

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

/-- **An operator on `q` conjugating a replaced qubit** acts on the one-qubit state only. -/
theorem local_conj_rep {q : Q} {A B : RM Q} (hA : IsLocalMat {q} A) (hB : IsLocalMat {q} B)
    (σ : Matrix F2 F2 ℂ) (S : RM Q) :
    A * rep q σ S * Bᴴ = rep q (loc1 q A * σ * (loc1 q B)ᴴ) S := by
  simp only [rep_eq_sum_rep1, Finset.mul_sum, Finset.sum_mul, local_conj_rep1 hA hB]

/-- **A family of operators on `q` whose one-qubit matrices discard the input**
(`∑_c K_c(i,a) conj K_c(j,b) = δ_{ab} τ(i,j)`) acts by discarding `q` and preparing `τ`. -/
theorem sum_local_conj {ι : Type*} [Fintype ι] {q : Q} {K : ι → RM Q}
    (hK : ∀ c, IsLocalMat {q} (K c)) (τ : Matrix F2 F2 ℂ)
    (h : ∀ i j a b, ∑ c, loc1 q (K c) i a * star (loc1 q (K c) j b) = if a = b then τ i j else 0)
    (S : RM Q) : ∑ c, K c * S * (K c)ᴴ = rep q τ S := by
  ext x y
  rw [Matrix.sum_apply, rep_apply]
  simp only [local_conj_apply (hK _) (hK _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ c, loc1 q (K c) (x q) a * S (Function.update x q a) (Function.update y q b) *
      star (loc1 q (K c) (y q) b) = (if a = b then τ (x q) (y q) else 0) *
        S (Function.update x q a) (Function.update y q b) := by
    intro b
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [e]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem loc1_add (q : Q) (A B : RM Q) : loc1 q (A + B) = loc1 q A + loc1 q B := by
  ext i j; rfl

theorem loc1_smul (q : Q) (c : ℂ) (A : RM Q) : loc1 q (c • A) = c • loc1 q A := by
  ext i j; rfl

theorem loc1_one (q : Q) : loc1 q (1 : RM Q) = 1 := by
  ext i j
  rw [loc1_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : Pi.single q i ≠ (Pi.single q j : Q → F2) := fun h' => h (by simpa using congrFun h' q)
    simp [h, h']

theorem loc1_mul {q : Q} {A B : RM Q} (hA : IsLocalMat {q} A) (hB : IsLocalMat {q} B) :
    loc1 q (A * B) = loc1 q A * loc1 q B := by
  ext i j
  rw [loc1_apply, Matrix.mul_apply, Matrix.mul_apply, sum_update_eq (Pi.single q i) q _
    fun u hu => by rw [local_zero_of_ne hA hu, zero_mul]]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : Function.update (Pi.single q i) q a = (Pi.single q a : Q → F2) := by
    funext j'
    by_cases h : j' = q
    · subst h; simp
    · simp [h]
  rw [loc1_apply_update hA, Pi.single_eq_same, e]
  rfl

/-- The one-qubit Pauli `X^a Z^b`: `(i, j) ↦ [i = j + a] (-1)^(b j)`. -/
noncomputable def pm1 (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = j + a then sg (b * j) else 0

theorem isLocalMat_pq (q : Q) (a b : F2) : IsLocalMat {q} (pq q a b) :=
  isLocalMat_pmat (single_mem_supF q a (mem_singleton_self q))
    (single_mem_supF q b (mem_singleton_self q))

theorem loc1_pq (q : Q) (a b : F2) : loc1 q (pq q a b) = pm1 a b := by
  ext i j
  rw [loc1_apply, pq, pmat_apply, single_dotProduct, Pi.single_eq_same, pm1, Matrix.of_apply,
    ← Pi.single_add]
  congr 1
  exact propext ⟨fun h => by simpa using congrFun h q, fun h => by rw [h]⟩

end Local

/-! ### Cooling, the Hadamard gate and the preparations, on a replaced qubit -/

section Cool

open QCoh NonUnital WaitingAncillas

variable {Q : Type} [Fintype Q] [DecidableEq Q]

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

/-- **A one-qubit map on `q` sends a replaced qubit to its image**: `(Φ ⊗ id)(σ ⊗ tr_q S) =
Φ(σ) ⊗ tr_q S`, for the map `WaitingAncillas.onSite q Φ` (`Φ` on `q`, the identity on the other
qubits). -/
theorem onSite_rep (q : Q) (Φ : Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ) (σ : Matrix F2 F2 ℂ)
    (S : RM Q) : WaitingAncillas.onSite q Φ (rep q σ S) = rep q (Φ σ) S := by
  simp only [rep_eq_sum_rep1, map_sum, onSite_rep1]

theorem isLocalMat_hadamard (q : Q) : IsLocalMat {q} (Clifford.hadamard q) :=
  isLocalMat_onSite q _

theorem loc1_onSite (q : Q) (K : Matrix F2 F2 ℂ) : loc1 q (Qubit.onSite q K) = K := by
  ext i j
  rw [loc1_apply, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_update_apply]
  rw [Finset.prod_eq_one fun j' hj' => by
    have h : j' ≠ q := by simpa using hj'
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Matrix.one_apply_eq]]
  simp

theorem loc1_hadamard (q : Q) : loc1 q (Clifford.hadamard q) = Qubit.hadamard :=
  loc1_onSite q _

end Cool

/-! ### The preparations of a Clifford circuit, on a replaced qubit -/

section Prep

open QCoh

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem f2_one_add_one : (1 : F2) + 1 = 0 := rfl

theorem bf_add (a b : Bool) : bf (a + b) = bf a + bf b := by
  cases a <;> cases b <;> rfl

/-- The ideal Kraus operator of the outcome `c` of a preparation of `q` with basis `β`: measure
(`Z` for `|0⟩`, `X` for `|+⟩`) and flip back. -/
noncomputable def prepK (q : Q) (β c : Bool) : RM Q :=
  if β then pq q 0 (bf c) * Pauli.measProj (Pauli.X q) (bf c)
  else pq q (bf c) 0 * Pauli.measProj (Pauli.Z q) (bf c)

/-- The Pauli fault `f` of a preparation of `q`. -/
noncomputable def prepP (q : Q) (f : Fault) : RM Q :=
  pq q (bf f.1.1.1) (bf f.2.1.1)

theorem skraus_prep (β h p d : Bool) (q : Q) (f : Fault) (c : Bool) :
    skraus β h p d (.prep q) f c = prepP q f * prepK q β c := by
  cases β <;> simp [skraus, hkraus, baseH, baseKraus, faultX, faultZ, toF_single, prepP, prepK,
    pq]

theorem isLocalMat_prepK (q : Q) (β c : Bool) : IsLocalMat {q} (prepK q β c) := by
  unfold prepK
  split_ifs
  · exact (isLocalMat_pq q _ _).mul (isLocalMat_measProjX q _)
  · exact (isLocalMat_pq q _ _).mul (isLocalMat_measProjZ q _)

theorem isLocalMat_prepP (q : Q) (f : Fault) : IsLocalMat {q} (prepP q f) :=
  isLocalMat_pq q _ _

theorem loc1_measProjZ (q : Q) (b : F2) :
    loc1 q (Pauli.measProj (Pauli.Z q) b) = (1 / 2 : ℂ) • (1 + sg b • pm1 0 1) := by
  rw [measProj_Z, loc1_smul, loc1_add, loc1_one, loc1_smul, ← loc1_pq q 0 1, pq, Pi.single_zero]

theorem loc1_measProjX (q : Q) (b : F2) :
    loc1 q (Pauli.measProj (Pauli.X q) b) = (1 / 2 : ℂ) • (1 + sg b • pm1 1 0) := by
  rw [measProj_X, loc1_smul, loc1_add, loc1_one, loc1_smul, ← loc1_pq q 1 0, pq, Pi.single_zero]

/-- The one-qubit matrices of the Kraus operators of a preparation: `|0⟩⟨c|` and
`|+⟩⟨(-1)^c|`. -/
theorem loc1_prepK (q : Q) (β c : Bool) (i j : F2) :
    loc1 q (prepK q β c) i j = if β then (1 / 2 : ℂ) * sg (bf c * j)
      else if i = 0 ∧ j = bf c then 1 else 0 := by
  cases β
  · simp only [prepK, Bool.false_eq_true, ↓reduceIte]
    rw [loc1_mul (isLocalMat_pq q _ _) (isLocalMat_measProjZ q _), loc1_pq, loc1_measProjZ]
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> cases c <;>
      simp [Matrix.mul_apply, sum_f2, pm1, Matrix.one_apply, f2_one_add_one] <;> norm_num
  · simp only [prepK, ↓reduceIte]
    rw [loc1_mul (isLocalMat_pq q _ _) (isLocalMat_measProjX q _), loc1_pq, loc1_measProjX]
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> cases c <;>
      simp [Matrix.mul_apply, pm1, Matrix.one_apply, f2_one_add_one]

/-- The state prepared: `|0⟩⟨0|` (`β = false`) or `|+⟩⟨+|` (`β = true`). -/
noncomputable def psi (β : Bool) : Matrix F2 F2 ℂ :=
  if β then Matrix.of fun _ _ => 1 / 2 else Matrix.single 0 0 1

/-- **The preparation discards the qubit and prepares `|0⟩` or `|+⟩`**: its Kraus operators
summed over the outcome. -/
theorem sum_prepK_conj (q : Q) (β : Bool) (S : RM Q) :
    ∑ c, prepK q β c * S * (prepK q β c)ᴴ = rep q (psi β) S := by
  refine sum_local_conj (fun c => isLocalMat_prepK q β c) _ (fun i j a b => ?_) S
  simp only [loc1_prepK, Fintype.sum_bool]
  cases β
  · rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [psi]
  · rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [psi] <;> norm_num

/-- **A faulty preparation, summed over its outcome**: the qubit is discarded and `P |ψ⟩⟨ψ| P†`
prepared, `P = X^x Z^z` its Pauli fault. -/
theorem sum_skraus_prep (β h p d : Bool) (q : Q) (f : Fault) (S : RM Q) :
    ∑ c, skraus β h p d (.prep q) f c * S * (skraus β h p d (.prep q) f c)ᴴ =
      rep q (pm1 (bf f.1.1.1) (bf f.2.1.1) * psi β * (pm1 (bf f.1.1.1) (bf f.2.1.1))ᴴ) S := by
  have e : ∀ c, skraus β h p d (.prep q) f c * S * (skraus β h p d (.prep q) f c)ᴴ =
      prepP q f * (prepK q β c * S * (prepK q β c)ᴴ) * (prepP q f)ᴴ := by
    intro c
    rw [skraus_prep, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prepK_conj,
    local_conj_rep (isLocalMat_prepP q f) (isLocalMat_prepP q f), prepP, loc1_pq]

end Prep

/-! ### Reusing a qubit as it is: random Pauli, then waiting -/

section ReuseMap

open QCoh NonUnital WaitingAncillas

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Hadamard gate on `q` (`β = true`) or the identity (`β = false`). -/
noncomputable def hgate (q : Q) (β : Bool) : RM Q :=
  if β then Clifford.hadamard q else 1

/-- The one-qubit Hadamard gate (`β = true`) or the identity (`β = false`). -/
noncomputable def h1 (β : Bool) : Matrix F2 F2 ℂ :=
  if β then Qubit.hadamard else 1

theorem isLocalMat_hgate (q : Q) (β : Bool) : IsLocalMat {q} (hgate q β) := by
  unfold hgate
  split_ifs
  · exact isLocalMat_hadamard q
  · exact isLocalMat_one _

theorem loc1_hgate (q : Q) (β : Bool) : loc1 q (hgate q β) = h1 β := by
  unfold hgate h1
  split_ifs
  · exact loc1_hadamard q
  · exact loc1_one q

/-- **Waiting `k` steps** under generalized amplitude damping of decay probability `γ` towards
the ground population `η` (amplitude damping for `η = 1`), as a map of one qubit. -/
noncomputable def coolMap (γ η : ℝ) (k : ℕ) : Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ :=
  (gadChannel γ η).map ^ k

/-- **The reuse of a qubit in place of a preparation** (Gottesman, Section 15.4.3, pp. 294-295):
the qubit `q`, in whatever state the computation left it (used, entangled, correlated with the
record), gets a uniformly random Pauli (`twirl`), is left to sit for `k` steps under generalized
amplitude damping (`coolMap`), gets a Hadamard gate if the preparation is of `|+⟩` (`β = true`),
and suffers the Pauli fault `f` of the location. No fresh qubit, no reset, no measurement and no
feed-forward are used: only unitary control with classical randomness, and the bath. -/
noncomputable def reuseMap (γ η : ℝ) (k : ℕ) (β : Bool) (q : Q) (f : Fault) (S : RM Q) : RM Q :=
  prepP q f * (hgate q β * WaitingAncillas.onSite q (coolMap γ η k) (twirl q S) *
    (hgate q β)ᴴ) * (prepP q f)ᴴ

/-- **The excited population of a reused qubit**: that of the maximally mixed state after `k`
steps of cooling, `1 - η - (1 - γ) ^ k (1/2 - η)`. -/
noncomputable def reusePop (γ η : ℝ) (k : ℕ) : ℝ :=
  HCool.coolPop γ η k (1 / 2)

theorem half_one_eq_thermal : ((1 / 2 : ℂ) • (1 : Matrix F2 F2 ℂ)) = thermal (1 / 2) := by
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [thermal]
  norm_num

/-- **Waiting cools the maximally mixed qubit** to the diagonal state of excited population
`reusePop γ η k` (`HCool.gad_pow_thermal`). -/
theorem coolMap_half {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) :
    coolMap γ η k ((1 / 2 : ℂ) • 1) = thermal (1 - reusePop γ η k) := by
  rw [half_one_eq_thermal, coolMap, HCool.gad_pow_thermal hγ hγ1 hη hη1, reusePop, HCool.coolPop,
    sub_sub_cancel]

/-- **The reused qubit, in one-qubit form**: the qubit is discarded and replaced by the cooled
state, rotated by the Hadamard gate and the fault. -/
theorem reuseMap_eq {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (β : Bool) (q : Q) (f : Fault) (S : RM Q) :
    reuseMap γ η k β q f S = rep q (pm1 (bf f.1.1.1) (bf f.2.1.1) *
      (h1 β * thermal (1 - reusePop γ η k) * (h1 β)ᴴ) * (pm1 (bf f.1.1.1) (bf f.2.1.1))ᴴ) S := by
  rw [reuseMap, twirl_eq, onSite_rep, coolMap_half hγ hγ1 hη hη1,
    local_conj_rep (isLocalMat_hgate q β) (isLocalMat_hgate q β), loc1_hgate,
    local_conj_rep (isLocalMat_prepP q f) (isLocalMat_prepP q f), prepP, loc1_pq]

theorem sqrt2_inv_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Hadamard gate on a diagonal qubit: `H diag(t, 1 - t) H = ((t + (-1)^(i+j) (1 - t)) / 2)`. -/
theorem hadamard_thermal (t : ℝ) :
    Qubit.hadamard * thermal t * Qubit.hadamardᴴ =
      Matrix.of fun i j => ((t : ℂ) + sg (i + j) * ((1 - t : ℝ) : ℂ)) / 2 := by
  have hs := sqrt2_inv_mul
  have hv : (1 : ZMod 2).val = 1 := rfl
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [Matrix.mul_apply, sum_f2, Qubit.hadamard, thermal, f2_one_add_one, hv]
  · linear_combination hs
  · linear_combination (2 * (t : ℂ) - 1) * hs
  · linear_combination (2 * (t : ℂ) - 1) * hs
  · linear_combination hs

/-- **The cooled state is a preparation with a stochastic flip**, in one-qubit form:
`P H^β diag(t, 1 - t) H^β P† = t P|ψ⟩⟨ψ|P† + (1 - t) P'|ψ⟩⟨ψ|P'†`, `P' = P X` for `|0⟩` and
`P' = P Z` for `|+⟩`. -/
theorem mix_one (t : ℝ) (β : Bool) (x z : F2) :
    pm1 x z * (h1 β * thermal t * (h1 β)ᴴ) * (pm1 x z)ᴴ =
      (t : ℂ) • (pm1 x z * psi β * (pm1 x z)ᴴ) + ((1 - t : ℝ) : ℂ) •
        (pm1 (x + if β then 0 else 1) (z + if β then 1 else 0) * psi β *
          (pm1 (x + if β then 0 else 1) (z + if β then 1 else 0))ᴴ) := by
  cases β
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, conjTranspose_one,
      Matrix.mul_one, add_zero]
    ext i j
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      simp [Matrix.mul_apply, sum_f2, pm1, psi, thermal, f2_one_add_one]
  · simp only [h1, ↓reduceIte, hadamard_thermal, add_zero]
    ext i j
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      simp [Matrix.mul_apply, sum_f2, pm1, psi, f2_one_add_one] <;> ring

/-- **The reuse of a qubit is a faulty preparation with a stochastic flip** (no twirling of the
damping is assumed): the reuse map is the preparation of `B` with its fault `f` with probability
`1 - e`, and with the fault `f` followed by a bit flip (`X` for `|0⟩`, `Z` for `|+⟩`,
`Hoist.tau β true`) with probability `e = reusePop γ η k`, each summed over its outcome. -/
theorem reuseMap_eq_mix {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (k : ℕ) (β h p d : Bool) (q : Q) (f : Fault) (S : RM Q) :
    reuseMap γ η k β q f S =
      ((1 - reusePop γ η k : ℝ) : ℂ) • ∑ c, skraus β h p d (.prep q) f c * S *
          (skraus β h p d (.prep q) f c)ᴴ +
        ((reusePop γ η k : ℝ) : ℂ) • ∑ c, skraus β h p d (.prep q) (f + Hoist.tau β true) c * S *
          (skraus β h p d (.prep q) (f + Hoist.tau β true) c)ᴴ := by
  rw [reuseMap_eq hγ hγ1 hη hη1, sum_skraus_prep, sum_skraus_prep, ← rep_smul_left,
    ← rep_smul_left, ← rep_add_left, mix_one, sub_sub_cancel]
  cases β <;> simp [Hoist.tau, bf_add]

end ReuseMap

/-! ### Evolution along a program, summed over branches and coins -/

section Evo

variable {L α V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **The forward evolution along a program** in the branch `m`: the location `x` applies the
map `st x (m x.1)` of its outcome bit. -/
def evo (st : L × α → Bool → V →ₗ[ℝ] V) (P : List (L × α)) (m : L → Bool) (S : V) : V :=
  P.foldl (fun S x => st x (m x.1) S) S

theorem evo_cons (st : L × α → Bool → V →ₗ[ℝ] V) (x : L × α) (P : List (L × α)) (m : L → Bool)
    (S : V) : evo st (x :: P) m S = evo st P m (st x (m x.1) S) := rfl

theorem evo_append_single (st : L × α → Bool → V →ₗ[ℝ] V) (P : List (L × α)) (x : L × α)
    (m : L → Bool) (S : V) : evo st (P ++ [x]) m S = st x (m x.1) (evo st P m S) := by
  simp [evo, List.foldl_append]

theorem evo_congr {st st' : L × α → Bool → V →ₗ[ℝ] V} {m m' : L → Bool} :
    ∀ {P : List (L × α)}, (∀ x ∈ P, st x (m x.1) = st' x (m' x.1)) →
      ∀ S, evo st P m S = evo st' P m' S
  | [], _, _ => rfl
  | x :: P, h, S => by
    rw [evo_cons, evo_cons, h x List.mem_cons_self]
    exact evo_congr (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- The record of a run: `rec x c` updates the record at the location `x` of outcome bit `c`. -/
def recRun (rec : L × α → Bool → (L → Bool) → (L → Bool)) (P : List (L × α)) (m : L → Bool)
    (r : L → Bool) : L → Bool :=
  P.foldl (fun r x => rec x (m x.1) r) r

theorem recRun_append_single (rec : L × α → Bool → (L → Bool) → (L → Bool)) (P : List (L × α))
    (x : L × α) (m : L → Bool) (r : L → Bool) :
    recRun rec (P ++ [x]) m r = rec x (m x.1) (recRun rec P m r) := by
  simp [recRun, List.foldl_append]

theorem recRun_congr {rec rec' : L × α → Bool → (L → Bool) → (L → Bool)} {m m' : L → Bool} :
    ∀ {P : List (L × α)}, (∀ x ∈ P, rec x (m x.1) = rec' x (m' x.1)) →
      ∀ r, recRun rec P m r = recRun rec' P m' r
  | [], _, _ => rfl
  | x :: P, h, r => by
    change recRun rec P m (rec x (m x.1) r) = recRun rec' P m' (rec' x (m' x.1) r)
    rw [h x List.mem_cons_self]
    exact recRun_congr (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem not_mem_of_nodup_append {P : List (L × α)} {x : L × α}
    (h : ((P ++ [x]).map Prod.fst).Nodup) : x.1 ∉ P.map Prod.fst := by
  rw [List.map_append, List.nodup_append] at h
  exact fun hx => h.2.2 _ hx _ (by simp) rfl

theorem nodup_of_nodup_append {P : List (L × α)} {x : L × α}
    (h : ((P ++ [x]).map Prod.fst).Nodup) : (P.map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append] at h
  exact h.1

variable [DecidableEq L]

theorem update_ne_of_mem {P : List (L × α)} {l : L} (hl : l ∉ P.map Prod.fst) (m : L → Bool)
    (b : Bool) : ∀ y ∈ P, Function.update m l b y.1 = m y.1 := fun y hy =>
  Function.update_of_ne (fun h => hl (by rw [← h]; exact List.mem_map_of_mem hy)) _ _

variable [Fintype L]

/-- **Splitting a sum over branches at the label `l`.** -/
theorem sum_split {M : Type*} [AddCommMonoid M] (l : L) (f : (L → Bool) → M) :
    ∑ m, f m = ∑ m, if m l = true then 0 else f m + f (Function.update m l true) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : L → Bool => m l = true)]
  have h1 : ∑ m ∈ Finset.univ.filter (fun m : L → Bool => m l = true), f m =
      ∑ m ∈ Finset.univ.filter (fun m : L → Bool => ¬ m l = true),
        f (Function.update m l true) := by
    refine Finset.sum_nbij' (fun m => Function.update m l false) (fun m => Function.update m l true)
      (fun m _ => by simp) (fun m _ => by simp) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
    · have hm' : m l = true := by simpa using hm
      rw [Function.update_idem, Function.update_eq_self_iff.mpr hm'.symm]
    · have hm' : m l = false := by simpa using hm
      rw [Function.update_idem, Function.update_eq_self_iff.mpr hm'.symm]
    · have hm' : m l = true := by simpa using hm
      rw [Function.update_idem, Function.update_eq_self_iff.mpr hm'.symm]
  rw [h1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m l = true <;> simp [hm, add_comm]

theorem prod_update_eq (μ : L → Bool → ℝ) (d : L → Bool) (l : L) (b : Bool) :
    ∏ l', μ l' (Function.update d l b l') = μ l b * ∏ l' ∈ Finset.univ.erase l, μ l' (d l') := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

/-- **Independent coins at every location, averaged out**: a mixture over independent coins
`d l` of law `μ l` of evolutions whose location `x` uses the coin `d x.1` is the evolution with
the averaged maps. -/
theorem sum_coins (A : L × α → Bool → Bool → V →ₗ[ℝ] V) (μ : L → Bool → ℝ)
    (hμ : ∀ l, μ l false + μ l true = 1) (m : L → Bool) (P : List (L × α))
    (hP : (P.map Prod.fst).Nodup) (S : V) :
    ∑ d : L → Bool, (∏ l, μ l (d l)) • evo (fun x c => A x c (d x.1)) P m S =
      evo (fun x c => μ x.1 false • A x c false + μ x.1 true • A x c true) P m S := by
  induction P using List.reverseRecOn with
  | nil =>
    change ∑ d : L → Bool, (∏ l, μ l (d l)) • S = S
    rw [← Finset.sum_smul, ← Fintype.prod_sum (fun l b => μ l b)]
    simp [add_comm, hμ]
  | append_singleton P x ih =>
    have hl := not_mem_of_nodup_append hP
    set Abar : V →ₗ[ℝ] V := μ x.1 false • A x (m x.1) false + μ x.1 true • A x (m x.1) true
    have hE : ∀ (d : L → Bool) (b : Bool),
        evo (fun y c => A y c (Function.update d x.1 b y.1)) P m S =
          evo (fun y c => A y c (d y.1)) P m S := fun d b =>
      evo_congr (fun y hy => by rw [update_ne_of_mem hl d b y hy]) S
    simp only [evo_append_single]
    rw [← ih (nodup_of_nodup_append hP), map_sum]
    simp only [map_smul]
    rw [sum_split x.1, sum_split x.1 (fun d => (∏ l, μ l (d l)) • _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d x.1 = true
    · simp [hd]
    · have hd' : d x.1 = false := by simpa using hd
      have hw : ∏ l, μ l (d l) = μ x.1 false * ∏ l' ∈ Finset.univ.erase x.1, μ l' (d l') := by
        rw [← prod_update_eq μ d x.1 false, ← hd', Function.update_eq_self]
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Function.update_self, hE, hw,
        prod_update_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
      set R := ∏ l' ∈ Finset.univ.erase x.1, μ l' (d l')
      have e1 : μ x.1 false * R * μ x.1 false + μ x.1 true * R * μ x.1 false = μ x.1 false * R := by
        linear_combination (μ x.1 false * R) * hμ x.1
      have e2 : μ x.1 false * R * μ x.1 true + μ x.1 true * R * μ x.1 true = μ x.1 true * R := by
        linear_combination (μ x.1 true * R) * hμ x.1
      rw [add_add_add_comm, ← add_smul, ← add_smul, e1, e2]

/-- **Outcome bits of silent locations summed out**: if the record ignores the outcome of the
silent locations (`hrec`), summing over the branches is unchanged when the map of a silent
location is replaced by the sum of its two outcome maps on the outcome `0` (and `0` on the outcome
`1`). The weight `Ψ` may depend on the branch at labels outside the program. -/
theorem sum_silent (st : L × α → Bool → V →ₗ[ℝ] V) (sil : L × α → Bool)
    (rec : L × α → Bool → (L → Bool) → (L → Bool)) (hrec : ∀ x, sil x = true → ∀ c r, rec x c r = r)
    (P : List (L × α)) (hP : (P.map Prod.fst).Nodup) :
    ∀ (Ψ : (L → Bool) → (L → Bool) → V →ₗ[ℝ] W) (r0 : L → Bool) (S : V),
      (∀ m l b, l ∈ P.map Prod.fst → Ψ (Function.update m l b) = Ψ m) →
      ∑ m, Ψ m (recRun rec P m r0) (evo st P m S) =
        ∑ m, Ψ m (recRun rec P m r0) (evo (fun x c => if sil x = true then
          (if c then 0 else st x false + st x true) else st x c) P m S) := by
  induction P using List.reverseRecOn with
  | nil => intro Ψ r0 S _; rfl
  | append_singleton P x ih =>
    intro Ψ r0 S hΨ
    have hl := not_mem_of_nodup_append hP
    have hP' := nodup_of_nodup_append hP
    set st' : L × α → Bool → V →ₗ[ℝ] V := fun x c => if sil x = true then
      (if c then 0 else st x false + st x true) else st x c
    have hR : ∀ (m : L → Bool) (b : Bool), recRun rec P (Function.update m x.1 b) r0 =
        recRun rec P m r0 := fun m b =>
      recRun_congr (fun y hy => by rw [update_ne_of_mem hl m b y hy]) r0
    have hE : ∀ (m : L → Bool) (b : Bool), evo st' P (Function.update m x.1 b) S =
        evo st' P m S := fun m b => evo_congr (fun y hy => by rw [update_ne_of_mem hl m b y hy]) S
    have hΨx : ∀ m b, Ψ (Function.update m x.1 b) = Ψ m := fun m b =>
      hΨ m x.1 b (by simp)
    have hΨP : ∀ m l b, l ∈ P.map Prod.fst → Ψ (Function.update m l b) = Ψ m := fun m l b h =>
      hΨ m l b (by simp [h])
    simp only [evo_append_single, recRun_append_single]
    by_cases hs : sil x = true
    · simp only [hrec x hs]
      have ih' := ih hP' (fun m r => (Ψ m r).comp (st x (m x.1))) r0 S (fun m l b hlP => by
        have hne : l ≠ x.1 := fun h => hl (h ▸ hlP)
        simp only [hΨP m l b hlP, Function.update_of_ne hne.symm])
      simp only [LinearMap.comp_apply] at ih'
      rw [ih', sum_split x.1, sum_split x.1 (fun m => Ψ m (recRun rec P m r0) (st' x (m x.1) _))]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m x.1 = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Function.update_self, hΨx, hR, hE, st',
          hs, LinearMap.add_apply, LinearMap.zero_apply, map_add, map_zero, add_zero]
    · have hs' : ∀ c, st' x c = st x c := fun c => by simp [st', hs]
      simp only [hs']
      have ih' := ih hP' (fun m r => (Ψ m (rec x (m x.1) r)).comp (st x (m x.1))) r0 S
        (fun m l b hlP => by
          have hne : l ≠ x.1 := fun h => hl (h ▸ hlP)
          simp only [hΨP m l b hlP, Function.update_of_ne hne.symm])
      simpa only [LinearMap.comp_apply] using ih'

end Evo

/-! ### The circuit without fresh qubits -/

section Circuit

open QCoh NonUnital WaitingAncillas

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Conjugation by `K`, as a real-linear map. -/
noncomputable def conjL (K : RM Q) : RM Q →ₗ[ℝ] RM Q where
  toFun S := K * S * Kᴴ
  map_add' S T := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c S := by simp

theorem conjL_apply (K S : RM Q) : conjL K S = K * S * Kᴴ := rfl

theorem twirl_add (q : Q) (S T : RM Q) : twirl q (S + T) = twirl q S + twirl q T := by
  simp only [twirl, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

theorem twirl_smul (q : Q) (c : ℝ) (S : RM Q) : twirl q (c • S) = c • twirl q S := by
  simp only [twirl, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _

/-- The reuse of a qubit, as a real-linear map. -/
noncomputable def reuseL (γ η : ℝ) (k : ℕ) (β : Bool) (q : Q) (f : Fault) : RM Q →ₗ[ℝ] RM Q where
  toFun := reuseMap γ η k β q f
  map_add' S T := by
    simp only [reuseMap, twirl_add, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c S := by
    simp only [reuseMap, twirl_smul, LinearMap.map_smul_of_tower, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

theorem reuseL_apply (γ η : ℝ) (k : ℕ) (β : Bool) (q : Q) (f : Fault) (S : RM Q) :
    reuseL γ η k β q f S = reuseMap γ η k β q f S := rfl

/-- The real part of the trace. -/
noncomputable def reTr : RM Q →ₗ[ℝ] ℝ where
  toFun S := (trace S).re
  map_add' S T := by simp [trace_add]
  map_smul' c S := by simp [trace_smul]

variable {Out : Type} (B : STower.Circuit Out)

/-- **The Kraus step of a location** of `B` with the Pauli faults `F`. -/
noncomputable def kstep (F : B.L → Fault) (x : B.L × CSSTower.Op B.Q) (c : Bool) :
    RM B.Q →ₗ[ℝ] RM B.Q :=
  conjL (skraus (B.basis x.1) (B.had x.1) (B.ph x.1) (B.dg x.1) x.2 (F x.1) c)

/-- **The step of a circuit whose preparations are replaced by the maps `G`**: a preparation of
`q` at `l` applies `G l q`, without outcome (the outcome `1` has the map `0`); the other
locations are those of `B`, by their Kraus operators. -/
noncomputable def gstep (F : B.L → Fault) (G : B.L → B.Q → RM B.Q →ₗ[ℝ] RM B.Q)
    (x : B.L × CSSTower.Op B.Q) (c : Bool) : RM B.Q →ₗ[ℝ] RM B.Q :=
  match x.2 with
  | .prep q => if c then 0 else G x.1 q
  | .cnot _ _ _ => kstep B F x c
  | .meas _ => kstep B F x c
  | .wait _ => kstep B F x c

theorem gstep_of_not_prep (F : B.L → Fault) (G : B.L → B.Q → RM B.Q →ₗ[ℝ] RM B.Q)
    (x : B.L × CSSTower.Op B.Q) (hx : Hoist.isPrep x.2 = false) (c : Bool) :
    gstep B F G x c = kstep B F x c := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => simp [Hoist.isPrep] at hx
  | _ => rfl

/-- **The step of the circuit without fresh qubits**: a preparation of `q` is the reuse of the
qubit `q` as it is (`reuseMap`: random Pauli, `k` steps of generalized amplitude damping, a
Hadamard gate for `|+⟩`, the Pauli fault of the location), without outcome; the other locations
are those of `B`. -/
noncomputable def rstep (γ η : ℝ) (k : ℕ) (F : B.L → Fault) :
    B.L × CSSTower.Op B.Q → Bool → RM B.Q →ₗ[ℝ] RM B.Q :=
  gstep B F fun l q => reuseL γ η k (B.basis l) q (F l)

/-- The record update of a location of `B` with the faults `F`. -/
def recU (F : B.L → Fault) (x : B.L × CSSTower.Op B.Q) (c : Bool) (r : B.L → Bool) : B.L → Bool :=
  qupd x.1 x.2 (c + flipOf (B.basis x.1) (F x.1)) r

theorem qrecord_eq (F : B.L → Fault) (m : B.L → Bool) :
    B.qrecord F m = recRun (recU B F) B.prog m 0 := rfl

/-- The weight of the record `r`: the real part of the trace on the branches of record `r`. -/
noncomputable def indTr (r : B.L → Bool) (_m r' : B.L → Bool) : RM B.Q →ₗ[ℝ] ℝ :=
  if r' = r then reTr else 0

theorem indTr_apply (r m r' : B.L → Bool) (S : RM B.Q) :
    indTr B r m r' S = if r' = r then (trace S).re else 0 := by
  unfold indTr
  split_ifs <;> rfl

theorem evo_kstep (F : B.L → Fault) (m : B.L → Bool) (ρ : RM B.Q) :
    ∀ (P : List (B.L × CSSTower.Op B.Q)) (M : RM B.Q), evo (kstep B F) P m (M * ρ * Mᴴ) =
      P.foldl (fun M x => skraus (B.basis x.1) (B.had x.1) (B.ph x.1) (B.dg x.1) x.2 (F x.1)
        (m x.1) * M) M * ρ * (P.foldl (fun M x => skraus (B.basis x.1) (B.had x.1) (B.ph x.1)
          (B.dg x.1) x.2 (F x.1) (m x.1) * M) M)ᴴ
  | [], _ => rfl
  | x :: P, M => by
    rw [evo_cons, List.foldl_cons, ← evo_kstep F m ρ P]
    congr 1
    simp only [kstep, conjL_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- **The Born rule of `B` on the input `ρ` as an evolution** summed over the branches. -/
theorem recDistI_eq_evo (ρ : RM B.Q) (F : B.L → Fault) (r : B.L → Bool) :
    MTower.recDistI B ρ F r = ∑ m, indTr B r m (recRun (recU B F) B.prog m 0)
      (evo (kstep B F) B.prog m ρ) := by
  unfold MTower.recDistI
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := evo_kstep B F m ρ B.prog 1
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  rw [indTr_apply, ← qrecord_eq, h]
  rfl

/-- **The record distribution of the circuit without fresh qubits**, on the input `ρ` (any state
of all the qubits, e.g. hot), with the Pauli faults `F`: every preparation of `B` reuses its
qubit as it is (`rstep`). -/
noncomputable def reuseRec (γ η : ℝ) (k : ℕ) (ρ : RM B.Q) (F : B.L → Fault) (r : B.L → Bool) :
    ℝ :=
  ∑ m, if B.qrecord F m = r then (trace (evo (rstep B γ η k F) B.prog m ρ)).re else 0

/-- **The outcome distribution of the circuit without fresh qubits.** -/
noncomputable def reuseLaw [DecidableEq Out] (γ η : ℝ) (k : ℕ) (ρ : RM B.Q) (F : B.L → Fault)
    (o : Out) : ℝ :=
  ∑ r, if B.readout r = o then reuseRec B γ η k ρ F r else 0

theorem recU_coolFault (F : B.L → Fault) (b : B.L → Bool) :
    ∀ x ∈ B.prog, ∀ c : Bool,
      recU B (F + fun l => HCool.coolFault B l (b l)) x c = recU B F x c := by
  intro x hx c
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q =>
    have hp : Hoist.prepAt B.prog l = false := by
      rw [Hoist.prepAt_of_mem B.nodup hx]; rfl
    funext r
    simp [recU, HCool.coolFault, hp]
  | _ => rfl

end Circuit

/-! ### The circuit without fresh qubits is the circuit with stochastic preparation faults -/

section Exact

open QCoh NonUnital WaitingAncillas

variable {Out : Type} (B : STower.Circuit Out)

theorem ofReal_smul_rm {Q : Type} [Fintype Q] [DecidableEq Q] (r : ℝ) (M : RM Q) :
    ((r : ℂ)) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

theorem recU_silent (F : B.L → Fault) (x : B.L × CSSTower.Op B.Q) (hx : Hoist.isPrep x.2 = true)
    (c : Bool) (r : B.L → Bool) : recU B F x c r = r := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => rfl
  | _ => simp [Hoist.isPrep] at hx

theorem kstep_add_coolFault (F : B.L → Fault) (x : B.L × CSSTower.Op B.Q) (hx : x ∈ B.prog)
    (hp : Hoist.isPrep x.2 = false) (d : Bool) (c : Bool) :
    kstep B (F + fun l => HCool.coolFault B l d) x c = kstep B F x c := by
  have h0 : HCool.coolFault B x.1 d = 0 := by
    rw [HCool.coolFault, Hoist.prepAt_of_mem B.nodup hx, hp]
    rfl
  simp only [kstep, Pi.add_apply, h0, add_zero]

/-- **Preparations replaced by stochastic preparations, exactly**: if every preparation of `B`
is replaced by a map `G l q` which is the preparation with its fault `F l` with probability
`1 - e` and with, in addition, a flip (`Hoist.tau`) with probability `e` (each summed over its
outcome), the record distribution is that of `B` with independent flips of probability `e` at
the preparations. The proof sums the evolution over independent coins (`RCool.sum_coins`) and
over the outcomes of the preparations (`RCool.sum_silent`). -/
theorem prepMix_eq (F : B.L → Fault) {e : ℝ} (G : B.L → B.Q → RM B.Q →ₗ[ℝ] RM B.Q)
    (hG : ∀ l q, (l, CSSTower.Op.prep q) ∈ B.prog → ∀ S, G l q S =
      (1 - e) • ∑ c, skraus (B.basis l) (B.had l) (B.ph l) (B.dg l) (.prep q) (F l) c * S *
          (skraus (B.basis l) (B.had l) (B.ph l) (B.dg l) (.prep q) (F l) c)ᴴ +
        e • ∑ c, skraus (B.basis l) (B.had l) (B.ph l) (B.dg l) (.prep q)
            (F l + Hoist.tau (B.basis l) true) c * S *
          (skraus (B.basis l) (B.had l) (B.ph l) (B.dg l) (.prep q)
            (F l + Hoist.tau (B.basis l) true) c)ᴴ)
    (ρ : RM B.Q) (r : B.L → Bool) :
    ∑ m, indTr B r m (recRun (recU B F) B.prog m 0) (evo (gstep B F G) B.prog m ρ) =
      ∑ b, HCool.wB (fun _ => e) b *
        MTower.recDistI B ρ (F + fun l => HCool.coolFault B l (b l)) r := by
  set μ : B.L → Bool → ℝ := fun _ c => if c then e else 1 - e with hμdef
  have hμ : ∀ l, μ l false + μ l true = 1 := fun l => by simp [μ]
  set A : B.L × CSSTower.Op B.Q → Bool → Bool → RM B.Q →ₗ[ℝ] RM B.Q :=
    fun x c d => kstep B (F + fun l => HCool.coolFault B l d) x c with hA
  set mix : B.L × CSSTower.Op B.Q → Bool → RM B.Q →ₗ[ℝ] RM B.Q :=
    fun x c => μ x.1 false • A x c false + μ x.1 true • A x c true with hmix
  set sil : B.L × CSSTower.Op B.Q → Bool := fun x => Hoist.isPrep x.2
  have hsil : ∀ x, sil x = true → ∀ c r, recU B F x c r = r := fun x hx c r =>
    recU_silent B F x hx c r
  have hR : ∀ b : B.L → Bool, recRun (recU B (F + fun l => HCool.coolFault B l (b l))) B.prog =
      recRun (recU B F) B.prog := fun b => funext fun m => funext fun r0 =>
    recRun_congr (fun x hx => recU_coolFault B F b x hx (m x.1)) r0
  have hrhs : ∑ b, HCool.wB (fun _ => e) b *
      MTower.recDistI B ρ (F + fun l => HCool.coolFault B l (b l)) r =
      ∑ m, indTr B r m (recRun (recU B F) B.prog m 0) (evo mix B.prog m ρ) := by
    simp only [recDistI_eq_evo, hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_coins A μ hμ m B.prog B.nodup ρ, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hrhs, sum_silent (gstep B F G) sil (recU B F) hsil B.prog B.nodup (indTr B r) 0 ρ
      (fun _ _ _ _ => rfl),
    sum_silent mix sil (recU B F) hsil B.prog B.nodup (indTr B r) 0 ρ (fun _ _ _ _ => rfl)]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (evo_congr (fun x hx => ?_) ρ)
  obtain ⟨l, op⟩ := x
  by_cases hp : Hoist.isPrep op = true
  · have hq : ∃ q, op = .prep q := by
      cases op with
      | prep q => exact ⟨q, rfl⟩
      | _ => simp [Hoist.isPrep] at hp
    obtain ⟨q, rfl⟩ := hq
    have hpa : Hoist.prepAt B.prog l = true := by
      rw [Hoist.prepAt_of_mem B.nodup hx]; rfl
    simp only [sil, hp, ↓reduceIte]
    congr 1
    ext S : 1
    simp only [gstep, Bool.false_eq_true, ↓reduceIte, add_zero, mix, A,
      LinearMap.add_apply, LinearMap.smul_apply, μ]
    rw [hG l q hx S, Fintype.sum_bool, Fintype.sum_bool]
    have h0 : HCool.coolFault B l false = 0 := HCool.coolFault_false B l
    have h1 : HCool.coolFault B l true = Hoist.tau (B.basis l) true := by
      simp [HCool.coolFault, hpa]
    simp only [kstep, conjL_apply, Pi.add_apply, h0, h1, add_zero]
    module
  · have hp' : Hoist.isPrep op = false := by simpa using hp
    have hs : sil (l, op) = false := hp'
    simp only [hs, Bool.false_eq_true, ↓reduceIte, mix, A,
      kstep_add_coolFault B F (l, op) hx hp', gstep_of_not_prep B F G (l, op) hp', μ]
    rw [← add_smul]
    simp

/-- **The circuit without fresh qubits, exactly** (Gottesman, Section 15.4.3, pp. 294-295: "we
can subvert the noise process to provide fresh ancillas"): on any input `ρ`, with any Pauli
faults `F`, the record distribution of the circuit `B` whose every preparation reuses its qubit
as it is (random Pauli, `k` steps of generalized amplitude damping) is that of `B` with the
faults `F` and, independently at every preparation, a bit flip of probability
`e = reusePop γ η k` (`HCool.coolFault`: `X` after `|0⟩`, `Z` after `|+⟩`). The used qubit may be
entangled with, or correlated through the record with, the rest: the random Pauli makes the
preparation fault exactly independent. -/
theorem reuseRec_eq {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (ρ : RM B.Q) (F : B.L → Fault) (r : B.L → Bool) :
    reuseRec B γ η k ρ F r = ∑ b, HCool.wB (fun _ => reusePop γ η k) b *
      MTower.recDistI B ρ (F + fun l => HCool.coolFault B l (b l)) r := by
  rw [← prepMix_eq B F _ (fun l q _ S => by
    rw [reuseL_apply, reuseMap_eq_mix hγ hγ1 hη hη1 k (B.basis l) (B.had l) (B.ph l) (B.dg l) q
      (F l) S, ofReal_smul_rm, ofReal_smul_rm]) ρ r]
  unfold reuseRec
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [indTr_apply, qrecord_eq]
  rfl

end Exact

/-! ### Thresholds without fresh qubits -/

section Threshold

open QCoh NonUnital WaitingAncillas

variable {Out : Type}

/-- **On a circuit that prepares every qubit before using it, the input does not matter**: the
record distribution on any input of trace one is that on `|0…0⟩` (the Heisenberg evolution of
the identity is a phase, `STower.sback_fixP`). -/
theorem recDistI_eq_vac (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {ρ : RM C.Q} (hρ : trace ρ = 1) (F : C.L → Fault) :
    MTower.recDistI C ρ F = MTower.recDistI C (MTower.vac C.Q) F := by
  refine eq_of_fhat_eq fun a => ?_
  rw [MTower.fourier_recDistI, MTower.fourier_recDistI]
  have h := (sback_fixP C.basis C.had C.ph C.dg a F C.prog ∅ ∅ (by simp) hC).2
  have hvac : trace (MTower.vac C.Q) = 1 := by
    rw [Matrix.trace, Finset.sum_eq_single 0 (fun u _ hu => by simp [MTower.vac, hu]) (by simp)]
    simp [MTower.vac]
  rcases hw : C.heis F a with _ | w
  · simp [pmatO]
  · have hu : w.2.1 = 0 := funext fun q => (h w hw q (Set.notMem_empty q)).1
    have hv : w.2.2 = 0 := funext fun q => (h w hw q (Set.notMem_empty q)).2
    simp only [pmatO, pmat4, hu, hv]
    rw [show toF (0 : C.Q → Bool) = 0 from funext fun _ => rfl, pmat_zero_zero, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, trace_smul, trace_smul, hρ, hvac]

variable [DecidableEq Out]

/-- **The outcome distribution of the circuit without fresh qubits**: that of `B` with
independent stochastic bit flips of probability `reusePop γ η k` at its preparations. -/
theorem reuseLaw_eq (B : STower.Circuit Out) {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (k : ℕ) (ρ : RM B.Q) (F : B.L → Fault) (o : Out) :
    reuseLaw B γ η k ρ F o = ∑ b, HCool.wB (fun _ => reusePop γ η k) b *
      MTower.bornLawI B ρ (F + fun l => HCool.coolFault B l (b l)) o := by
  unfold reuseLaw MTower.bornLawI
  simp only [reuseRec_eq B hγ hγ1 hη hη1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

variable [Fintype Out] {I : Type} [Fintype I]

/-- **The outcome distribution of the circuit without fresh qubits** under an adversarial local
stochastic Pauli noise `ν` of the locations of `B` (the faults of a reused qubit are those of the
location of its preparation), on the input `ρ` of all its qubits. -/
noncomputable def reuseOut (B : STower.Circuit Out) (γ η : ℝ) (k : ℕ) (ρ : RM B.Q)
    (ν : AdvNoise (snoisy B) I) (o : Out) : ℝ :=
  ∑ i, ν.w i * reuseLaw B γ η k ρ (ν.real i).val o

theorem reusePop_nonneg {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1) (k : ℕ) :
    0 ≤ reusePop γ η k :=
  HCool.coolPop_nonneg hγ hγ1 hη1 (by norm_num) k

theorem reusePop_le_one {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (k : ℕ) :
    reusePop γ η k ≤ 1 :=
  HCool.coolPop_le_one hγ hγ1 hη (by norm_num) k

/-- **The preparation error of a reused qubit**: at most `(1 - η) + (1 - γ) ^ k / 2`, the entropy
of the bath plus the transient of the cooling of a maximally mixed qubit. -/
theorem reusePop_le {γ η : ℝ} (hγ1 : γ ≤ 1) (hη1 : η ≤ 1) (k : ℕ) :
    reusePop γ η k ≤ (1 - η) + (1 - γ) ^ k / 2 := by
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  unfold reusePop HCool.coolPop
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hη1)]

theorem reusePop_one (γ : ℝ) (k : ℕ) : reusePop γ 1 k = (1 - γ) ^ k / 2 := by
  unfold reusePop HCool.coolPop
  ring

/-- **The circuit without fresh qubits is the circuit with stochastic preparation faults, under
any adversarial noise**: an adversarial local stochastic Pauli noise of rates
`ν.rate + reusePop γ η k` on `B` has the outcome distribution of the circuit without fresh
qubits. -/
theorem exists_advNoise_reuse (B : STower.Circuit Out) (hB : PrepFirstH B.gates ∅ B.prog)
    {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) {ρ : RM B.Q}
    (hρ : trace ρ = 1) (ν : AdvNoise (snoisy B) I) :
    ∃ ν' : AdvNoise (snoisy B) (I × (B.L → Bool)),
      (∀ x, ν'.rate x = ν.rate x + reusePop γ η k) ∧ ν'.out = reuseOut B γ η k ρ ν := by
  set e := reusePop γ η k
  have he0 : 0 ≤ e := reusePop_nonneg hγ hγ1 hη1 k
  have he1 : e ≤ 1 := reusePop_le_one hγ hγ1 hη k
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins B ν (fun _ => HCool.coolCoin e)
    (fun _ c => by cases c <;> simp [HCool.coolCoin, he0, he1]) (fun _ => by simp [HCool.coolCoin])
    (HCool.coolFault B) (fun _ => e) (fun x => HCool.sum_coolFault_le B he0 x)
  refine ⟨ν', hrate, ?_⟩
  rw [advNoise_coins_out B ν _ _ ν' hw hr]
  funext o
  unfold reuseOut
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reuseLaw_eq B hγ hγ1 hη hη1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hI : MTower.bornLawI B ρ ((ν.real i).val + fun l => HCool.coolFault B l (b l)) =
      B.bornLaw ((ν.real i).val + fun l => HCool.coolFault B l (b l)) := by
    rw [← HCool.bornLawI_vac]
    funext o'
    unfold MTower.bornLawI
    rw [recDistI_eq_vac B hB hρ]
  rw [hI, mul_assoc]
  rfl

/-- **A threshold without fresh qubits, on the Clifford tower** (Gottesman, Section 15.4.3,
pp. 294-295). Let `C` be a Clifford circuit with `T` locations, every qubit prepared before use,
and `B` the level `l` of its tower. Start all the qubits of `B` in any state `ρ` (hot,
entangled, anything), and implement every preparation of `B` by reusing its qubit as it is: a
uniformly random Pauli, `k` steps of generalized amplitude damping `γ` towards the ground
population `η`, and a Hadamard gate for `|+⟩`. Under any adversarial local stochastic Pauli noise
of rate `p` on the locations of `B`, if `p + e ≤ p_th = 1 / 327645` with
`e = reusePop γ η k ≤ (1 - η) + (1 - γ) ^ k / 2`, the outcome distribution is within
`T p_th ((p + e) / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem towerS_reuse_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + reusePop γ η k ≤ towerThreshold) (l : ℕ) {ρ : RM (towerS C l).Q}
    (hρ : trace ρ = 1) (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (reuseOut (towerS C l) γ η k ρ ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + reusePop γ η k) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_reuse (towerS C l) (prepFirstH_towerS C hC l) hγ
    hγ1 hη hη1 k hρ ν
  rw [← hout]
  exact towerS_born_statDist_le C hC (by linarith [reusePop_nonneg hγ hγ1 hη1 k]) hth l ν'
    fun L => by rw [hrate]; linarith [hν L]

/-- **A threshold for amplitude damping without fresh qubits, on the Clifford tower**: under
amplitude damping `γ > 0` and any adversarial local stochastic Pauli noise of rate `p < p_th`,
there is a waiting time `k` such that every accuracy `ε > 0` is reached by all high enough levels
of the tower, whatever the state `ρ` of the qubits at the start, every preparation reusing its
qubit as it is. -/
theorem towerS_reuse_threshold (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ρ : RM (towerS C l).Q, trace ρ = 1 →
      ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (towerS C l)) J), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (reuseOut (towerS C l) γ 1 k ρ ν) (snoisy C).ideal ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp) (by linarith : 1 - γ < 1)
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  have he : reusePop γ 1 k = (1 - γ) ^ k / 2 := reusePop_one γ k
  obtain ⟨l₀, hl₀⟩ := WaitReset.exists_level_le 1 one_ne_zero (th := towerThreshold)
    (Nat.cast_nonneg (Fintype.card C.L)) (by rw [towerThreshold_eq]; norm_num)
    (by linarith : 0 ≤ p + reusePop γ 1 k) (by linarith) hε
  refine ⟨k, l₀, fun l hl ρ hρ J _ ν hν => ?_⟩
  have h := towerS_reuse_statDist_le C hC hp0 hγ.le hγ1 zero_le_one le_rfl k (by linarith) l hρ
    ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

end Threshold

/-! ### A bounded pool of qubits: the local tower without fresh qubits -/

section Pool

open QLocal

variable {Out : Type}

/-- **The sites of the local tower**: `140 ^ l` times those of the logical level. -/
theorem qtower_N (X : QPlaced Out) : ∀ l, (qtower X l).N = 140 ^ l * X.N
  | 0 => by simp [qtower]
  | l + 1 => by
    rw [show (qtower X (l + 1)).N = 2 * (70 * (qtower X l).N) from rfl, qtower_N X l]
    ring

/-- **The local tower acts on a bounded pool of qubits**: the level `l` has at most `140 ^ l N`
qubits, `N` the sites of the logical circuit, whatever the number of its locations (the sites
are reused by qubits whose lives do not overlap, `QLocal.slot`). -/
theorem card_qtower_Q_le (X : QPlaced Out) (l : ℕ) :
    Fintype.card (qtower X l).C.Q ≤ 140 ^ l * X.N := by
  rw [← qtower_N]
  simpa using Fintype.card_le_of_injective _ (qtower X l).inj

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The local threshold without fresh qubits** (Gottesman, Sections 15.2.2-15.2.3 and 15.4.3):
the level `l` of the local tower (nearest-neighbour `CNOT`s on two lines, at most `140 ^ l N`
qubits, `card_qtower_Q_le`), all its qubits in any state `ρ` at the start and every preparation
reusing its qubit as it is (random Pauli, `k` steps of generalized amplitude damping), under any
adversarial local stochastic Pauli noise of rate `p` with `p + reusePop γ η k ≤ p_loc`: the
outcome distribution is within `T p_loc ((p + e) / p_loc) ^ (2 ^ l)` of the ideal one. -/
theorem qtower_reuse_statDist_le (X : QPlaced Out) {r₀ : ℕ} (h0 : RangeOK X.pos X.C.prog r₀)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + reusePop γ η k ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    {ρ : RM (qtower X l).C.Q} (hρ : trace ρ = 1) (ν : AdvNoise (snoisy (qtower X l).C) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (reuseOut (qtower X l).C γ η k ρ ν) (snoisy X.C).ideal ≤ Fintype.card
        X.C.L *
      (thresholdRate (localConst r₀) 1 *
        ((p + reusePop γ η k) / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_reuse (qtower X l).C (qtower X l).prep hγ hγ1 hη
    hη1 k hρ ν
  rw [← hout]
  exact qtower_statDist_le X h0 (by linarith [reusePop_nonneg hγ hγ1 hη1 k]) hth l ν'
    fun L => by rw [hrate]; linarith [hν L]

/-- **Every Clifford circuit without fresh qubits, on a bounded pool, with an explicit bound**:
the circuit `C` laid out on two lines (`localized`), its local tower at level `l` on at most
`140 ^ l (2 N)` qubits, all of them in any state at the start, every preparation reusing its
qubit as it is; if `p + reusePop γ η k ≤ p_loc = 1 / 708971684445`. -/
theorem localize_reuse_statDist_le {N : ℕ} (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) {p γ η : ℝ} (hp0 : 0 ≤ p)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + reusePop γ η k ≤ 1 / 708971684445) (l : ℕ)
    {ρ : RM (qtower (localized C pos hC) l).C.Q} (hρ : trace ρ = 1)
    (ν : AdvNoise (snoisy (qtower (localized C pos hC) l).C) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (reuseOut (qtower (localized C pos hC) l).C γ η k ρ ν) (snoisy C).ideal ≤
      Fintype.card (localized C pos hC).C.L *
        (1 / 708971684445 * ((p + reusePop γ η k) / (1 / 708971684445)) ^ (2 ^ l)) := by
  have h := qtower_reuse_statDist_le (localized C pos hC) (rangeOK_conv_strip C pos) hp0 hγ hγ1
    hη hη1 k (by rwa [thresholdRate_localConst_two]) l hρ ν hν
  rw [thresholdRate_localConst_two] at h
  rwa [localized_ideal C pos hpos hC] at h

/-- **A threshold for amplitude damping without fresh qubits, on a bounded pool of qubits**
(Gottesman, Section 15.4.3, pp. 294-295: "we can subvert the noise process to provide fresh
ancillas ... The used ancillas will contain a lot of entropy, so we let them sit for a while.
They eventually relax back to the ground state, making them once more suitable for use. For a
weak enough amplitude damping channel, a threshold theorem is once again possible"). Let `C` be a
Clifford circuit on `N` sites, acting on prepared qubits. Under amplitude damping `γ > 0` and any
adversarial local stochastic Pauli noise of rate `p < p_loc = 1 / 708971684445`, for every
`ε > 0` there are a waiting time `k` and a level `l₀` such that every level `l ≥ l₀` of the local
tower of `C`
* acts on at most `140 ^ l (2 N)` qubits (independent of the length of `C`), and
* started in any state of these qubits, with every preparation reusing its qubit as it is (a
  random Pauli, then `k` steps of amplitude damping), has an outcome distribution within `ε` of
  the ideal one of `C`. -/
theorem localize_reuse_threshold {N : ℕ} (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) {p γ : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / 708971684445) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l →
      Fintype.card (qtower (localized C pos hC) l).C.Q ≤ 140 ^ l * (2 * N) ∧
      ∀ ρ : RM (qtower (localized C pos hC) l).C.Q, trace ρ = 1 →
        ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (qtower (localized C pos hC) l).C) J),
          (∀ L, ν.rate L ≤ p) →
          totalVariationDistance (reuseOut (qtower (localized C pos hC) l).C γ 1 k ρ ν)
              (snoisy C).ideal ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp) (by linarith : 1 - γ < 1)
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  have he : reusePop γ 1 k = (1 - γ) ^ k / 2 := reusePop_one γ k
  obtain ⟨l₀, hl₀⟩ := WaitReset.exists_level_le 1 one_ne_zero (th := 1 / 708971684445)
    (Nat.cast_nonneg (Fintype.card (localized C pos hC).C.L)) (by norm_num)
    (by linarith : 0 ≤ p + reusePop γ 1 k) (by linarith) hε
  refine ⟨k, l₀, fun l hl => ⟨card_qtower_Q_le _ l, fun ρ hρ J _ ν hν => ?_⟩⟩
  have h := localize_reuse_statDist_le C pos hpos hC hp0 hγ.le hγ1 zero_le_one le_rfl k
    (by linarith) l hρ ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

end Pool

/-! ### Clifford + `T` circuits with encoded magic states -/

section Magic

open MTower ATower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

/-- **The physical outcome distribution of a level of the Clifford + `T` tower without fresh
qubits**: every preparation of the slice of the level reuses its qubit as it is, on the input of
the level (with its encoded magic states); the controller decodes the record in time order. -/
noncomputable def reusePhysLaw (lv : ILevel A) (γ η : ℝ) (k : ℕ) (F : lv.B.L → Fault) (o : Out) :
    ℝ :=
  ∑ r, if A.C.readout (lv.dec r) = o then
    reuseRec (lv.slice (lv.dec r)) γ η k lv.inp F r else 0

omit [Fintype Out] in
theorem reusePhysLaw_eq (lv : ILevel A) {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (k : ℕ) (F : lv.B.L → Fault) (o : Out) :
    reusePhysLaw lv γ η k F o = ∑ b, HCool.wB (fun _ => reusePop γ η k) b *
      lv.physLaw (F + fun x => HCool.coolFault lv.B x (b x)) o := by
  unfold reusePhysLaw ILevel.physLaw
  calc _ = ∑ r, ∑ b, (if A.C.readout (lv.dec r) = o then HCool.wB (fun _ => reusePop γ η k) b *
        recDistI (lv.slice (lv.dec r)) lv.inp
          (F + fun x => HCool.coolFault lv.B x (b x)) r else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hc : A.C.readout (lv.dec r) = o
        · simp only [hc, ↓reduceIte]
          exact reuseRec_eq (lv.slice (lv.dec r)) hγ hγ1 hη hη1 k lv.inp F r
        · simp [hc]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp

/-- **The threshold without fresh qubits for Clifford + `T` circuits** (with encoded magic
states): the level `l`, every preparation reusing its qubit as it is (random Pauli, `k` steps of
generalized amplitude damping), on the input encoded `l` times, under any adversarial local
stochastic Pauli noise of rate `p` with `p + reusePop γ η k ≤ p_th`: the physical outcome
distribution is within `|L| p_th ((p + e) / p_th) ^ (2 ^ l)` of the adaptive Born law of `A`. -/
theorem magic_reuse_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + reusePop γ η k ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i * reusePhysLaw (ilevel A ρ l) γ η k
        (ν.real i).val o)
      (A.adaptLaw ρ) ≤ Fintype.card A.C.L *
        (towerThreshold * ((p + reusePop γ η k) / towerThreshold) ^ (2 ^ l)) := by
  set e := reusePop γ η k
  have he0 : 0 ≤ e := reusePop_nonneg hγ hγ1 hη1 k
  have he1 : e ≤ 1 := reusePop_le_one hγ hγ1 hη k
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (ilevel A ρ l).B ν
    (fun _ => HCool.coolCoin e) (fun _ c => by cases c <;> simp [HCool.coolCoin, he0, he1])
    (fun _ => by simp [HCool.coolCoin]) (HCool.coolFault (ilevel A ρ l).B) (fun _ => e)
    (fun x => HCool.sum_coolFault_le _ he0 x)
  have h := magic_statDist_le hρ (by linarith) hth l ν' fun L => by
    rw [hrate]
    linarith [hν L]
  convert h using 2
  funext o
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reusePhysLaw_eq _ hγ hγ1 hη hη1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw, hr, mul_assoc]
  rfl

/-- **Non-vacuity: the `T` gate by injection without fresh qubits**: the tower of `tInj` on the
magic state encoded `l` times, every preparation reusing its qubit with `k` steps of amplitude
damping `γ`, with `p + (1 - γ) ^ k / 2 ≤ p_th`, reproduces the statistics of `T† |+⟩` measured in
the `X` basis. -/
theorem tInj_reuse_statDist_le {p γ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hth : p + (1 - γ) ^ k / 2 ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel tInj rhoA l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i * reusePhysLaw (ilevel tInj rhoA l) γ 1 k (ν.real
        i).val o)
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        6 * (towerThreshold * ((p + (1 - γ) ^ k / 2) / towerThreshold) ^ (2 ^ l)) := by
  have h := magic_reuse_statDist_le isDensity_rhoA hp0 hγ hγ1 zero_le_one le_rfl k
    (by rwa [reusePop_one]) l ν hν
  rw [tInj_adaptLaw, reusePop_one] at h
  simpa using h

end Magic

/-! ### Non-vacuity -/

section Examples

open QLocal

variable {I : Type} [Fintype I]

/-- **Non-vacuity on the Clifford tower**: the phase circuit `S² H |0⟩` measured in the `X`
basis (ideal outcome `1`), every level of its tower started in any state, every preparation
reusing its qubit as it is with `30` steps of amplitude damping `1 / 2`, under any adversarial
noise of rate `10⁻⁶`. -/
theorem phaseMinus_reuse (l : ℕ) {ρ : RM (towerS phaseMinus l).Q} (hρ : trace ρ = 1)
    (ν : AdvNoise (snoisy (towerS phaseMinus l)) I) (hν : ∀ L, ν.rate L ≤ 1 / 1000000) :
    totalVariationDistance (reuseOut (towerS phaseMinus l) (1 / 2) 1 30 ρ ν) (fun b => if b then 1
        else 0) ≤
      5 * (towerThreshold * ((1 / 1000000 + 1 / 2 ^ 31) / towerThreshold) ^ (2 ^ l)) := by
  have he : reusePop (1 / 2) 1 30 = 1 / 2 ^ 31 := by rw [reusePop_one]; norm_num
  have h := towerS_reuse_statDist_le phaseMinus prepFirstH_phaseMinus (p := 1 / 1000000)
    (γ := 1 / 2) (η := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl 30
    (by rw [he, towerThreshold_eq]; norm_num) l hρ ν hν
  rw [phaseMinus_ideal, show Fintype.card phaseMinus.L = 5 from rfl, Nat.cast_ofNat, he] at h
  exact h

/-- **Non-vacuity on a bounded pool**: the hypotheses of `localize_reuse_threshold` hold for the
phase circuit on one site. -/
theorem phaseMinus_localize_reuse {ε : ℝ} (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l →
      Fintype.card (qtower (localized phaseMinus (id : Fin 1 → Fin 1)
        prepFirstH_phaseMinus) l).C.Q ≤ 140 ^ l * 2 ∧
      ∀ ρ, trace ρ = 1 → ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (qtower
          (localized phaseMinus (id : Fin 1 → Fin 1) prepFirstH_phaseMinus) l).C) J),
        (∀ L, ν.rate L ≤ 1 / 10 ^ 12) →
        totalVariationDistance (reuseOut (qtower (localized phaseMinus (id : Fin 1 → Fin 1)
          prepFirstH_phaseMinus) l).C (1 / 2) 1 k ρ ν) (fun b => if b then 1 else 0) ≤ ε := by
  obtain ⟨k, l₀, h⟩ := localize_reuse_threshold phaseMinus id Function.injective_id
    prepFirstH_phaseMinus (p := 1 / 10 ^ 12) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hε
  refine ⟨k, l₀, fun l hl => ⟨by simpa using (h l hl).1, fun ρ hρ J _ ν hν => ?_⟩⟩
  rw [← phaseMinus_ideal]
  exact (h l hl).2 ρ hρ J ν hν

end Examples

end RCool
