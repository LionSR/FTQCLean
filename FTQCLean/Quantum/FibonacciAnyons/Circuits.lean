/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.FibonacciAnyons.Qubits
import FTQCLean.FT.SafeSwap.Transversal
import FTQCLean.FT.Universal.GateSet

/-!
# Quantum computation by braiding Fibonacci anyons

A quantum circuit on `n` qubits is simulated by moving `4 n` Fibonacci anyons around each other. The
anyons are created in pairs from the vacuum, they are exchanged by a braid, and then the total
charges of groups of anyons are measured. For every circuit of `T` gates over a finite set of gates,
and for every `ε > 0`, there is a braid of `O(n T polylog (n T / ε))` exchanges whose measurement
distribution is within `ε` of that of the circuit (`Fibonacci.exists_braid_circuit`). The constant
and the exponent depend on the set of gates alone. So the motion of the anyons is enough for a
universal quantum computer, with no other operation between the preparation and the measurement.

The proof replaces the circuit by a Clifford + `T` word
(`HilbertMB.MemTower.FProg.exists_word_approx`), brings the two qubits of each `CNOT` together with
swaps (`NearestNeighbor.compile`), and replaces each gate on one qubit or on two neighbours by a
braid of their 4 or 8 anyons (`Fibonacci.exists_place_one`, `Fibonacci.exists_place_two`).

## Main definitions

* `Fibonacci.vacuumPairs`: the state of `2 n` pairs created from the vacuum.
* `Fibonacci.chargeAt`: the total charge of the first anyons on a fusion path.
* `Fibonacci.readout`: the bits given by the charges of the first `4 k + 2` anyons.
* `Fibonacci.braidLaw`: the measurement distribution after a braid.

## Main statements

* `Fibonacci.vacuumPairs_vac`: the pairs from the vacuum are the state `|0…0⟩` of the qubits.
* `Fibonacci.exists_braid_circuit`: braiding simulates every circuit over a finite set of gates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17; M. H. Freedman, M. Larsen and Z. Wang, *A modular functor which is
universal for quantum computation*, Commun. Math. Phys. 227 (2002).
-/

open Matrix SolovayKitaev CompilingBudget NearestNeighbor
open HilbertMB.MemTower.FProg MagicRealize
open scoped Matrix.Norms.L2Operator

namespace Fibonacci

/-! ### Preparation and measurement -/

/-- **`2 n` pairs of anyons created from the vacuum**, one pair after the other. -/
noncomputable def vacuumPairs : ∀ n : ℕ, Op (4 * n) 0
  | 0 => 1
  | n + 1 => fun a => cup (4 * n + 2) a * (cup (4 * n) a * vacuumPairs n a)

theorem cup_vac (n : ℕ) : cup n .vac =
    mapMat (P := FusionPath n .vac ⊕ FusionPath n .tau) (I := FusionPath n .vac) Sum.inl := by
  have h {A B : Type} [DecidableEq A] [DecidableEq B] :
      fromRows (1 : Matrix A A ℂ) (0 : Matrix B A ℂ) = mapMat Sum.inl := by
    ext (i | i) j <;> simp [Matrix.one_apply]
  exact h

theorem mapMat_mul_mapMat {P Q I : Type} [Fintype P] [DecidableEq P] [DecidableEq Q] (g : P → Q)
    (f : I → P) : mapMat g * mapMat f = mapMat (g ∘ f) := by
  rw [mul_mapMat]
  rfl

/-- **The pairs created from the vacuum are the encoded state `|0…0⟩`.** -/
theorem vacuumPairs_vac : ∀ n : ℕ,
    vacuumPairs n .vac = mapMat (I := FusionPath 0 .vac) fun _ => enc n 0
  | 0 => by
    ext ⟨⟩ ⟨⟩
    rfl
  | n + 1 => by
    change cup (4 * n + 2) .vac * (cup (4 * n) .vac * vacuumPairs n .vac) = _
    rw [vacuumPairs_vac n, cup_vac, cup_vac]
    exact (congrArg _ (mapMat_mul_mapMat _ _)).trans (mapMat_mul_mapMat _ _)

/-- **The total charge of the first `j` anyons** on a fusion path. For `j ≥ n` it is the total
charge `a` of all `n` anyons. -/
def chargeAt (j : ℕ) : ∀ (n : ℕ) (a : Charge), FusionPath n a → Charge
  | 0, a, _ => a
  | n + 1, .vac, p => if n < j then .vac else chargeAt j n .tau p
  | n + 1, .tau, p => if n < j then .tau else
      Sum.elim (chargeAt j n .vac) (chargeAt j n .tau) p

/-- **The measured bits**: the bit `k` is `0` if the first `4 k + 2` anyons have the total charge
`1`, and `1` if they have the total charge `τ`. -/
def readout (n : ℕ) (p : FusionPath (4 * n) .vac) : Fin n → F2 := fun k =>
  if chargeAt (4 * k + 2) (4 * n) .vac p = .vac then 0 else 1

theorem chargeAt_addQubit {n j : ℕ} (h : j ≤ n) (p : FusionPath n .vac) (c : F2) :
    chargeAt j (n + 4) .vac (addQubit p c) = chargeAt j n .vac p := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [chargeAt, ite_eq_right (show ¬n + 3 < j by omega),
      ite_eq_right (show ¬n + 2 < j by omega), ite_eq_right (show ¬n + 1 < j by omega),
      ite_eq_right (show ¬n < j by omega)]
    rfl
  · simp only [chargeAt, ite_eq_right (show ¬n + 3 < j by omega),
      ite_eq_right (show ¬n + 2 < j by omega), ite_eq_right (show ¬n + 1 < j by omega),
      ite_eq_right (show ¬n < j by omega)]
    rfl

theorem chargeAt_addQubit_last (n : ℕ) (p : FusionPath n .vac) (c : F2) :
    chargeAt (n + 2) (n + 4) .vac (addQubit p c) = if c = 0 then .vac else .tau := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [chargeAt, ite_eq_right (show ¬n + 3 < n + 2 by omega),
      ite_eq_right (show ¬n + 2 < n + 2 by omega), ite_eq_left (show n + 1 < n + 2 by omega)]
    rfl
  · simp only [chargeAt, ite_eq_right (show ¬n + 3 < n + 2 by omega),
      ite_eq_right (show ¬n + 2 < n + 2 by omega), ite_eq_left (show n + 1 < n + 2 by omega)]
    rfl

/-- The measurement gives the bits of an encoded computational basis state. -/
theorem readout_enc : ∀ (n : ℕ) (x : Fin n → F2), readout n (enc n x) = x
  | 0, _ => Subsingleton.elim _ _
  | n + 1, x => by
    rw [← Fin.snoc_init_self x, enc_snoc]
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have h := chargeAt_addQubit_last (4 * n) (enc n (Fin.init x)) (x (Fin.last n))
      refine (congrArg (fun a => if a = Charge.vac then (0 : F2) else 1) h).trans ?_
      rcases F2.eq_zero_or_eq_one (x (Fin.last n)) with h | h <;> rw [h] <;> rfl
    | cast k =>
      rw [Fin.snoc_castSucc]
      have h := chargeAt_addQubit (j := 4 * k.val + 2) (by omega) (enc n (Fin.init x))
        (x (Fin.last n))
      refine (congrArg (fun a => if a = Charge.vac then (0 : F2) else 1) h).trans ?_
      exact congrFun (readout_enc n (Fin.init x)) k

/-- The state in the column `i` of a matrix. -/
noncomputable def colState {P I : Type} (A : Matrix P I ℂ) (i : I) : EuclideanSpace ℂ P :=
  (EuclideanSpace.equiv P ℂ).symm fun p => A p i

theorem norm_colState_le {P I : Type} [Fintype P] [Fintype I] [DecidableEq I] (A : Matrix P I ℂ)
    (i : I) : ‖colState A i‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (EuclideanSpace.single i 1)
  rw [show ‖(EuclideanSpace.single i 1 : EuclideanSpace ℂ I)‖ = 1 by simp, mul_one] at h
  refine le_of_eq_of_le (congrArg _ ?_) h
  ext p
  simp [colState]

/-- **The measurement distribution of a braid**: `2 n` pairs of anyons are created from the vacuum,
the braid acts on the `4 n` anyons, and the total charges of the first `4 k + 2` anyons are
measured. -/
noncomputable def braidLaw (n : ℕ) (w : List (Fin (4 * n - 1) × Bool)) : (Fin n → F2) → ℝ :=
  fun x => ∑ p with readout n p = x,
    born (colState ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * vacuumPairs n .vac) ()) p

theorem braidLaw_eq (n : ℕ) (w : List (Fin (4 * n - 1) × Bool)) :
    braidLaw n w = fun x => ∑ p with readout n p = x,
      born (colState ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n) 0) p := by
  unfold braidLaw
  rw [vacuumPairs_vac, mul_mapMat, encMat, mul_mapMat]
  rfl

theorem norm_colState_of_isometry {P I : Type} [Fintype P] [DecidableEq I]
    {A : Matrix P I ℂ} (hA : Aᴴ * A = 1) (i : I) : ‖colState A i‖ = 1 := by
  have h : ((‖colState A i‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A) i i := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun p _ => (Complex.conj_mul' (A p i)).symm
  rw [hA, Matrix.one_apply_eq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)

theorem mul_isometry {P Q I : Type} [Fintype P] [Fintype Q] [DecidableEq Q] [DecidableEq I]
    {A : Matrix P Q ℂ} {B : Matrix Q I ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  calc (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB]

/-- A braid takes the encoded qubits to orthonormal states. -/
theorem fibRep_mul_encMat_isometry (n : ℕ) (w : List (Fin (4 * n - 1) × Bool)) :
    ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n)ᴴ *
      ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n) = 1 :=
  mul_isometry (mem_unitaryGroup_iff'.1 (fibRep (4 * n) (BraidGroup.ofWord w) .vac).property)
    (encMat_isometry n)

/-- The measurement distribution of a braid is a probability distribution. -/
theorem isProbDist_braidLaw (n : ℕ) (w : List (Fin (4 * n - 1) × Bool)) :
    IsProbDist (braidLaw n w) := by
  rw [braidLaw_eq]
  have h := isProbDist_born (norm_colState_of_isometry (fibRep_mul_encMat_isometry n w) 0)
  exact ⟨fun x => Finset.sum_nonneg fun p _ => h.nonneg p,
    (Finset.sum_fiberwise _ _ _).trans h.sum_eq_one⟩

/-- The measurement distribution of the encoded state after a gate on the qubits. -/
theorem sum_born_encMat_mul (n : ℕ) (M : Matrix (Fin n → F2) (Fin n → F2) ℂ) (x : Fin n → F2) :
    ∑ p with readout n p = x, born (colState (encMat n * M) 0) p =
      born (circuitOut M (EuclideanSpace.single 0 1)) x := by
  have h (p) : (encMat n * M) p 0 = if p = enc n (readout n p) then M (readout n p) 0 else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with hp
    · rw [Finset.sum_eq_single (readout n p), encMat, mapMat_apply, ite_eq_left hp, one_mul]
      · intro y _ hy
        rw [encMat, mapMat_apply, ite_eq_right, zero_mul]
        rintro rfl
        exact hy (readout_enc n y).symm
      · exact fun h => absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [encMat, mapMat_apply, ite_eq_right, zero_mul]
      rintro rfl
      exact hp (by rw [readout_enc])
  rw [Finset.sum_eq_single (enc n x)]
  · simp [born, colState, circuitOut, h, readout_enc]
  · intro p hp hne
    have hp' := (Finset.mem_filter.1 hp).2
    have h' : (encMat n * M) p 0 = 0 := by rw [h, hp', ite_eq_right hne]
    simp [born, colState, h']
  · intro h
    simp [readout_enc] at h

/-- **A braid that acts on the encoded qubits as a circuit up to `δ` has the measurement
distribution of the circuit up to `δ`.** -/
theorem statDist_braidLaw_le {n : ℕ} {w : List (Fin (4 * n - 1) × Bool)} {z : ℂ} (hz : ‖z‖ = 1)
    {M : Matrix (Fin n → F2) (Fin n → F2) ℂ} (hM : M ∈ unitaryGroup (Fin n → F2) ℂ) {δ : ℝ}
    (h : ‖z • ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n) - encMat n * M‖ ≤ δ) :
    statDist (braidLaw n w) (born (circuitOut M (EuclideanSpace.single 0 1))) ≤ δ := by
  set A := (fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n
  have h₁ : born (colState A 0) = born (colState (z • A) 0) := by
    funext p
    simp [born, colState, hz]
  have h₂ : colState (z • A) 0 = z • colState A 0 := rfl
  have h₃ : (encMat n * M)ᴴ * (encMat n * M) = 1 :=
    mul_isometry (encMat_isometry n) (mem_unitaryGroup_iff'.1 hM)
  rw [braidLaw_eq, h₁, ← funext (sum_born_encMat_mul n M)]
  refine (statDist_map_le (readout n) _ _).trans ((statDist_born_le ?_
    (norm_colState_of_isometry h₃ 0)).trans ?_)
  · rw [h₂, norm_smul, hz, one_mul]
    exact norm_colState_of_isometry (fibRep_mul_encMat_isometry n w) 0
  · exact (norm_colState_le (z • A - encMat n * M) 0).trans h

/-! ### The gates on one qubit and on two neighbours -/

/-- **The local gates** on a line of `n` qubits: the unitaries on one qubit and on two
neighbours. -/
def localGates (n : ℕ) : Set (Matrix (Fin n → F2) (Fin n → F2) ℂ) :=
  {M | (∃ (a : Fin n) (V : Matrix F2 F2 ℂ), V ∈ unitaryGroup F2 ℂ ∧ M = Qubit.onSite a V) ∨
    ∃ (a b : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ), G ∈ unitaryGroup (F2 × F2) ℂ ∧
      a.val + 1 = b.val ∧ M = twoSite a b G}

/-- **A braid acts on the encoded qubits as `M` up to `δ`** and a phase, with at most `L`
exchanges. -/
def ApproxBy {n : ℕ} (M : Matrix (Fin n → F2) (Fin n → F2) ℂ) (δ L : ℝ) : Prop :=
  ∃ (w : List (Fin (4 * n - 1) × Bool)) (z : ℂ), ‖z‖ = 1 ∧
    ‖z • ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n) - encMat n * M‖ ≤ δ ∧
    (w.length : ℝ) ≤ L

/-- The exponents of the Solovay–Kitaev theorem for 4 and 8 anyons are at most `10`, since
`4 m + 1 ≤ 49 ≤ (3 / 2) ^ 10` for the dimensions `m + 1 ≤ 13`. -/
theorem skExponentM_le_ten {m : ℕ} (hm : m ≤ 12) : skExponentM m ≤ 10 := by
  unfold skExponentM
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have hm' : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have h := Real.log_le_log (by positivity) (show 4 * (m : ℝ) + 1 ≤ (3 / 2) ^ 10 by
    norm_num
    linarith)
  rw [Real.log_pow] at h
  push_cast at h
  exact h

/-- **A local gate is approximated by a braid** with a number of exchanges that does not depend on
the number of qubits. -/
theorem exists_approxBy_localGates : ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}
    {M : Matrix (Fin n → F2) (Fin n → F2) ℂ}, M ∈ localGates n → ∀ {δ Λ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      1 ≤ Λ → Real.log (1 / δ) ≤ Λ → ApproxBy M δ (K * Λ ^ 10) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_braid_word_encoded (n := 4) (by omega) .vac
  obtain ⟨K₂, hK₂, h₂⟩ := exists_braid_word_encoded (n := 8) (by omega) .vac
  refine ⟨max K₁ K₂, by positivity, fun {n M} hM δ Λ hδ hδ' hΛ hl => ?_⟩
  have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ]
    linarith)
  have key {K : ℝ} {m : ℕ} (hK : 1 ≤ K) (hK' : K ≤ max K₁ K₂) (hm : m ≤ 12) :
      K * Real.log (1 / δ) ^ skExponentM m ≤ max K₁ K₂ * Λ ^ 10 := by
    have h : Real.log (1 / δ) ^ skExponentM m ≤ Λ ^ 10 := by
      calc _ ≤ Λ ^ skExponentM m := Real.rpow_le_rpow hl0 hl (skExponentM_nonneg m)
        _ ≤ Λ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ (skExponentM_le_ten hm)
        _ = Λ ^ 10 := by exact_mod_cast Real.rpow_natCast Λ 10
    exact mul_le_mul hK' h (Real.rpow_nonneg hl0 _) (by positivity)
  rcases hM with ⟨a, V, hV, rfl⟩ | ⟨a, b, G, hG, hab, rfl⟩
  · obtain ⟨w, z, hz, h, hw⟩ := h₁ (mapMat_isometry encOne_injective) hV hδ hδ'
    obtain ⟨w', hw', h'⟩ := exists_place_one h a
    refine ⟨w', z, hz, h'.le, ?_⟩
    rw [hw']
    exact hw.trans (key hK₁ (le_max_left _ _) (by decide))
  · obtain ⟨w, z, hz, h, hw⟩ := h₂ (mapMat_isometry encTwo_injective) hG hδ hδ'
    obtain ⟨w', hw', h'⟩ := exists_place_two h hab
    refine ⟨w', z, hz, h'.le, ?_⟩
    rw [hw']
    exact hw.trans (key hK₂ (le_max_right _ _) (by decide))

/-- **The errors of the gates of a circuit add up**, and so do the numbers of exchanges. -/
theorem ApproxBy.prod {n : ℕ} {δ L : ℝ} : ∀ {l : List (Matrix (Fin n → F2) (Fin n → F2) ℂ)},
    (∀ M ∈ l, M ∈ unitaryGroup (Fin n → F2) ℂ ∧ ApproxBy M δ L) →
      ApproxBy l.prod (l.length * δ) (l.length * L)
  | [], _ => ⟨[], 1, norm_one, by simp [BraidGroup.ofWord], by simp⟩
  | M :: l, h => by
    obtain ⟨hM, w₁, z₁, hz₁, h₁, hw₁⟩ := h M List.mem_cons_self
    obtain ⟨w₂, z₂, hz₂, h₂, hw₂⟩ := ApproxBy.prod fun N hN => h N (List.mem_cons_of_mem _ hN)
    have hl : l.prod ∈ unitaryGroup (Fin n → F2) ℂ :=
      Submonoid.list_prod_mem _ fun N hN => (h N (List.mem_cons_of_mem _ hN)).1
    refine ⟨w₁ ++ w₂, z₁ * z₂, by rw [norm_mul, hz₁, hz₂, one_mul], ?_, ?_⟩
    · set U₁ := fibRep (4 * n) (BraidGroup.ofWord w₁) .vac with hU₁
      set U₂ := fibRep (4 * n) (BraidGroup.ofWord w₂) .vac with hU₂
      have hU : fibRep (4 * n) (BraidGroup.ofWord (w₁ ++ w₂)) .vac = U₁ * U₂ := by
        rw [BraidGroup.ofWord_append, map_mul, Pi.mul_apply]
      have key : (z₁ * z₂) • ((U₁ * U₂).val * encMat n) - encMat n * (M :: l).prod =
          z₁ • (U₁.val * (z₂ • (U₂.val * encMat n) - encMat n * l.prod)) +
            (z₁ • (U₁.val * encMat n) - encMat n * M) * l.prod := by
        rw [List.prod_cons, Submonoid.coe_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_sub, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
        abel
      rw [hU, key, List.length_cons]
      push_cast
      have e₁ : ‖z₁ • (U₁.val * (z₂ • (U₂.val * encMat n) - encMat n * l.prod))‖ ≤
          l.length * δ := by
        rw [norm_smul, hz₁, one_mul]
        refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans h₂)
        exact norm_le_one_of_mem_unitary U₁.property
      have e₂ : ‖(z₁ • (U₁.val * encMat n) - encMat n * M) * l.prod‖ ≤ δ :=
        (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (norm_le_one_of_mem_unitary hl)).trans h₁)
      linarith [norm_add_le (z₁ • (U₁.val * (z₂ • (U₂.val * encMat n) - encMat n * l.prod)))
        ((z₁ • (U₁.val * encMat n) - encMat n * M) * l.prod)]
    · rw [List.length_append, List.length_cons]
      push_cast
      linarith

theorem mapMat_mem_unitaryGroup {I : Type} [Fintype I] [DecidableEq I] {f : I → I}
    (hf : Function.Injective f) : mapMat f ∈ unitaryGroup I ℂ :=
  mem_unitaryGroup_iff'.2 (mapMat_isometry hf)

theorem swap4_mem_unitaryGroup : swap4 ∈ unitaryGroup (F2 × F2) ℂ := by
  have h : swap4 = mapMat Prod.swap := by
    ext x y
    rw [mapMat_apply]
    rfl
  exact h ▸ mapMat_mem_unitaryGroup Prod.swap_injective

theorem cnot4_mem_unitaryGroup : Universality.CliffordTGate.cnotLocal ∈ unitaryGroup (F2 × F2) ℂ :=
    by
  have h : Universality.CliffordTGate.cnotLocal = mapMat fun y : F2 × F2 => (y.1, y.2 + y.1) := by
    ext x y
    rw [mapMat_apply]
    rfl
  rw [h]
  refine mapMat_mem_unitaryGroup fun x y hxy => ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
  exact Prod.ext h₁ (add_right_cancel (h₂.trans (by rw [h₁])))

theorem flipQubits_mem_unitaryGroup {G : Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : G ∈ unitaryGroup (F2 × F2) ℂ) : flipQubits G ∈ unitaryGroup (F2 × F2) ℂ :=
  reindex_mem_unitaryGroup (Equiv.prodComm F2 F2) G hG

/-- A unitary on two qubits is unitary on the register. -/
theorem twoSite_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {G : Matrix (F2 × F2) (F2 × F2) ℂ} (hG : G ∈ unitaryGroup (F2 × F2) ℂ) :
    twoSite a b G ∈ unitaryGroup (ι → F2) ℂ := by
  have he : Function.Injective ![a, b] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have h : twoSite a b G = CompilingEmbedded.embMat ![a, b]
      (reindex (finTwoArrowEquiv F2).symm (finTwoArrowEquiv F2).symm G) := by
    ext x y
    have hr : (∀ k, k ≠ a → k ≠ b → x k = y k) ↔ ∀ i, (∀ k, ![a, b] k ≠ i) → x i = y i := by
      simp [Fin.forall_fin_two, eq_comm]
    rw [twoSite, of_apply, CompilingEmbedded.embMat_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hr.1 h₁) h₂
    · exact absurd (hr.2 h₂) h₁
    · rfl
  rw [h]
  exact CompilingEmbedded.embMat_mem_unitary he (reindex_mem_unitaryGroup _ G hG)

theorem mem_unitaryGroup_of_mem_localGates {n : ℕ} {M : Matrix (Fin n → F2) (Fin n → F2) ℂ}
    (hM : M ∈ localGates n) : M ∈ unitaryGroup (Fin n → F2) ℂ := by
  rcases hM with ⟨a, V, hV, rfl⟩ | ⟨a, b, G, hG, hab, rfl⟩
  · exact Universality.onSite_mem_unitaryGroup a hV
  · refine twoSite_mem_unitaryGroup (fun h => ?_) hG
    rw [h] at hab
    omega

/-- The gates of the nearest-neighbour version of a unitary gate are unitary. -/
theorem mem_unitaryGroup_of_mem_downBlock {n : ℕ} {a : Fin n} {G : Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : G ∈ unitaryGroup (F2 × F2) ℂ) : ∀ (b : ℕ) (hb : b < n), ∀ g ∈ downBlock a G b hb,
      g.G ∈ unitaryGroup (F2 × F2) ℂ
  | b, hb, g, hg => by
    rw [downBlock] at hg
    split_ifs at hg with h
    · rw [List.mem_singleton.1 hg]
      exact hG
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | hg | rfl
      · exact swap4_mem_unitaryGroup
      · exact mem_unitaryGroup_of_mem_downBlock hG (b - 1) (by omega) g hg
      · exact swap4_mem_unitaryGroup

theorem circuitMatrix_eq_prod {n : ℕ} (C : List (Gate2 (Fin n))) :
    circuitMatrix C = (C.reverse.map Gate2.toMatrix).prod := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [circuitMatrix_cons, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

/-- **A gate of a Clifford + `T` word is a product of at most `2 n` local gates.** -/
theorem exists_localGates {n : ℕ} (g : RGate (Fin n)) :
    ∃ l : List (Matrix (Fin n → F2) (Fin n → F2) ℂ), (∀ M ∈ l, M ∈ localGates n) ∧
      l.prod = g.mat ∧ l.length ≤ 2 * n := by
  have one {a : Fin n} {V : Matrix F2 F2 ℂ} (hV : V ∈ unitaryGroup F2 ℂ) :
      ∃ l : List (Matrix (Fin n → F2) (Fin n → F2) ℂ), (∀ M ∈ l, M ∈ localGates n) ∧
        l.prod = Qubit.onSite a V ∧ l.length ≤ 2 * n :=
    ⟨[Qubit.onSite a V], fun M hM => .inl ⟨a, V, hV, List.mem_singleton.1 hM⟩,
      List.prod_singleton, by have := a.isLt; simp; omega⟩
  have rot (θ : ℝ) : Qubit.rot θ ∈ unitaryGroup F2 ℂ := by
    rw [Universality.rot_eq_rotAxis_ez]
    exact (mem_specialUnitaryGroup_iff.1
      (Universality.rotAxis_mem_specialUnitaryGroup Universality.normSq3_ez θ)).1
  cases g with
  | had j => exact one Universality.qubitHadamard_mem_unitaryGroup
  | t j => exact one (rot _)
  | tdg j => exact one (rot _)
  | cx c t h =>
    set g : Gate2 (Fin n) := ⟨c, t, Universality.CliffordTGate.cnotLocal⟩ with hg
    have hu : ∀ g' ∈ compileGate g, g'.G ∈ unitaryGroup (F2 × F2) ℂ := by
      intro g' hg'
      unfold compileGate at hg'
      split_ifs at hg'
      · exact mem_unitaryGroup_of_mem_downBlock cnot4_mem_unitaryGroup _ _ _ hg'
      · exact mem_unitaryGroup_of_mem_downBlock
          (flipQubits_mem_unitaryGroup cnot4_mem_unitaryGroup) _ _ _ hg'
      · rw [List.mem_singleton.1 hg']
        exact cnot4_mem_unitaryGroup
    have hnn : ∀ g' ∈ compileGate g, g'.IsNN := fun g' hg' =>
      isNN_of_mem_compile (C := [g]) (fun g₀ hg₀ => by rw [List.mem_singleton.1 hg₀]; exact h) g'
        (List.mem_flatMap.2 ⟨g, List.mem_singleton_self g, hg'⟩)
    refine ⟨(compileGate g).reverse.map Gate2.toMatrix, fun M hM => .inr ?_, ?_, ?_⟩
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hM
      rw [List.mem_reverse] at hg'
      rcases hnn g' hg' with h' | h'
      · exact ⟨g'.a, g'.b, g'.G, hu g' hg', h', rfl⟩
      · exact ⟨g'.b, g'.a, flipQubits g'.G, flipQubits_mem_unitaryGroup (hu g' hg'), h',
          twoSite_comm _ _ _⟩
    · rw [← circuitMatrix_eq_prod, compileGate_matrix]
      ext x y
      change twoSite c t Universality.CliffordTGate.cnotLocal x y = Clifford.cnot c t x y
      rw [twoSite, Clifford.cnot, of_apply, of_apply, Universality.CliffordTGate.cnotLocal,
          of_apply, ← ite_and]
      refine ite_congr (propext ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩) (fun _ => rfl) fun _ => rfl
      · obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂
        funext k
        rcases eq_or_ne k t with rfl | hk
        · rw [Function.update_self, h₃]
        · rw [Function.update_of_ne hk]
          rcases eq_or_ne k c with rfl | hk'
          · exact h₂
          · exact h₁ k hk' hk
      · rintro rfl
        exact ⟨fun k _ hk => Function.update_of_ne hk _ _,
          Prod.ext (Function.update_of_ne h _ _) (Function.update_self _ _ _)⟩
    · rw [List.length_map, List.length_reverse]
      have := c.isLt
      rcases length_compileGate_le g with h' | h'
      · omega
      · exact absurd (Fin.ext (by omega)) h

/-! ### The simulation of quantum circuits -/

/-- The logarithm of the accuracy of one gate, for `N` gates in place of `T ≤ x`: it is at most a
constant times `log (2 + x / ε)`. -/
theorem log_gate_accuracy_le {B N x ε : ℝ} (hB : 1 ≤ B) (hN : 0 ≤ N) (hx : 1 ≤ x) (hε : 0 < ε)
    (hε' : ε < 1) (h : N + 1 ≤ B * x * Real.log (2 + x / ε) ^ 4) :
    Real.log (1 / (ε / (2 * (N + 1)))) ≤ (Real.log (2 * B) + 5) * Real.log (2 + x / ε) := by
  have hxε : x ≤ x / ε := le_div_self (by positivity) hε hε'.le
  set Λ := Real.log (2 + x / ε)
  have hΛ : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hB' : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have h₁ : 1 / (ε / (2 * (N + 1))) ≤ 2 * B * Λ ^ 4 * (2 + x / ε) := by
    rw [one_div_div, div_le_iff₀ hε]
    have h₂ : 2 * B * Λ ^ 4 * (2 + x / ε) * ε = 2 * B * Λ ^ 4 * (2 * ε + x) := by
      field_simp
    rw [h₂]
    have : 0 ≤ B * Λ ^ 4 * ε := by positivity
    nlinarith
  calc _ ≤ Real.log (2 * B * Λ ^ 4 * (2 + x / ε)) := Real.log_le_log (by positivity) h₁
    _ = Real.log (2 * B) + 4 * Real.log Λ + Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ _ := by
        have := Real.log_le_sub_one_of_pos (show 0 < Λ by linarith)
        nlinarith

/-- **Braiding Fibonacci anyons simulates every quantum circuit over a finite set of gates.** For a
finite family of unitary gates, each on at least one qubit, there is a constant `K` such that for
every circuit `c` of `T` gates of the family on `n` qubits and every `ε > 0` there is a braid of
`4 n` anyons with at most `K n T log (2 + n T / ε) ^ 14` exchanges whose measurement distribution is
within `ε` of that of `c`. The anyons are created in pairs from the vacuum, and the charges of
groups of anyons are measured after the braid; there is no other operation. -/
theorem exists_braid_circuit {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] (U : ∀ g, unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (c : List (Σ g, κ g ↪ Fin n)) {ε : ℝ}, 0 < ε →
      ∃ w : List (Fin (4 * n - 1) × Bool),
        (w.length : ℝ) ≤ polyBound K 14 (n * c.length) ε ∧
        statDist (braidLaw n w) (gateSetLaw U c) ≤ ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_word_approx U
  obtain ⟨K₂, hK₂, h₂⟩ := exists_approxBy_localGates
  set B : ℝ := 32 * K₁ + 1
  have hB : 1 ≤ B := by linarith
  set A : ℝ := Real.log (2 * B) + 5
  have hA : 1 ≤ A := by linarith [Real.log_nonneg (show 1 ≤ 2 * B by linarith)]
  refine ⟨B * K₂ * A ^ 10, by positivity, fun {n} c {ε} hε => ?_⟩
  have hpoly : 0 ≤ polyBound (B * K₂ * A ^ 10) 14 (n * c.length) ε := by
    unfold polyBound
    have : 0 ≤ Real.log (2 + ((n * c.length : ℕ) : ℝ) / ε) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((n * c.length : ℕ) : ℝ) / ε := by positivity
      linarith)
    positivity
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact ⟨[], by simpa using hpoly,
      (statDist_le_one (isProbDist_braidLaw n _) (isProbDist_gateSetLaw _ _)).trans hε1⟩
  obtain ⟨gl, hgl, hd⟩ := h₁ c (half_pos hε)
  choose f hf₁ hf₂ hf₃ using exists_localGates (n := n)
  set l := gl.reverse.flatMap f with hl
  have hprod : l.prod = (gl.reverse.map RGate.mat).prod := by
    rw [hl, List.flatMap_def, List.prod_flatten, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g _ => hf₂ g)
  have hlen : (l.length : ℝ) ≤ 2 * n * gl.length := by
    have h : l.length ≤ gl.reverse.length * (2 * n) := by
      rw [hl, List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (2 * n) fun x hx => ?_).trans (by simp)
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      exact hf₃ g
    rw [List.length_reverse] at h
    have h' : (l.length : ℝ) ≤ gl.length * (2 * n) := by exact_mod_cast h
    linarith
  have hloc : ∀ M ∈ l, M ∈ localGates n := fun M hM => by
    obtain ⟨g, -, hM⟩ := List.mem_flatMap.1 hM
    exact hf₁ g M hM
  have hu : l.prod ∈ unitaryGroup (Fin n → F2) ℂ :=
    Submonoid.list_prod_mem _ fun M hM => mem_unitaryGroup_of_mem_localGates (hloc M hM)
  have key {δ L : ℝ} (h : ApproxBy l.prod δ L) (hδ : δ ≤ ε / 2)
      (hL : L ≤ polyBound (B * K₂ * A ^ 10) 14 (n * c.length) ε) :
      ∃ w : List (Fin (4 * n - 1) × Bool),
        (w.length : ℝ) ≤ polyBound (B * K₂ * A ^ 10) 14 (n * c.length) ε ∧
        statDist (braidLaw n w) (gateSetLaw U c) ≤ ε := by
    obtain ⟨w, z, hz, h, hw⟩ := h
    refine ⟨w, hw.trans hL, ?_⟩
    have h' := statDist_braidLaw_le hz hu h
    rw [hprod] at h'
    linarith [statDist_triangle (braidLaw n w) (wordLaw gl) (gateSetLaw U c),
      show statDist (braidLaw n w) (wordLaw gl) ≤ δ from h']
  rcases Nat.eq_zero_or_pos (n * c.length) with h0 | h0
  · have hc : c = [] := by
      cases c with
      | nil => rfl
      | cons x c =>
        have := (x.2 (Classical.arbitrary _)).isLt
        simp at h0
        omega
    have hgl0 : gl = [] := by
      rw [hc, polyBound] at hgl
      simpa using hgl
    have hl0 : l = [] := by rw [hl, hgl0]; rfl
    refine key (δ := 0) (L := 0) ?_ (by positivity) hpoly
    rw [hl0]
    simpa using ApproxBy.prod (n := n) (δ := 0) (L := 0) (l := []) (by simp)
  · set x : ℝ := ((n * c.length : ℕ) : ℝ) with hx
    have hx1 : 1 ≤ x := by
      rw [hx]
      exact_mod_cast h0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_mul_pos_right h0
    have hxε : x ≤ x / ε := le_div_self (by positivity) hε hε1.le
    set Λ := Real.log (2 + x / ε) with hΛ
    have hΛ1 : 1 ≤ Λ := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith
    have hgl' : (gl.length : ℝ) ≤ 16 * K₁ * c.length * Λ ^ 4 := by
      have hT : (c.length : ℝ) ≤ x := by
        rw [hx]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) c.length]
      have h2 : Real.log (2 + c.length / (ε / 2)) ≤ 2 * Λ := by
        have hle : 2 + c.length / (ε / 2) ≤ (2 + x / ε) ^ 2 := by
          have e : (c.length : ℝ) / (ε / 2) = 2 * (c.length / ε) := by field_simp
          have : (c.length : ℝ) / ε ≤ x / ε := div_le_div_of_nonneg_right hT hε.le
          have : 0 ≤ x / ε := by positivity
          nlinarith
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        exact_mod_cast this
      have h3 : 0 ≤ Real.log (2 + c.length / (ε / 2)) := Real.log_nonneg (by
        have : (0 : ℝ) ≤ c.length / (ε / 2) := by positivity
        linarith)
      calc (gl.length : ℝ) ≤ K₁ * c.length * Real.log (2 + c.length / (ε / 2)) ^ 4 := hgl
        _ ≤ K₁ * c.length * (2 * Λ) ^ 4 := by gcongr
        _ = _ := by ring
    have hN : (l.length : ℝ) + 1 ≤ B * x * Λ ^ 4 := by
      have e : (l.length : ℝ) ≤ 32 * K₁ * x * Λ ^ 4 := by
        calc (l.length : ℝ) ≤ 2 * n * gl.length := hlen
          _ ≤ 2 * n * (16 * K₁ * c.length * Λ ^ 4) := by gcongr
          _ = _ := by
            rw [hx]
            push_cast
            ring
      have h4 : 1 ≤ x * Λ ^ 4 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hΛ1)
      calc _ ≤ 32 * K₁ * x * Λ ^ 4 + x * Λ ^ 4 := add_le_add e h4
        _ = _ := by ring
    have hN0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    set δ : ℝ := ε / (2 * (l.length + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlog := log_gate_accuracy_le hB hN0 hx1 hε hε1 hN
    refine key (ApproxBy.prod fun M hM => ⟨mem_unitaryGroup_of_mem_localGates (hloc M hM),
      h₂ (hloc M hM) hδ0 hδ1 (one_le_mul_of_one_le_of_one_le hA hΛ1) hlog⟩) ?_ ?_
    · rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · calc (l.length : ℝ) * (K₂ * (A * Λ) ^ 10) ≤ B * x * Λ ^ 4 * (K₂ * (A * Λ) ^ 10) := by
            gcongr
            linarith
        _ = _ := by
            unfold polyBound
            ring

end Fibonacci
