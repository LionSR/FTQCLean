/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MergeSplit.LogicalState
import FTQCLean.FT.SweepRule.Unitary.Environment
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# The measurement-free circuit as a channel: the trace distance

The operators of `Environment.lean` are now isometries, and after the half round `h` they may depend
on the discarded ancillas of the half rounds before (`IsAdversary`). Then the operators `envCirc`,
over all states of the discarded ancillas, are the Kraus operators of a channel
(`sum_envCirc`). For a mixture over local stochastic fault sets:

* `memory_threshold`: **the state of the data and a reference system after the circuit is within
  trace distance `2 (T + 1) L⁴ ε^(⌊L/4⌋ / (2 · rate 4 · placeCount 4))`,
  `ε = causes · r / thresholdRate 4`, of the state before it** (the bound of `circuit_threshold`).
-/

open Finset Matrix PersistentEnv
open LinearCode (sgn)
open scoped ComplexOrder Kronecker

namespace SweepRule.Unitary

/-! ### Families of matrices with `∑ Mᴴ M = 1` -/

section Complete

variable {ι m : Type*} {n : Type} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]

theorem sum_dotProduct {M : ι → Matrix m n ℂ} (h : ∑ x, (M x)ᴴ * M x = 1) (v w : n → ℂ) :
    ∑ x, star (M x *ᵥ v) ⬝ᵥ (M x *ᵥ w) = star v ⬝ᵥ w := by
  simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← dotProduct_sum, ← sum_mulVec, h, one_mulVec]

theorem dotProduct_isometry {M : Matrix m n ℂ} (h : Mᴴ * M = 1) (v w : n → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

theorem sum_eq_one {M : ι → Matrix m n ℂ}
    (h : ∀ v w, ∑ x, star (M x *ᵥ v) ⬝ᵥ (M x *ᵥ w) = star v ⬝ᵥ w) : ∑ x, (M x)ᴴ * M x = 1 := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one] at h1
  rw [Matrix.sum_apply]
  refine Eq.trans h1 ?_
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

omit [Fintype n] in
theorem sum_kronecker_eq_one {M : ι → Matrix m n ℂ} (h : ∑ x, (M x)ᴴ * M x = 1) (E : Type)
    [Fintype E] [DecidableEq E] :
    ∑ x, (M x ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (M x ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
  rw [IndependentNoise.sum_kronecker_one, h, one_kronecker_one]

omit [Fintype n] in
theorem kronecker_isometry {M : Matrix m n ℂ} (h : Mᴴ * M = 1) (E : Type) [Fintype E]
    [DecidableEq E] : (M ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (M ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, h, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one]

end Complete

/-! ### The gates are isometries -/

theorem star_sgn (a : F2) : star (sgn a) = sgn a := by
  rcases isSign_sgn a with h | h <;> simp [h]

/-- `dualize` preserves inner products. -/
theorem dualize_dotProduct {D : Type} [Fintype D] [DecidableEq D] {δ : D → D}
    (hδ : Function.Involutive δ) (φ χ : Vec D) :
    star (dualize δ φ) ⬝ᵥ dualize δ χ = star φ ⬝ᵥ χ := by
  have h : ∀ φ χ : Vec D, star (dualize δ φ) ⬝ᵥ χ = star φ ⬝ᵥ dualize δ χ := fun φ χ => by
    change ∑ y, star (_ * ∑ x, sgn (x ⬝ᵥ (y ∘ δ)) * φ x) * χ y =
      ∑ x, star (φ x) * (_ * ∑ y, sgn (y ⬝ᵥ (x ∘ δ)) * χ y)
    simp only [star_mul', star_sum, star_sgn, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show x ⬝ᵥ (y ∘ δ) = y ⬝ᵥ (x ∘ δ) by rw [← dotProduct_comp hδ, dotProduct_comm]]
    simp
    ring
  rw [h, dualize_dualize hδ]

variable {L : ℕ} [NeZero L]

theorem join_dotProduct (Φ Ψ : State (Dat L) (Anc L)) :
    star (join Φ) ⬝ᵥ join Ψ = ∑ a, ∑ y, star (Φ y a) * Ψ y a := by
  rw [← Fintype.sum_prod_type', dotProduct, ← (Equiv.sumArrowEquivProdArrow _ _ _).sum_comp]
  rfl

theorem gate_dotProduct (σ : Step) (Φ Ψ : State (Dat L) (Anc L)) :
    star (join (gate σ Φ)) ⬝ᵥ join (gate σ Ψ) = star (join Φ) ⬝ᵥ join Ψ := by
  rw [join_dotProduct, join_dotProduct]
  cases σ with
  | prep => rfl
  | cx b s => exact sum_congr rfl fun a _ =>
      Equiv.sum_comp (Equiv.addRight (a ᵥ* mat b s)) fun y => star (Φ y a) * Ψ y a
  | had =>
    rw [sum_comm, sum_comm (s := univ (α := Anc L → F2))]
    exact sum_congr rfl fun y _ =>
      dualize_dotProduct (δ := id) (fun _ => rfl) (Φ y) (Ψ y)
  | ccz m =>
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    simp only [gate, cczL, star_mul', star_sgn]
    rcases isSign_sgn (ctl m a ⬝ᵥ y) with h | h <;> simp [h]

omit [NeZero L] in
theorem join_split (φ : (Anc L ⊕ Dat L → F2) → ℂ) : join (split φ) = φ :=
  funext fun s => congrArg φ (Sum.elim_comp_inl_inr s)

theorem isometry_of_dotProduct {m : Type*} {n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {f : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (h : ∀ v w, star (f v) ⬝ᵥ f w = star v ⬝ᵥ w) :
    f.toMatrix'ᴴ * f.toMatrix' = 1 := by
  have h1 := sum_eq_one (ι := Unit) (M := fun _ => f.toMatrix') fun v w => by
    simpa only [univ_unique, sum_singleton, LinearMap.toMatrix'_mulVec] using h v w
  simpa using h1

theorem inj_isometry :
    (injLin (L := L)).toMatrix'ᴴ * (injLin (L := L)).toMatrix' = 1 :=
  isometry_of_dotProduct fun φ χ => by
    have h : (injLin φ, injLin χ) = (join (gate .had (zero φ)), join (gate .had (zero χ))) := by
      have h1 : ∀ φ : Vec (Dat L), join (gate .had (zero φ)) = injLin φ := fun φ =>
        funext fun s => by simp [injLin, join, gate, hadL, zero, plus, LinearCode.sgn_zero]
      rw [h1, h1]
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, gate_dotProduct, join_dotProduct]
    simp [zero, dotProduct, apply_ite]

theorem out_complete : ∑ k, (outLin (L := L) k).toMatrix'ᴴ * (outLin k).toMatrix' = 1 :=
  sum_eq_one fun φ χ => by
    simp only [LinearMap.toMatrix'_mulVec]
    rw [← join_split φ, ← join_split χ, join_dotProduct]
    exact sum_congr rfl fun k _ => dualize_dotProduct dualDat_involutive _ _

theorem step_isometry (ks : ℕ → Anc L → F2) {i : ℕ} (hi : ¬ (i % 11 = 0 ∧ i ≠ 0)) :
    (stepLin ks i).toMatrix'ᴴ * (stepLin ks i).toMatrix' = 1 :=
  isometry_of_dotProduct fun φ χ => by
    change star (join (step ks i (split φ))) ⬝ᵥ join (step ks i (split χ)) = _
    rw [step, step, ite_eq_right hi, ite_eq_right hi, gate_dotProduct, join_split, join_split]

theorem step_reset (ks : ℕ → Anc L → F2) (h : ℕ) :
    (stepLin ks (11 * h + 11)).toMatrix' = injLin.toMatrix' * (outLin (ks h)).toMatrix' := by
  rw [← LinearMap.toMatrix'_comp]
  refine congrArg _ (LinearMap.ext fun φ => ?_)
  change join (step ks _ _) = _
  rw [step, ite_eq_left (by omega), show (11 * h + 11) % 11 = 0 by omega,
    show (11 * h + 11) / 11 - 1 = h by omega]
  rfl

/-! ### The circuit is a channel -/

variable {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}

/-- **An adversary** for the fault set `Φ`: after the step `i` the isometry `U ks i` acts on the
faulty qubits and the environment `E`. It may depend on the ancillas `ks j` that were discarded
before, in the half rounds `j < i / 11`. -/
structure IsAdversary (Φ : Finset (CLoc T L)) (U : (ℕ → Anc L → F2) → ℕ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) : Prop where
  /-- The operators act on the faulty qubits and the environment. -/
  mem : ∀ ks i, U ks i ∈ interactionsOn (faultyAt Φ i)
  /-- The operators are isometries. -/
  isometry : ∀ ks i, (U ks i)ᴴ * U ks i = 1
  /-- The operators do not depend on ancillas that are discarded later. -/
  causal : ∀ ks ks' i, (∀ j < i / 11, ks j = ks' j) → U ks i = U ks' i

/-- The states of the discarded ancillas of the first `n` half rounds. -/
def ext {n : ℕ} (k : Fin n → Anc L → F2) (j : ℕ) : Anc L → F2 :=
  if h : j < n then k ⟨j, h⟩ else 0

/-- The state of the register and the environment after `n` steps. -/
noncomputable def envState (U : (ℕ → Anc L → F2) → ℕ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) (ks : ℕ → Anc L → F2)
    (v : (Anc L ⊕ Dat L → F2) × E → ℂ) (n : ℕ) : (Anc L ⊕ Dat L → F2) × E → ℂ :=
  seqState (fun i => (stepLin ks i).toMatrix' ⊗ₖ (1 : Matrix E E ℂ)) (U ks) v n

variable {Φ : Finset (CLoc T L)} {U : (ℕ → Anc L → F2) → ℕ →
  Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}

theorem envState_succ (ks : ℕ → Anc L → F2) (v : (Anc L ⊕ Dat L → F2) × E → ℂ) (n : ℕ) :
    envState U ks v (n + 1) = U ks n *ᵥ
      ((stepLin ks n).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ envState U ks v n) := rfl

theorem stepLin_congr {ks ks' : ℕ → Anc L → F2} {n : ℕ}
    (hk : n % 11 = 0 ∧ n ≠ 0 → ks (n / 11 - 1) = ks' (n / 11 - 1)) :
    stepLin ks n = stepLin ks' n := by
  refine LinearMap.ext fun φ => congrArg join (?_ : step ks n (split φ) = step ks' n (split φ))
  by_cases h0 : n % 11 = 0 ∧ n ≠ 0
  · rw [step, step, hk h0]
  · rw [step, step, ite_eq_right h0, ite_eq_right h0]

theorem envState_congr (hU : IsAdversary Φ U) {ks ks' : ℕ → Anc L → F2} {h : ℕ}
    (hk : ∀ j < h, ks j = ks' j) (v : (Anc L ⊕ Dat L → F2) × E → ℂ) (n : ℕ)
    (hn : n ≤ 11 * h + 11) : envState U ks v n = envState U ks' v n := by
  induction n with
  | zero => simp only [envState, seqState]
  | succ n ih =>
    rw [envState_succ, envState_succ, ih (by omega), stepLin_congr fun h0 => hk _ (by omega),
      hU.causal ks ks' n fun j hj => hk j (by omega)]

/-- Inside a half round the steps preserve inner products. -/
theorem envState_dotProduct (hU : IsAdversary Φ U) (ks : ℕ → Anc L → F2) (h : ℕ)
    (v w : (Anc L ⊕ Dat L → F2) × E → ℂ) (m : ℕ) (hm : m < 11) :
    star (envState U ks v (11 * h + m + 1)) ⬝ᵥ envState U ks w (11 * h + m + 1) =
      star ((stepLin ks (11 * h)).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ envState U ks v (11 * h)) ⬝ᵥ
        ((stepLin ks (11 * h)).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ envState U ks w (11 * h)) := by
  induction m with
  | zero => rw [add_zero, envState_succ, envState_succ, dotProduct_isometry (hU.isometry ks _)]
  | succ m ih =>
    rw [envState_succ, envState_succ, dotProduct_isometry (hU.isometry ks _),
      dotProduct_isometry (kronecker_isometry (step_isometry ks (by omega)) E), ← add_assoc,
      ih (by omega)]

theorem sum_snoc {n : ℕ} (f : (ℕ → Anc L → F2) → ℂ) : ∑ k : Fin (n + 1) → Anc L → F2, f (ext k) =
    ∑ k : Fin n → Anc L → F2, ∑ x, f (ext (Fin.snoc (α := fun _ => Anc L → F2) k x)) := by
  rw [← (Fin.snocEquiv fun _ => Anc L → F2).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

omit [NeZero L] in
theorem ext_snoc {n : ℕ} (k : Fin n → Anc L → F2) (x : Anc L → F2) :
    (∀ j < n, ext (Fin.snoc (α := fun _ => Anc L → F2) k x) j = ext k j) ∧
      ext (Fin.snoc (α := fun _ => Anc L → F2) k x) n = x := by
  refine ⟨fun j hj => ?_, by simp [ext, Fin.snoc]⟩
  simp [ext, Fin.snoc, hj, Nat.lt_succ_of_lt hj]

/-- After a half round, the sum over the states of the ancillas discarded before. -/
theorem sum_envState (hU : IsAdversary Φ U) (v w : (Anc L ⊕ Dat L → F2) × E → ℂ) (h : ℕ) :
    ∑ k : Fin h → Anc L → F2, star (envState U (ext k) v (11 * h + 11)) ⬝ᵥ
      envState U (ext k) w (11 * h + 11) = star v ⬝ᵥ w := by
  induction h with
  | zero =>
    rw [univ_unique, sum_singleton]
    exact (envState_dotProduct hU _ 0 v w 10 (by omega)).trans
      (dotProduct_isometry (kronecker_isometry (step_isometry _ (by omega)) E) _ _)
  | succ h ih =>
    rw [sum_snoc fun ks => star (envState U ks v _) ⬝ᵥ envState U ks w _, ← ih]
    refine sum_congr rfl fun k _ => ?_
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (sum_dotProduct (sum_kronecker_eq_one out_complete E) _ _)
    obtain ⟨h1, h2⟩ := ext_snoc k x
    rw [envState_dotProduct hU _ (h + 1) v w 10 (by omega), show 11 * (h + 1) = 11 * h + 11 by ring,
      step_reset, h2, envState_congr hU h1 v _ le_rfl, envState_congr hU h1 w _ le_rfl,
      ← Matrix.one_mul (1 : Matrix E E ℂ), mul_kronecker_mul, Matrix.one_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_isometry (kronecker_isometry inj_isometry E)]

/-- The circuit is the last measurement after `11 * (2 * (T + L) + 1) + 11` steps. -/
theorem envCirc_mulVec (Φ : Finset (CLoc T L)) (U : (ℕ → Anc L → F2) → ℕ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) (ks : ℕ → Anc L → F2)
    (v : (Dat L → F2) × E → ℂ) : envCirc Φ ks (U ks) *ᵥ v =
      ((outLin (ks (2 * (T + L) + 1))).toMatrix' ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ
        envState U ks (injLin.toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ v)
          (11 * (2 * (T + L) + 1) + 11) := by
  simp only [envCirc, SeqGadget.envEval, LinearMap.compMultilinearMap_apply, stepProd_apply,
    sandwich, LinearMap.coe_mk, AddHom.coe_mk, gadget]
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    prod_mulVec (fun i => (stepLin ks i).toMatrix' ⊗ₖ (1 : Matrix E E ℂ)) (U ks)]
  rfl

/-- **The circuit with an adversary is a channel**: the operators `envCirc`, over the states of all
discarded ancillas, satisfy `∑ Kᴴ K = 1`. -/
theorem sum_envCirc (hU : IsAdversary Φ U) :
    ∑ k : Fin (2 * (T + L) + 1 + 1) → Anc L → F2,
      (envCirc Φ (ext k) (U (ext k)))ᴴ * envCirc Φ (ext k) (U (ext k)) = 1 := by
  refine sum_eq_one fun v w => ?_
  simp only [envCirc_mulVec]
  rw [sum_snoc fun ks => star ((outLin (ks (2 * (T + L) + 1))).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ
    envState U ks _ _) ⬝ᵥ ((outLin (ks _)).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *ᵥ envState U ks _ _),
    ← dotProduct_isometry (kronecker_isometry inj_isometry E) v w, ← sum_envState hU]
  refine sum_congr rfl fun k _ => ?_
  refine Eq.trans (sum_congr rfl fun x _ => ?_)
    (sum_dotProduct (sum_kronecker_eq_one out_complete E) _ _)
  obtain ⟨h1, h2⟩ := ext_snoc k x
  rw [h2, envState_congr hU h1 _ _ le_rfl, envState_congr hU h1 _ _ le_rfl]

/-! ### The state of the data and the reference system -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The state of the data and the reference system `R`, with the environment `E` traced out, for the
state vector `Ψ` of data, environment and reference. -/
noncomputable def reduced (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    Matrix ((Dat L → F2) × R) ((Dat L → F2) × R) ℂ :=
  ∑ e, vecMulVec (fun p => Ψ ((p.1, e), p.2)) (star fun p => Ψ ((p.1, e), p.2))

/-- **The state of the data and the reference system after the circuit** with the adversary `U`: the
discarded ancillas and the environment are traced out. -/
noncomputable def output (Φ : Finset (CLoc T L)) (U : (ℕ → Anc L → F2) → ℕ →
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    (Ψ : ((Dat L → F2) × E) × R → ℂ) : Matrix ((Dat L → F2) × R) ((Dat L → F2) × R) ℂ :=
  ∑ k : Fin (2 * (T + L) + 1 + 1) → Anc L → F2,
    reduced ((envCirc Φ (ext k) (U (ext k)) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ Ψ)

omit [DecidableEq E] [DecidableEq R] in
theorem reduced_state (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    (reduced Ψ).PosSemidef ∧ (reduced Ψ).trace = star Ψ ⬝ᵥ Ψ := by
  refine ⟨posSemidef_sum _ fun e _ => posSemidef_vecMulVec_self_star _, ?_⟩
  simp only [reduced, trace_sum, trace_vecMulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- The output is a state. -/
theorem output_state (hU : IsAdversary Φ U) (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    (output Φ U Ψ).PosSemidef ∧ (output Φ U Ψ).trace = star Ψ ⬝ᵥ Ψ := by
  refine ⟨posSemidef_sum _ fun k _ => (reduced_state _).1, ?_⟩
  rw [output, trace_sum, sum_congr rfl fun k _ => (reduced_state _).2]
  exact sum_dotProduct (sum_kronecker_eq_one (sum_envCirc hU) R) Ψ Ψ

omit [DecidableEq E] in
theorem env_mulVec (V : Matrix E E ℂ) (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    (((1 : Matrix (Dat L → F2) (Dat L → F2) ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ Ψ =
      fun q => (V *ᵥ fun e => Ψ ((q.1.1, e), q.2)) q.1.2 := by
  funext ⟨⟨y, e⟩, r⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]
  simp

/-- **If the data decouple, the encoded state is exactly preserved**, with its entanglement with the
reference system. -/
theorem output_eq (hΦ : Decouples Φ) (hU : IsAdversary Φ U) {Ψ : ((Dat L → F2) × E) × R → ℂ}
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) : output Φ U Ψ = reduced Ψ := by
  choose V hV using fun ks => hΦ E ks (U ks) (hU.mem ks)
  obtain ⟨ψ, hψ, h0⟩ := exists_isCode L
  have hc : ∀ a b : E → ℂ, ∑ k : Fin (2 * (T + L) + 1 + 1) → Anc L → F2,
      star (V (ext k) *ᵥ a) ⬝ᵥ (V (ext k) *ᵥ b) = star a ⬝ᵥ b := fun a b => by
    let F : (E → ℂ) → ((Dat L → F2) × E) × Unit → ℂ := fun a q => ψ q.1.1 * a q.1.2
    have h1 : ∀ ks a, (envCirc Φ ks (U ks) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ F a =
        F (V ks *ᵥ a) := fun ks a => by
      rw [hV ks Unit (F a) fun e _ => by
        have h : (fun y => ψ y * a e) = a e • ψ := funext fun y => mul_comm _ _
        exact h ▸ (codeSp L).smul_mem (a e) hψ, env_mulVec]
      funext q
      simp only [F, mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have h2 : ∀ a b, star (F a) ⬝ᵥ F b = (star ψ ⬝ᵥ ψ) * (star a ⬝ᵥ b) := fun a b => by
      simp only [F, dotProduct, Fintype.sum_prod_type, univ_unique, sum_singleton, Pi.star_apply,
        star_mul', sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
    have h3 := sum_dotProduct (sum_kronecker_eq_one (sum_envCirc hU) Unit) (F a) (F b)
    simp only [h1, h2, ← mul_sum] at h3
    exact mul_left_cancel₀ (fun h => h0 (dotProduct_star_self_eq_zero.1 h)) h3
  ext ⟨y, r⟩ ⟨y', r'⟩
  have h2 := hc (fun e => Ψ ((y', e), r')) fun e => Ψ ((y, e), r)
  simp only [dotProduct, Pi.star_apply, mul_comm (star _)] at h2
  simp only [output, hV _ R Ψ hΨ, reduced, env_mulVec, Matrix.sum_apply]
  exact h2

open Classical in
/-- **A local circuit without measurement for Toom's rule on the 4D toric code is a memory for
arbitrary noise on random faulty locations.**

`Ψ` is a unit vector of data, environment and a reference system `R`, with encoded data. The set `Φ`
of faulty locations is random, local stochastic with the rate `p ≤ r ^ 7`, where
`causes · r ≤ Dim.thresholdRate 4` and `8 ≤ L`, on `T` rounds, and `L + 1` rounds without faults
follow. For every `Φ` there is an adversary `U Φ` (`IsAdversary`): an
isometry after every step on the faulty qubits and an environment that is never renewed. Then the
state of data and reference after the circuit, averaged over `Φ`, has at most the trace distance on
the right (half the trace norm) from the state before it. The bound is that of `circuit_threshold`.
It is below `1` only for `r` well below `Dim.thresholdRate 4 / causes` (an astronomically small
rate), and for each such `r` it tends to `0` as `L → ∞`.

The noise model is that of Aharonov and Ben-Or, arXiv:quant-ph/9906129, Section 2.10, without their
constant factor, and contains the adversarial independent stochastic noise of Aliferis, Gottesman
and Preskill, arXiv:quant-ph/0504218. For what is not covered see `decouples_threshold`. The
environment is one finite system for all `Φ`, and the adversary reads the discarded ancillas in the
standard basis. -/
theorem memory_threshold (hL : 8 ≤ L) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpr : p ≤ r ^ 7) (hθ : causes * r ≤ Dim.thresholdRate 4) {w : Finset (CLoc T L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {U : Finset (CLoc T L) → (ℕ → Anc L → F2) → ℕ →
      Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hU : ∀ Φ, IsAdversary Φ (U Φ)) {Ψ : ((Dat L → F2) × E) × R → ℂ}
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (∑ Φ, (w Φ : ℂ) • output Φ (U Φ) Ψ) (reduced Ψ) ≤
      2 * ((T + 1 : ℕ) * L ^ 4 * (causes * r / Dim.thresholdRate 4) ^
        (((L / 4 : ℕ) : ℝ) / (2 * Dim.rate 4 * Dim.placeCount 4))) := by
  refine (LogicalQubits.traceDistance_mixture_le hw.nonneg hw.sum_eq_one (fun Φ _ => ?_)
    (reduced_state Ψ).1 ((reduced_state Ψ).2.trans h1) (fun Φ => ¬ Decouples Φ)
    fun Φ _ h => output_eq (not_not.1 h) (hU Φ) hΨ).trans
    (decouples_threshold hL hp hr hr1 hpr hθ hw)
  exact ⟨(output_state (hU Φ) Ψ).1, (output_state (hU Φ) Ψ).2.trans h1⟩

end SweepRule.Unitary
