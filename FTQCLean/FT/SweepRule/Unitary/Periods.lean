/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.PeriodMemory
import FTQCLean.FT.SweepRule.Unitary.Linked

/-!
# The measurement-free circuit as a product of half rounds

`fullOp J g O N ks h` is the product of `h` half rounds: new ancillas `J`, eleven steps `g m`, each
followed by an operator `N i`, and the ancillas discarded in the state `ks j` by `O (ks j)`.

* `envCirc_eq`: the circuit with an environment of `Environment.lean` is such a product.
* `fullOp_pauli`: with Pauli operators after the steps it is the circuit `circ`, up to a phase.
* `exists_amplitudes`: **the amplitudes of the fault sets of the circuit**, if every step has
  amplitudes (`PeriodAmplitudes.Amplitudes`).
-/

open Finset Matrix LocalFamilies BathFamilies PeriodAmplitudes PersistentEnv
open scoped Kronecker

namespace SweepRule.Unitary

section Product

variable {K D A : Type*} [Fintype K] [Fintype D] [DecidableEq D]

/-- The first `m` steps of a half round, after new ancillas `J`. -/
def halfOp (J : Matrix K D ℂ) (g N : ℕ → Matrix K K ℂ) : ℕ → Matrix K D ℂ
  | 0 => J
  | m + 1 => N m * (g m * halfOp J g N m)

/-- The product of `h` half rounds. The steps are numbered through all half rounds. -/
def fullOp (J : Matrix K D ℂ) (g : ℕ → Matrix K K ℂ) (O : A → Matrix D K ℂ)
    (N : ℕ → Matrix K K ℂ) (ks : ℕ → A) : ℕ → Matrix D D ℂ
  | 0 => 1
  | h + 1 => O (ks h) * halfOp J g (fun m => N (11 * h + m)) 11 * fullOp J g O N ks h

theorem fullOp_congr {J : Matrix K D ℂ} {g : ℕ → Matrix K K ℂ} {O : A → Matrix D K ℂ}
    {N : ℕ → Matrix K K ℂ} {ks ks' : ℕ → A} {h : ℕ} (hk : ∀ j < h, ks j = ks' j) :
    fullOp J g O N ks h = fullOp J g O N ks' h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [fullOp, fullOp, hk h h.lt_succ_self, ih fun j hj => hk j (by omega)]

/-- The product of the half rounds is the sequence of all steps, if the first step of a half round
is `J * O k`. -/
theorem fullOp_mulVec [DecidableEq K] {J : Matrix K D ℂ} {g G : ℕ → Matrix K K ℂ}
    {O : A → Matrix D K ℂ} (N : ℕ → Matrix K K ℂ) {ks : ℕ → A} (h0 : g 0 = 1)
    (hG : ∀ h, ∀ m < 11, (m ≠ 0 ∨ h = 0) → G (11 * h + m) = g m)
    (hR : ∀ h, G (11 * h + 11) = J * O (ks h)) (v : D → ℂ) (h : ℕ) :
    O (ks h) *ᵥ seqState G N (J *ᵥ v) (11 * h + 11) = fullOp J g O N ks (h + 1) *ᵥ v := by
  have key : ∀ h m, m < 11 → seqState G N (J *ᵥ v) (11 * h + m + 1) =
      halfOp J g (fun m => N (11 * h + m)) (m + 1) *ᵥ (fullOp J g O N ks h *ᵥ v) := by
    have hstep : ∀ h m, m + 1 < 11 → seqState G N (J *ᵥ v) (11 * h + m + 1) =
        halfOp J g (fun m => N (11 * h + m)) (m + 1) *ᵥ (fullOp J g O N ks h *ᵥ v) →
        seqState G N (J *ᵥ v) (11 * h + (m + 1) + 1) =
          halfOp J g (fun m => N (11 * h + m)) (m + 1 + 1) *ᵥ (fullOp J g O N ks h *ᵥ v) :=
      fun h m hm ih => by
        rw [seqState, halfOp, ← mulVec_mulVec, ← mulVec_mulVec, ← ih,
          hG h (m + 1) hm (.inl (by omega)), add_assoc]
    intro h
    induction h with
    | zero =>
      intro m hm
      induction m with
      | zero =>
        rw [seqState, halfOp, halfOp, h0, hG 0 0 hm (.inr rfl), h0, Matrix.one_mul, one_mulVec,
          fullOp, one_mulVec, show seqState G N (J *ᵥ v) (11 * 0) = J *ᵥ v from rfl, mulVec_mulVec]
      | succ m ih => exact hstep 0 m hm (ih (by omega))
    | succ h ihh =>
      intro m hm
      induction m with
      | zero =>
        have h1 := ihh 10 (by omega)
        rw [seqState, halfOp, halfOp, h0, Matrix.one_mul, add_zero, mul_add, mul_one, hR,
          show 11 * h + 11 = 11 * h + 10 + 1 by ring, h1, fullOp]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      | succ m ih => exact hstep (h + 1) m hm (ih (by omega))
  rw [show 11 * h + 11 = 11 * h + 10 + 1 by ring, key h 10 (by omega), fullOp]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

end Product

variable {L : ℕ} [NeZero L]

/-- The steps of a half round as matrices. -/
noncomputable def gateMat (m : ℕ) : Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ :=
  (stepLin (fun _ => 0) m).toMatrix'

theorem gateMat_zero : gateMat (L := L) 0 = 1 :=
  (congrArg _ (LinearMap.ext fun φ => join_split φ :
    stepLin (fun _ => 0) 0 = (LinearMap.id : ((Anc L ⊕ Dat L → F2) → ℂ) →ₗ[ℂ] _))).trans
      LinearMap.toMatrix'_id

theorem stepLin_eq (ks : ℕ → Anc L → F2) (h : ℕ) {m : ℕ} (hm : m < 11) (h1 : m ≠ 0 ∨ h = 0) :
    (stepLin ks (11 * h + m)).toMatrix' = gateMat m := by
  refine congrArg _ (LinearMap.ext fun φ => congrArg join
    (?_ : step ks (11 * h + m) (split φ) = step (fun _ => 0) m (split φ)))
  rw [step, step, ite_eq_right (by omega), ite_eq_right (by omega),
    show (11 * h + m) % 11 = m % 11 by omega]

/-- The half rounds of the circuit with an environment `E`. -/
noncomputable def envFull {E : Type} [Fintype E] [DecidableEq E]
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    (ks : ℕ → Anc L → F2) (h : ℕ) : Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ :=
  fullOp (injLin.toMatrix' ⊗ₖ 1) (fun m => gateMat m ⊗ₖ 1) (fun k => (outLin k).toMatrix' ⊗ₖ 1)
    U ks h

/-- The half rounds of the circuit without an environment. -/
noncomputable def sysFull (N : ℕ → Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ)
    (ks : ℕ → Anc L → F2) (h : ℕ) : Matrix (Dat L → F2) (Dat L → F2) ℂ :=
  fullOp injLin.toMatrix' gateMat (fun k => (outLin k).toMatrix') N ks h

/-- **The circuit with an environment is the product of its half rounds.** -/
theorem envCirc_eq {T : ℕ} (Φ : Finset (CLoc T L)) {E : Type} [Fintype E] [DecidableEq E]
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    (ks : ℕ → Anc L → F2) : envCirc Φ ks U = envFull U ks (2 * (T + L) + 1 + 1) := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [envCirc_mulVec Φ (fun _ => U) ks v, envFull, ← fullOp_mulVec U
    (G := fun i => (stepLin ks i).toMatrix' ⊗ₖ 1) (by rw [gateMat_zero, one_kronecker_one])
    (fun h m hm h1 => by rw [stepLin_eq ks h hm h1]) fun h => by
      rw [step_reset, ← mul_kronecker_mul, Matrix.one_mul]]
  rfl

/-- **With Pauli operators the product is the circuit of the frames**, up to a phase. -/
theorem fullOp_pauli (P : ℕ → Pauli (Anc L ⊕ Dat L)) (ks : ℕ → Anc L → F2) (ψ : Vec (Dat L))
    (h : ℕ) : ∃ c : ℂ, sysFull (fun i => Pauli.toMatrix (P i)) ks (h + 1) *ᵥ ψ =
      c • circ (frames P) ks ψ (h + 1) := by
  obtain ⟨c, -, hc⟩ := seqState_eq ks P ψ h 10 (by omega)
  refine ⟨c, ?_⟩
  rw [sysFull, ← fullOp_mulVec _ (G := fun i => (stepLin ks i).toMatrix')
    (O := fun k => (outLin k).toMatrix') gateMat_zero
    (fun h m hm h1 => stepLin_eq ks h hm h1) (fun h => step_reset ks h),
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  refine (congrArg (outLin (ks h)) hc).trans ?_
  rw [map_smul]
  rfl

/-! ### Amplitudes -/

variable {T : ℕ} {E X : Type} [Fintype E] [DecidableEq E] [Zero X] [DecidableEq X]

/-- The number of the step of a location. -/
def idx (l : CLoc T L) : ℕ := 11 * l.1.1 + l.1.2

/-- The locations in the steps `a, …, b - 1`. -/
def between (T L a b : ℕ) [NeZero L] : Finset (CLoc T L) := {l | a ≤ idx l ∧ idx l < b}

theorem between_union {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    Disjoint (between T L b c) (between T L a b) ∧
      between T L b c ∪ between T L a b = between T L a c := by
  constructor
  · refine Finset.disjoint_left.2 fun l h1 h2 => ?_
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    omega
  · ext l
    simp only [between, mem_union, mem_filter, mem_univ, true_and]
    omega

variable {η : ℝ} {W : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
  {f : ℕ → (CLoc T L → X → ℂ) → Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ}

open LocalDecoder.Sweep.Circuit (amplitudes_unit_mul amplitudes_mul_unit)

/-- The amplitudes of a part of a half round. -/
theorem amplitudes_halfOp (hW : ∀ i, ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
      (between T L i (i + 1)) η (fun Φ _ => K Φ) (fun _ => W i) fun _ => f i) (h : ℕ) :
    ∀ m ≤ 11, ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
      (between T L (11 * h) (11 * h + m)) η (fun Φ _ => K Φ)
      (fun _ => halfOp (injLin.toMatrix' ⊗ₖ (1 : Matrix E E ℂ)) (fun m => gateMat m ⊗ₖ 1)
        (fun m => W (11 * h + m)) m)
      fun _ v => halfOp injLin.toMatrix' gateMat (fun m => f (11 * h + m) v) m := by
  intro m hm
  induction m with
  | zero =>
    have h1 : between T L (11 * h) (11 * h + 0) = ∅ := by
      ext l
      simp only [between, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [h1]
    exact ⟨_, amplitudes_const (S := CLoc T L) (X := X) (E := E) (R := Unit) η
      (C := fun _ => injLin.toMatrix') (by simpa using inj_isometry)⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih (by omega)
    obtain ⟨K', hK'⟩ := hW (11 * h + m)
    have h1 := amplitudes_const (S := CLoc T L) (X := X) (E := E) (R := Unit) η
      (C := fun _ => gateMat (L := L) m)
      (by rw [univ_unique, sum_singleton]; exact step_isometry (fun _ => 0) (by omega))
    have h2 := amplitudes_unit_mul (Finset.disjoint_empty_left _) h1 hK
    rw [empty_union] at h2
    obtain ⟨h3, h4⟩ := between_union (T := T) (L := L) (a := 11 * h) (b := 11 * h + m)
      (c := 11 * h + m + 1) (by omega) (by omega)
    have h5 := amplitudes_unit_mul h3 hK' h2
    rw [h4] at h5
    exact ⟨_, h5⟩

/-- **The amplitudes of the fault sets of the circuit.** The outcomes `k` are the states of the
discarded ancillas. -/
theorem exists_amplitudes (hW : ∀ i, ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
      (between T L i (i + 1)) η (fun Φ _ => K Φ) (fun _ => W i) fun _ => f i) (h : ℕ) :
    ∃ K : Finset (CLoc T L) → (Fin h → Anc L → F2) → _, Amplitudes (between T L 0 (11 * h)) η K
      (fun k => envFull W (ext k) h) fun k v => sysFull (fun i => f i v) (ext k) h := by
  induction h with
  | zero =>
    have h1 : between T L 0 (11 * 0) = ∅ := by
      ext l
      simp [between]
    rw [h1]
    have h2 := amplitudes_const (S := CLoc T L) (X := X) (E := E) (R := Fin 0 → Anc L → F2) η
      (C := fun _ => (1 : Matrix (Dat L → F2) (Dat L → F2) ℂ)) (by simp)
    simp only [one_kronecker_one] at h2
    exact ⟨_, h2⟩
  | succ h ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := amplitudes_halfOp hW h 11 le_rfl
    have h1 := amplitudes_mul_unit (Finset.disjoint_empty_left _)
      (amplitudes_const (S := CLoc T L) (X := X) (E := E) η (out_complete (L := L))) hK'
    rw [empty_union] at h1
    obtain ⟨h2, h3⟩ := between_union (T := T) (L := L) (a := 0) (b := 11 * h) (c := 11 * h + 11)
      (by omega) (by omega)
    have h4 := (h1.mul h2 hK).reindex (Fin.snocEquiv fun _ => Anc L → F2).symm
    rw [h3] at h4
    have h5 : ∀ k : Fin (h + 1) → Anc L → F2, ext k h = k (Fin.last h) ∧
        ∀ j < h, ext k j = ext (Fin.init k) j := fun k => by
      refine ⟨by simp [ext, Fin.last], fun j hj => ?_⟩
      simp [ext, hj, Nat.lt_succ_of_lt hj, Fin.init]
    have h6 : (fun k : Fin (h + 1) → Anc L → F2 => envFull W (ext k) (h + 1)) = fun k =>
        (outLin (k (Fin.last h))).toMatrix' ⊗ₖ (1 : Matrix E E ℂ) *
          halfOp (injLin.toMatrix' ⊗ₖ (1 : Matrix E E ℂ)) (fun m => gateMat m ⊗ₖ 1)
            (fun m => W (11 * h + m)) 11 * envFull W (ext (Fin.init k)) h := funext fun k => by
      rw [envFull, fullOp, (h5 k).1, fullOp_congr (h5 k).2]
      rfl
    have h7 : (fun (k : Fin (h + 1) → Anc L → F2) v => sysFull (fun i => f i v) (ext k) (h + 1)) =
        fun k v => (outLin (k (Fin.last h))).toMatrix' *
          halfOp injLin.toMatrix' gateMat (fun m => f (11 * h + m) v) 11 *
            sysFull (fun i => f i v) (ext (Fin.init k)) h := funext fun k => funext fun v => by
      rw [sysFull, fullOp, (h5 k).1, fullOp_congr (h5 k).2]
      rfl
    rw [h6, h7]
    exact ⟨_, h4⟩

end SweepRule.Unitary
