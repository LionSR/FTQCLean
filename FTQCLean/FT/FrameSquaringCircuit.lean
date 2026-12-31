/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FrameSquaringTwirl
import FTQCLean.FT.Tower.TwirledNoise

/-!
# Random frames on a Clifford circuit with a shared bath

The Clifford circuits of `STower` (preparations, `H`, `S`, `S†`, `CNOT`, waits, `Z` and `X`
measurements), with Hamiltonian noise and an arbitrary bath. The noise model matches the location
model of the tower and Gottesman's locally bounded noise: after every location `x`, the operator
`N x` acts on the qubits of `x` and on a bath shared by all locations. Each `N x` is conjugated by
a fresh uniformly random Pauli frame `P_F ⊗ 1`, `F` on all qubits (on the qubits outside `x` the
frame cancels). The frames are ideal and are undone at once, so no outcome is reinterpreted.

* `physLaw`: the outcome distribution of this physical circuit on `|0…0⟩ ⊗ ψ`, by the Born rule.
* `physStep_eq`: the frame average at one location is the sum over the Pauli labels `e` of
  `(P_e K_x ⊗ coef (N x) e)`, by `twirl_eq`.
* `physRho_eq`, `physBranch_eq`, `physLaw_eq`: **the physical circuit is the mixture over the
  Pauli histories `E`** of the circuit with the Pauli faults of `E` (`faults`). The weights are
  `weight E = ‖K_E ψ‖²`, where `K_E` (`bathK`) is the product of the bath coefficients along the
  circuit. The bath correlates the locations.
* `sum_weight`: for unitary `N x` the weights sum to `‖ψ‖²`.
* `frameNoise`, `physLaw_eq_out`: given a bound `p ^ #S` for the probability that the history is
  non-identity at every location of `S`, this is an adversarial local stochastic Pauli noise
  (`AdvNoise`) on `snoisy`. The threshold theorems of the tower then apply
  (`FTQCLean.FT.FrameSquaringThreshold`).

Not covered: noise on qubits outside the locations, faulty frames, and errors that depend on the
frame. Software frame tracking, where frames are not undone but propagated and the outcomes
flipped, is a remark only.
-/

open Finset Matrix STower HTower CSSTower TwirlS
open scoped Kronecker

namespace FrameSquaring

section Fold

variable {L κ M : Type*} [DecidableEq L] [Fintype L] [Fintype κ] [DecidableEq κ] [Zero κ]
  [AddCommMonoid M]

omit [DecidableEq L] [Fintype L] in
/-- A fold of additive maps commutes with finite sums. -/
theorem foldl_sum (Φ : L → M →+ M) (P : List L) {α : Type*} (s : Finset α) (X : α → M) :
    P.foldl (fun Y y => Φ y Y) (∑ i ∈ s, X i) = ∑ i ∈ s, P.foldl (fun Y y => Φ y Y) (X i) := by
  induction P generalizing X with
  | nil => rfl
  | cons y P ih => simp only [List.foldl_cons, map_sum]; exact ih _

omit [Fintype L] [Fintype κ] [DecidableEq κ] [Zero κ] in
theorem foldl_congr_of_not_mem (Φ : L → κ → M →+ M) {P : List L} {y : L} (hy : y ∉ P)
    (E : L → κ) (e : κ) (X : M) :
    P.foldl (fun Y x => Φ x (Function.update E y e x) Y) X =
      P.foldl (fun Y x => Φ x (E x) Y) X := by
  induction P generalizing X with
  | nil => rfl
  | cons x P ih =>
    simp only [List.foldl_cons]
    rw [Function.update_of_ne (fun h => hy (by rw [h]; exact List.mem_cons_self)),
      ih (fun h => hy (List.mem_cons_of_mem _ h))]

/-- **A fold of sums is the sum over histories.** Along a list `P` without repetitions, folding
the maps `Y ↦ ∑_e Φ y e Y` is the sum over the histories `E` (zero outside `P`) of folding the
maps `Φ y (E y)`. -/
theorem foldl_sum_fun (Φ : L → κ → M →+ M) (P : List L) (hP : P.Nodup) (X : M) :
    P.foldl (fun Y y => ∑ e, Φ y e Y) X =
      ∑ E ∈ univ.filter (fun E : L → κ => ∀ y, y ∉ P → E y = 0),
        P.foldl (fun Y y => Φ y (E y) Y) X := by
  induction P generalizing X with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    rw [show (univ.filter fun E : L → κ => ∀ y : L, E y = 0) = {0} from by
      ext E; simp [funext_iff]]
    simp
  | cons y P ih =>
    have hy : y ∉ P := (List.nodup_cons.1 hP).1
    simp only [List.foldl_cons]
    rw [ih (List.nodup_cons.1 hP).2]
    have h1 : ∀ E : L → κ, P.foldl (fun Y x => Φ x (E x) Y) (∑ e, Φ y e X) =
        ∑ e, P.foldl (fun Y x => Φ x (Function.update E y e x) Y) (Φ y e X) := fun E => by
      rw [show (fun Y x => Φ x (E x) Y) = fun Y x => (Φ x (E x)) Y from rfl,
        foldl_sum (fun x => Φ x (E x))]
      exact sum_congr rfl fun e _ => (foldl_congr_of_not_mem Φ hy E e _).symm
    simp_rw [h1]
    rw [← sum_product']
    refine sum_bij' (fun p _ => Function.update p.1 y p.2) (fun E _ => (Function.update E y 0, E y))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨E, e⟩ h
      simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
      intro x hx
      rw [Function.update_of_ne (fun h' => hx (by rw [h']; exact List.mem_cons_self))]
      exact h.1 x (fun h' => hx (List.mem_cons_of_mem _ h'))
    · intro E h
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
      intro x hx
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Function.update_of_ne hxy]
        exact h x (fun h' => by
          rcases List.mem_cons.1 h' with h'' | h''
          · exact hxy h''
          · exact hx h'')
    · rintro ⟨E, e⟩ h
      simp only [mem_product, mem_filter, mem_univ, true_and] at h
      simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
      funext x
      by_cases hxy : x = y
      · subst hxy; simp [h.1 x hy]
      · simp [Function.update_of_ne hxy]
    · intro E _
      simp
    · rintro ⟨E, e⟩ _
      simp only [Function.update_self]

end Fold

section Kron

open Matrix
open scoped Kronecker

variable {L m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- A product of Kronecker products is the Kronecker product of the products. -/
theorem foldl_kronecker (a : L → Matrix m m ℂ) (b : L → Matrix n n ℂ) (P : List L)
    (A : Matrix m m ℂ) (C : Matrix n n ℂ) :
    P.foldl (fun M y => (a y ⊗ₖ b y) * M) (A ⊗ₖ C) =
      P.foldl (fun M y => a y * M) A ⊗ₖ P.foldl (fun M y => b y * M) C := by
  induction P generalizing A C with
  | nil => rfl
  | cons y P ih => simp only [List.foldl_cons]; rw [← mul_kronecker_mul, ih]

omit [DecidableEq m] in
/-- A fold of conjugations is the conjugation by the product. -/
theorem foldl_conj (c : L → Matrix m m ℂ) (P : List L) (K X : Matrix m m ℂ) :
    P.foldl (fun Y y => c y * Y * (c y)ᴴ) (K * X * Kᴴ) =
      P.foldl (fun M y => c y * M) K * X * (P.foldl (fun M y => c y * M) K)ᴴ := by
  induction P generalizing K with
  | nil => rfl
  | cons y P ih =>
    simp only [List.foldl_cons]
    rw [← ih, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq m] [DecidableEq n] in
theorem trace_conj_kronecker (A ρ : Matrix m m ℂ) (C σ : Matrix n n ℂ) :
    trace ((A ⊗ₖ C) * (ρ ⊗ₖ σ) * (A ⊗ₖ C)ᴴ) = trace (A * ρ * Aᴴ) * trace (C * σ * Cᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker]

end Kron


section Encode

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sysPauli_eq_pmat (x z : Q → F2) : sysPauli x z = pmat x z := by
  ext s t
  rw [sysPauli, pmat_apply]
  congr 1
  simp only [ph, F2.sign_eq_ite]
  rcases F2.eq_zero_or_eq_one (z ⬝ᵥ t) with h | h <;> simp [h]

/-- The bit of an element of `F2`. -/
def bit (c : F2) : Bool := decide (c = 1)

theorem bf_bit (c : F2) : F2.ofBool (bit c) = c := by
  rcases F2.eq_zero_or_eq_one c with h | h <;> simp [h, bit]

/-- A Pauli label `e = (x, z)` is supported on the qubits of the location `op`. -/
def Supp (op : Op Q) (e : (Q → F2) × (Q → F2)) : Prop :=
  ∀ q, q ∉ op.supp → e.1 q = 0 ∧ e.2 q = 0

/-- **The fault of a location with the Pauli label `e`** (no record flip). -/
def enc : Op Q → (Q → F2) × (Q → F2) → Fault
  | .cnot a b _, e => (((bit (e.1 a), bit (e.1 b)), false), ((bit (e.2 a), bit (e.2 b)), false))
  | .prep q, e | .meas q, e | .wait q, e =>
    (((bit (e.1 q), false), false), ((bit (e.2 q), false), false))

omit [Fintype Q] [DecidableEq Q] in
theorem enc_zero (op : Op Q) : enc op 0 = 0 := by
  cases op <;> rfl

omit [Fintype Q] [DecidableEq Q] in
theorem flipFree_enc (op : Op Q) (e : (Q → F2) × (Q → F2)) : FlipFree (enc op e) := by
  cases op <;> exact ⟨rfl, rfl⟩

omit [Fintype Q] in
theorem single_eq_of_supp {q : Q} {y : Q → F2} (h : ∀ r, r ≠ q → y r = 0) :
    Pi.single q (y q) = y := by
  funext r
  by_cases hr : r = q
  · subst hr; simp
  · rw [Pi.single_eq_of_ne hr, h r hr]

/-- On a label supported on the location, the Pauli operator of its fault is the label's. -/
theorem pf_enc {op : Op Q} {e : (Q → F2) × (Q → F2)} (he : Supp op e) :
    pf op (enc op e) = sysPauli e.1 e.2 := by
  rw [sysPauli_eq_pmat, pf]
  cases op with
  | cnot a b hab =>
    have hx : ∀ y : Q → F2, (∀ q, q ∉ [a, b] → y q = 0) →
        toF (Pi.single a (bit (y a)) + Pi.single b (bit (y b))) = y := fun y hy => by
      funext r
      simp only [toF_apply, Pi.add_apply]
      by_cases hra : r = a
      · subst hra; simp [Pi.single_eq_of_ne hab, bf_bit]
      · by_cases hrb : r = b
        · subst hrb; simp [Pi.single_eq_of_ne hra, bf_bit]
        · simp [Pi.single_eq_of_ne hra, Pi.single_eq_of_ne hrb,
            hy r (by simp [hra, hrb])]
    simp only [enc, faultX, faultZ]
    rw [hx _ fun q hq => (he q hq).1, hx _ fun q hq => (he q hq).2]
  | prep q | meas q | wait q =>
    have hx : ∀ y : Q → F2, (∀ r, r ∉ [q] → y r = 0) → toF (Pi.single q (bit (y q))) = y :=
      fun y hy => by
        rw [toF_single, bf_bit]
        exact single_eq_of_supp fun r hr => hy r (by simp [hr])
    simp only [enc, faultX, faultZ]
    rw [hx _ fun r hr => (he r hr).1, hx _ fun r hr => (he r hr).2]

end Encode

section Circ

variable {Out : Type} (D : STower.Circuit Out) {B : Type} [Fintype B] [DecidableEq B]

/-- The shape of the location with the label `l`. -/
noncomputable def opOf (l : D.L) : Op D.Q :=
  (Classical.choose (List.mem_map.1 (D.complete l))).2

theorem opOf_eq {x : D.L × Op D.Q} (hx : x ∈ D.prog) : opOf D x.1 = x.2 := by
  have h := Classical.choose_spec (List.mem_map.1 (D.complete x.1))
  have := List.inj_on_of_nodup_map D.nodup h.1 hx h.2
  rw [opOf, this]

/-- The ideal Kraus operator of the location `x` in the branch `m`. -/
noncomputable def locK (x : D.L × Op D.Q) (m : D.L → Bool) : Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2 0 (m x.1)

/-- A noise operator conjugated by the frame `F`: `(P_F ⊗ 1)* N (P_F ⊗ 1)`. -/
noncomputable def frameConj (F : (D.Q → F2) × (D.Q → F2))
    (N : Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) : Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
  star (pauli F.1 F.2 * lift 1) * N * (pauli F.1 F.2 * lift 1)

/-- **One location of the physical circuit, with its framed noise**, in the branch `m`: the
ideal operator of `x`, then the noise `N x.1` on the system and the bath, inside a uniformly
random Pauli frame, averaged over the frame. -/
noncomputable def physStep (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (x : D.L × Op D.Q) (m : D.L → Bool) (Y : Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) :
    Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
  ((2 : ℂ) ^ Fintype.card D.Q * 2 ^ Fintype.card D.Q)⁻¹ • ∑ F : (D.Q → F2) × (D.Q → F2),
    frameConj D F (N x.1) * (locK D x m ⊗ₖ 1) * Y * star (frameConj D F (N x.1) * (locK D x m ⊗ₖ 1))

/-- The unnormalized state of the branch `m` of the physical circuit, started in `ρ ⊗ ψ`. -/
noncomputable def physRhoI (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (ψ : B → ℂ) (m : D.L → Bool) :
    Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
  D.prog.foldl (fun Y x => physStep D N x m Y) (ρ ⊗ₖ vecMulVec ψ (star ψ))

/-- The unnormalized state of the branch `m` of the physical circuit, started in `|0…0⟩ ⊗ ψ`. -/
noncomputable def physRho (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (ψ : B → ℂ)
    (m : D.L → Bool) : Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
  physRhoI D N (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))) ψ m

/-- **The outcome distribution of the physical circuit**: Born probabilities of the branches,
grouped by their records and read out. -/
noncomputable def physLaw [DecidableEq Out]
    (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (ψ : B → ℂ)
    (o : Out) : ℝ :=
  ∑ r, if D.readout r = o then
    ∑ m, (if D.qrecord 0 m = r then (trace (physRho D N ψ m)).re else 0) else 0

/-- The Kraus operator of the label `e` at the location `x`, on system and bath. -/
noncomputable def physA (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (x : D.L × Op D.Q) (m : D.L → Bool) (e : (D.Q → F2) × (D.Q → F2)) :
    Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
  (sysPauli e.1 e.2 * locK D x m) ⊗ₖ coef (N x.1) e.1 e.2

/-- **The twirl at one location.** -/
theorem physStep_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (x : D.L × Op D.Q) (m : D.L → Bool) (Y : Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) :
    physStep D N x m Y = ∑ e, physA D N x m e * Y * (physA D N x m e)ᴴ := by
  have h1 : ∀ F : (D.Q → F2) × (D.Q → F2),
      frameConj D F (N x.1) * (locK D x m ⊗ₖ 1) * Y * star (frameConj D F (N x.1) *
        (locK D x m ⊗ₖ (1 : Matrix B B ℂ))) =
      frameConj D F (N x.1) * ((locK D x m ⊗ₖ 1) * Y * (locK D x m ⊗ₖ 1)ᴴ) *
        star (frameConj D F (N x.1)) := fun F => by
    rw [star_mul, star_eq_conjTranspose (locK D x m ⊗ₖ 1)]
    simp only [Matrix.mul_assoc]
  rw [physStep, sum_congr rfl fun F _ => h1 F]
  simp only [frameConj]
  rw [twirl_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [physA, pauli_mul_lift_eq_kronecker, ← Matrix.mul_one (coef (N x.1) e.1 e.2),
    mul_kronecker_mul, star_eq_conjTranspose, conjTranspose_mul]
  simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- The bath operator of the history `E`: the product of the bath coefficients along the circuit.
-/
noncomputable def bathK (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (E : D.L → (D.Q → F2) × (D.Q → F2)) : Matrix B B ℂ :=
  D.prog.foldl (fun M x => coef (N x.1) (E x.1).1 (E x.1).2 * M) 1

/-- The system operator of the history `E` in the branch `m`. -/
noncomputable def sysK (E : D.L → (D.Q → F2) × (D.Q → F2)) (m : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  D.prog.foldl (fun M x => (sysPauli (E x.1).1 (E x.1).2 * locK D x m) * M) 1

/-- **The probability of the Pauli history `E`**: `‖K_E ψ‖²`, with `K_E` the bath operator. -/
noncomputable def weight (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (ψ : B → ℂ)
    (E : D.L → (D.Q → F2) × (D.Q → F2)) : ℝ :=
  ∑ b, ‖(bathK D N E *ᵥ ψ) b‖ ^ 2

/-- The faults of the locations for the history `E`. -/
noncomputable def faults (E : D.L → (D.Q → F2) × (D.Q → F2)) : D.L → Fault :=
  fun l => enc (opOf D l) (E l)

/-- A fold along the program is a fold along its labels. -/
theorem foldl_prog {M : Type} (g : M → D.L × Op D.Q → M) (X : M) :
    D.prog.foldl g X = (D.prog.map Prod.fst).foldl (fun Y l => g Y (l, opOf D l)) X := by
  rw [List.foldl_map]
  exact foldl_congr_mem (fun x hx Y => by rw [opOf_eq D hx]) X

/-- **The physical branch is the mixture over Pauli histories.** -/
theorem physRhoI_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (ψ : B → ℂ) (m : D.L → Bool) :
    physRhoI D N ρ ψ m = ∑ E : D.L → (D.Q → F2) × (D.Q → F2),
      (sysK D E m ⊗ₖ bathK D N E) *
        (ρ ⊗ₖ vecMulVec ψ (star ψ)) *
        (sysK D E m ⊗ₖ bathK D N E)ᴴ := by
  let Φ : D.L → ((D.Q → F2) × (D.Q → F2)) →
      Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ →+ Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ :=
    fun l e => AddMonoidHom.mk' (fun Y => physA D N (l, opOf D l) m e * Y *
      (physA D N (l, opOf D l) m e)ᴴ) fun Y Y' => by simp [Matrix.mul_add, Matrix.add_mul]
  simp only [physRhoI, physStep_eq]
  rw [foldl_prog]
  have h := foldl_sum_fun Φ (D.prog.map Prod.fst) D.nodup
    (ρ ⊗ₖ vecMulVec ψ (star ψ))
  simp only [Φ, AddMonoidHom.mk'_apply] at h
  rw [h, filter_true_of_mem fun E _ y hy => absurd (D.complete y) hy]
  refine sum_congr rfl fun E _ => ?_
  have h1 := foldl_conj (fun l => physA D N (l, opOf D l) m (E l)) (D.prog.map Prod.fst) 1
    (ρ ⊗ₖ vecMulVec ψ (star ψ))
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h1
  rw [h1, ← one_kronecker_one]
  simp only [physA]
  rw [foldl_kronecker, sysK, bathK, foldl_prog D (fun M x => (sysPauli (E x.1).1 (E x.1).2 *
    locK D x m) * M), foldl_prog D (fun M x => coef (N x.1) (E x.1).1 (E x.1).2 * M)]

theorem physRho_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (ψ : B → ℂ)
    (m : D.L → Bool) : physRho D N ψ m = ∑ E : D.L → (D.Q → F2) × (D.Q → F2),
      (sysK D E m ⊗ₖ bathK D N E) *
        (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ vecMulVec ψ (star ψ)) *
        (sysK D E m ⊗ₖ bathK D N E)ᴴ :=
  physRhoI_eq D N _ ψ m

theorem foldl_mul_zero {L' n : Type*} [Fintype n] (c : L' → Matrix n n ℂ) (P : List L') :
    P.foldl (fun M y => c y * M) 0 = 0 := by
  induction P with
  | nil => rfl
  | cons y P ih => simp only [List.foldl_cons, Matrix.mul_zero, ih]

theorem foldl_mul_eq_zero {L' n : Type*} [Fintype n] (c : L' → Matrix n n ℂ) {P : List L'} {x : L'}
    (hx : x ∈ P) (h0 : c x = 0) (K : Matrix n n ℂ) : P.foldl (fun M y => c y * M) K = 0 := by
  induction P generalizing K with
  | nil => simp at hx
  | cons y P ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h; rw [h0, Matrix.zero_mul, foldl_mul_zero]
    · exact ih h _

theorem norm_sg (a : F2) : ‖F2.sign ℂ a‖ = 1 := by
  rcases F2.eq_zero_or_eq_one a with h | h <;> simp [h]

/-- On a history supported on the locations, the system operator is the Kraus operator of the
branch with the faults of the history, up to a phase. -/
theorem sysK_eq_smul {E : D.L → (D.Q → F2) × (D.Q → F2)} (hE : ∀ x ∈ D.prog, Supp x.2 (E x.1))
    (m : D.L → Bool) : ∃ c : ℂ, ‖c‖ = 1 ∧ sysK D E m = c • D.krausOf (faults D E) m := by
  have key : ∀ P : List (D.L × Op D.Q), (∀ x ∈ P, x ∈ D.prog) → ∀ (K : Matrix _ _ ℂ) (c : ℂ),
      ‖c‖ = 1 → ∃ c' : ℂ, ‖c'‖ = 1 ∧
        P.foldl (fun M x => (sysPauli (E x.1).1 (E x.1).2 * locK D x m) * M) (c • K) =
          c' • P.foldl (fun M x => skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2
            (faults D E x.1) (m x.1) * M) K := by
    intro P
    induction P with
    | nil => intro _ K c hc; exact ⟨c, hc, rfl⟩
    | cons x P ih =>
      intro hP K c hc
      have hx := hP x List.mem_cons_self
      simp only [List.foldl_cons]
      have h1 : (sysPauli (E x.1).1 (E x.1).2 * locK D x m) * (c • K) =
          (c * F2.sign ℂ (toF (faultZ x.2 (enc x.2 (E x.1))) ⬝ᵥ toF (faultX x.2 0))) •
            (skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2 (faults D E x.1)
              (m x.1) * K) := by
        rw [← pf_enc (hE x hx), locK, pf_mul_skraus, zero_add, faults, opOf_eq D hx,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
      rw [h1]
      exact ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) _ _ (by
        rw [norm_mul, hc, norm_sg, one_mul])
  obtain ⟨c, hc, h⟩ := key D.prog (fun x hx => hx) 1 1 norm_one
  rw [one_smul] at h
  exact ⟨c, hc, h⟩

/-- **The physical branch probability.** If the noise of every location acts on its qubits and
the bath only, the Born probability of the branch `m` is the mixture over the Pauli histories `E`
of the Born probabilities with the faults of `E`, with the weights `‖K_E ψ‖²`. -/
theorem physBranch_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0) (ψ : B → ℂ)
    (m : D.L → Bool) : (trace (physRho D N ψ m)).re =
      ∑ E, weight D N ψ E * D.branchProb (faults D E) m := by
  rw [physRho_eq, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [trace_conj_kronecker, trace_mul_vecMulVec, trace_mul_vecMulVec, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]
  by_cases hE : ∀ x ∈ D.prog, Supp x.2 (E x.1)
  · obtain ⟨c, hc, h⟩ := sysK_eq_smul D hE m
    congr 1
    rw [h, STower.Circuit.branchProb]
    refine sum_congr rfl fun u _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul,
      mulVec_single_one, col_apply, Complex.normSq_eq_norm_sq]
  · simp only [not_forall] at hE
    obtain ⟨x, hx, hs⟩ := hE
    have h0 : bathK D N E = 0 := by
      unfold bathK
      exact foldl_mul_eq_zero (c := fun y : D.L × Op D.Q => coef (N y.1) (E y.1).1 (E y.1).2)
        hx (hloc x hx _ hs) 1
    simp [weight, h0]

theorem qrecord_faults (E : D.L → (D.Q → F2) × (D.Q → F2)) (m : D.L → Bool) :
    D.qrecord (faults D E) m = D.qrecord 0 m :=
  qrec_congr_flip _ (fun l => by
    have h := flipOf_add_flipFree (D.basis l) 0 _ (flipFree_enc (opOf D l) (E l))
    rwa [zero_add] at h) m

/-- **The physical outcome distribution is the mixture of the Born rules with Pauli faults.** -/
theorem physLaw_eq [DecidableEq Out] (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0) (ψ : B → ℂ) (o : Out) :
    physLaw D N ψ o = ∑ E, weight D N ψ E * D.bornLaw (faults D E) o := by
  simp only [physLaw, physBranch_eq D N hloc, STower.Circuit.bornLaw, STower.Circuit.recDist,
    qrecord_faults, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · simp

theorem foldl_mul_start {L' n : Type*} [Fintype n] [DecidableEq n] (c : L' → Matrix n n ℂ)
    (P : List L')
    (K : Matrix n n ℂ) : P.foldl (fun M y => c y * M) K = P.foldl (fun M y => c y * M) 1 * K := by
  induction P generalizing K with
  | nil => simp
  | cons y P ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, ih (c y * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- **The weights of the Pauli histories sum to `‖ψ‖²`** if every noise operator is unitary. -/
theorem sum_weight (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hU : ∀ l, N l ∈ unitary _) (ψ : B → ℂ) : ∑ E, weight D N ψ E = ∑ b, ‖ψ b‖ ^ 2 := by
  set P := (D.prog.map Prod.fst).reverse
  let c : D.L → (D.Q → F2) × (D.Q → F2) → Matrix B B ℂ := fun l e => coef (N l) e.1 e.2
  let Φ : D.L → (D.Q → F2) × (D.Q → F2) → ((B → ℂ) → ℝ) →+ ((B → ℂ) → ℝ) :=
    fun l e => AddMonoidHom.mk' (fun g v => g (c l e *ᵥ v)) fun g g' => rfl
  set g0 : (B → ℂ) → ℝ := fun v => ∑ b, ‖v b‖ ^ 2
  have hA : ∀ (E : D.L → (D.Q → F2) × (D.Q → F2)) (Pl : List D.L) (g : (B → ℂ) → ℝ) (v : B → ℂ),
      Pl.reverse.foldl (fun g l => Φ l (E l) g) g v =
        g ((Pl.foldl (fun M l => c l (E l) * M) 1) *ᵥ v) := by
    intro E Pl
    induction Pl with
    | nil => intro g v; simp
    | cons x Pl ih =>
      intro g v
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, foldl_mul_start, Matrix.mul_one]
      change (List.foldl (fun g l => Φ l (E l) g) g Pl.reverse) (c x (E x) *ᵥ v) = _
      rw [ih, mulVec_mulVec]
  have hw : ∀ E, weight D N ψ E = P.foldl (fun g l => Φ l (E l) g) g0 ψ := fun E => by
    rw [hA, weight, bathK, List.foldl_map]
  have hfix : ∀ Pl : List D.L, Pl.foldl (fun g l => ∑ e, Φ l e g) g0 = g0 := by
    intro Pl
    induction Pl with
    | nil => rfl
    | cons x Pl ih =>
      rw [List.foldl_cons]
      convert ih using 2
      funext v
      simp only [g0, Finset.sum_apply, Φ, AddMonoidHom.mk'_apply, c]
      rw [Fintype.sum_prod_type]
      exact sum_coef_sq_eq (hU x) v
  simp_rw [hw]
  rw [← Finset.sum_apply ψ, ← filter_true_of_mem (s := univ)
    (p := fun E : D.L → (D.Q → F2) × (D.Q → F2) => ∀ y, y ∉ P → E y = 0)
    (fun E _ y hy => absurd (List.mem_reverse.2 (D.complete y)) hy),
    ← foldl_sum_fun Φ P (List.nodup_reverse.2 D.nodup), hfix]

/-- The locations at which the history `E` is not the identity. -/
def histPath (E : D.L → (D.Q → F2) × (D.Q → F2)) : Finset D.L := univ.filter fun l => E l ≠ 0

/-- **The framed noise as adversarial local stochastic Pauli noise**, given the bound `p ^ #S`
for the probability that the history is non-identity at every location of `S`. -/
noncomputable def frameNoise [Fintype Out] [DecidableEq Out]
    (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (hU : ∀ l, N l ∈ unitary _)
    {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1) (p : ℝ)
    (hp : ∀ S : Finset D.L, ∑ E with S ⊆ histPath D E, weight D N ψ E ≤ p ^ #S) :
    AdvNoise (snoisy D) (D.L → (D.Q → F2) × (D.Q → F2)) where
  w := weight D N ψ
  w_nonneg E := sum_nonneg fun _ _ => by positivity
  w_sum := by rw [sum_weight D N hU, hψ]
  path := histPath D
  real E := ⟨faults D E, fun l hl => by
    simp only [histPath, mem_filter, mem_univ, true_and, not_not] at hl
    simp [faults, hl, enc_zero]⟩
  rate _ := p
  sum_superset_le S := by rw [prod_const]; exact hp S

/-- **The physical circuit with framed noise has the outcome distribution of `frameNoise`.** -/
theorem physLaw_eq_out [Fintype Out] [DecidableEq Out]
    (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (hU : ∀ l, N l ∈ unitary _)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1) (p : ℝ)
    (hp : ∀ S : Finset D.L, ∑ E with S ⊆ histPath D E, weight D N ψ E ≤ p ^ #S) :
    physLaw D N ψ = (frameNoise D N hU hψ p hp).out := by
  funext o
  rw [physLaw_eq D N hloc]
  rfl

end Circ

end FrameSquaring
