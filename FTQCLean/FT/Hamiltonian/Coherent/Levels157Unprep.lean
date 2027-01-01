/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Rotate

/-!
# Lemma 15.7 iterated: waits on qubits that are never prepared

The \*-decoder of one level (`QHam.exists_uniformDecoder`) is stated for circuits in which every
location, waits included, acts on a prepared qubit. The circuit simulated at the next level is
itself a simulation, and its gadgets contain waits on qubits that are never prepared
(`CSSTower.idle`), so this hypothesis does not pass from one level to the next. This file removes
it. The simulation of a circuit `F` depends only on `F.fixC`, the circuit in which the waits on
unprepared qubits are replaced by preparations, and `F.fixC` satisfies the hypothesis. What is
needed is **one isometry, the same for all sets `Φ` of locations, which maps the fault runs of
`F.fixC` on `Φ` to combinations of fault runs of `F` on `Φ`** (`QHam.exists_unprep`).

The isometry is a product of Hadamard transforms. In the model of `QCoh` a preparation leaves in
its cell the value the qubit had before, in the basis of the preparation. For a clean qubit and a
preparation in the basis `Z` the preparation acts as a wait. In the basis `X` it leaves the qubit
and the cell in the state `|+⟩|+⟩` instead of `|0⟩|0⟩`; a Hadamard transform of the cell and one
of the qubit at the end of the circuit repair this. Until the next preparation of the qubit only
waits act on it, since all gates and measurements act on prepared qubits; the Hadamard transform
commutes with the ideal waits and conjugates the operators of the faulty ones, which stay local.
A later preparation of the qubit absorbs the transform of the qubit into a transform of its own
cell. The cells of the measurements are never changed.

## Main definitions

* `QHam.IsUnprep`: an isometry that carries the fault runs of one program to those of another.

## Main statements

* `QHam.IsUnprep.cons`: the isometry is built one location at a time.
* `QHam.exists_isUnprep`: the isometry for `CSSTower.fixP`.
* `QHam.exists_unprep`: the isometry from the fault runs of `F.fixC` to those of `F`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67), and its iteration, eqs. (15.91)-(15.96).
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower MFU

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-! ### The operators of the locations of a program -/

section Loc

variable {β h p d : L → Bool} {Φ : Finset L} {l : L} {A T : Finset Q}

/-- The operators `N` of the location `x` are the ideal ones if `x` is not in `Φ` and act on the
qubits of the location (and its cell) if `x` is in `Φ`: the condition of `QCoh.Frames` at one
location. -/
def LocOK (β h p d : L → Bool) (Φ : Finset L) (x : L × Op Q)
    (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  (x.1 ∉ Φ → N = fun b => skraus (β x.1) (h x.1) (p x.1) (d x.1) x.2 0 b) ∧
    (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N b))

omit [Fintype L] [DecidableEq L] in
theorem LocOK.isLocalMat {x : L × Op Q} {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : LocOK β h p d Φ x N) (b : Bool) : IsLocalMat (opSupp x.2) (N b) := by
  by_cases hx : x.1 ∈ Φ
  · exact hN.2 hx b
  · rw [hN.1 hx]
    exact isLocalMat_skraus _ _ _ _ _ _

omit [Fintype Q] [DecidableEq Q] in
theorem isLocalMat_mixC {S : Finset Q} {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : ∀ b, IsLocalMat S (N b)) (c b : Bool) : IsLocalMat S (mixC c N b) := by
  cases c
  · exact hN b
  · change IsLocalMat S (∑ a, had2 b a • N a)
    exact isLocalMat_sum _ fun a _ => (hN a).smul _

/-- Operators on the qubit `q` of a rotated set pass through the rotation as their conjugates by
the Hadamard gate. -/
theorem rotK_mul_of_mem {q : Q} (hq : q ∈ A) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : IsLocalMat {q} N) :
    rotK A * N = Clifford.hadamard q * N * Clifford.hadamard q * rotK A := by
  have hc : rotK (A.erase q) * N = N * rotK (A.erase q) :=
    (isLocalMat_rotK _).commute hN (disjoint_singleton_right.mpr (notMem_erase q A))
  rw [rotK_erase hq, Matrix.mul_assoc, hc, Matrix.mul_assoc _ (Clifford.hadamard q),
    ← Matrix.mul_assoc (Clifford.hadamard q) (Clifford.hadamard q), Clifford.hadamard_mul_self,
    Matrix.one_mul, Matrix.mul_assoc]

omit [Fintype L] [DecidableEq L] in
/-- A location on qubits that are not rotated keeps its operators. -/
theorem locStep_of_disjoint {op : Op Q} (hA : Disjoint (opSupp op) A)
    {N : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hN : LocOK β h p d Φ (l, op) N) :
    ∃ N', LocOK β h p d Φ (l, op) N' ∧ ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
      rotK A *ᵥ (mixC false N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ) := by
  refine ⟨N, hN, fun φ _ b => ?_⟩
  change rotK A *ᵥ (N b *ᵥ φ) = _
  rw [mulVec_mulVec, mulVec_mulVec, (isLocalMat_rotK A).commute (hN.isLocalMat b) hA.symm]

omit [Fintype L] [DecidableEq L] in
/-- A plain wait on a rotated qubit: its operators are conjugated by the Hadamard gate. -/
theorem locStep_wait {q : Q} (hq : q ∈ A) (hh : h l = false) (hp : p l = false)
    {N : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hN : LocOK β h p d Φ (l, .wait q) N) :
    ∃ N', LocOK β h p d Φ (l, .wait q) N' ∧ ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
      rotK A *ᵥ (mixC false N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ) := by
  refine ⟨fun b => Clifford.hadamard q * N b * Clifford.hadamard q, ⟨fun hl => ?_, fun hl b => ?_⟩,
    fun φ _ b => ?_⟩
  · have e := hN.1 hl
    have e2 := skraus_wait (β l) false false (d l) q
    simp only [hh, hp, Bool.false_eq_true, ite_false] at e e2 ⊢
    rw [e, e2]
    funext b
    cases b
    · simp [Clifford.hadamard_mul_self]
    · simp
  · exact ((isLocalMat_onSite q _).mul (hN.2 hl b)).mul (isLocalMat_onSite q _)
  · change rotK A *ᵥ (N b *ᵥ φ) = _
    rw [mulVec_mulVec, mulVec_mulVec, rotK_mul_of_mem hq (hN.isLocalMat b)]

omit [Fintype L] [DecidableEq L] in
/-- A preparation of a rotated qubit absorbs the rotation into a transform of its cell. -/
theorem locStep_prep {q : Q} (hq : q ∈ A) {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : LocOK β h p d Φ (l, .prep q) N) :
    ∃ N', LocOK β h p d Φ (l, .prep q) N' ∧ ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
      rotK (A.erase q) *ᵥ (mixC true N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ) := by
  have hloc := isLocalMat_mixC hN.isLocalMat true
  refine ⟨fun b => mixC true N b * Clifford.hadamard q, ⟨fun hl => ?_, fun hl b => ?_⟩,
    fun φ _ b => ?_⟩
  · have e := hN.1 hl
    simp only [skraus_prep] at e ⊢
    rw [e]
    funext b
    rw [mixC_pkrS, Matrix.mul_assoc, Clifford.hadamard_mul_self, Matrix.mul_one]
  · exact (hloc b).mul (isLocalMat_onSite q _)
  · rw [mulVec_mulVec, mulVec_mulVec, rotK_erase hq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Clifford.hadamard q), Clifford.hadamard_mul_self, Matrix.one_mul,
      (isLocalMat_rotK _).commute (hloc b) (disjoint_singleton_right.mpr (notMem_erase q A))]

omit [Fintype L] [DecidableEq L] in
/-- A plain wait on a clear qubit against a preparation in the basis `Z`. -/
theorem locStep_unprepZ {q : Q} (hq : q ∉ T) (hA : A ⊆ T) (hβ : β l = false) (hh : h l = false)
    (hp : p l = false) {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : LocOK β h p d Φ (l, .prep q) N) :
    ∃ N', LocOK β h p d Φ (l, .wait q) N' ∧ ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
      rotK A *ᵥ (mixC false N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ) := by
  have hcomm : ∀ (φ : (Q → F2) → ℂ) b, rotK A *ᵥ (mixC false N b *ᵥ φ) =
      N b *ᵥ (rotK A *ᵥ φ) := by
    intro φ b
    change rotK A *ᵥ (N b *ᵥ φ) = _
    rw [mulVec_mulVec, mulVec_mulVec, (isLocalMat_rotK A).commute (hN.isLocalMat b)
      (disjoint_singleton_right.mpr fun h => hq (hA h))]
  by_cases hl : l ∈ Φ
  · exact ⟨N, ⟨fun h => absurd hl h, fun _ => hN.2 hl⟩, fun φ _ b => hcomm φ b⟩
  · refine ⟨_, ⟨fun _ => rfl, fun h => absurd h hl⟩, fun φ hφ b => ?_⟩
    have e := congrFun (hN.1 hl) b
    have e1 := congrFun (skraus_prep (β l) (h l) (p l) (d l) q) b
    have e2 := congrFun (skraus_wait (β l) (h l) (p l) (d l) q) b
    simp only [hβ, hh, hp, Bool.false_eq_true, ite_false] at e e1 e2 ⊢
    rw [hcomm, e, e1, e2]
    exact pkr_xz_mulVec_of_zeroOff (hφ.mulVec ((isLocalMat_rotK A).mono hA)) hq b

omit [Fintype L] [DecidableEq L] in
/-- A plain wait on a clear qubit against a preparation in the basis `X`: the cell is transformed
and the qubit becomes a rotated qubit. -/
theorem locStep_unprepX {q : Q} (hq : q ∉ T) (hA : A ⊆ T) (hβ : β l = true) (hh : h l = false)
    (hp : p l = false) {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : LocOK β h p d Φ (l, .prep q) N) :
    ∃ N', LocOK β h p d Φ (l, .wait q) N' ∧ ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
      rotK (insert q A) *ᵥ (mixC true N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ) := by
  have hloc := isLocalMat_mixC hN.isLocalMat true
  have hqA : q ∉ A := fun h => hq (hA h)
  have hcomm : ∀ (φ : (Q → F2) → ℂ) b, rotK (insert q A) *ᵥ (mixC true N b *ᵥ φ) =
      (Clifford.hadamard q * mixC true N b) *ᵥ (rotK A *ᵥ φ) := by
    intro φ b
    rw [mulVec_mulVec, mulVec_mulVec, rotK_insert hqA, Matrix.mul_assoc, Matrix.mul_assoc,
      (isLocalMat_rotK A).commute (hloc b) (disjoint_singleton_right.mpr hqA)]
  by_cases hl : l ∈ Φ
  · exact ⟨fun b => Clifford.hadamard q * mixC true N b, ⟨fun h => absurd hl h, fun _ b =>
      (isLocalMat_onSite q _).mul (hloc b)⟩, fun φ _ b => hcomm φ b⟩
  · refine ⟨_, ⟨fun _ => rfl, fun h => absurd h hl⟩, fun φ hφ b => ?_⟩
    have e := hN.1 hl
    have e1 := skraus_prep (β l) (h l) (p l) (d l) q
    have e2 := congrFun (skraus_wait (β l) (h l) (p l) (d l) q) b
    simp only [hβ, hh, hp, Bool.false_eq_true, ite_false] at e e1 e2 ⊢
    rw [hcomm, e, e1, e2, mixC_pkrS]
    refine (congrArg (· *ᵥ (rotK A *ᵥ φ)) (hadamard_mul_pkr_mul q b)).trans ?_
    exact pkr_xz_mulVec_of_zeroOff (hφ.mulVec ((isLocalMat_rotK A).mono hA)) hq b

end Loc

/-! ### The isometry, one location at a time -/

/-- If the image of a vector has a nonzero amplitude, the image of a configuration in the support
of the vector has it as well. -/
theorem exists_single_ne_zero_of_map_ne_zero {Y Z : Type} [Finite Y] [DecidableEq Y]
    (U : (Y → ℂ) →ₗ[ℂ] (Z → ℂ)) {ζ : Y → ℂ} {z : Z} (h : U ζ z ≠ 0) :
    ∃ y, ζ y ≠ 0 ∧ U (Pi.single y 1) z ≠ 0 := by
  cases nonempty_fintype Y
  by_contra! hc
  refine h ?_
  rw [eq_sum_single ζ, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : ζ y = 0
  · rw [h0, zero_mul]
  · rw [hc y h0, mul_zero]

/-- **An isometry that carries the fault runs of the program `P` to those of the program `R`** on
the same set of locations, whatever the set (Lemma 15.7, eq. (15.67)): `T` are the qubits already
touched and `A ⊆ T` the qubits on which the state of `R` is the state of `P` after a Hadamard
gate. The cells of the measurements are kept. -/
structure IsUnprep (β h p d : L → Bool) (T A : Finset Q) (P R : List (L × Op Q))
    (U : (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ)) : Prop where
  inner : ∀ ξ ξ' : Cfg L Q → ℂ, ∑ p, star (U ξ p) * U ξ' p = ∑ p, star (ξ p) * ξ' p
  cells : ∀ p p', U (Pi.single p 1) p' ≠ 0 →
    ∀ l, (∀ x ∈ R, x.1 = l → isMeas x.2 = true) → p'.1 l = p.1 l
  runs : ∀ (Φ : Finset L) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ),
    (∀ x ∈ P, LocOK β h p d Φ x (M x.1)) →
    ∃ M' : L → Bool → Matrix (Q → F2) (Q → F2) ℂ, (∀ x ∈ R, LocOK β h p d Φ x (M' x.1)) ∧
      ∀ ξ : Cfg L Q → ℂ, (∀ s, ZeroOff T fun y => ξ (s, y)) →
        U (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ) =
          R.foldl (fun ξ x => slotC x.1 (M' x.1) ξ) (qopL (rotK A) ξ)

/-- At the end of the programs the isometry is the Hadamard gate on the rotated qubits. -/
theorem IsUnprep.nil (β h p d : L → Bool) (T A : Finset Q) :
    IsUnprep β h p d T A [] [] (qopL (rotK A)) where
  inner := qopL_inner (rotK_conjTranspose_mul_self A)
  cells _ _ h l _ := congrFun (qopL_single_ne_zero h) l
  runs _ M _ := ⟨M, fun _ hx => absurd hx List.not_mem_nil, fun _ _ => rfl⟩

/-- **The isometry for one more location at the beginning** of the programs: the transform of the
cell of the location, if any, followed by the isometry for the rest. -/
theorem IsUnprep.cons {β h p d : L → Bool} {T T' A A' : Finset Q} {P R : List (L × Op Q)}
    {U : (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ)} {l : L} {op op' : Op Q} (c : Bool)
    (hlP : l ∉ P.map Prod.fst) (hlR : l ∉ R.map Prod.fst) (hc : c = true → isMeas op = false)
    (hT : T ⊆ T') (hop' : opSupp op' ⊆ T')
    (hstep : ∀ (Φ : Finset L) (N : Bool → Matrix (Q → F2) (Q → F2) ℂ),
      LocOK β h p d Φ (l, op') N → ∃ N', LocOK β h p d Φ (l, op) N' ∧
        ∀ φ : (Q → F2) → ℂ, ZeroOff T φ → ∀ b,
          rotK A' *ᵥ (mixC c N b *ᵥ φ) = N' b *ᵥ (rotK A *ᵥ φ))
    (hU : IsUnprep β h p d T' A' P R U) :
    IsUnprep β h p d T A ((l, op') :: P) ((l, op) :: R) (U ∘ₗ cellV c l) where
  inner ξ ξ' := (hU.inner _ _).trans (cellHad_inner _ ξ ξ')
  cells p p' hpp l₀ hl₀ := by
    obtain ⟨p₁, h1, h2⟩ := exists_single_ne_zero_of_map_ne_zero U hpp
    rw [hU.cells p₁ p' h2 l₀ fun x hx => hl₀ x (List.mem_cons_of_mem _ hx)]
    refine (cellHad_single_ne_zero _ h1).2 l₀ fun hmem => ?_
    cases c
    · simp at hmem
    · have e : l₀ = l := by simpa using hmem
      have := hl₀ (l, op) List.mem_cons_self e.symm
      rw [hc rfl] at this
      exact Bool.false_ne_true this
  runs Φ M hM := by
    obtain ⟨M₀, hM₀, hrun⟩ := hU.runs Φ M fun x hx => hM x (List.mem_cons_of_mem _ hx)
    have hl := hM (l, op') List.mem_cons_self
    obtain ⟨N', hN', hN⟩ := hstep Φ (M l) hl
    have hne : ∀ x ∈ R, x.1 ≠ l := fun x hx h => hlR (List.mem_map.mpr ⟨x, hx, h⟩)
    refine ⟨Function.update M₀ l N', fun x hx => ?_, fun ξ hξ => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [Function.update_self]
        exact hN'
      · rw [Function.update_of_ne (hne x hx)]
        exact hM₀ x hx
    · have hz : ∀ s, ZeroOff T' fun y => slotC l (mixC c (M l)) ξ (s, y) := fun s =>
        ((hξ (Function.update s l false)).mono hT).mulVec
          ((isLocalMat_mixC hl.isLocalMat c (s l)).mono hop')
      have e1 : qopL (rotK A') (slotC l (mixC c (M l)) ξ) = slotC l N' (qopL (rotK A) ξ) :=
        funext fun p => congrFun (hN _ (hξ (Function.update p.1 l false)) (p.1 l)) p.2
      rw [List.foldl_cons, List.foldl_cons, LinearMap.comp_apply, cellV_foldl c l M P hlP,
        cellV_slotC_self, hrun _ hz, e1, Function.update_self]
      exact foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (hne x hx)]) _

/-- **The isometry between a program and the program in which the waits on untouched qubits are
preparations**: `T` are the qubits already touched, `S` the qubits prepared, `A` the qubits that
are rotated. -/
theorem exists_isUnprep (β h p d : L → Bool) (R : List (L × Op Q)) :
    ∀ (T : Finset Q) (S : Set Q) (A : Finset Q), S ⊆ ↑T → A ⊆ T → (∀ q ∈ A, q ∉ S) →
      (R.map Prod.fst).Nodup → PrepFirstH (fun l => h l || p l) S R →
        ∃ U, IsUnprep β h p d T A (fixP T R) R U := by
  induction R with
  | nil => exact fun T S A _ _ _ _ _ => ⟨_, IsUnprep.nil β h p d T A⟩
  | cons x R ih =>
    obtain ⟨l, op⟩ := x
    intro T S A hST hAT hAS hnd hR
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hl, hnd⟩ := hnd
    have hlP : ∀ T' : Finset Q, l ∉ (fixP T' R).map Prod.fst := fun T' => by
      rw [map_fst_fixP]
      exact hl
    have hdis : ∀ q ∈ S, q ∉ A := fun q hq hA => hAS q hA hq
    cases op with
    | prep q =>
      have hST' : insert q S ⊆ ↑(insert q T) := by
        rw [Finset.coe_insert]
        exact Set.insert_subset_insert hST
      by_cases hq : q ∈ A
      · obtain ⟨U, hU⟩ := ih (insert q T) (insert q S) (A.erase q) hST'
          ((erase_subset q A).trans (hAT.trans (subset_insert q T)))
          (fun q' hq' => by
            rw [mem_erase] at hq'
            simp only [Set.mem_insert_iff, not_or]
            exact ⟨hq'.1, hAS q' hq'.2⟩) hnd hR
        exact ⟨_, hU.cons true (hlP _) hl (fun _ => rfl) (subset_insert q T)
          (by simp [opSupp]) fun Φ N hN => locStep_prep hq hN⟩
      · obtain ⟨U, hU⟩ := ih (insert q T) (insert q S) A hST' (hAT.trans (subset_insert q T))
          (fun q' hq' => by
            simp only [Set.mem_insert_iff, not_or]
            exact ⟨fun h => hq (h ▸ hq'), hAS q' hq'⟩) hnd hR
        exact ⟨_, hU.cons false (hlP _) hl (fun h => absurd h (by simp)) (subset_insert q T)
          (by simp [opSupp]) fun Φ N hN => locStep_of_disjoint (by simpa [opSupp] using hq) hN⟩
    | cnot a b hab =>
      obtain ⟨U, hU⟩ := ih T S A hST hAT hAS hnd hR.2.2
      refine ⟨_, hU.cons false (hlP _) hl (fun h => absurd h (by simp)) subset_rfl ?_
        fun Φ N hN => locStep_of_disjoint ?_ hN⟩
      · intro q hq
        simp only [opSupp, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hST hR.1
        · exact hST hR.2.1
      · simp only [opSupp, disjoint_insert_left, disjoint_singleton_left]
        exact ⟨hdis a hR.1, hdis b hR.2.1⟩
    | meas q =>
      obtain ⟨U, hU⟩ := ih T S A hST hAT hAS hnd hR.2
      exact ⟨_, hU.cons false (hlP _) hl (fun h => absurd h (by simp)) subset_rfl
        (singleton_subset_iff.mpr (hST hR.1))
        fun Φ N hN => locStep_of_disjoint (by simpa [opSupp] using hdis q hR.1) hN⟩
    | wait q =>
      by_cases hqT : q ∈ T
      · obtain ⟨U, hU⟩ := ih T S A hST hAT hAS hnd hR.2
        have e : fixP T ((l, Op.wait q) :: R) = (l, .wait q) :: fixP T R := by simp [fixP, hqT]
        rw [e]
        refine ⟨_, hU.cons false (hlP _) hl (fun h => absurd h (by simp)) subset_rfl
          (singleton_subset_iff.mpr hqT) fun Φ N hN => ?_⟩
        by_cases hqA : q ∈ A
        · have hg : (h l || p l) = false := by
            by_contra hg
            exact hAS q hqA (hR.1 (by simpa only [Bool.not_eq_false] using hg))
          rw [Bool.or_eq_false_iff] at hg
          exact locStep_wait hqA hg.1 hg.2 hN
        · exact locStep_of_disjoint (by simpa [opSupp] using hqA) hN
      · have hg : (h l || p l) = false := by
          by_contra hg
          exact hqT (hST (hR.1 (by simpa only [Bool.not_eq_false] using hg)))
        rw [Bool.or_eq_false_iff] at hg
        have e : fixP T ((l, Op.wait q) :: R) = (l, .prep q) :: fixP (insert q T) R := by
          simp [fixP, hqT]
        have hST' : S ⊆ ↑(insert q T) := hST.trans (by simp)
        rw [e]
        cases hβ : β l
        · obtain ⟨U, hU⟩ := ih (insert q T) S A hST' (hAT.trans (subset_insert q T)) hAS hnd hR.2
          exact ⟨_, hU.cons false (hlP _) hl (fun h => absurd h (by simp)) (subset_insert q T)
            (by simp [opSupp]) fun Φ N hN => locStep_unprepZ hqT hAT hβ hg.1 hg.2 hN⟩
        · obtain ⟨U, hU⟩ := ih (insert q T) S (insert q A) hST' (insert_subset_insert q hAT)
            (fun q' hq' => by
              rcases mem_insert.mp hq' with rfl | hq'
              · exact fun h => hqT (hST h)
              · exact hAS q' hq') hnd hR.2
          exact ⟨_, hU.cons true (hlP _) hl (fun _ => rfl) (subset_insert q T)
            (by simp [opSupp]) fun Φ N hN => locStep_unprepX hqT hAT hβ hg.1 hg.2 hN⟩

/-- **One isometry from the fault runs of `F.fixC` to those of `F`, for all sets of locations**:
if the gates and measurements of `F` act on prepared qubits, there is an isometry of the amplitude
vectors, which keeps the record of `F`, and maps, for every set `Φ` of locations, the fault runs
on `Φ` of the circuit `F.fixC`, in which the waits on unprepared qubits are preparations, to
combinations of fault runs on `Φ` of `F`. -/
theorem exists_unprep {Out : Type} (F : STower.Circuit Out) (hF : PrepFirstH F.gates ∅ F.prog) :
    ∃ U : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg F.L F.Q → ℂ),
      (∀ ξ ξ' : Cfg F.L F.Q → ℂ, ∑ p, star (U ξ p) * U ξ' p = ∑ p, star (ξ p) * ξ' p) ∧
      (∀ p p', U (Pi.single p 1) p' ≠ 0 → regRec F.prog p'.1 = regRec F.prog p.1) ∧
      ∀ (Φ : Finset F.L) (ξ : Cfg F.L F.Q → ℂ), ξ ∈ runSpanC F.fixC Φ → U ξ ∈ runSpanC F Φ := by
  obtain ⟨U, hU⟩ := exists_isUnprep F.basis F.had F.ph F.dg F.prog ∅ ∅ ∅ (by simp) subset_rfl
    (by simp) F.nodup hF
  refine ⟨U, hU.inner, fun p p' h => regRec_congr_of_meas _ fun x hx q hq =>
    hU.cells p p' h x.1 fun y hy hyx => ?_, fun Φ ξ hξ => ?_⟩
  · rw [List.inj_on_of_nodup_map F.nodup hy hx hyx, hq]
    rfl
  · refine (Submodule.span_le (p := (runSpanC F Φ).comap U)).mpr ?_ hξ
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨M', hM', hrun⟩ := hU.runs Φ M hM
    refine Submodule.subset_span ⟨M', hM', ?_⟩
    have hz : ∀ s : F.L → Bool, ZeroOff ∅ fun y => (cfg0 : Cfg F.L F.Q → ℂ) (s, y) := by
      intro s y hy q _
      simp only [cfg0, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
      exact congrFun (congrArg Prod.snd hy.1) q
    have e : qopL (rotK ∅) (cfg0 : Cfg F.L F.Q → ℂ) = cfg0 := by
      funext p
      rw [qopL_apply, rotK_empty, one_mulVec]
    refine Eq.trans ?_ (hrun cfg0 hz).symm
    rw [e]
    rfl

end QHam
