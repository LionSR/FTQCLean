/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.FibonacciAnyons.Gates
import FTQCLean.Quantum.Channel.Diamond.DiamondNorm
import FTQCLean.FT.Noise.Architecture
import QICLean.Analysis.TraceNorm.SubmatrixTraceNorm

/-!
# Qubits in groups of four Fibonacci anyons

A qubit is a group of four Fibonacci anyons with the total charge `1`: the charge of the first two
anyons is `1` for the state `|0⟩` and `τ` for the state `|1⟩`. So `n` qubits are `4 n` anyons, and
the encoded states are some of the fusion paths of these anyons. The exchanges of the anyons are
universal on the encoded qubits: every unitary on the `n` qubits is approximated, up to a phase, by
a braid (`Fibonacci.exists_braid_word_qubits`).

A braid of the four anyons of one qubit, or of the eight anyons of two neighbours, acts on `n`
qubits as the same gate, with the same accuracy (`Fibonacci.exists_place_one`,
`Fibonacci.exists_place_two`). So the number of exchanges for one gate does not depend on the number
of qubits.

## Main definitions

* `Fibonacci.addQubit`, `Fibonacci.enc`: the fusion path of a computational basis state.
* `Fibonacci.encMat`: the encoding isometry.
* `Fibonacci.before`: a state of the charge `1` placed before other anyons.

## Main statements

* `Fibonacci.exists_braid_word_qubits`: every unitary on `n` qubits is approximated by a braid.
* `Fibonacci.exists_place_one`, `Fibonacci.exists_place_two`: the gates on one qubit and on two
  neighbours.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17; M. H. Freedman, M. Larsen and Z. Wang, *A modular functor which is
universal for quantum computation*, Commun. Math. Phys. 227 (2002); the encoding in four anyons
follows C. Nayak, S. H. Simon, A. Stern, M. Freedman and S. Das Sarma, *Non-Abelian anyons and
topological quantum computation*, Rev. Mod. Phys. 80 (2008).
-/

open Matrix SolovayKitaev FTQCLean.GateDensity NearestNeighbor
open scoped Matrix.Norms.L2Operator Kronecker

namespace Fibonacci

/-! ### The matrix of an injection -/

section Injection

variable {P Q I C D : Type}

/-- **The matrix of a map of basis states**, `∑ |f i⟩⟨i|`: the columns `f i` of the identity. It is
an isometry if the map is injective. -/
abbrev mapMat [DecidableEq P] (f : I → P) : Matrix P I ℂ := (1 : Matrix P P ℂ).submatrix id f

theorem mapMat_apply [DecidableEq P] (f : I → P) (q : P) (i : I) :
    mapMat f q i = if q = f i then 1 else 0 := by
  rw [mapMat, submatrix_apply, Matrix.one_apply]
  rfl

theorem mul_mapMat [Fintype P] [DecidableEq P] (M : Matrix Q P ℂ) (f : I → P) :
    M * mapMat f = M.submatrix id f :=
  mul_submatrix_one (Equiv.refl P) f M

theorem conjTranspose_mapMat_mul [Fintype P] [DecidableEq P] (f : I → P) (g : C → P) :
    (mapMat f)ᴴ * mapMat g = (1 : Matrix P P ℂ).submatrix f g := by
  rw [mul_mapMat, mapMat, conjTranspose_submatrix, conjTranspose_one, submatrix_submatrix]
  rfl

theorem mapMat_isometry [Fintype P] [DecidableEq P] [DecidableEq I] {f : I → P}
    (hf : Function.Injective f) : (mapMat f)ᴴ * mapMat f = 1 :=
  submatrix_one_adjoint_mul_of_injective f hf

/-- **A gate on a part of a system has the same accuracy on the whole system.** The part has the
states `Q`, and the isometries `A c` place it in the whole system with the states `P`. -/
theorem norm_place_le [Fintype P] [Fintype Q] [Fintype I] [Finite C] [Fintype D] [DecidableEq Q]
    [DecidableEq I] [DecidableEq C] [DecidableEq D] {A : C → Matrix P Q ℂ}
    (hA : ∀ c c', (A c)ᴴ * A c' = if c = c' then 1 else 0) {S : Matrix P P ℂ} {R : Matrix Q Q ℂ}
    (hS : ∀ c, S * A c = A c * R) {E : Matrix Q I ℂ} {V : Matrix I I ℂ} (e : I × C ≃ D)
    {F : Matrix P D ℂ} {W : Matrix D D ℂ} (hF : ∀ q i c, F q (e (i, c)) = (A c * E) q i)
    (hW : ∀ i c i' c', W (e (i, c)) (e (i', c')) = if c = c' then V i i' else 0) (z : ℂ) :
    ‖z • (S * F) - F * W‖ ≤ ‖z • (R * E) - E * V‖ := by
  have := Fintype.ofFinite C
  set Φ : Matrix P (Q × C) ℂ := of fun q x => A x.2 q x.1
  have hΦ : Φᴴ * Φ = 1 := by
    ext ⟨q, c⟩ ⟨q', c'⟩
    have h := congrFun₂ (hA c c') q q'
    refine h.trans ?_
    by_cases hc : c = c'
    · simp [hc, Matrix.one_apply]
    · simp [hc]
  set X := z • (R * E) - E * V
  have h₃ (q i c) : (Φ * (X ⊗ₖ (1 : Matrix C C ℂ))) q (i, c) = (A c * X) q i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Φ]
  have key : z • (S * F) - F * W =
      reindex (Equiv.refl P) e (Φ * (X ⊗ₖ (1 : Matrix C C ℂ))) := by
    ext q d
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective d
    have h₁ : (S * F) q (e (i, c)) = (A c * (R * E)) q i := by
      rw [← Matrix.mul_assoc, ← hS, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ => by rw [hF]
    have h₂ : (F * W) q (e (i, c)) = (A c * (E * V)) q i := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [hF, hW, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [reindex_apply, submatrix_apply, e.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply, h₃,
      Matrix.sub_apply, Matrix.smul_apply, h₁, h₂, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.smul_apply]
  rw [key]
  calc _ ≤ ‖Φ * (X ⊗ₖ (1 : Matrix C C ℂ))‖ := l2_opNorm_reindex_le _ _ _
    _ ≤ ‖Φ‖ * ‖X ⊗ₖ (1 : Matrix C C ℂ)‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖X‖ := mul_le_mul (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hΦ)
        (IndependentNoise.l2_opNorm_kronecker_one_le' X) (norm_nonneg _) zero_le_one
    _ = ‖X‖ := one_mul _

end Injection

/-! ### The approximation of a unitary on encoded states -/

/-- **A unitary on encoded states is approximated by a braid**, up to a phase. The encoding `E` is
any isometry into a fusion space of `n ≥ 3` anyons. -/
theorem exists_braid_word_encoded {n : ℕ} (hn : 3 ≤ n) (a : Charge) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] {E : Matrix (FusionPath n a) I ℂ}, Eᴴ * E = 1 →
      ∀ {V : Matrix I I ℂ}, V ∈ unitaryGroup I ℂ → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ (w : List (Fin (n - 1) × Bool)) (z : ℂ), ‖z‖ = 1 ∧
          ‖z • ((fibRep n (BraidGroup.ofWord w) a).val * E) - E * V‖ < ε ∧
          (w.length : ℝ) ≤ K * Real.log (1 / ε) ^
            skExponentM (Fintype.card (FusionPath n a) - 1) := by
  obtain ⟨K, hK, h⟩ := exists_braid_word hn a
  refine ⟨K, hK, fun {I} _ _ E hE V hV ε hε hε' => ?_⟩
  set U : Matrix (FusionPath n a) (FusionPath n a) ℂ := 1 - E * Eᴴ + E * V * Eᴴ
  have hUE : U * E = E * V := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one,
      sub_self, zero_add, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hU : U ∈ unitaryGroup (FusionPath n a) ℂ := by
    have hV' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have h₁ : Uᴴ = 1 - E * Eᴴ + E * Vᴴ * Eᴴ := by
      simp [U, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc]
    have h₂ : Uᴴ * E = E * Vᴴ := by
      rw [h₁, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE,
        Matrix.mul_one, sub_self, zero_add, Matrix.mul_assoc, hE, Matrix.mul_one]
    calc Uᴴ * U = Uᴴ - Uᴴ * E * Eᴴ + Uᴴ * E * V * Eᴴ := by
          simp only [U, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [h₂, Matrix.mul_assoc E Vᴴ V, hV', Matrix.mul_one, h₁]
          abel
  obtain ⟨w, z, hz, h₁, h₂⟩ := h ⟨U, hU⟩ ε hε hε'
  refine ⟨w, z, hz, lt_of_le_of_lt ?_ h₁, h₂⟩
  calc _ = ‖(z • (fibRep n (BraidGroup.ofWord w) a).val - U) * E‖ := by
        rw [Matrix.sub_mul, hUE, Matrix.smul_mul]
    _ ≤ ‖z • (fibRep n (BraidGroup.ofWord w) a).val - U‖ * ‖E‖ := l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _)
        (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hE)

/-! ### The encoding -/

/-- **One more qubit**: four anyons with the total charge `1` after anyons with the total charge
`1`. The charge of the first two of the four is `1` for the bit `0`, and `τ` for the bit `1`. -/
def addQubit {n : ℕ} (p : FusionPath n .vac) (c : F2) : FusionPath (n + 4) .vac :=
  if c = 0 then .inl (.inl p) else .inr (.inr (.inl p))

theorem addQubit_injective {n : ℕ} {p p' : FusionPath n .vac} {c c' : F2}
    (h : addQubit p c = addQubit p' c') : p = p' ∧ c = c' := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c' with rfl | rfl
  · exact ⟨Sum.inl_injective (Sum.inl_injective (β := FusionPath (n + 2) .tau) h), rfl⟩
  · exact absurd (a := (Sum.inl _ : FusionPath (n + 2) .vac ⊕ FusionPath (n + 2) .tau) = .inr _) h
      Sum.inl_ne_inr
  · exact absurd (a := (Sum.inr _ : FusionPath (n + 2) .vac ⊕ FusionPath (n + 2) .tau) = .inl _) h
      Sum.inr_ne_inl
  · exact ⟨Sum.inl_injective (Sum.inr_injective (α := FusionPath (n + 1) .vac)
      (Sum.inr_injective (α := FusionPath (n + 2) .vac) h)), rfl⟩

/-- **The fusion path of a computational basis state** of `n` qubits in `4 n` anyons. -/
def enc : ∀ n : ℕ, (Fin n → F2) → FusionPath (4 * n) .vac
  | 0, _ => ()
  | n + 1, x => addQubit (enc n (Fin.init x)) (x (Fin.last n))

theorem enc_snoc (n : ℕ) (x : Fin n → F2) (c : F2) :
    enc (n + 1) (Fin.snoc (α := fun _ => F2) x c) = addQubit (enc n x) c := by
  rw [enc, Fin.init_snoc, Fin.snoc_last]

theorem enc_injective : ∀ n, Function.Injective (enc n)
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, x, y, h => by
    obtain ⟨h₁, h₂⟩ := addQubit_injective h
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, enc_injective n h₁, h₂]

/-- **The encoding of `n` qubits in `4 n` anyons**, an isometry. -/
def encMat (n : ℕ) : Matrix (FusionPath (4 * n) .vac) (Fin n → F2) ℂ := mapMat (enc n)

theorem encMat_isometry (n : ℕ) : (encMat n)ᴴ * encMat n = 1 := mapMat_isometry (enc_injective n)

/-- **The exchanges of Fibonacci anyons are universal for quantum computation.** Every unitary on
`n ≥ 1` qubits, encoded in `4 n` anyons, is approximated up to a phase by a braid of the anyons. The
number of exchanges is polylogarithmic in the accuracy, with a constant that depends on `n`. -/
theorem exists_braid_word_qubits {n : ℕ} (hn : 0 < n) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (U : unitaryGroup (Fin n → F2) ℂ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∃ (w : List (Fin (4 * n - 1) × Bool)) (z : ℂ), ‖z‖ = 1 ∧
        ‖z • ((fibRep (4 * n) (BraidGroup.ofWord w) .vac).val * encMat n) - encMat n * U.val‖ < ε ∧
        (w.length : ℝ) ≤ K * Real.log (1 / ε) ^
          skExponentM (Fintype.card (FusionPath (4 * n) .vac) - 1) := by
  obtain ⟨K, hK, h⟩ := exists_braid_word_encoded (n := 4 * n) (by omega) .vac
  exact ⟨K, hK, fun U ε hε hε' => h (encMat_isometry n) U.property hε hε'⟩

/-! ### More anyons after a braid -/

/-- The insertion of one more qubit in the state `c`. -/
def qubitMat (n : ℕ) (c : F2) : Matrix (FusionPath (n + 4) .vac) (FusionPath n .vac) ℂ :=
  mapMat fun p => addQubit p c

theorem qubitMat_orthonormal (n : ℕ) (c c' : F2) :
    (qubitMat n c)ᴴ * qubitMat n c' = if c = c' then 1 else 0 := by
  rw [qubitMat, qubitMat, conjTranspose_mapMat_mul]
  ext p p'
  rw [submatrix_apply, Matrix.one_apply]
  by_cases hc : c = c'
  · subst hc
    rw [ite_eq_left rfl, Matrix.one_apply]
    exact ite_congr (propext ⟨fun h => (addQubit_injective h).1, fun h => by rw [h]⟩)
      (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (addQubit_injective h).2]
    rfl

/-- The operators on the first anyons commute with the insertion of one more qubit. -/
theorem ext_mul_qubitMat {n m : ℕ} (X : Op n m) (c : F2) :
    ext (ext (ext (ext X))) .vac * qubitMat m c = qubitMat n c * X .vac := by
  have h₀ {A B C A' B' C' : Type} [Fintype A] [Fintype A'] [Fintype B'] [Fintype C']
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq A'] [DecidableEq B']
      [DecidableEq C'] (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C C' ℂ) :
      fromBlocks (fromBlocks X 0 0 Y) 0 0 Z *
          mapMat (P := (A' ⊕ B') ⊕ C') (fun p => .inl (.inl p)) =
        mapMat (P := (A ⊕ B) ⊕ C) (fun p => .inl (.inl p)) * X := by
    rw [mul_mapMat]
    ext ((i | i) | i) j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have h₁ {A B C D A' B' C' D' : Type} [Fintype A] [Fintype A'] [Fintype B'] [Fintype C']
      [Fintype D'] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq A']
      [DecidableEq B'] [DecidableEq C'] [DecidableEq D'] (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ)
      (Z : Matrix C C' ℂ) (T : Matrix D D' ℂ) :
      fromBlocks Z 0 0 (fromBlocks T 0 0 (fromBlocks X 0 0 Y)) *
          mapMat (P := C' ⊕ D' ⊕ A' ⊕ B') (fun p => .inr (.inr (.inl p))) =
        mapMat (P := C ⊕ D ⊕ A ⊕ B) (fun p => .inr (.inr (.inl p))) * X := by
    rw [mul_mapMat]
    ext (i | i | i | i) j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · exact h₀ (X .vac) (X .tau) (ext (ext X) .tau)
  · exact h₁ (X .vac) (X .tau) (ext (ext X) .vac) (X .tau)

/-- A map that carries the exchanges of `j` anyons to exchanges of `n` anyons carries the braids. -/
theorem fibRep_ofWord_map_mul {n j : ℕ} (f : Fin (j - 1) → Fin (n - 1)) {a a' : Charge}
    {A : Matrix (FusionPath n a) (FusionPath j a') ℂ}
    (h : ∀ i, braidMat n (f i) a * A = A * braidMat j i a') (w : List (Fin (j - 1) × Bool)) :
    (fibRep n (BraidGroup.ofWord (w.map (Prod.map f id))) a).val * A =
      A * (fibRep j (BraidGroup.ofWord w) a').val := by
  induction w with
  | nil => simp [BraidGroup.ofWord]
  | cons p w ih =>
    have hp : (fibRep n (BraidGroup.ofWord [Prod.map f id p]) a).val * A =
        A * (fibRep j (BraidGroup.ofWord [p]) a').val := by
      obtain ⟨i, b⟩ := p
      cases b
      · have h₁ : (fibRep n (BraidGroup.ofWord [(f i, false)]) a).val =
            (braidMat n (f i) a)ᴴ := by
          simp [BraidGroup.ofWord, star_eq_conjTranspose]
        have h₂ : (fibRep j (BraidGroup.ofWord [(i, false)]) a').val = (braidMat j i a')ᴴ := by
          simp [BraidGroup.ofWord, star_eq_conjTranspose]
        have h₃ : (braidMat n (f i) a)ᴴ * braidMat n (f i) a = 1 :=
          mem_unitaryGroup_iff'.1 (braidMat_mem _ _ _)
        have h₄ : braidMat j i a' * (braidMat j i a')ᴴ = 1 :=
          mem_unitaryGroup_iff.1 (braidMat_mem _ _ _)
        change (fibRep n (BraidGroup.ofWord [(f i, false)]) a).val * A = _
        rw [h₁, h₂]
        calc (braidMat n (f i) a)ᴴ * A =
              (braidMat n (f i) a)ᴴ * (A * braidMat j i a') * (braidMat j i a')ᴴ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, h₄, Matrix.mul_one]
          _ = _ := by rw [← h i, ← Matrix.mul_assoc, h₃, Matrix.one_mul]
      · simpa [BraidGroup.ofWord] using h i
    rw [List.map_cons, fibRep_ofWord_cons, fibRep_ofWord_cons p, Submonoid.coe_mul,
      Submonoid.coe_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]

/-- **One more qubit after a braid** does not change the accuracy. The map `f` gives the paths of
the encoded states before the insertion, and `F` gives them after it. -/
theorem norm_after_le {n : ℕ} {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
    {f : I → FusionPath n .vac} {F : D → FusionPath (n + 4) .vac} (e : I × F2 ≃ D)
    (hF : ∀ i c, F (e (i, c)) = addQubit (f i) c) {V : Matrix I I ℂ} {V' : Matrix D D ℂ}
    (hV : ∀ i c i' c', V' (e (i, c)) (e (i', c')) = if c = c' then V i i' else 0)
    (w : List (Fin (n - 1) × Bool)) (z : ℂ) :
    ∃ w' : List (Fin (n + 4 - 1) × Bool), w'.length = w.length ∧
      ‖z • ((fibRep (n + 4) (BraidGroup.ofWord w') .vac).val * mapMat F) - mapMat F * V'‖ ≤
        ‖z • ((fibRep n (BraidGroup.ofWord w) .vac).val * mapMat f) - mapMat f * V‖ := by
  refine ⟨w.map (Prod.map (Fin.castLE (by omega)) id), List.length_map _, ?_⟩
  refine norm_place_le (qubitMat_orthonormal n) (fun c => ?_) e (fun q i c => ?_) hV z
  · refine fibRep_ofWord_map_mul (Fin.castLE (by omega)) (fun i => ?_) w
    rw [Fin.val_castLE, braidMat_succ (by omega), braidMat_succ (by omega),
      braidMat_succ (by omega), braidMat_succ (by omega)]
    exact ext_mul_qubitMat _ c
  · rw [mul_mapMat, submatrix_apply, mapMat_apply, hF, qubitMat, mapMat_apply]
    rfl

/-! ### More anyons before a braid -/

theorem ext_zero (n m : ℕ) : ext (0 : Op n m) = 0 := by
  funext a
  cases a
  · rfl
  · exact fromBlocks_zero

/-- **A state `p` of the charge `1` placed before `j` anyons.** -/
def before {n : ℕ} (p : FusionPath n .vac) : ∀ j, Op (n + j) j
  | 0 => fun a => match a with
    | .vac => mapMat fun _ => p
    | .tau => 0
  | j + 1 => ext (before p j)

theorem before_orthonormal {n : ℕ} (p p' : FusionPath n .vac) : ∀ j a,
    (before p j a)ᴴ * before p' j a = if p = p' then 1 else 0
  | 0, .vac => by
    refine (conjTranspose_mapMat_mul _ _).trans ?_
    ext ⟨⟩ ⟨⟩
    change (1 : Matrix (FusionPath n .vac) (FusionPath n .vac) ℂ) p p' = _
    rw [Matrix.one_apply]
    split_ifs <;> rfl
  | 0, .tau => by
    ext i
    exact i.elim
  | j + 1, a => by
    change (ext (before p j) a)ᴴ * ext (before p' j) a = _
    rw [← ext_conjTranspose, ← ext_mul, funext (before_orthonormal p p' j)]
    split_ifs
    · exact congrFun (ext_one j) a
    · exact congrFun (ext_zero j j) a

/-- The exchanges of the last `j` anyons act on these anyons alone. -/
theorem braidMat_mul_before {n : ℕ} (p : FusionPath n .vac) : ∀ {j i : ℕ}, i + 1 < j → ∀ a,
    braidMat (n + j) (n + i) a * before p j a = before p j a * braidMat j i a
  | j + 1, i, h, a => by
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · change braidMat (n + j + 1) (n + i) a * ext (before p j) a = ext (before p j) a * _
      rw [braidMat_succ (by omega), braidMat_succ h', ← ext_mul, ← ext_mul,
        funext (braidMat_mul_before p h')]
    · obtain rfl : j = i + 1 := by omega
      change braidMat (n + i + 2) (n + i) a * ext (ext (before p i)) a =
        ext (ext (before p i)) a * _
      rw [braidMat_last, braidMat_last]
      exact braidLast_mul_ext_ext _ a

/-- The placement of the state `p` before one more qubit. -/
theorem before_addQubit {n j : ℕ} {p : FusionPath n .vac} {r : FusionPath j .vac}
    {s : FusionPath (n + j) .vac} (h : ∀ q, before p j .vac q r = if q = s then 1 else 0) (c : F2)
    (q : FusionPath (n + j + 4) .vac) :
    before p (j + 4) .vac q (addQubit r c) = if q = addQubit s c then 1 else 0 := by
  have h₁ := congrFun₂ (ext_mul_qubitMat (before p j) c) q r
  rw [qubitMat, mul_mapMat, submatrix_apply] at h₁
  refine h₁.trans ?_
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun x _ => by rw [h x, mul_ite, mul_one, mul_zero]]
  rw [Finset.sum_ite_eq' _ s, ite_eq_left (Finset.mem_univ s), qubitMat, mapMat_apply]

theorem before_zero {n : ℕ} (p q : FusionPath n .vac) :
    before p 0 .vac q () = if q = p then 1 else 0 := mapMat_apply _ q ()

/-- **Other anyons before a braid** do not change the accuracy. The map `f` gives the paths of the
encoded states of the last anyons, `g` those of the anyons before them, and `F` those of all. -/
theorem norm_before_le {n j : ℕ} {I X D : Type} [Fintype I] [Finite X] [Fintype D] [DecidableEq I]
    [DecidableEq D] {f : I → FusionPath j .vac} {g : X → FusionPath n .vac}
    {F : D → FusionPath (n + j) .vac} (hg : Function.Injective g) (e : I × X ≃ D)
    (hF : ∀ q i x, before (g x) j .vac q (f i) = if q = F (e (i, x)) then 1 else 0)
    {V : Matrix I I ℂ} {V' : Matrix D D ℂ}
    (hV : ∀ i x i' x', x = x' → V' (e (i, x)) (e (i', x')) = V i i')
    (hV' : ∀ i x i' x', x ≠ x' → V' (e (i, x)) (e (i', x')) = 0)
    (w : List (Fin (j - 1) × Bool)) (z : ℂ) :
    ∃ w' : List (Fin (n + j - 1) × Bool), w'.length = w.length ∧
      ‖z • ((fibRep (n + j) (BraidGroup.ofWord w') .vac).val * mapMat F) - mapMat F * V'‖ ≤
        ‖z • ((fibRep j (BraidGroup.ofWord w) .vac).val * mapMat f) - mapMat f * V‖ := by
  classical
  refine ⟨w.map (Prod.map (fun i : Fin (j - 1) => ⟨n + i, by omega⟩) id), List.length_map _, ?_⟩
  refine norm_place_le (A := fun x => before (g x) j .vac) (fun x x' => ?_) (fun x => ?_) e
    (fun q i x => ?_) (fun i x i' x' => ?_) z
  · rw [before_orthonormal]
    exact ite_congr (propext hg.eq_iff) (fun _ => rfl) fun _ => rfl
  · refine fibRep_ofWord_map_mul (fun i : Fin (j - 1) => (⟨n + i, by omega⟩ : Fin (n + j - 1)))
      (fun i => ?_) w
    exact braidMat_mul_before (g x) (by omega) .vac
  · rw [mul_mapMat, submatrix_apply, mapMat_apply, id, hF]
  · split_ifs with h
    · exact hV i x i' x' h
    · exact hV' i x i' x' h

/-! ### The gates on one qubit and on two neighbours -/

/-- The paths of the states of one qubit. -/
def encOne (c : F2) : FusionPath 4 .vac := addQubit (n := 0) () c

/-- The paths of the states of two qubits. -/
def encTwo (x : F2 × F2) : FusionPath 8 .vac := addQubit (encOne x.1) x.2

theorem encOne_injective : Function.Injective encOne := fun _ _ h => (addQubit_injective h).2

theorem encTwo_injective : Function.Injective encTwo := fun x y h => by
  obtain ⟨h₁, h₂⟩ := addQubit_injective h
  exact Prod.ext (encOne_injective h₁) h₂

theorem before_encOne {n : ℕ} (p : FusionPath n .vac) (q : FusionPath (n + 4) .vac) (c : F2) :
    before p 4 .vac q (encOne c) = if q = addQubit p c then 1 else 0 :=
  before_addQubit (j := 0) (s := p) (before_zero p) c q

theorem before_encTwo {n : ℕ} (p : FusionPath n .vac) (q : FusionPath (n + 8) .vac)
    (x : F2 × F2) :
    before p 8 .vac q (encTwo x) = if q = addQubit (addQubit p x.1) x.2 then 1 else 0 :=
  before_addQubit (j := 4) (s := addQubit p x.1) (fun q => before_encOne p q x.1) x.2 q

/-- The equivalence that puts the bit of the last qubit after the other bits. -/
def snocBits (n : ℕ) : (Fin n → F2) × F2 ≃ (Fin (n + 1) → F2) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => F2)

theorem snocBits_apply {n : ℕ} (x : Fin n → F2) (c : F2) :
    snocBits n (x, c) = Fin.snoc (α := fun _ => F2) x c := rfl

/-- The equivalence that puts two bits after the other bits. -/
def snocTwoBits (n : ℕ) : (F2 × F2) × (Fin n → F2) ≃ (Fin (n + 2) → F2) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm).trans
    ((Equiv.prodCongr (snocBits n) (Equiv.refl F2)).trans (snocBits (n + 1)))

theorem snocTwoBits_apply {n : ℕ} (x : Fin n → F2) (c d : F2) :
    snocTwoBits n ((c, d), x) =
      Fin.snoc (α := fun _ => F2) (Fin.snoc (α := fun _ => F2) x c) d := rfl

theorem onSite_castSucc {n : ℕ} (a : Fin n) (K : Matrix F2 F2 ℂ) (x y : Fin n → F2) (c d : F2) :
    Qubit.onSite a.castSucc K (snocBits n (x, c)) (snocBits n (y, d)) =
      if c = d then Qubit.onSite a K x y else 0 := by
  rw [Qubit.onSite_apply, Qubit.onSite_apply, snocBits_apply, snocBits_apply,
    ← ite_and]
  simp [Fin.forall_fin_succ', and_comm, (Fin.castSucc_ne_last a).symm]

theorem onSite_last {n : ℕ} (K : Matrix F2 F2 ℂ) (x y : Fin n → F2) (c d : F2) :
    Qubit.onSite (Fin.last n) K (snocBits n (x, c)) (snocBits n (y, d)) =
      if x = y then K c d else 0 := by
  rw [Qubit.onSite_apply, snocBits_apply, snocBits_apply]
  simp [Fin.forall_fin_succ', funext_iff]

theorem twoSite_castSucc {n : ℕ} (a b : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ)
    (x y : Fin n → F2) (c d : F2) :
    twoSite a.castSucc b.castSucc G (snocBits n (x, c)) (snocBits n (y, d)) =
      if c = d then twoSite a b G x y else 0 := by
  rw [twoSite, twoSite, of_apply, of_apply, snocBits_apply, snocBits_apply, ← ite_and]
  simp [Fin.forall_fin_succ', and_comm, (Fin.castSucc_ne_last a).symm,
    (Fin.castSucc_ne_last b).symm]

theorem twoSite_last {n : ℕ} (G : Matrix (F2 × F2) (F2 × F2) ℂ) (x y : Fin n → F2)
    (c d : F2 × F2) :
    twoSite (Fin.last n).castSucc (Fin.last (n + 1)) G (snocTwoBits n (c, x))
      (snocTwoBits n (d, y)) = if x = y then G c d else 0 := by
  obtain ⟨c, c'⟩ := c
  obtain ⟨d, d'⟩ := d
  rw [twoSite, of_apply, snocTwoBits_apply, snocTwoBits_apply]
  simp [Fin.forall_fin_succ', funext_iff]

/-- **A gate on one of `n` qubits by a braid**, with the accuracy and the number of exchanges of
the gate on a single qubit. -/
theorem exists_place_one {w : List (Fin (4 - 1) × Bool)} {z : ℂ} {K : Matrix F2 F2 ℂ} {δ : ℝ}
    (h : ‖z • ((fibRep 4 (BraidGroup.ofWord w) .vac).val * mapMat encOne) -
      mapMat encOne * K‖ < δ) :
    ∀ {n : ℕ} (a : Fin n), ∃ w' : List (Fin (4 * n - 1) × Bool), w'.length = w.length ∧
      ‖z • ((fibRep (4 * n) (BraidGroup.ofWord w') .vac).val * encMat n) -
        encMat n * Qubit.onSite a K‖ < δ
  | n + 1, a => by
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨w', h₁, h₂⟩ := norm_before_le (j := 4) (F := enc (n + 1)) (V' := Qubit.onSite _ K)
        (enc_injective n) ((Equiv.prodComm _ _).trans (snocBits n))
        (fun q c x => (before_encOne (enc n x) q c).trans (by rw [← enc_snoc]; rfl))
        (fun c x d y hx => (onSite_last K x y c d).trans (ite_eq_left hx))
        (fun c x d y hx => (onSite_last K x y c d).trans (ite_eq_right hx)) w z
      exact ⟨w', h₁, h₂.trans_lt h⟩
    | cast a =>
      obtain ⟨w₀, h₀, h₀'⟩ := exists_place_one h a
      obtain ⟨w', h₁, h₂⟩ := norm_after_le (F := enc (n + 1)) (snocBits n) (enc_snoc n)
        (fun x c y d => onSite_castSucc a K x y c d) w₀ z
      exact ⟨w', h₁.trans h₀, h₂.trans_lt h₀'⟩

/-- **A gate on two neighbours among `n` qubits by a braid**, with the accuracy and the number of
exchanges of the gate on two qubits. -/
theorem exists_place_two {w : List (Fin (8 - 1) × Bool)} {z : ℂ} {G : Matrix (F2 × F2) (F2 × F2) ℂ}
    {δ : ℝ}
    (h : ‖z • ((fibRep 8 (BraidGroup.ofWord w) .vac).val * mapMat encTwo) -
      mapMat encTwo * G‖ < δ) :
    ∀ {n : ℕ} {a b : Fin n}, a.val + 1 = b.val →
      ∃ w' : List (Fin (4 * n - 1) × Bool), w'.length = w.length ∧
        ‖z • ((fibRep (4 * n) (BraidGroup.ofWord w') .vac).val * encMat n) -
          encMat n * twoSite a b G‖ < δ
  | n + 1, a, b, hab => by
    rcases eq_or_ne b (Fin.last n) with rfl | hb
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨a, by simpa using hab.symm⟩
      obtain rfl : a = (Fin.last m).castSucc := Fin.ext (by simpa using hab)
      obtain ⟨w', h₁, h₂⟩ := norm_before_le (j := 8) (F := enc (m + 2))
        (V' := twoSite (Fin.last m).castSucc (Fin.last (m + 1)) G)
        (enc_injective m) (snocTwoBits m)
        (fun q c x => (before_encTwo (enc m x) q c).trans (by rw [← enc_snoc, ← enc_snoc]; rfl))
        (fun c x d y hx => (twoSite_last G x y c d).trans (ite_eq_left hx))
        (fun c x d y hx => (twoSite_last G x y c d).trans (ite_eq_right hx)) w z
      exact ⟨w', h₁, h₂.trans_lt h⟩
    · obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      obtain ⟨a, rfl⟩ : ∃ a' : Fin n, a'.castSucc = a :=
        ⟨⟨a, by have := b.isLt; simp at hab; omega⟩, rfl⟩
      obtain ⟨w₀, h₀, h₀'⟩ := exists_place_two h (a := a) (b := b) (by simpa using hab)
      obtain ⟨w', h₁, h₂⟩ := norm_after_le (F := enc (n + 1)) (snocBits n) (enc_snoc n)
        (fun x c y d => twoSite_castSucc a b G x y c d) w₀ z
      exact ⟨w', h₁.trans h₀, h₂.trans_lt h₀'⟩

end Fibonacci
