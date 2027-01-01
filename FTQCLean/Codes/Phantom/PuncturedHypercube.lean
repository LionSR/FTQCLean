/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.Hilbert

/-!
# Punctured hypercube codes are phantom

arXiv:2601.20927 (phantom codes), App. `app:qrm/construction`, Thm. *Punctured hypercube codes are
phantom*: deleting the qubit at the point `0` of the `[[2^D, D, 2]]` hypercube code gives a
phantom code on `2^D - 1` qubits encoding `D` logical qubits.

The qubits are the nonzero points of `F₂^D`, `D = m + 2`. The `X`-stabilizer code is the
punctured `R*(0, D)`, spanned by the all-ones word, and the `Z`-stabilizer code is
`R*(1, D)^⊥ = puncturedReedMullerEven (D - 2) D`, so that the `X` logicals together with the
`X` stabilizers form `R*(1, D)` (the source's "punctured `RM(1, D)^*` code").
The `X` logical `X̄_i` is the coordinate function `v ↦ v_i`, as in the source; the paired `Z`
logical is chosen as the weight-two word on the points `e_o` and `e_o + e_j` with `o ≠ j`
(the source pairs `x_i` with its complement monomial; by
`CSSCode.isPhantom_iff` the choice of CSS logical basis is immaterial).

Every invertible `M ∈ GL(D, F₂)` fixes `0`, hence permutes the nonzero points, and preserves
`R*(r, D)` (`comp_mem_puncturedReedMuller`); it acts on the logical qubits by `M`.

## Main results

* `CSSCode.puncturedHypercubeCode m`: the punctured hypercube code, `D = m + 2`.
* `CSSCode.card_add_one_puncturedHypercube`, `CSSCode.numLogical_puncturedHypercubeCode`:
  `n = 2^D - 1`, `k = D`.
* `CSSCode.puncturedHypercube_isPhantom`: the code is phantom.
* `CSSCode.puncturedHypercube_exists_permQubits_mul_encoder`: the Hilbert-space form.

The distances `d_X = 2^{D-1} - 1`, `d_Z = 2` of the source are not formalized here.
-/

open Matrix Module Finset

namespace CSSCode

variable (m : ℕ)

/-- The nonzero points of `F₂^D`, `D = m + 2`: the qubits of the punctured hypercube code. -/
abbrev PuncturedPoint := {x : Fin (m + 2) → ZMod 2 // x ≠ 0}

/-- The **punctured hypercube code** (arXiv:2601.20927, Thm. *Punctured hypercube codes are
phantom*): `X` stabilizers the punctured `R*(0, D)` (the all-ones word on `2^D - 1` qubits) and
`Z` stabilizers `R*(1, D)^⊥`, `D = m + 2`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/xz_7_3_2> -/
def puncturedHypercubeCode : CSSCode (PuncturedPoint m) where
  C_X := puncturedReedMuller 0 (m + 2)
  C_Z := puncturedReedMullerEven m (m + 2)
  orth := by
    have h : (puncturedReedMullerEven m (m + 2)).dual = puncturedReedMuller 1 (m + 2) :=
      dual_puncturedReedMullerEven m 1
    rw [h]
    exact puncturedReedMuller_mono (by omega) _

/-- `C_Z^⊥ = R*(1, D)`: the `X` logicals and stabilizers form the punctured first-order
Reed–Muller code. -/
theorem dual_C_Z_puncturedHypercubeCode :
    (puncturedHypercubeCode m).C_Z.dual = puncturedReedMuller 1 (m + 2) :=
  dual_puncturedReedMullerEven m 1

/-- The punctured hypercube code has `2^D - 1` qubits. -/
theorem card_add_one_puncturedHypercube :
    Fintype.card (PuncturedPoint m) + 1 = 2 ^ (m + 2) :=
  LinearCode.card_binaryHammingCode_index (m + 2)

/-- The punctured hypercube code encodes `D = m + 2` logical qubits (arXiv:2601.20927,
Thm. *Punctured hypercube codes are phantom*). -/
theorem numLogical_puncturedHypercubeCode :
    (puncturedHypercubeCode m).toStabCode.numLogical = m + 2 := by
  have h := (puncturedHypercubeCode m).numLogical_toStabCode_add
  have hX : finrank F2 (puncturedHypercubeCode m).C_X = 1 := by
    change finrank (ZMod 2) (puncturedReedMuller 0 (m + 2)) = 1
    rw [finrank_puncturedReedMuller (by omega)]
    simp
  have hZ := finrank_puncturedReedMullerEven_add_one (r := m) (m := m + 2) (by omega)
  have hZ' : finrank F2 (puncturedHypercubeCode m).C_Z =
      finrank (ZMod 2) (puncturedReedMullerEven m (m + 2)) := rfl
  have hc := card_add_one_puncturedHypercube m
  have hs := Nat.sum_range_choose (m + 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_succ_self_right,
    Nat.choose_self] at hs
  omega

/-! ### Linear permutations of the nonzero points -/

variable {m}

/-- An invertible matrix maps nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero_iff (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2)) (hM : M.det ≠ 0)
    (v : Fin (m + 2) → ZMod 2) : mulVecPerm M hM v ≠ 0 ↔ v ≠ 0 := by
  have h0 : mulVecPerm M hM 0 = 0 := mulVec_zero M
  constructor
  · intro h hv
    exact h (by rw [hv]; exact h0)
  · intro hv h
    exact hv ((mulVecPerm M hM).injective (h.trans h0.symm))

/-- The linear permutation `v ↦ M v` of the nonzero points of `F₂^D`, `M` invertible
(arXiv:2601.20927, proof of Thm. *Punctured hypercube codes are phantom*: `GL(D, F₂)` fixes the
punctured point `0`). -/
noncomputable def mulVecPermNZ (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) : Equiv.Perm (PuncturedPoint m) :=
  (mulVecPerm M hM).subtypePerm (mulVec_ne_zero_iff M hM)

@[simp] theorem mulVecPermNZ_apply (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) (v : PuncturedPoint m) : (mulVecPermNZ M hM v).val = M *ᵥ v.val :=
  rfl

/-- A linear map of `F₂^D` restricted to points that it keeps nonzero preserves the punctured
Reed–Muller code `R*(r, D)` (arXiv:2601.20927, eq. `RM_affine_automorphism` and
[MacWilliams–Sloane, Ch. 13, Thm. 24] as cited in the proof of Thm. *Punctured hypercube codes
are phantom*). -/
theorem comp_mem_puncturedReedMuller (N : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (g : PuncturedPoint m → PuncturedPoint m) (hg : ∀ v, (g v).val = N *ᵥ v.val) {r : ℕ}
    {v : PuncturedPoint m → ZMod 2} (hv : v ∈ puncturedReedMuller r (m + 2)) :
    v ∘ g ∈ puncturedReedMuller r (m + 2) := by
  obtain ⟨f, hf, rfl⟩ := LinearCode.mem_restrict.1 hv
  refine LinearCode.mem_restrict.2 ⟨fun w => f (N *ᵥ w), comp_mulVec_mem_reedMuller N hf, ?_⟩
  funext w
  simp [hg]

/-- A permutation preserving a code in both directions preserves it in the `iff` form. -/
theorem comp_mem_iff_of_forall {κ : Type*} {D : LinearCode F2 κ} {σ : Equiv.Perm κ}
    (h₁ : ∀ v ∈ D, v ∘ σ ∈ D) (h₂ : ∀ v ∈ D, v ∘ σ.symm ∈ D) (v : κ → F2) :
    v ∘ σ ∈ D ↔ v ∈ D := by
  refine ⟨fun h => ?_, h₁ v⟩
  have := h₂ _ h
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-- The linear permutations preserve `R*(r, D)` in the `iff` form. -/
theorem comp_mulVecPermNZ_mem_iff (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) (r : ℕ) (v : PuncturedPoint m → ZMod 2) :
    v ∘ mulVecPermNZ M hM ∈ puncturedReedMuller r (m + 2) ↔
      v ∈ puncturedReedMuller r (m + 2) :=
  comp_mem_iff_of_forall (fun _ hv => comp_mem_puncturedReedMuller M _ (fun _ => rfl) hv)
    (fun _ hv => comp_mem_puncturedReedMuller M⁻¹ _ (fun _ => rfl) hv) v

/-- A permutation preserving `D` preserves `D^⊥`. -/
theorem comp_mem_dual_iff {κ : Type*} [Fintype κ] {D : LinearCode F2 κ} {σ : Equiv.Perm κ}
    (hD : ∀ v : κ → F2, v ∘ σ ∈ D ↔ v ∈ D) (v : κ → F2) : v ∘ σ ∈ D.dual ↔ v ∈ D.dual := by
  have hD' : ∀ w : κ → F2, w ∘ σ.symm ∈ D ↔ w ∈ D := fun w => by
    rw [← hD (w ∘ σ.symm), Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine comp_mem_iff_of_forall (fun _ hv => comp_mem_dual hD hv)
    (fun _ hv => comp_mem_dual hD' hv) v

/-- **Linear permutations are automorphisms of the punctured hypercube code**
(arXiv:2601.20927, proof of Thm. *Punctured hypercube codes are phantom*). -/
theorem isPermAut_puncturedHypercube (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) : (puncturedHypercubeCode m).IsPermAut (mulVecPermNZ M hM) := by
  refine ⟨comp_mulVecPermNZ_mem_iff M hM 0, fun v => ?_⟩
  have hZ : (puncturedHypercubeCode m).C_Z = (puncturedReedMuller 1 (m + 2)).dual := by
    rw [← dual_C_Z_puncturedHypercubeCode, LinearCode.dual_dual]
  rw [hZ]
  exact comp_mem_dual_iff (comp_mulVecPermNZ_mem_iff M hM 1) v

/-! ### The logical basis -/

/-- An index different from `j` (`D ≥ 2`). -/
def otherIndex (j : Fin (m + 2)) : Fin (m + 2) :=
  if j = 0 then 1 else 0

theorem otherIndex_ne (j : Fin (m + 2)) : otherIndex j ≠ j := by
  unfold otherIndex
  split_ifs with h
  · rw [h]
    exact Fin.ne_of_val_ne (by simp)
  · exact Ne.symm h

/-- The nonzero point `e_o`, `o = otherIndex j`. -/
def zPoint₁ (j : Fin (m + 2)) : PuncturedPoint m :=
  ⟨Pi.single (otherIndex j) 1, fun h => by
    simpa using congrFun h (otherIndex j)⟩

/-- The nonzero point `e_o + e_j`, `o = otherIndex j`. -/
def zPoint₂ (j : Fin (m + 2)) : PuncturedPoint m :=
  ⟨Pi.single (otherIndex j) 1 + Pi.single j 1, fun h => by
    have := congrFun h j
    simp [otherIndex_ne j] at this⟩

/-- The coordinate functions read `δ_ij` off the difference of the two points:
`(e_o)_i + (e_o + e_j)_i = (e_j)_i`. -/
theorem zPoint_add (j i : Fin (m + 2)) :
    (zPoint₁ j).val i + (zPoint₂ j).val i =
      (Pi.single j (1 : ZMod 2) : Fin (m + 2) → ZMod 2) i := by
  simp only [zPoint₁, zPoint₂, Pi.add_apply]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

variable (m)

/-- The logical `Z̄_j` of the punctured hypercube code: the weight-two word on `e_o` and
`e_o + e_j` (arXiv:2601.20927, proof of Thm. *Punctured hypercube codes are phantom*). -/
def puncturedHypercubeZ (j : Fin (m + 2)) : PuncturedPoint m → F2 :=
  Pi.single (zPoint₁ j) 1 + Pi.single (zPoint₂ j) 1

/-- **The CSS logical basis of the punctured hypercube code**: `X̄_i = (v ↦ v_i)`, as in the
source, and `Z̄_j` the word `puncturedHypercubeZ m j` (arXiv:2601.20927, proof of
Thm. *Punctured hypercube codes are phantom*). -/
theorem isLogicalBasis_puncturedHypercube :
    (puncturedHypercubeCode m).IsLogicalBasis (fun i : Fin (m + 2) => puncturedMonomial {i})
      (puncturedHypercubeZ m) :=
  .ofPairing
    (fun i => by
      rw [dual_C_Z_puncturedHypercubeCode]
      exact puncturedMonomial_mem_puncturedReedMuller (by simp))
    (fun j => LinearCode.mem_dual.2 fun c hc => by
      rw [puncturedHypercubeZ, dotProduct_add, dotProduct_single, dotProduct_single, mul_one,
        mul_one]
      change c ∈ puncturedReedMuller 0 (m + 2) at hc
      rw [puncturedReedMuller_eq_span] at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨S, hS, rfl⟩ := hc
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS), puncturedMonomial_empty]
        simp only [Pi.one_apply]
        decide
      | zero => simp
      | add c d _ _ hc hd => simp only [Pi.add_apply]; rw [add_add_add_comm, hc, hd, add_zero]
      | smul a c _ hc => simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_add, hc, mul_zero])
    (fun l j => by
      rw [puncturedHypercubeZ, add_dotProduct, single_dotProduct, single_dotProduct, one_mul,
        one_mul, puncturedMonomial_singleton]
      change (zPoint₁ l).val j + (zPoint₂ l).val j = _
      rw [zPoint_add, Pi.single_apply]
      simp only [eq_comm])
    (by rw [Fintype.card_fin, numLogical_puncturedHypercubeCode])

/-- In the logical basis `isLogicalBasis_puncturedHypercube` the linear permutation `v ↦ M v` acts
on the logical qubits by `M` (arXiv:2601.20927, proof of Thm. *Punctured hypercube codes are
phantom*). -/
theorem permXMatrix_puncturedHypercube (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) :
    permXMatrix (fun i : Fin (m + 2) => puncturedMonomial {i}) (puncturedHypercubeZ m)
      (mulVecPermNZ M hM) = M := by
  ext i j
  change (Pi.single (zPoint₁ j) 1 + Pi.single (zPoint₂ j) 1) ⬝ᵥ
    (puncturedMonomial {i} ∘ mulVecPermNZ M hM) = M i j
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  simp only [Function.comp_apply, puncturedMonomial_singleton, mulVecPermNZ_apply]
  rw [← Pi.add_apply (M *ᵥ _), ← mulVec_add]
  have hsum : (zPoint₁ j).val + (zPoint₂ j).val = Pi.single j 1 := funext (zPoint_add j)
  rw [hsum, mulVec_single_one]
  rfl

/-- **Punctured hypercube codes are phantom** in the basis `isLogicalBasis_puncturedHypercube`
(arXiv:2601.20927, Thm. *Punctured hypercube codes are phantom*). -/
theorem puncturedHypercube_phantomIn : (isLogicalBasis_puncturedHypercube m).PhantomIn :=
  (isLogicalBasis_puncturedHypercube m).phantomIn_iff.2 fun M hM =>
    ⟨_, isPermAut_puncturedHypercube M hM, permXMatrix_puncturedHypercube m M hM⟩

/-- **Punctured hypercube codes are phantom** (arXiv:2601.20927, Thm. *Punctured hypercube codes
are phantom*): the `[[2^D - 1, D]]` punctured hypercube codes, `D ≥ 2`, are phantom. -/
theorem puncturedHypercube_isPhantom : (puncturedHypercubeCode m).IsPhantom :=
  ⟨_, _, _, _, puncturedHypercube_phantomIn m⟩

/-- **The Hilbert-space form** (arXiv:2601.20927, Def. `def:phantom_code`): on the punctured
hypercube code every logical `CNOT_ab` is a physical qubit permutation on the encoded states. -/
theorem puncturedHypercube_exists_permQubits_mul_encoder {a b : Fin (m + 2)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (PuncturedPoint m),
      permQubits σ * (isLogicalBasis_puncturedHypercube m).encoder =
        (isLogicalBasis_puncturedHypercube m).encoder * Clifford.cnot a b :=
  (puncturedHypercube_phantomIn m).exists_permQubits_mul_encoder _ hab

/-- The `[[7, 3]]` punctured `[[8, 3, 2]]` code of arXiv:2601.20927, Tab.
`tab:gate_for_phantom_codes`, is phantom. -/
theorem puncturedHypercube_7_3_isPhantom : (puncturedHypercubeCode 1).IsPhantom :=
  puncturedHypercube_isPhantom 1

end CSSCode
