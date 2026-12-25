/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.ExRec
import FTQCLean.FT.Gadget.UnitaryDecoder
import FTQCLean.FT.Gadget.EffectiveChain

/-!
# Registers with a unitary decoder, and decoded rectangles

To move the decoder through a whole encoded circuit, including its bad rectangles, the notes use
the *unitary decoder*: the change of coordinates `ud` from the physical space `X` to logical
qubits and syndrome, `Λ × K`, whose blocks of rows `k` are the Kraus operators of the ideal
decoder. A `UnitaryReg` is a register of encoded blocks (`FT.CodeReg`) with such a unitary
decoder, in whose coordinates the space `err σ` of the states with at most `σ b` errors on the
block `b` is the logical space tensored with a subspace of syndromes, the range of an orthogonal
projector `filt σ`. For a stabilizer code these are `StabCode.Frame.embed` and
`StabCode.syndromeFilter` (`StabCode.Frame.projMatrix_errorSpace`).

In these coordinates the rectangles of an encoded circuit become operations on `Λ × K`:

* a correct gate rectangle on inputs with at most `σ` errors is `U ⊗ A c` on every Kraus
  operator, once restricted to the syndromes of `filt σ`
  (`FT.UnitaryReg.exists_conj_mul_filt_eq_kronecker`, by the Uhlmann step of
  `FTQCLean.FT.Gadget.UnitaryDecoder`); completing it by `U ⊗ (1 - filt σ)` gives a quantum
  channel of the form `U ⊗ (channel on K)` (`FT.extK`) which agrees with the rectangle on
  the states it receives (`FT.map_extK`);
* a correct preparation rectangle prepares `ψ ⊗ a c` (`FT.UnitaryReg.exists_mul_eq_replicateCol`);
* a correct measurement rectangle measures the logical qubits in the computational basis
  (`FT.UnitaryReg.trace_effect_mul_eq`);
* error correction satisfying (EC-A) leaves states supported on the syndromes of `filt σ`
  (`FT.UnitaryReg.filt_mul_conj_map_mul_filt`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (the unitary decoder; correctness
with respect to the unitary decoder; good exRecs become faultless locations).

## Main definitions

* `FT.UnitaryReg`: a register of encoded blocks with a unitary decoder.
* `FT.conjK`, `FT.extK`: a Kraus family in decoded coordinates, and its completion.

## Main statements

* `FT.IsFTGate.rect_correct`: correctness of a rectangle on inputs with at most `σ₁` errors.
* `FT.UnitaryReg.exists_conj_mul_filt_eq_kronecker`: decoded correct gate rectangles.
* `FT.UnitaryReg.exists_mul_eq_replicateCol`: decoded correct preparation rectangles.
* `FT.UnitaryReg.trace_effect_mul_eq`: decoded correct measurement rectangles.
-/

open Matrix Finset
open scoped Kronecker

namespace FT

/-! ### Correct rectangles on inputs with few errors -/

section Rect

variable {X Y Λ Λ' K K' B B₂ β β' : Type*} [Fintype X] [Fintype Y] [Fintype Λ] [Fintype K]
  [Fintype K'] [Fintype B] [Fintype B₂] [Fintype β] [Fintype β'] [DecidableEq X] [DecidableEq Y]

/-- **A rectangle is correct on inputs with few errors** (Trivedi, NAT3045 (2026), Part 3, §1.3,
the example of an exRec containing a single gate, without the leading error correction). If
the input has at most `σ₁` errors, the gate `s` faults and the trailing error correction `σ₂`
faults, with `∑ σ₁ + s + ∑ σ₂ ≤ t`, then decoding after the gate and the error correction equals
decoding the input and applying the ideal gate. -/
theorem IsFTGate.rect_correct {t : ℕ} {In : CodeReg X Λ K β} {Out : CodeReg Y Λ' K' β'}
    {U : Matrix Λ' Λ ℂ} {G : Gadget ℕ X Y B} {E₂ : Gadget (β' → ℕ) Y Y B₂}
    (hG : IsFTGate t In Out U G) (hE₂ : IsFTEC t Out E₂) {σ₁ : β → ℕ} {s : ℕ} {σ₂ : β' → ℕ}
    (hgood : ∑ b, σ₁ b + s + ∑ b, σ₂ b ≤ t) {W : B → Matrix Y X ℂ} (hW : W ∈ G s)
    {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E₂ σ₂) {u v : X → ℂ} (hu : u ∈ In.err σ₁)
    (hv : v ∈ In.err σ₁) :
    decodeOut Out.dec (kcomp W₂ W) u v = U * decodeOut In.dec (idK X) u v * Uᴴ := by
  have hgate : ∑ b, σ₁ b + s ≤ t := le_trans (Nat.le_add_right _ _) hgood
  rw [← hG.correct s σ₁ hgate W hW _ hu _ hv, decodeOut_kcomp, decodeOut_eq_sum_idK Out.dec W]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine hE₂.correct σ₂ (fun _ ↦ ∑ b, σ₁ b + s) (fun b ↦ ?_) W₂ hW₂ _
    (hG.prop s σ₁ hgate W hW c _ hu) _ (hG.prop s σ₁ hgate W hW c _ hv)
  exact le_trans (Nat.add_le_add_left (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ b)) _)
    hgood

end Rect

/-! ### Kraus families in decoded coordinates -/

section Families

variable {X Λ K : Type} [Fintype X] [Fintype Λ] [Fintype K] [DecidableEq X] [DecidableEq Λ]
  [DecidableEq K]

/-- A Kraus family on the physical space in the coordinates `ud` of a unitary decoder: the
operators `ud * V c * udᴴ`. -/
def conjK (ud : Matrix (Λ × K) X ℂ) (V : KrausFamily X X) : KrausFamily (Λ × K) (Λ × K) :=
  ⟨V.Index, fun c ↦ ud * V.op c * udᴴ⟩

omit [DecidableEq Λ] [DecidableEq K] in
theorem conjK_map {ud : Matrix (Λ × K) X ℂ} (hud : udᴴ * ud = 1) (V : KrausFamily X X)
    (ρ : Matrix X X ℂ) : (conjK ud V).map (ud * ρ * udᴴ) = ud * V.map ρ * udᴴ := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ud * V.op c * udᴴ * (ud * ρ * udᴴ) * (ud * V.op c * udᴴ)ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc udᴴ ud, hud, Matrix.one_mul, ← Matrix.mul_assoc udᴴ ud, hud,
    Matrix.one_mul]

theorem isTP_conjK {ud : Matrix (Λ × K) X ℂ} (hud : udᴴ * ud = 1) (hud' : ud * udᴴ = 1)
    {V : KrausFamily X X} (hV : V.IsTP) : (conjK ud V).IsTP := by
  have hV' : ∑ c, (V.op c)ᴴ * V.op c = 1 := hV
  change ∑ c, (ud * V.op c * udᴴ)ᴴ * (ud * V.op c * udᴴ) = 1
  have h : ∀ c, (ud * V.op c * udᴴ)ᴴ * (ud * V.op c * udᴴ) = ud * ((V.op c)ᴴ * V.op c) * udᴴ :=
    fun c ↦ by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc udᴴ ud, hud, Matrix.one_mul]
  simp_rw [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hV', Matrix.mul_one, hud']

/-- The completion of a decoded gate rectangle `V` restricted to the syndromes of the projector
`P`: the operators `V c * (1 ⊗ P)` and `U ⊗ (1 - P)`. When `V c * (1 ⊗ P) = U ⊗ A c`, it is the
ideal gate `U` tensored with a Kraus family on the syndrome (Trivedi, NAT3045 (2026), Part 3,
§1.3: a good exRec becomes a faultless location, with an operation `E` on the syndrome). -/
def extK (V : KrausFamily (Λ × K) (Λ × K)) (U : Matrix Λ Λ ℂ) (P : Matrix K K ℂ) :
    KrausFamily (Λ × K) (Λ × K) :=
  ⟨Option V.Index, fun o ↦ o.elim (U ⊗ₖ (1 - P)) fun c ↦ V.op c * (1 ⊗ₖ P)⟩

omit [Fintype Λ] [Fintype K] [DecidableEq K] in
theorem one_kronecker_conjTranspose {P : Matrix K K ℂ} (hP : Pᴴ = P) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ P)ᴴ = 1 ⊗ₖ P := by
  rw [conjTranspose_kronecker, conjTranspose_one, hP]

omit [DecidableEq K] in
theorem one_kronecker_mul_self {P : Matrix K K ℂ} (hPP : P * P = P) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ P) * (1 ⊗ₖ P) = 1 ⊗ₖ P := by
  rw [← mul_kronecker_mul, Matrix.one_mul, hPP]

theorem isTP_extK {V : KrausFamily (Λ × K) (Λ × K)} (hV : V.IsTP) {U : Matrix Λ Λ ℂ}
    (hU : Uᴴ * U = 1) {P : Matrix K K ℂ} (hP : Pᴴ = P) (hPP : P * P = P) :
    (extK V U P).IsTP := by
  have hV' : ∑ c, (V.op c)ᴴ * V.op c = 1 := hV
  change ∑ o : Option V.Index, _ = 1
  rw [Fintype.sum_option]
  change (U ⊗ₖ (1 - P))ᴴ * (U ⊗ₖ (1 - P)) +
    ∑ c, (V.op c * (1 ⊗ₖ P))ᴴ * (V.op c * (1 ⊗ₖ P)) = 1
  have h1 : ∑ c, (V.op c * ((1 : Matrix Λ Λ ℂ) ⊗ₖ P))ᴴ * (V.op c * (1 ⊗ₖ P)) = 1 ⊗ₖ P := by
    have h : ∀ c, (V.op c * ((1 : Matrix Λ Λ ℂ) ⊗ₖ P))ᴴ * (V.op c * (1 ⊗ₖ P)) =
        (1 ⊗ₖ P) * ((V.op c)ᴴ * V.op c) * (1 ⊗ₖ P) := fun c ↦ by
      simp only [conjTranspose_mul, one_kronecker_conjTranspose hP, Matrix.mul_assoc]
    simp_rw [h]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hV', Matrix.mul_one, one_kronecker_mul_self hPP]
  have h2 : (U ⊗ₖ (1 - P))ᴴ * (U ⊗ₖ (1 - P)) = (1 : Matrix Λ Λ ℂ) ⊗ₖ (1 - P) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, conjTranspose_sub, conjTranspose_one,
      hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPP, sub_self, sub_zero]
  rw [h1, h2, ← kronecker_add, sub_add_cancel, one_kronecker_one]

/-- On states supported on the syndromes of `P`, the completion acts as the original family. -/
theorem map_extK (V : KrausFamily (Λ × K) (Λ × K)) (U : Matrix Λ Λ ℂ)
    {P : Matrix K K ℂ} (hP : Pᴴ = P) (hPP : P * P = P) {ρ : Matrix (Λ × K) (Λ × K) ℂ}
    (hρ : (1 ⊗ₖ P) * ρ * (1 ⊗ₖ P) = ρ) : (extK V U P).map ρ = V.map ρ := by
  rw [KrausFamily.map_apply]
  change ∑ o : Option V.Index, _ = _
  rw [Fintype.sum_option]
  change (U ⊗ₖ (1 - P)) * ρ * (U ⊗ₖ (1 - P))ᴴ +
    ∑ c, V.op c * (1 ⊗ₖ P) * ρ * (V.op c * (1 ⊗ₖ P))ᴴ = _
  have h0 : (U ⊗ₖ (1 - P)) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ P) = 0 := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
      kronecker_zero]
  have h1 : (U ⊗ₖ (1 - P)) * ρ = 0 := by
    rw [← hρ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, Matrix.zero_mul, zero_add, KrausFamily.map_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [conjTranspose_mul, one_kronecker_conjTranspose hP,
    show V.op c * (1 ⊗ₖ P) * ρ * ((1 ⊗ₖ P) * (V.op c)ᴴ) =
      V.op c * ((1 ⊗ₖ P) * ρ * (1 ⊗ₖ P)) * (V.op c)ᴴ by simp only [Matrix.mul_assoc], hρ]

end Families

/-! ### Registers with a unitary decoder -/

/-- A register of encoded blocks with a unitary decoder (Trivedi, NAT3045 (2026), Part 3, §1.3,
the unitary decoder mapping the stabilizers to `Z` on the syndrome qubits): a unitary `ud` from
the physical space to logical qubits and syndromes, whose blocks of rows are the Kraus operators
of the ideal decoder, and in whose coordinates the states with at most `σ b` errors on the block
`b` are those supported on the syndromes of an orthogonal projector `filt σ`. -/
structure UnitaryReg (X Λ K β : Type) [Fintype X] [Fintype Λ] [Fintype K] [DecidableEq X]
    [DecidableEq Λ] [DecidableEq K]
    extends CodeReg X Λ K β where
  /-- The unitary decoder. -/
  ud : Matrix (Λ × K) X ℂ
  ud_mul_conjTranspose : ud * udᴴ = 1
  conjTranspose_mul_ud : udᴴ * ud = 1
  /-- The ideal decoder keeps the logical qubits of the unitary decoder. -/
  dec_eq : ∀ k, dec k = ud.submatrix (fun l ↦ (l, k)) id
  /-- The projector onto the syndromes of the errors allowed by `σ`. -/
  filt : (β → ℕ) → Matrix K K ℂ
  conjTranspose_filt : ∀ σ, (filt σ)ᴴ = filt σ
  filt_mul_filt : ∀ σ, filt σ * filt σ = filt σ
  /-- The states with at most `σ b` errors on every block `b` are those whose decoded syndrome
  lies in the range of `filt σ`. -/
  mem_err_iff : ∀ σ x, x ∈ err σ ↔ ((1 : Matrix Λ Λ ℂ) ⊗ₖ filt σ) *ᵥ (ud *ᵥ x) = ud *ᵥ x

namespace UnitaryReg

variable {X Λ K β : Type} [Fintype X] [Fintype Λ] [Fintype K] [DecidableEq X] [DecidableEq Λ]
  [DecidableEq K] (R : UnitaryReg X Λ K β)

theorem dec_eq_fun : R.dec = fun k ↦ R.ud.submatrix (fun l ↦ (l, k)) id :=
  funext R.dec_eq

/-- The decoded vector of a state with at most `σ` errors is supported on the syndromes of
`filt σ`, as a matrix statement: if every output of `W` has at most `σ` errors, then
`(1 ⊗ filt σ) * ud * W = ud * W`. -/
theorem filt_mul_ud_mul {Y : Type} [Fintype Y] {σ : β → ℕ} {W : Matrix X Y ℂ}
    (hW : ∀ x, W *ᵥ x ∈ R.err σ) : ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) * (R.ud * W) = R.ud * W := by
  refine ext_iff_mulVec.mpr fun x ↦ ?_
  simp only [← mulVec_mulVec]
  exact (R.mem_err_iff σ _).mp (hW x)

/-- **Error correction leaves the syndromes allowed by `σ`** (Trivedi, NAT3045 (2026), Part 3,
§1.2, (EC-A), in decoded coordinates): if every output of the Kraus family `E` has at most `σ`
errors, its output, decoded, is supported on the syndromes of `filt σ`. -/
theorem filt_mul_conj_map_mul_filt {σ : β → ℕ} {E : KrausFamily X X}
    (hE : ∀ c x, E.op c *ᵥ x ∈ R.err σ) (ρ : Matrix X X ℂ) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) * (R.ud * E.map ρ * R.udᴴ) * (1 ⊗ₖ R.filt σ) =
      R.ud * E.map ρ * R.udᴴ := by
  simp only [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := R.filt_mul_ud_mul (hE c)
  have h' : (E.op c)ᴴ * R.udᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) = (E.op c)ᴴ * R.udᴴ := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_mul,
      one_kronecker_conjTranspose (R.conjTranspose_filt σ)] at this
  calc ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) * (R.ud * (E.op c * ρ * (E.op c)ᴴ) * R.udᴴ) *
        (1 ⊗ₖ R.filt σ)
      = (((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) * (R.ud * E.op c)) * ρ *
          ((E.op c)ᴴ * R.udᴴ * (1 ⊗ₖ R.filt σ)) := by simp only [Matrix.mul_assoc]
    _ = R.ud * (E.op c * ρ * (E.op c)ᴴ) * R.udᴴ := by
        rw [h, h']; simp only [Matrix.mul_assoc]

/-- **Correctness for the unitary decoder of a gate rectangle** (Trivedi, NAT3045 (2026), Part 3,
§1.3, "correctness w.r.t. non-unitary decoder implies correctness w.r.t. unitary decoder"). If
the Kraus family `W` is correct for the unitary gate `U` on inputs with at most `σ` errors, then
in decoded coordinates, on the syndromes of `filt σ`, each of its operators is `U ⊗ A c`. -/
theorem exists_conj_mul_filt_eq_kronecker {U : Matrix Λ Λ ℂ} (hU : Uᴴ * U = 1)
    (W : KrausFamily X X) (σ : β → ℕ)
    (h : ∀ u ∈ R.err σ, ∀ v ∈ R.err σ,
      decodeOut R.dec W.op u v = U * decodeOut R.dec (idK X) u v * Uᴴ) :
    ∃ A : W.Index → Matrix K K ℂ, ∀ c,
      R.ud * W.op c * R.udᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) = U ⊗ₖ A c := by
  have hmem : ∀ (ψ : Λ → ℂ) (b : K → ℂ),
      R.udᴴ *ᵥ vecKronecker ψ (R.filt σ *ᵥ b) ∈ R.err σ := by
    intro ψ b
    have e : ∀ v, R.ud *ᵥ (R.udᴴ *ᵥ v) = v := fun v ↦ by
      rw [mulVec_mulVec, R.ud_mul_conjTranspose, one_mulVec]
    rw [R.mem_err_iff, e, kronecker_mulVec_vecKronecker, one_mulVec, mulVec_mulVec,
      R.filt_mul_filt]
  have hS := mem_starCorrect_of_partialTraceRight hU (W := decodedGadget R.ud R.udᴴ W.op)
    (S := LinearMap.range (R.filt σ).mulVecLin) (P := R.filt σ) (fun b ↦ ⟨b, rfl⟩)
    fun ψ φ a ha ↦ by
      obtain ⟨b, rfl⟩ := ha
      have := h _ (hmem ψ b) _ (hmem φ b)
      rw [R.dec_eq_fun, decodeOut_submatrix, decodeOut_submatrix_idK _ _
        R.ud_mul_conjTranspose] at this
      exact this
  obtain ⟨A, hA⟩ := hS
  refine ⟨fun c ↦ Matrix.of fun k k₀ ↦ A (k, c) k₀, fun c ↦ ?_⟩
  ext ⟨l, k⟩ ⟨l₀, k₀⟩
  have := congrFun (congrFun hA (l, (k, c))) (l₀, k₀)
  simpa [Matrix.mul_apply, decodedGadget, kronecker_apply] using this

/-- **Correctness for the unitary decoder of a preparation rectangle** (Trivedi, NAT3045 (2026),
Part 3, §1.3, the state preparation location). If decoding the output of the Kraus family `W`
from the one-dimensional space gives the normalized state `ψ`, then in decoded coordinates each
of its operators prepares `ψ ⊗ a c`. -/
theorem exists_mul_eq_replicateCol {ψ : Λ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (W : KrausFamily Unit X)
    (h : decodeOut R.dec W.op (fun _ ↦ 1) (fun _ ↦ 1) = vecMulVec ψ (star ψ)) :
    ∃ a : W.Index → K → ℂ, ∀ c, R.ud * W.op c = replicateCol Unit (vecKronecker ψ (a c)) := by
  set w : W.Index → Λ × K → ℂ := fun c ↦ R.ud *ᵥ (W.op c *ᵥ fun _ ↦ 1) with hw
  let m : Λ → K × W.Index → ℂ := fun l p ↦ w p.2 (l, p.1)
  have hgram : ∀ j k, star (m k) ⬝ᵥ m j = 1 * (ψ j * star (ψ k)) := by
    intro j k
    have hjk := congrFun (congrFun h j) k
    rw [R.dec_eq_fun] at hjk
    simp only [decodeOut, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] at hjk
    rw [one_mul, ← hjk, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [m, hw, Pi.star_apply]
    rw [mul_comm]
    rfl
  have hc : ∑ j, star (ψ j) * ψ j = 1 := hψ
  have key := fun l ↦ eq_smul_of_star_dotProduct_eq m ψ (fun j ↦ star (ψ j)) 1 hgram hc l
  refine ⟨fun c k ↦ (∑ j, star (ψ j) • m j) (k, c), fun c ↦ ?_⟩
  ext ⟨l, k⟩ u
  have := congrFun (key l) (k, c)
  simp only [m, hw, Pi.smul_apply, smul_eq_mul] at this
  rw [replicateCol_apply, vecKronecker_apply, ← this]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- **Correctness for the unitary decoder of a measurement rectangle** (Trivedi, NAT3045 (2026),
Part 3, §1.3, the measurement location). If the measurement gadget `W` is correct on inputs with
at most `σ` errors, then on decoded states supported on the syndromes of `filt σ` its outcome
probabilities are those of the measurement of the logical qubits in the computational basis. -/
theorem trace_effect_mul_eq [Fintype β] {t : ℕ} {BM : Type*} [Fintype BM]
    {M : Gadget ℕ X Unit (Λ × BM)} (hM : IsFTMeas t R.toCodeReg M) {s : ℕ} {σ : β → ℕ}
    (hs : ∑ b, σ b + s ≤ t) {W : Λ × BM → Matrix Unit X ℂ} (hW : W ∈ M s)
    {ρ : Matrix (Λ × K) (Λ × K) ℂ}
    (hρ : ((1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ) * ρ * (1 ⊗ₖ R.filt σ) = ρ) (m : Λ) :
    ((∑ c, (W (m, c))ᴴ * W (m, c)) * (R.udᴴ * ρ * R.ud)).trace =
      ((Matrix.single m m 1 ⊗ₖ 1) * ρ).trace := by
  set F : Matrix (Λ × K) (Λ × K) ℂ := (1 : Matrix Λ Λ ℂ) ⊗ₖ R.filt σ with hF
  have hFh : Fᴴ = F := one_kronecker_conjTranspose (R.conjTranspose_filt σ)
  set Px : Matrix X X ℂ := R.udᴴ * F * R.ud with hPx
  set Q : Matrix X X ℂ := ∑ c, (W (m, c))ᴴ * W (m, c) with hQ
  set S : Matrix (Λ × K) (Λ × K) ℂ := Matrix.single m m 1 ⊗ₖ 1 with hS
  have hPh : Pxᴴ = Px := by
    rw [hPx, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hFh,
      Matrix.mul_assoc]
  have hFF : F * F = F := one_kronecker_mul_self (R.filt_mul_filt σ)
  have hudP : R.ud * Px = F * R.ud := by
    rw [hPx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.ud_mul_conjTranspose, Matrix.one_mul]
  -- the columns of `Px` have at most `σ` errors
  have hcol : ∀ j, (fun b ↦ Px b j) ∈ R.err σ := by
    intro j
    have : (fun b ↦ Px b j) = Px *ᵥ Pi.single j 1 := by
      funext b; simp [mulVec, dotProduct, Pi.single_apply]
    have e : ∀ v, R.ud *ᵥ (Px *ᵥ v) = F *ᵥ (R.ud *ᵥ v) := fun v ↦ by
      rw [mulVec_mulVec, hudP, ← mulVec_mulVec]
    rw [this, R.mem_err_iff, ← hF, e]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hFF]
  -- the two effects agree as forms on states with at most `σ` errors
  have hL : ∀ (V : Matrix Unit X ℂ) (x y : X → ℂ),
      star y ⬝ᵥ ((Vᴴ * V) *ᵥ x) = (V *ᵥ x) () * star ((V *ᵥ y) ()) := by
    intro V x y
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp [dotProduct, mul_comm]
  have hR : ∀ a b : Λ × K → ℂ, star b ⬝ᵥ (S *ᵥ a) = ∑ k, a (m, k) * star (b (m, k)) := by
    intro a b
    simp only [hS, dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply,
      Matrix.single_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq, ite_and, mul_comm]
  have hform : ∀ x ∈ R.err σ, ∀ y ∈ R.err σ,
      star y ⬝ᵥ (Q *ᵥ x) = star y ⬝ᵥ ((R.udᴴ * S * R.ud) *ᵥ x) := by
    intro x hx y hy
    have h1 := hM.correct s σ hs W hW x hx y hy m
    rw [hQ, sum_mulVec, dotProduct_sum]
    simp_rw [hL]
    rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
      star_star, hR, decodeOut_idK, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vecMulVec_apply, R.dec_eq k]
    rfl
  -- hence `Px Q Px = Px Q' Px`
  have hentry : ∀ (A : Matrix X X ℂ) (i j : X),
      (Px * A * Px) i j = star (fun b ↦ Px b i) ⬝ᵥ (A *ᵥ fun b ↦ Px b j) := by
    intro A i j
    have hs : ∀ b, star (Px b i) = Px i b := fun b ↦ by
      have := congrFun (congrFun hPh i) b
      rwa [conjTranspose_apply] at this
    simp only [Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, hs, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQQ : Px * Q * Px = Px * (R.udᴴ * S * R.ud) * Px := by
    ext i j
    rw [hentry, hentry, hform _ (hcol j) _ (hcol i)]
  -- the state is supported on the allowed syndromes
  have hρx : R.udᴴ * ρ * R.ud = Px * (R.udᴴ * ρ * R.ud) * Px := by
    conv_lhs => rw [← hρ]
    simp only [hPx, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.ud R.udᴴ, R.ud_mul_conjTranspose, Matrix.one_mul,
      ← Matrix.mul_assoc R.ud R.udᴴ, R.ud_mul_conjTranspose, Matrix.one_mul]
  have hcyc : ∀ A : Matrix X X ℂ, (A * (Px * (R.udᴴ * ρ * R.ud) * Px)).trace =
      (Px * A * Px * (R.udᴴ * ρ * R.ud)).trace := fun A ↦ by
    rw [show A * (Px * (R.udᴴ * ρ * R.ud) * Px) = (A * Px * (R.udᴴ * ρ * R.ud)) * Px by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  calc (Q * (R.udᴴ * ρ * R.ud)).trace
      = (Px * Q * Px * (R.udᴴ * ρ * R.ud)).trace := by rw [← hcyc, ← hρx]
    _ = (Px * (R.udᴴ * S * R.ud) * Px * (R.udᴴ * ρ * R.ud)).trace := by rw [hQQ]
    _ = ((R.udᴴ * S * R.ud) * (R.udᴴ * ρ * R.ud)).trace := by rw [← hcyc, ← hρx]
    _ = (S * ρ).trace := by
        rw [show R.udᴴ * S * R.ud * (R.udᴴ * ρ * R.ud) = R.udᴴ * (S * ρ) * R.ud by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc R.ud R.udᴴ, R.ud_mul_conjTranspose, Matrix.one_mul],
          trace_mul_cycle, R.ud_mul_conjTranspose, Matrix.one_mul]

end UnitaryReg

end FT
