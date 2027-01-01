/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.T271
import FTQCLean.Codes.Quantum.Transversal.QuadraticResidue79
import FTQCLean.Codes.Quantum.Transversal.DoublingSigned

/-!
# `[[429, 1, 13]]` and `[[587, 1, 15]]` codes with transversal `T`

Signed doubling (`Doubling.isSTE_double`) of the quadratic-residue `[[79, 1, 15]]` code
`QR79.css` with the `[[271, 1, 11]]` code `TransversalT271.css` gives a `[[429, 1, 13]]` code
(`code429`), and doubling `QR79.css` with that code gives a `[[587, 1, 15]]` code (`code587`). On
both, the transversal gate `Clifford.transversalSignedT`, with `T†` on the two copies of `QR79.css`
for `429` (`T†` on the first copy and `T` on the second for `587`) and `T` elsewhere, preserves
the code space and acts as logical `T` up to a global phase.

Jain and Albert (arXiv:2408.12752, Table II) list `[[441, 1, 13]]` at distance `13`.

Not proved: that these lengths are the least possible for codes with transversal `T`.
-/

open Doubling Matrix

namespace TransversalT429

open TransversalT271 (Q271 S271 te271 card271)

theorem sd79 : IsSD QR79.css.C_X 15 :=
  isSD_of_css _ QR79.isSelfDual QR79.isDoublyEven QR79.numLogical QR79.xDistGE

/-- An odd-weight word of `S^⊥`, padded with one coordinate in each copy of `C`, is orthogonal to
the doubled code. -/
theorem mem_dual_double_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {C : LinearCode F2 α} {S : LinearCode F2 β} (i : α) {z : β → F2} (hz : z ∈ S.dual)
    (hodd : hammingNorm z % 2 = 1) :
    (Sum.elim (Pi.single i 1) (Sum.elim (Pi.single i 1) z) : α ⊕ (α ⊕ β) → F2) ∈
      (double C S).dual := by
  rw [LinearCode.mem_dual]
  rintro v ⟨hA, e, hB, hCm⟩
  rw [dotProduct_split]
  change pA v ⬝ᵥ Pi.single i 1 + pB v ⬝ᵥ Pi.single i 1 + pC v ⬝ᵥ z = 0
  have hz' := LinearCode.mem_dual.1 hz _ hCm
  rw [add_dotProduct] at hz'
  have h1 : (e • (1 : β → F2)) ⬝ᵥ z = e := by
    rw [smul_dotProduct, Doubling.one_dotProduct, ← Nat.mod_add_div (hammingNorm z) 2, hodd]
    push_cast
    rw [show (2 : F2) = 0 from rfl, zero_mul, add_zero, smul_eq_mul, mul_one]
  rw [h1] at hz'
  rw [hB, dotProduct_single, dotProduct_single, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, mul_one, mul_one]
  have hc : pC v ⬝ᵥ z = e := by
    rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    exact hz'
  rw [hc]
  exact (by decide : ∀ p e : F2, p + (p + e) + e = 0) _ _

/-! ### `[[429, 1, 13]]` -/

/-- The qubits of the `[[429, 1, 13]]` code. -/
abbrev Q429 := Fin (40 + 39) ⊕ (Fin (40 + 39) ⊕ Q271)

instance : DecidableEq Q429 :=
  inferInstanceAs (DecidableEq (Fin (40 + 39) ⊕ (Fin (40 + 39) ⊕ Q271)))

/-- The `X`-checks of the `[[429, 1, 13]]` code. -/
def S429 : LinearCode F2 Q429 := double QR79.css.C_X S271

/-- The signs: `T†` on the two copies of `QR79.css`, `T` on the `[[271, 1, 11]]` code. -/
def sgn429 : Q429 → Bool := dsgn false false fun _ => true

theorem card429 : Fintype.card Q429 = 429 := by simp

theorem hammingNorm_one {ι : Type*} [Fintype ι] :
    hammingNorm (1 : ι → F2) = Fintype.card ι := by
  have h0 := hammingNorm_one_add_add_hammingNorm (0 : ι → F2)
  rwa [add_zero, hammingNorm_zero, add_zero] at h0

theorem ste429 : IsSTE S429 13 sgn429 :=
  isSTE_double sd79 te271.isSTE false false
    (by rw [signedWeight_true, hammingNorm_one, card271]; simp) (by norm_num) le_rfl

theorem signedWeight_one_429 : signedWeight sgn429 1 = 113 := by
  rw [sgn429, signedWeight_split, pA_one, pB_one, pC_one, signedWeight_true, hammingNorm_one,
    hammingNorm_one, card271]
  simp

/-- The `[[429, 1, 13]]` code. -/
def css : CSSCode Q429 := toCSS S429

/-- **The distance is `13`.** -/
theorem distance : css.toStabCode.distance = 13 := by
  rw [CSSCode.distance_toStabCode]
  have hx : (13 : ℕ∞) ≤ css.xDistance :=
    CSSCode.le_xDistance_iff.2 (xDistGE_toCSS_of_isSTE ste429)
  have hz : (13 : ℕ∞) ≤ css.zDistance :=
    CSSCode.le_zDistance_iff.2 (zDistGE_toCSS_of_isSTE ste429)
  have h271 : (Sum.elim QR47.logicalX 0 : Q271 → F2) ∈ S271.dual :=
    sumElim_mem_dual_double QR47.logicalX_mem_dual
  have hw271 : hammingNorm (Sum.elim QR47.logicalX 0 : Q271 → F2) = 11 := by
    rw [F2.hammingNorm_sumElim, hammingNorm_zero, add_zero, QR47.hammingNorm_logicalX]
  have hmem := mem_dual_double_single (C := QR79.css.C_X) (0 : Fin (40 + 39)) h271
    (by rw [hw271])
  have hwt : hammingNorm (Sum.elim (Pi.single (0 : Fin (40 + 39)) 1)
      (Sum.elim (Pi.single (0 : Fin (40 + 39)) 1) (Sum.elim QR47.logicalX 0)) : Q429 → F2) =
        13 := by
    rw [F2.hammingNorm_sumElim, F2.hammingNorm_sumElim, hw271, hammingNorm_single]
    exact one_ne_zero
  have hle := zDistance_toCSS_le (S := S429) hmem (by rw [hwt])
  rw [hwt] at hle
  exact le_antisymm (min_le_of_right_le hle) (le_min hx hz)

/-- **A `[[429, 1, 13]]` code with transversal `T`.** The CSS code `css` on `429` qubits encodes one
qubit with distance `13`; `T†` on the `158` qubits of the two copies of `QR79.css` and `T` on the
other `271` preserve its code space and act as logical `T` up to a global phase. -/
theorem code429 :
    Fintype.card Q429 = 429 ∧ css.toStabCode.numLogical = 1 ∧ css.toStabCode.distance = 13 ∧
      (∀ ψ ∈ css.toStabCode.codeSpace,
        Clifford.transversalSignedT sgn429 *ᵥ ψ ∈ css.toStabCode.codeSpace) ∧
      Clifford.transversalSignedT sgn429 *ᵥ css.cosetState 0 =
        Complex.exp ((Clifford.signedTGlobalAngle sgn429 : ℂ) * Complex.I) • css.cosetState 0 ∧
      Clifford.transversalSignedT sgn429 *ᵥ css.cosetState 1 =
        (Complex.exp ((Clifford.signedTGlobalAngle sgn429 : ℂ) * Complex.I) * phase8 1) •
          css.cosetState 1 :=
  ⟨card429, numLogical_toCSS ste429.one_notMem, distance,
    fun _ hψ => map_codeSpace_transversalSignedT ste429.eight_dvd hψ,
    transversalSignedT_logical ste429.eight_dvd (by rw [signedWeight_one_429]; rfl)⟩

/-! ### `[[587, 1, 15]]` -/

/-- The qubits of the `[[587, 1, 15]]` code. -/
abbrev Q587 := Fin (40 + 39) ⊕ (Fin (40 + 39) ⊕ Q429)

instance : DecidableEq Q587 :=
  inferInstanceAs (DecidableEq (Fin (40 + 39) ⊕ (Fin (40 + 39) ⊕ Q429)))

/-- The `X`-checks of the `[[587, 1, 15]]` code. -/
def S587 : LinearCode F2 Q587 := double QR79.css.C_X S429

/-- The signs: `T†` on the first copy of `QR79.css`, `T` on the second, `sgn429` on the rest. -/
def sgn587 : Q587 → Bool := dsgn false true sgn429

theorem card587 : Fintype.card Q587 = 587 := by simp

theorem ste587 : IsSTE S587 15 sgn587 :=
  isSTE_double sd79 ste429 false true (by rw [signedWeight_one_429]; simp) le_rfl
    (by norm_num)

theorem signedWeight_one_587 : signedWeight sgn587 1 = 113 := by
  rw [sgn587, signedWeight_split, pA_one, pB_one, pC_one, signedWeight_one_429, hammingNorm_one]
  simp

/-- The `[[587, 1, 15]]` code. -/
def css587 : CSSCode Q587 := toCSS S587

/-- **The distance is `15`.** -/
theorem distance587 : css587.toStabCode.distance = 15 := by
  rw [CSSCode.distance_toStabCode]
  have hx : (15 : ℕ∞) ≤ css587.xDistance :=
    CSSCode.le_xDistance_iff.2 (xDistGE_toCSS_of_isSTE ste587)
  have hz : (15 : ℕ∞) ≤ css587.zDistance :=
    CSSCode.le_zDistance_iff.2 (zDistGE_toCSS_of_isSTE ste587)
  have hwt : hammingNorm (Sum.elim QR79.logicalX 0 : Q587 → F2) = 15 := by
    rw [F2.hammingNorm_sumElim, hammingNorm_zero, add_zero, QR79.hammingNorm_logicalX]
  have hle := zDistance_toCSS_le (S := S587) (sumElim_mem_dual_double QR79.logicalX_mem_dual)
    (by rw [hwt])
  rw [hwt] at hle
  exact le_antisymm (min_le_of_right_le hle) (le_min hx hz)

/-- **A `[[587, 1, 15]]` code with transversal `T`.** -/
theorem code587 :
    Fintype.card Q587 = 587 ∧ css587.toStabCode.numLogical = 1 ∧
      css587.toStabCode.distance = 15 ∧
      (∀ ψ ∈ css587.toStabCode.codeSpace,
        Clifford.transversalSignedT sgn587 *ᵥ ψ ∈ css587.toStabCode.codeSpace) ∧
      Clifford.transversalSignedT sgn587 *ᵥ css587.cosetState 0 =
        Complex.exp ((Clifford.signedTGlobalAngle sgn587 : ℂ) * Complex.I) • css587.cosetState 0 ∧
      Clifford.transversalSignedT sgn587 *ᵥ css587.cosetState 1 =
        (Complex.exp ((Clifford.signedTGlobalAngle sgn587 : ℂ) * Complex.I) * phase8 1) •
          css587.cosetState 1 :=
  ⟨card587, numLogical_toCSS ste587.one_notMem, distance587,
    fun _ hψ => map_codeSpace_transversalSignedT ste587.eight_dvd hψ,
    transversalSignedT_logical ste587.eight_dvd (by rw [signedWeight_one_587]; rfl)⟩

end TransversalT429
