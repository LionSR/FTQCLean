/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.DerivedCorrection
import FTQCLean.FT.Lemma135.QuditVerifiedCat
import FTQCLean.FT.Lemma135.MeasRound

/-!
# Lemma 13.5, deterministic form, with cat states of any even order

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3). The
measured logical operators `U_a = V P_a V†` are involutions, so they can be measured with qubit
cat states (`StabCode.Frame.lemma135_deterministic_of_involutions`) or with cat states of any
even order `r`, for example the order of the physical factors. Here the cat states and the
rounds are those of order `r` (`QuditCat.round`), and a reported value `o : ZMod r` is read as
the bit `orderBit o` (`0 ↦ 0`, `r / 2 ↦ 1`; no other value survives the logical projector).

The one-qubit factors of the transversal implementations are arbitrary unitaries: the controlled
gate of a cat qudit in the state `b` applies the power `W^b`, `b < r`, and only the logical
operator needs to have order dividing `r`.
-/

open Finset Matrix QCode HierarchyTeleportation Lemma135Derived
open CliffordMeasurement (eigProj ω zpowMod mul_eigProj sum_eigProj eigProj_mul_of ω_two_one)
open VerifiedCatChain (descProd)

namespace Magic133Det

variable {r : ℕ} [NeZero r]

/-- The bit reported by a measurement of an involution with cat states of order `r`: the value
`r / 2` is the eigenvalue `-1`, every other value is read as `+1`. -/
def orderBit (o : ZMod r) : ZMod 2 := if 2 * o.val = r then 1 else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **For `r = 2 j` the residue `j` is the one with `2 o = r`**: a residue `o` modulo `r` equals
`j` exactly when twice its representative is `r`. -/
theorem eq_natCast_half_iff {j : ℕ} (hj : r = j + j) (o : ZMod r) :
    o = j ↔ 2 * o.val = r := by
  have hjr : j < r := by have := NeZero.ne r; omega
  constructor
  · rintro rfl
    rw [ZMod.val_natCast_of_lt hjr]
    omega
  · intro h
    rw [← ZMod.natCast_zmod_val o]
    congr 1
    omega

/-- **For `r = 2 j`, `ω^j = -1`**: the square of `ω^j` is `1` and `ω^j ≠ 1`. -/
theorem ω_natCast_half {j : ℕ} (hj : r = j + j) : ω (j : ZMod r) = -1 := by
  have h2 : ω (j : ZMod r) * ω (j : ZMod r) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← Nat.cast_add, ← hj, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  refine (mul_self_eq_one_iff.mp h2).resolve_left fun h => ?_
  have h0 := (eq_natCast_half_iff hj 0).mp
    (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)).symm
  rw [ZMod.val_zero] at h0
  exact NeZero.ne r (by omega)

/-- **The projectors of the identity**: `Π_o 1` is `1` for `o = 0` and vanishes otherwise. -/
theorem eigProj_one (o : ZMod r) : eigProj (1 : Matrix n n ℂ) o = if o = 0 then 1 else 0 := by
  simpa using eigProj_mul_of (U := (1 : Matrix n n ℂ)) (A := 1) (c' := 0)
    (fun b => by simp [zpowMod]) o

/-- **Powers of an involution on its projectors of order `2`**: `U^k Π_c = (ω c)^k Π_c`. -/
theorem pow_mul_eigProj_two {U : Matrix n n ℂ} (hU : U ^ 2 = 1) (c : ZMod 2) (k : ℕ) :
    U ^ k * eigProj U c = ω c ^ k • eigProj U c := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, one_smul]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, mul_eigProj hU, smul_smul, pow_succ]

/-- **A projector of order `r` on a projector of order `2` of an involution**: if the eigenvalue
`ω c` of order `2` is the eigenvalue `ω c'` of order `r`, then `Π_o Π_c` is `Π_c` for `o = c'`
and vanishes otherwise. -/
theorem eigProj_mul_eigProj_two {U : Matrix n n ℂ} (hU : U ^ 2 = 1) {c : ZMod 2} {c' : ZMod r}
    (hc : ω c' = ω c) (o : ZMod r) :
    eigProj U o * eigProj U c = if o = c' then eigProj U c else 0 :=
  eigProj_mul_of (fun b => by
    rw [zpowMod, pow_mul_eigProj_two hU, ← hc, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]) o

/-- **The spectral projector of order `r` of an involution**: it is the projector of order `2`
onto the eigenvalue `orderBit o` when `o` is `0` or `r / 2`, and vanishes otherwise. -/
theorem eigProj_of_mul_self {U : Matrix n n ℂ} (hU : U * U = 1) (hr : U ^ r = 1) (o : ZMod r) :
    eigProj U o = if o = 0 ∨ 2 * o.val = r then eigProj U (orderBit o) else 0 := by
  have hU2 : U ^ 2 = 1 := by rw [pow_two, hU]
  rcases Nat.even_or_odd r with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hsum : eigProj U (0 : ZMod 2) + eigProj U (1 : ZMod 2) = 1 :=
      (Fin.sum_univ_two fun c : ZMod 2 => eigProj U c).symm.trans (sum_eigProj (r := 2) U)
    have hsplit : eigProj U o =
        eigProj U o * eigProj U (0 : ZMod 2) + eigProj U o * eigProj U (1 : ZMod 2) := by
      rw [← Matrix.mul_add, hsum, Matrix.mul_one]
    rw [hsplit, eigProj_mul_eigProj_two hU2 (c' := 0) (by simp),
      eigProj_mul_eigProj_two hU2 ((ω_natCast_half hj).trans ω_two_one.symm)]
    simp only [eq_natCast_half_iff hj o, orderBit]
    by_cases h1 : 2 * o.val = r
    · have h0 : o ≠ 0 := by
        rintro rfl
        rw [ZMod.val_zero] at h1
        exact NeZero.ne r (by omega)
      simp [h0, h1]
    · by_cases h0 : o = 0
      · simp [h0, NeZero.ne' r]
      · simp [h0, h1]
  · obtain rfl : U = 1 := by rw [← hr, hj, pow_succ, pow_mul, hU2, one_pow, Matrix.one_mul]
    have h2 : ¬ 2 * o.val = r := by omega
    simp [eigProj_one, orderBit, h2]

/-- **The reported value of `2 t + 1` equal values is that value.** -/
theorem qmaj_const (t : ℕ) (c : ZMod r) : qmaj t (fun _ => c) = c := by
  by_contra h
  have h' := qmaj_spec t (fun _ => c) (Ne.symm h)
  simp at h'

/-- **Descending products agree when their first `k` factors agree.** -/
theorem descProd_congr {M : Type*} [Monoid M] {f g : ℕ → M} {k : ℕ}
    (h : ∀ a < k, f a = g a) : descProd f k = descProd g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descProd, descProd, h k (Nat.lt_succ_self k), ih fun a ha => h a (by omega)]

/-- **A descending product with a vanishing factor among the first `k` vanishes.** -/
theorem descProd_eq_zero {M : Type*} [MonoidWithZero M] {f : ℕ → M} {k a : ℕ} (ha : a < k)
    (h : f a = 0) : descProd f k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [descProd]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · rw [ih ha, mul_zero]
    · rw [h, zero_mul]

variable {lam : Type} [Fintype lam] [DecidableEq lam] {t : ℕ}

/-- **The derived correction for outcomes of order `r`**: with `Q` a Pauli operator whose
syndrome is the bits of the reported values, `V Q V†` maps the measured logical state into
`ℂ V|ξ⟩` (the state is zero when some reported value is neither `0` nor `r / 2`). -/
theorem correction_mulVec_of_order {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsGeneratedBy fun i : Fin k => M i) (hS : S.numLogical = 0)
    {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (hpow : ∀ a < k, conjOps V M a ^ r = 1) (oA : ℕ → ℕ → ZMod r) {Q : Pauli lam}
    (hQ : Pauli.syndrome (fun i : Fin k => M i) Q = fun i : Fin k => orderBit (qmaj t (oA i)))
    (y : (lam → F2) → ℂ) :
    ∃ c : ℂ, (V * Pauli.toMatrix Q * Vᴴ) *ᵥ
      (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) = c • (V *ᵥ ξ) := by
  have hinv : ∀ a < k, conjOps V M a * conjOps V M a = 1 := fun a ha =>
    conjOps_mul_self hV (S.isHermitian (hM.mem ⟨a, ha⟩))
  by_cases hall : ∀ a < k, qmaj t (oA a) = 0 ∨ 2 * (qmaj t (oA a)).val = r
  · set oB : ℕ → ℕ → ZMod 2 := fun a _ => orderBit (qmaj t (oA a))
    have hqB : ∀ a, qmaj t (oB a) = orderBit (qmaj t (oA a)) := fun a => qmaj_const t _
    have hproj : IdealDecoder.blockProjQ oA (conjOps V M) t k =
        IdealDecoder.blockProjQ oB (conjOps V M) t k := by
      refine descProd_congr fun a ha => ?_
      rw [eigProj_of_mul_self (hinv a ha) (hpow a ha), ite_eq_left (hall a ha), hqB]
    rw [hproj]
    exact correction_mulVec hV hM hS hξ hξ0 oB (hQ.trans (funext fun i => (hqB i).symm)) y
  · simp only [not_forall, not_or] at hall
    obtain ⟨a, ha, h0, h1⟩ := hall
    have hzero : IdealDecoder.blockProjQ oA (conjOps V M) t k = 0 := by
      refine descProd_eq_zero ha ?_
      rw [eigProj_of_mul_self (hinv a ha) (hpow a ha), ite_eq_right (not_or.mpr ⟨h0, h1⟩)]
    exact ⟨0, by rw [hzero, Matrix.zero_mulVec, Matrix.mulVec_zero, zero_smul]⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Lemma 13.5 (Gottesman), deterministic clause, for a stabilizer code with a transversal
implementation of the Clifford group, with verified cat states of an even order `r`.** Let the
code have distance at least `2 t + 1` and a transversal implementation `⨂ w U` of every logical
Clifford gate `U`. Let `V ∈ C₃` and let `P_0, …, P_{k-1}` be a basis of the stabilizer of a
stabilizer state `|ξ⟩`. Starting from an EC branch on any input, measure the Clifford operators
`U_a = V P_a V†` in sequence, each by `2 t + 1` rounds with cat states of order `r` interleaved
with EC branches, the cat state of round `i` of block `a` being the accepted output of the branch
`cb a i` of the verified preparation, with arbitrary gate and readout faults. Then there is a
Pauli operator `Q` whose syndrome is the bits of the reported values, `V Q V†` is a Clifford gate,
and its transversal implementation (followed by any error `E` on `s` qubits) completes a
fault-tolerant preparation of `V |ξ⟩`, whatever the outcomes. The unitary factors `w U i` may have
any order. -/
theorem _root_.StabCode.Frame.lemma135_deterministic_of_order {S : StabCode ι}
    (hr : Even r) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {k m : ℕ} (hd : S.DistGE (2 * t + 1))
    (w : Matrix.unitaryGroup (lam → F2) ℂ → ι → Matrix F2 F2 ℂ)
    (hwu : ∀ U ∈ Clifford lam, ∀ i, w U i ∈ Matrix.unitaryGroup F2 ℂ)
    (hw : ∀ U ∈ Clifford lam, Matrix.piKron (w U) * F.encoderMatrix z =
      F.encoderMatrix z * (U : Matrix (lam → F2) (lam → F2) ℂ))
    {V : Matrix.unitaryGroup (lam → F2) ℂ} (hV3 : V ∈ Clifford.hierarchy lam 3)
    {S' : StabCode lam} {P : ℕ → Pauli lam} (hP : S'.IsBasis fun i : Fin k => P i)
    (hS' : S'.numLogical = 0) {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S'.codeSpace) (hξ0 : ξ ≠ 0)
    (e : Fin (m + 1) ≃ ι) (cb : ℕ → ℕ → QuditVerifiedCat.QVerCat r m) (tv : ℕ)
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → ZMod r)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {E : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} (hE : E ∈ siteErrors (fun _ : ι => F2) s)
    (ψ : (ι → F2) → ℂ) :
    (∀ a, teleportCorr V (P a) ∈ Clifford lam) ∧
      ∃ Q : Pauli lam,
        Pauli.syndrome (fun i : Fin k => P i) Q =
          (fun i : Fin k => orderBit (qmaj t fun j => ∑ q, mm i j q)) ∧
        teleportCorr V Q ∈ Clifford lam ∧
        (F.toIdealDecoder z hMin hd).IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          ((E * FT.transversal1 (w (teleportCorr V Q))) *ᵥ
            (IdealDecoder.measBlocks (fun a i => QuditCat.round (w (teleportCorr V (P a)))
              (QuditVerifiedCat.reindex e ((cb a i).state tv)) (G a i) (M a i) (mm a i))
              B t k *ᵥ (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults
            (fun a i => (cb a i).faults tv + (T a i).card + (T' a i).card) sB t k + s)) := by
  refine ⟨fun a => teleportCorr_mem_clifford hV3 (P a), ?_⟩
  obtain ⟨Q, hQ⟩ := hP.exists_syndrome_eq
    fun i : Fin k => orderBit (qmaj t fun j => ∑ q, mm i j q)
  have hcl := teleportCorr_mem_clifford hV3 Q
  refine ⟨Q, hQ, hcl, ?_⟩
  have hC := F.transversal1_isFTGate z hMin hd (hwu _ hcl) (hw _ hcl) hE
  rw [coe_teleportCorr] at hC
  have hunit : ∀ a i, IsUnit (w (teleportCorr V (P a)) i) := fun a i =>
    IsUnit.of_mul_eq_one _
      (Unitary.mul_star_self_of_mem (hwu _ (teleportCorr_mem_clifford hV3 (P a)) i))
  have hU : ∀ a < k, (F.toIdealDecoder z hMin hd).IsLogicalOrder r
      (Matrix.piKron (w (teleportCorr V (P a))))
      (conjOps (V : Matrix (lam → F2) (lam → F2) ℂ) P a) := by
    intro a ha
    have h := hw _ (teleportCorr_mem_clifford hV3 (P a))
    rw [coe_teleportCorr] at h
    obtain ⟨j, rfl⟩ := hr
    refine IdealDecoder.isLogicalOrder_piKron (hunit a) h ?_
    rw [← two_mul, pow_mul, pow_two,
      conjOps_mul_self V.property (S'.isHermitian (hP.isGeneratedBy.mem ⟨a, ha⟩)), one_pow]
  exact IdealDecoder.measBlocksQ_correct_isFTPrep (oA := fun a i => ∑ q, mm a i q) hU
    (fun a _ i _ => QuditCat.round_isQuditRound (hunit a) (mm a i)
      (QuditVerifiedCat.reindex_mem_filterSpace e ((cb a i).mem_filterSpace tv)) (hG a i)
      (hM a i))
    hB hC hB₀ (fun y => correction_mulVec_of_order V.property hP.isGeneratedBy hS' hξ hξ0
      (fun a ha => (hU a ha).pow_eq_one) _ hQ y) ψ

end Magic133Det
