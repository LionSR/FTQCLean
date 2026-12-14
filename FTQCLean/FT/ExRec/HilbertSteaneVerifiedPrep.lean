/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneECChannel

/-!
# A verified ancilla for the Steane code without post-selection, as channel locations

`FTQCLean.FT.ExRec.HilbertSteaneECChannel` writes the Steane EC gadget as channel locations of the
level below, but with each encoded ancilla prepared by a single location: a faulty preparation may
leave an arbitrary state on the ancilla, so the gadget satisfies the ECRP and ECCP only if such a
fault counts as seven faults (`ecWeight`). This file builds a **fault-tolerant preparation of
`|0̄⟩` without post-selection** (trace preserving: every outcome is kept and corrected), as
`38` channel locations, and proves that one fault anywhere in it leaves a single-qubit error on
`|0̄⟩`.

## The gadget

On the register `ECQ → F2` of `FTQCLean.FT.ExRec.HilbertSteaneECOps` (three blocks, records
`(κ, j, i)`): the block `0` is the **kept block**, the blocks `1`, `2` are two **copies**.

* `0, 1, 2`: the preparations of the three blocks in `|0̄⟩` (`prepOp`, one location each; any
  fault is an arbitrary operator on the block and its environment);
* `3 + k`, `10 + k`: the `CNOT`s from the kept qubit `k` to the qubit `k` of the first and second
  copy (`cxOp 0 1 k`, `cxOp 0 2 k`);
* `17 + t`: the `Z` measurement of the qubit `t` of the first copy (`t < 7`) or `t - 7` of the
  second, written into the seven private copies `(κ, j, i)` of its record (`zmeasOp`);
* `31 + i`: the correction `X^{g_i}` of the kept qubit `i`, controlled by its private copies `u`,
  `v` of the two records (`vcorrOp`): `g = sxDec u` if `u + v ∈ C_X` (the two comparisons agree
  modulo the simplex code), `g = 0` otherwise (`gfun`). `sxDec` returns, for every record, a word
  bringing it back into `C_X`: the Hamming decoding, plus the all-ones word on a logical flip.

The comparison of the kept block with a copy measures, through the transversal `CNOT`, the `X`
error of the kept block modulo `C_X`, logical flips included. With one fault: a faulty preparation
of the kept block is detected identically by both copies and corrected; a faulty copy disagrees
with the other copy, so nothing is corrected, and its `Z` errors reach the kept block only as
`Z` errors, harmless on `|0̄⟩`; a faulty `CNOT` leaves errors on one column; a faulty measurement
of one copy is vetoed by the other copy (its private records may even be inconsistent); a faulty
correction acts on one kept qubit.

## Main results

* `eq_actQ_of_invariant`, `mem_sxV1_of_supp`: the span `sxV1` of the single-qubit errors on
  `|0̄⟩` contains every vector constant on the cosets of the simplex words vanishing on a qubit `q`
  and supported on `C_X ∪ (C_X + e_q)`, and every vector supported on `C_X` (the characters of the
  simplex code are the coordinate characters, `sum_sgn_vecMul`).
* `vsl_projT_XP`: the measured slices of the two transversal `CNOT`s after preparations in any
  states `φ`: the kept block in `d ↦ φ 0 d φ 1 (b + d) φ 2 (c + d)` (`Tf`).
* `col_supp_of_prep`, `col_mem_of_actQ`, `col_mem_ideal`: the three cases of one faulty
  preparation, one faulty `CNOT` (single-qubit errors on one column), and no fault.
* `slice_caseA`, `slice_caseB`, `slice_caseC`: no fault after the `CNOT`s, one faulty measurement,
  one faulty correction.
* `ver_mem` (**the verified preparation of `|0̄⟩`, one fault**): for every product of one operator
  per location, ideal outside the fault path and arbitrary on the qubits of the faulty location,
  with at most one faulty location, the slices between configurations of the copies and the
  records are operators on the kept block whose columns are single-qubit errors on `|0̄⟩`; without
  fault, multiples of `|0̄⟩`.

## Restrictions

* The preparation of each block in `|0̄⟩` is one location (Definition 10.1 allows multi-qubit
  preparation locations); its faults are arbitrary on the block. An encoder from single-qubit
  preparations and `CNOT`s with one fault also yields an arbitrary operator on the block, but is
  not written out here.
* `t = 1`: one fault per gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.1 (verified preparation of encoded ancillas, Figures 13.1–13.3, here
without post-selection: two comparisons and a classically controlled correction), Definitions
10.1–10.3, Section 12.3.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace SteaneCh

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice

/-! ### The simplex code and its decoder -/

/-- **A word of the `[7, 3, 4]` simplex code** `C_X` of the Steane code: a combination `c ᵥ* H`
of the rows of the parity-check matrix of the Hamming code. -/
def IsSx (x : Fin 7 → F2) : Prop := ∃ c : Fin 3 → F2, c ᵥ* checkMatrix = x

instance : DecidablePred IsSx := fun _ => Fintype.decidableExistsFintype

theorem isSx_iff_mem (x : Fin 7 → F2) : IsSx x ↔ x ∈ css.C_X := by
  rw [css, CSSCode.ofWeaklySelfDual_C_X, dual_code, LinearCode.mem_ofGenerator]
  rfl

theorem isSx_add {x y : Fin 7 → F2} (hx : IsSx x) (hy : IsSx y) : IsSx (x + y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', Matrix.add_vecMul _ _ _⟩

theorem isSx_zero : IsSx 0 := ⟨0, Matrix.zero_vecMul _⟩

theorem f2_add_self' (a : F2) : a + a = 0 := by
  fin_cases a <;> decide

theorem vec_add_self (x : Fin 7 → F2) : x + x = 0 := by
  funext i
  exact f2_add_self' _

theorem isSx_of_add {x y : Fin 7 → F2} (hx : IsSx x) (hxy : IsSx (x + y)) : IsSx y := by
  have h := isSx_add hx hxy
  rwa [← add_assoc, vec_add_self, zero_add] at h

/-- The unit word of the qubit `q`. -/
def e1 (q : Fin 7) : Fin 7 → F2 := Pi.single q 1

theorem not_isSx_e1_add : ∀ (c : Fin 3 → F2) (q : Fin 7), ¬IsSx (c ᵥ* checkMatrix + e1 q) := by
  unfold e1
  decide

theorem not_isSx_add_e1 {x : Fin 7 → F2} (hx : IsSx x) (q : Fin 7) : ¬IsSx (x + e1 q) := by
  obtain ⟨c, rfl⟩ := hx
  exact not_isSx_e1_add c q

theorem exists_isSx_one : ∀ q : Fin 7, ∃ c : Fin 3 → F2, (c ᵥ* checkMatrix) q = 1 := by
  decide

/-- **The decoder of the comparison**: the correction word, read from a comparison record `u`, that
brings `u` back into the simplex code: the Hamming decoding of `u` plus, if the decoded word is a
codeword of odd weight (a logical flip of `|0̄⟩`), the all-ones word. -/
def sxDec (u : Fin 7 → F2) : Fin 7 → F2 :=
  if ∑ i, (u + decoder (checkMatrix *ᵥ u)) i = 0 then decoder (checkMatrix *ᵥ u)
  else decoder (checkMatrix *ᵥ u) + 1

set_option maxRecDepth 100000 in
/-- The decoder brings every record into the simplex code. -/
theorem isSx_add_sxDec : ∀ u : Fin 7 → F2, IsSx (u + sxDec u) := by
  unfold sxDec IsSx decoder
  decide

theorem sxDec_vecMul : ∀ c : Fin 3 → F2, sxDec (c ᵥ* checkMatrix) = 0 := by
  unfold sxDec decoder
  decide

theorem sxDec_vecMul_add_e1 :
    ∀ (c : Fin 3 → F2) (q : Fin 7), sxDec (c ᵥ* checkMatrix + e1 q) = e1 q := by
  unfold sxDec decoder e1
  decide

theorem sxDec_of_isSx {u : Fin 7 → F2} (hu : IsSx u) : sxDec u = 0 := by
  obtain ⟨c, rfl⟩ := hu
  exact sxDec_vecMul c

theorem sxDec_of_isSx_add_e1 {u : Fin 7 → F2} (hu : IsSx u) (q : Fin 7) :
    sxDec (u + e1 q) = e1 q := by
  obtain ⟨c, rfl⟩ := hu
  exact sxDec_vecMul_add_e1 c q

/-- **The correction word of the verification** from the records `u` (first copy) and `v` (second
copy): `sxDec u` if the records agree modulo the simplex code, `0` otherwise. -/
def gfun (u v : Fin 7 → F2) : Fin 7 → F2 := if IsSx (u + v) then sxDec u else 0

theorem gfun_of_isSx_left {u v : Fin 7 → F2} (hu : IsSx u) : gfun u v = 0 := by
  unfold gfun
  split_ifs
  · exact sxDec_of_isSx hu
  · rfl

theorem gfun_of_isSx_right {u v : Fin 7 → F2} (hv : IsSx v) : gfun u v = 0 := by
  unfold gfun
  split_ifs with h
  · have hu : IsSx u := by
      have := isSx_add h hv
      rwa [add_assoc, vec_add_self, add_zero] at this
    exact sxDec_of_isSx hu
  · rfl

/-! ### Vectors on a block: the span of single-qubit errors on `|0̄⟩` -/

/-- The indicator of the simplex code: `|0̄⟩` of the Steane code, unnormalized. -/
noncomputable def sxInd (d : Fin 7 → F2) : ℂ := if IsSx d then 1 else 0

/-- **The single-qubit operator `e` on the qubit `q` of a block** applied to the vector `φ`. -/
noncomputable def actQ (q : Fin 7) (e : Matrix F2 F2 ℂ) (φ : (Fin 7 → F2) → ℂ) :
    (Fin 7 → F2) → ℂ :=
  fun d => ∑ z, e (d q) z * φ (Function.update d q z)

/-- **The span of the single-qubit errors on `|0̄⟩`**: the vectors `e_q |0̄⟩` for all qubits `q` and
single-qubit operators `e`. -/
noncomputable def sxV1 : Submodule ℂ ((Fin 7 → F2) → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Fin 7 × Matrix F2 F2 ℂ => actQ p.1 p.2 sxInd)

theorem update_eq_add (d : Fin 7 → F2) (q : Fin 7) (z : F2) :
    Function.update d q z = d + (z - d q) • e1 q := by
  funext i
  by_cases h : i = q
  · subst h
    simp [e1]
  · simp [e1, h]

theorem update_self_add_e1 (d : Fin 7 → F2) (q : Fin 7) :
    Function.update d q (d q + 1) = d + e1 q := by
  rw [update_eq_add]
  congr 2
  ring_nf
  simp

theorem update_self' (d : Fin 7 → F2) (q : Fin 7) : Function.update d q (d q) = d := by
  simp

theorem f2_eq_or' : ∀ a b : F2, a = b ∨ a = b + 1 := by
  decide

/-- **A function constant on the cosets of the simplex words vanishing on `q`, supported on
`C_X ∪ (C_X + e_q)`, is a single-qubit error on the qubit `q` of `|0̄⟩`.** -/
theorem eq_actQ_of_invariant (q : Fin 7) (f : (Fin 7 → F2) → ℂ)
    (hsupp : ∀ d, f d ≠ 0 → IsSx d ∨ IsSx (d + e1 q))
    (hinv : ∀ d c, IsSx c → c q = 0 → f (d + c) = f d) :
    ∃ e : Matrix F2 F2 ℂ, f = actQ q e sxInd := by
  obtain ⟨c1, hc1⟩ := exists_isSx_one q
  set u : F2 → F2 → Fin 7 → F2 := fun y z => Function.update (z • (c1 ᵥ* checkMatrix)) q y
  refine ⟨Matrix.of fun y z => f (u y z), funext fun d => ?_⟩
  simp only [actQ, Matrix.of_apply, sxInd]
  have hxor : ∀ z z', IsSx (Function.update d q z) → IsSx (Function.update d q z') → z = z' := by
    intro z z' hz hz'
    by_contra hne
    have hz'' : z' = z + 1 := by
      rcases f2_eq_or' z' z with h | h
      · exact absurd h.symm hne
      · exact h
    apply not_isSx_add_e1 hz q
    rw [← update_self_add_e1, Function.update_idem, Function.update_self, ← hz'']
    exact hz'
  by_cases hex : ∃ z0, IsSx (Function.update d q z0)
  · obtain ⟨z0, hz0⟩ := hex
    rw [Finset.sum_eq_single z0 (fun z _ hz => by
      rw [ite_eq_right (fun h => hz (hxor z z0 h hz0)), mul_zero]) (fun h => absurd (mem_univ _) h),
      ite_eq_left hz0, mul_one]
    -- `d` and `u (d q) z0` differ by a simplex word vanishing on `q`
    have h2 : (2 : F2) = 0 := rfl
    have hsum : d = u (d q) z0 + (Function.update d q z0 + z0 • (c1 ᵥ* checkMatrix)) := by
      funext i
      by_cases hi : i = q
      · subst hi
        simp only [u, Pi.add_apply, Function.update_self, Pi.smul_apply, smul_eq_mul, hc1,
          mul_one]
        linear_combination (-z0) * h2
      · simp only [u, Pi.add_apply, Function.update_of_ne hi, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(z0 * (c1 ᵥ* checkMatrix) i)) * h2
    have hc : IsSx (Function.update d q z0 + z0 • (c1 ᵥ* checkMatrix)) := by
      refine isSx_add hz0 ⟨z0 • c1, ?_⟩
      rw [Matrix.smul_vecMul]
    have hcq : (Function.update d q z0 + z0 • (c1 ᵥ* checkMatrix)) q = 0 := by
      simp only [Pi.add_apply, Function.update_self, Pi.smul_apply, smul_eq_mul, hc1, mul_one]
      exact f2_add_self' z0
    calc f d = f (u (d q) z0 + (Function.update d q z0 + z0 • (c1 ᵥ* checkMatrix))) :=
          congrArg f hsum
      _ = f (u (d q) z0) := hinv _ _ hc hcq
  · push Not at hex
    rw [Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (hex z), mul_zero]]
    by_contra hf
    rcases hsupp d hf with h | h
    · exact hex (d q) (by rwa [update_self'])
    · exact hex (d q + 1) (by rwa [update_self_add_e1])

/-! ### Vectors supported on the simplex code -/

/-- The signs of the weight-`4` simplex words: `1 + ∑_q (-1)^{v_q} = 8 [v = 0]`. -/
theorem sum_sgn_vecMul : ∀ a : Fin 3 → F2,
    (1 + ∑ q : Fin 7, (if (a ᵥ* checkMatrix) q = 0 then 1 else -1 : ℤ)) =
      if a ᵥ* checkMatrix = 0 then 8 else 0 := by
  decide

/-- The phase operator `Z` on one qubit. -/
def zmat : Matrix F2 F2 ℂ := Matrix.of fun y z => if y = z then (if y = 0 then 1 else -1) else 0

theorem actQ_zmat (q : Fin 7) (φ : (Fin 7 → F2) → ℂ) (d : Fin 7 → F2) :
    actQ q zmat φ d = (if d q = 0 then 1 else -1) * φ d := by
  simp only [actQ, zmat, Matrix.of_apply]
  rw [Finset.sum_eq_single (d q) (fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul])
    (fun h => absurd (mem_univ _) h), ite_eq_left rfl, update_self']

theorem actQ_one (q : Fin 7) (φ : (Fin 7 → F2) → ℂ) : actQ q 1 φ = φ := by
  funext d
  simp only [actQ, Matrix.one_apply]
  rw [Finset.sum_eq_single (d q) (fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul])
    (fun h => absurd (mem_univ _) h), ite_eq_left rfl, one_mul, update_self']

theorem actQ_mem_sxV1 (q : Fin 7) (e : Matrix F2 F2 ℂ) : actQ q e sxInd ∈ sxV1 :=
  Submodule.subset_span ⟨(q, e), rfl⟩

theorem sxInd_mem_sxV1 : sxInd ∈ sxV1 := by
  rw [← actQ_one 0 sxInd]
  exact actQ_mem_sxV1 _ _

theorem sgn_mul_sgn (a b : F2) :
    ((if a = 0 then 1 else -1 : ℂ) * if b = 0 then 1 else -1) = if a + b = 0 then 1 else -1 := by
  rcases f2_eq_or' a 0 with rfl | rfl <;> rcases f2_eq_or' b 0 with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl]

/-- **The basis vector of a simplex word is a combination of single-qubit `Z` errors on `|0̄⟩`**
(the characters of the simplex code are the coordinate characters). -/
theorem delta_mem_sxV1 {c : Fin 7 → F2} (hc : IsSx c) :
    (fun d => if d = c then (1 : ℂ) else 0) ∈ sxV1 := by
  have e : (fun d => if d = c then (1 : ℂ) else 0) = (1 / 8 : ℂ) • (sxInd +
      ∑ q, (if c q = 0 then 1 else -1 : ℂ) • actQ q zmat sxInd) := by
    funext d
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, actQ_zmat,
      smul_eq_mul]
    by_cases hd : IsSx d
    · have hcd := isSx_add hc hd
      obtain ⟨a, ha⟩ := hcd
      have hz := sum_sgn_vecMul a
      rw [ha] at hz
      have hz' : (1 + ∑ q : Fin 7, (if (c + d) q = 0 then 1 else -1 : ℂ)) =
          if c + d = 0 then 8 else 0 := by
        have := congrArg (fun z : ℤ => (z : ℂ)) hz
        push_cast at this
        convert this using 2
      have hcd0 : c + d = 0 ↔ d = c := by
        constructor
        · intro h
          have := congrArg (· + c) h
          rwa [add_comm c d, add_assoc, vec_add_self, add_zero, zero_add] at this
        · rintro rfl
          exact vec_add_self _
      simp only [sxInd, ite_eq_left hd, mul_one]
      have hs : ∑ q, (if c q = 0 then 1 else -1 : ℂ) * (if d q = 0 then 1 else -1) =
          ∑ q : Fin 7, (if (c + d) q = 0 then 1 else -1 : ℂ) :=
        Finset.sum_congr rfl fun q _ => sgn_mul_sgn _ _
      rw [hs, hz']
      by_cases h : d = c
      · rw [ite_eq_left h, ite_eq_left (hcd0.2 h)]
        norm_num
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcd0.1 h'))]
        norm_num
    · have hne : d ≠ c := fun h => hd (h ▸ hc)
      simp [sxInd, hd, hne]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ sxInd_mem_sxV1
    (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (actQ_mem_sxV1 _ _)))

/-- **Every vector supported on the simplex code is a combination of single-qubit errors on
`|0̄⟩`.** -/
theorem mem_sxV1_of_supp {f : (Fin 7 → F2) → ℂ} (hf : ∀ d, f d ≠ 0 → IsSx d) : f ∈ sxV1 := by
  have e : f = ∑ c, (if IsSx c then f c else 0) • fun d => if d = c then (1 : ℂ) else 0 := by
    funext d
    rw [Finset.sum_apply, Finset.sum_eq_single d]
    · simp only [Pi.smul_apply, smul_eq_mul, ite_true, mul_one]
      by_cases h : IsSx d
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        by_contra h'
        exact h (hf d h')
    · intro c _ hc
      simp [Ne.symm hc]
    · intro h
      exact absurd (mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases h : IsSx c
  · rw [ite_eq_left h]
    exact Submodule.smul_mem _ _ (delta_mem_sxV1 h)
  · rw [ite_eq_right h, zero_smul]
    exact Submodule.zero_mem _

/-! ### Generic lemmas -/

/-- A sum over configurations vanishing off the configurations differing from `v` only at `s`. -/
theorem sum_eq_sum_update {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : (ι → α) → ℂ) (v : ι → α) (s : ι) (hf : ∀ u, f u ≠ 0 → ∀ i, i ≠ s → u i = v i) :
    ∑ u, f u = ∑ z, f (Function.update v s z) := by
  classical
  have hinj : Function.Injective fun z : α => Function.update v s z := fun z z' h => by
    simpa using congrFun h s
  rw [← Finset.sum_image (s := univ) (g := fun z => Function.update v s z) (f := f)
    (fun z _ z' _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
  by_contra h
  apply hu
  refine Finset.mem_image.2 ⟨u s, mem_univ _, funext fun i => ?_⟩
  by_cases hi : i = s
  · subst hi
    simp
  · rw [Function.update_of_ne hi, hf u h i hi]

/-- **A fault after an operator of the chain**, moved to the end of the chain. -/
theorem prodUpTo_update_mul_right {X : Type} [Fintype X] [DecidableEq X]
    (U : ℕ → Matrix X X ℂ) (k : ℕ) (W : Matrix X X ℂ) (hW : ∀ t, t ≠ k → W * U t = U t * W) :
    ∀ n, prodUpTo (Function.update U k (U k * W)) n = prodUpTo U n * (if k < n then W else 1)
  | 0 => by simp [prodUpTo_zero]
  | n + 1 => by
    rw [prodUpTo_succ, prodUpTo_update_mul_right U k W hW n, prodUpTo_succ]
    by_cases h : n = k
    · subst h
      rw [Function.update_self, ite_eq_right (lt_irrefl n), ite_eq_left (Nat.lt_succ_self n),
        Matrix.mul_one]
      have hc : ∀ m, m ≤ n → W * prodUpTo U m = prodUpTo U m * W := by
        intro m hm
        induction m with
        | zero => rw [prodUpTo_zero, Matrix.mul_one, Matrix.one_mul]
        | succ m ih =>
          rw [prodUpTo_succ, ← Matrix.mul_assoc, hW m (by omega), Matrix.mul_assoc,
            ih (by omega), Matrix.mul_assoc]
      rw [Matrix.mul_assoc, hc n le_rfl, Matrix.mul_assoc]
    · rw [Function.update_of_ne h, Matrix.mul_assoc]
      by_cases h' : k < n
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- **A product with one operator commuting with all the others**: the operator pulled out to the
left, the hole filled by the identity. -/
theorem prodUpTo_eq_mul_hole {X : Type} [Fintype X] [DecidableEq X] (Z : ℕ → Matrix X X ℂ)
    (k : ℕ) (hZ : ∀ t, t ≠ k → Z k * Z t = Z t * Z k) :
    ∀ n, prodUpTo Z n = (if k < n then Z k else 1) * prodUpTo (Function.update Z k 1) n := by
  intro n
  have h := prodUpTo_update_mul (Function.update Z k 1) k (Z k) (fun t ht => by
    rw [Function.update_of_ne ht]
    exact hZ t ht) n
  rw [← h]
  congr 1
  funext t
  by_cases ht : t = k
  · subst ht
    simp
  · rw [Function.update_of_ne ht, Function.update_of_ne ht]

/-! ### The operators of the verification -/

/-- `|0̄⟩` of the Steane code, normalized: the state of the kept block and of its copies. -/
noncomputable def zeta0 : (Fin 7 → F2) → ℂ := nrmz (zeroState css)

theorem zeroState_css_eq : zeroState css = sxInd := by
  funext d
  simp only [zeroState, sxInd]
  by_cases h : IsSx d
  · rw [ite_eq_left h, ite_eq_left ((isSx_iff_mem d).1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isSx_iff_mem d).2 h'))]

-- Mathlib's `Real.lt`/`Real.le` unfold to Cauchy sequences; keep them opaque so that checking
-- the positivity of a finite sum does not evaluate it.
attribute [local irreducible] Real.instLT Real.instLE in
theorem zeta0_eq : ∃ κ : ℂ, κ ≠ 0 ∧ zeta0 = κ • sxInd := by
  refine ⟨((Real.sqrt (∑ x, Complex.normSq (sxInd x)) : ℝ) : ℂ)⁻¹, ?_, by
    rw [zeta0, nrmz, zeroState_css_eq]⟩
  refine inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (sxInd x))
    (mem_univ 0))
  simp [sxInd, isSx_zero]

/-- **The Pauli `X^w` on a block.** -/
noncomputable def xw (w : Fin 7 → F2) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  DepthOne.permM (· + w)

theorem permM_mul_apply_of_invol {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : ∀ a, f (f a) = a) (M : Matrix α α ℂ) (a b : α) :
    (DepthOne.permM f * M) a b = M (f a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f a)]
  · rw [DepthOne.permM_apply, ite_eq_left (hf a).symm, one_mul]
  · intro c _ hc
    rw [DepthOne.permM_apply, ite_eq_right (fun h => hc (by rw [h, hf])), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem xw_mul_apply (w : Fin 7 → F2) (M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (d d' : Fin 7 → F2) :
    (xw w * M) d d' = M (d + w) d' :=
  permM_mul_apply_of_invol (fun a => by rw [add_assoc, vec_add_self, add_zero]) M d d'

theorem xw_mul_xw (w w' : Fin 7 → F2) : xw w * xw w' = xw (w + w') := by
  rw [xw, xw, permM_mul]
  congr 1
  funext d
  simp only [Function.comp_apply]
  rw [add_assoc, add_comm w' w]

theorem xw_zero : xw 0 = 1 := by
  rw [xw]
  convert DepthOne.permM_id
  funext d
  simp

/-- The record of the first copy read by the correction of the kept qubit `i`. -/
def rowB (ρ : Rg) (i : Fin 7) : Fin 7 → F2 := fun j => ρ (0, j, i)

/-- The record of the second copy read by the correction of the kept qubit `i`. -/
def rowC (ρ : Rg) (i : Fin 7) : Fin 7 → F2 := fun j => ρ (1, j, i)

/-- The correction bit of the kept qubit `i`, from its private copies of the two records. -/
def gbit (ρ : Rg) (i : Fin 7) : F2 := gfun (rowB ρ i) (rowC ρ i) i

/-- The corrections of the kept qubits of `s`. -/
def gvec (s : Finset (Fin 7)) (ρ : Rg) : Fin 7 → F2 := fun i => if i ∈ s then gbit ρ i else 0

/-- **The classically controlled correction of the kept qubit `i`**: `X^{g_i}` with the bit
`g_i = gfun u v i` computed from the private copies `u`, `v` of the two comparison records. -/
noncomputable def vcorrOp (i : Fin 7) : Matrix Reg Reg ℂ :=
  ctrl fun ρ => lift0 (xw (Pi.single i (gbit ρ i)))

/-- **The `Z` measurement `t`** of the qubit `sV t` (qubit `t` of the first copy for `t < 7`,
qubit `t - 7` of the second copy otherwise) with the outcome `m`, written into the seven copies
`idxR q = t` of its record, which held `r`. -/
noncomputable def zmeasOp (t : ℕ) (m : F2) (r : Fin 7 → F2) : Matrix Reg Reg ℂ :=
  kr (piKronecker (Function.update (fun _ => 1) (sV t) (hZ m)))
    (piKronecker fun q => if idxR q = t then wrF m (r q.2.2) else 1)

/-- **The ideal channel of the location `l` of the verified preparation** (`l < 38`): the
preparations of the kept block `0` and of its copies `1`, `2` in `|0̄⟩` (`0, 1, 2`), the `CNOT`s
from the kept block to the first copy (`3 … 9`) and to the second copy (`10 … 16`), the `Z`
measurements of the copies (`17 … 30`) and the classically controlled corrections of the kept
block (`31 … 37`). -/
noncomputable def vGate (l : ℕ) : KFam Reg :=
  if l = 0 then ⟨Fin 7 → F2, prepOp 0 zeta0⟩
  else if l = 1 then ⟨Fin 7 → F2, prepOp 1 zeta0⟩
  else if l = 2 then ⟨Fin 7 → F2, prepOp 2 zeta0⟩
  else if l < 10 then KFam.unitFam (cxOp 0 1 (fin7 (l - 3)))
  else if l < 17 then KFam.unitFam (cxOp 0 2 (fin7 (l - 10)))
  else if l < 31 then ⟨F2 × (Fin 7 → F2), fun p => zmeasOp (l - 17) p.1 p.2⟩
  else if l < 38 then KFam.unitFam (vcorrOp (fin7 (l - 31)))
  else KFam.one

/-- The qubits of the block `c`. -/
def blkSet (c : Fin 3) : Finset (Fin 3 × Fin 7) := univ.filter fun q => q.1 = c

/-- **The qubits of the location `l` of the verified preparation.** -/
def vSupp (l : ℕ) : Finset ECQ :=
  if l = 0 then (blkSet 0).disjSum ∅
  else if l = 1 then (blkSet 1).disjSum ∅
  else if l = 2 then (blkSet 2).disjSum ∅
  else if l < 10 then ({(0, fin7 (l - 3)), (1, fin7 (l - 3))} : Finset (Fin 3 × Fin 7)).disjSum ∅
  else if l < 17 then
    ({(0, fin7 (l - 10)), (2, fin7 (l - 10))} : Finset (Fin 3 × Fin 7)).disjSum ∅
  else if l < 31 then ({sV (l - 17)} : Finset (Fin 3 × Fin 7)).disjSum
    (univ.filter fun q : RIdx => idxR q = l - 17)
  else if l < 38 then ({(0, fin7 (l - 31))} : Finset (Fin 3 × Fin 7)).disjSum
    (univ.filter fun q : RIdx => q.2.2 = fin7 (l - 31))
  else ∅

/-- The environment slices of the maps at the location `l` of the verified preparation. -/
noncomputable def vLocSet (F : Finset ℕ) (l : ℕ) : Set (Matrix Reg Reg ℂ) :=
  if l ∈ F then faultSet (vSupp l) else Set.range (vGate l).op

/-! ### Column spaces -/

/-- The operators on a block all of whose columns lie in `P`. -/
def colSub (P : Submodule ℂ ((Fin 7 → F2) → ℂ)) :
    Submodule ℂ (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) where
  carrier := {M | ∀ x, (fun d => M d x) ∈ P}
  add_mem' hM hN x := P.add_mem (hM x) (hN x)
  zero_mem' _ := P.zero_mem
  smul_mem' c _ hM x := P.smul_mem c (hM x)

/-- The operator `|f⟩⟨x|` on a block. -/
def colOp (f : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun d d' => if d' = x then f d else 0

theorem colOp_mem {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} {f : (Fin 7 → F2) → ℂ} (hf : f ∈ P)
    (x : Fin 7 → F2) : colOp f x ∈ colSub P := by
  intro x'
  by_cases h : x' = x
  · convert hf using 1
    funext d
    simp [colOp, h]
  · convert P.zero_mem using 1
    funext d
    simp [colOp, h]

theorem xw_mul_colOp (w : Fin 7 → F2) (f : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    xw w * colOp f x = colOp (fun d => f (d + w)) x := by
  ext d d'
  rw [xw_mul_apply]
  rfl

/-! ### Entries of the operators on the blocks -/

/-- The basis state `v` with the block `c` replaced by `x`. -/
def setB (c : Fin 3) (v : V) (x : Fin 7 → F2) : V := fun q => if q.1 = c then x q.2 else v q

theorem resetV_mul_apply (c : Fin 3) (φ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) (W : Matrix V V ℂ)
    (v v' : V) : (resetV c φ x * W) v v' = φ (fun i => v (c, i)) * W (setB c v x) v' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (setB c v x)]
  · simp only [resetV, Matrix.of_apply, setB]
    rw [ite_eq_left ⟨by simp, fun q hq => by simp [hq]⟩]
  · intro w _ hw
    simp only [resetV, Matrix.of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    apply hw
    funext q
    simp only [setB]
    by_cases hq : q.1 = c
    · rw [ite_eq_left hq, ← h1]
      obtain ⟨c', i⟩ := q
      simp only at hq
      subst hq
      rfl
    · rw [ite_eq_right hq, h2 q hq]
  · intro h
    exact absurd (mem_univ _) h

@[simp] theorem setB_zero_gl (d a b x : Fin 7 → F2) : setB 0 (gl d a b) x = gl x a b := by
  funext ⟨c, i⟩
  fin_cases c <;> rfl

@[simp] theorem setB_one_gl (d a b x : Fin 7 → F2) : setB 1 (gl d a b) x = gl d x b := by
  funext ⟨c, i⟩
  fin_cases c <;> rfl

@[simp] theorem setB_two_gl (d a b x : Fin 7 → F2) : setB 2 (gl d a b) x = gl d a x := by
  funext ⟨c, i⟩
  fin_cases c <;> rfl

theorem gl_eq_gl_iff (d a b d' a' b' : Fin 7 → F2) :
    gl d a b = gl d' a' b' ↔ d = d' ∧ a = a' ∧ b = b' := by
  rw [eq_gl_iff]
  simp

theorem gl_eq_off_zero (d a b d' a' b' : Fin 7 → F2) :
    (∀ q : Fin 3 × Fin 7, q.1 ≠ 0 → gl d a b q = gl d' a' b' q) ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨funext fun i => h (1, i) (by simp), funext fun i => h (2, i) (by simp)⟩
  · rintro ⟨rfl, rfl⟩ ⟨c, i⟩ hc
    fin_cases c
    · exact absurd rfl hc
    · rfl
    · rfl

theorem resetV_zero_gl (φ : (Fin 7 → F2) → ℂ) (x d a b d' a' b' : Fin 7 → F2) :
    resetV 0 φ x (gl d a b) (gl d' a' b') = if d' = x ∧ a = a' ∧ b = b' then φ d else 0 := by
  simp only [resetV, Matrix.of_apply, gl_zero, gl_eq_off_zero]

/-- The three preparations of the verification. -/
noncomputable def R3 (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2) : Matrix V V ℂ :=
  resetV 2 (φ 2) (x 2) * resetV 1 (φ 1) (x 1) * resetV 0 (φ 0) (x 0)

theorem R3_apply (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2)
    (d b c d' b' c' : Fin 7 → F2) :
    R3 φ x (gl d b c) (gl d' b' c') =
      if d' = x 0 ∧ b' = x 1 ∧ c' = x 2 then φ 0 d * φ 1 b * φ 2 c else 0 := by
  rw [R3, Matrix.mul_assoc, resetV_mul_apply, setB_two_gl, resetV_mul_apply, setB_one_gl,
    resetV_zero_gl]
  simp only [gl_two, gl_one]
  change φ 2 c * (φ 1 b * _) = _
  by_cases h : d' = x 0 ∧ b' = x 1 ∧ c' = x 2
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    ring
  · rw [ite_eq_right h]
    rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1.symm, h'.2.2.symm⟩), mul_zero, mul_zero]

theorem cnotMap_gl_01 (d a b : Fin 7 → F2) : cnotMap 0 1 (gl d a b) = gl d (a + d) b := by
  funext ⟨c, i⟩
  fin_cases c <;> simp [cnotMap, gl]

theorem cnotMap_gl_02 (d a b : Fin 7 → F2) : cnotMap 0 2 (gl d a b) = gl d a (b + d) := by
  funext ⟨c, i⟩
  fin_cases c <;> simp [cnotMap, gl]

/-- The two transversal `CNOT`s of the verification after the preparations. -/
noncomputable def XP (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2) : Matrix V V ℂ :=
  cnotMat 0 2 * cnotMat 0 1 * R3 φ x

theorem XP_apply (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2)
    (d b c d' b' c' : Fin 7 → F2) :
    XP φ x (gl d b c) (gl d' b' c') =
      if d' = x 0 ∧ b' = x 1 ∧ c' = x 2 then φ 0 d * φ 1 (b + d) * φ 2 (c + d) else 0 := by
  rw [XP, Matrix.mul_assoc, cnotMat_eq_permM (by decide),
    permM_mul_apply_of_invol (cnotMap_cnotMap (by decide)), cnotMat_eq_permM (by decide),
    permM_mul_apply_of_invol (cnotMap_cnotMap (by decide)), cnotMap_gl_02, cnotMap_gl_01,
    R3_apply]

/-- **The measurement projector** of the qubits of `T` onto the outcomes `mm`. -/
noncomputable def projT (T : Finset (Fin 3 × Fin 7)) (mm : Fin 3 × Fin 7 → F2) : Matrix V V ℂ :=
  piKronecker fun q => if q ∈ T then hZ (mm q) else 1

theorem projT_mul_apply (T : Finset (Fin 3 × Fin 7)) (mm : Fin 3 × Fin 7 → F2) (W : Matrix V V ℂ)
    (v v' : V) : (projT T mm * W) v v' = (if ∀ q ∈ T, v q = mm q then W v v' else 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [projT, piKronecker_apply]
    by_cases h : ∀ q ∈ T, v q = mm q
    · rw [ite_eq_left h, Finset.prod_eq_one, one_mul]
      intro q _
      by_cases hq : q ∈ T
      · simp [hq, hZ, h q hq]
      · simp [hq]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨q, hq, hne⟩ := h
      rw [Finset.prod_eq_zero (mem_univ q) (by simp [hq, hZ, hne]), zero_mul]
  · intro w _ hw
    rw [projT, piKronecker_apply]
    obtain ⟨q, hq⟩ := Function.ne_iff.1 (Ne.symm hw)
    rw [Finset.prod_eq_zero (mem_univ q), zero_mul]
    by_cases hT : q ∈ T
    · simp [hT, hZ, hq]
    · simp only [hT, ite_false]
      exact one_apply_ne hq
  · intro h
    exact absurd (mem_univ _) h

/-- The measured records `mm` of the qubits of `T` agree with the blocks `1`, `2` in `b`, `c`. -/
def PassT (T : Finset (Fin 3 × Fin 7)) (mm : Fin 3 × Fin 7 → F2) (b c : Fin 7 → F2) : Prop :=
  ∀ q ∈ T, gl 0 b c q = mm q

instance (T : Finset (Fin 3 × Fin 7)) (mm : Fin 3 × Fin 7 → F2) (b c : Fin 7 → F2) :
    Decidable (PassT T mm b c) := by
  unfold PassT
  infer_instance

/-- **The core of the verification**: the measured slices of the two transversal `CNOT`s after
the preparations of the blocks in `φ 0, φ 1, φ 2`. -/
theorem vsl_projT_XP (T : Finset (Fin 3 × Fin 7)) (hT : ∀ q ∈ T, q.1 ≠ 0)
    (mm : Fin 3 × Fin 7 → F2) (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2)
    (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (projT T mm * XP φ x) =
      (if PassT T mm b c ∧ b' = x 1 ∧ c' = x 2 then (1 : ℂ) else 0) •
        colOp (fun d => φ 0 d * φ 1 (b + d) * φ 2 (c + d)) (x 0) := by
  ext d d'
  simp only [vsl, Matrix.of_apply, projT_mul_apply, XP_apply, Matrix.smul_apply, colOp,
    smul_eq_mul]
  have hgl : (∀ q ∈ T, gl d b c q = mm q) ↔ PassT T mm b c := by
    refine forall₂_congr fun q hq => ?_
    obtain ⟨c0, i⟩ := q
    fin_cases c0
    · exact absurd rfl (hT _ hq)
    · rfl
    · rfl
  by_cases h1 : PassT T mm b c
  · rw [ite_eq_left (hgl.2 h1)]
    by_cases h2 : d' = x 0 <;> by_cases h3 : b' = x 1 <;> by_cases h4 : c' = x 2 <;>
      simp [h1, h2, h3, h4]
  · rw [ite_eq_right (fun h => h1 (hgl.1 h)), ite_eq_right (fun h => h1 h.1), zero_mul]

/-! ### Single-qubit operators on the blocks -/

theorem mem_span_piKron_of_isSupportedOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι → F2) (ι → F2) ℂ} {S : Finset ι} (h : ManyBody.IsSupportedOn A S) :
    A ∈ Submodule.span ℂ (Set.range fun B : ι → Matrix F2 F2 ℂ =>
      piKronecker fun i => if i ∈ S then B i else 1) := by
  rw [HilbertMB.SteaneCh.span_range_piKronecker_ite]
  exact h

/-- The single-qubit operator `e` on the qubit `s` of the blocks. -/
noncomputable def onQ (s : Fin 3 × Fin 7) (e : Matrix F2 F2 ℂ) : Matrix V V ℂ :=
  piKronecker (Function.update (fun _ => 1) s e)

theorem isSupportedOn_onQ (s : Fin 3 × Fin 7) (e : Matrix F2 F2 ℂ) :
    ManyBody.IsSupportedOn (onQ s e) {s} := by
  rw [onQ, piKron_update_eq_ite]
  exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
      ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)

theorem resetV_isSupportedOn' (c : Fin 3) (φ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    ManyBody.IsSupportedOn (resetV c φ x) (blkSet c) :=
  resetV_isSupportedOn c φ x

theorem onQ_mul_resetV_self (c : Fin 3) (q : Fin 7) (e : Matrix F2 F2 ℂ)
    (φ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    onQ (c, q) e * resetV c φ x = resetV c (actQ q e φ) x := by
  ext w v
  rw [Matrix.mul_apply, sum_eq_sum_update _ w (c, q) (fun u hu i hi => by
    by_contra hne
    exact hu (by rw [(isSupportedOn_onQ (c, q) e).apply_eq_zero (by simpa using hi)
      (Ne.symm hne), zero_mul]))]
  simp only [onQ, piKronecker_update_apply, resetV, Matrix.of_apply, actQ]
  have hoff : ∀ z, (∀ q' : Fin 3 × Fin 7, q'.1 ≠ c → Function.update w (c, q) z q' = v q') ↔
      ∀ q' : Fin 3 × Fin 7, q'.1 ≠ c → w q' = v q' := fun z => by
    refine forall₂_congr fun q' hq' => ?_
    rw [Function.update_of_ne (fun h => hq' (by rw [h]))]
  have hblk : ∀ z, (fun i => Function.update w (c, q) z (c, i)) =
      Function.update (fun i => w (c, i)) q z := fun z => by
    funext i
    by_cases hi : i = q
    · subst hi
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (by simp [hi])]
  simp only [hoff, hblk]
  by_cases h : (fun i => v (c, i)) = x ∧ ∀ q' : Fin 3 × Fin 7, q'.1 ≠ c → w q' = v q'
  · simp only [ite_eq_left h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_self, Finset.prod_eq_one (fun j hj => by
      rw [Function.update_of_ne (by simpa using hj)]
      simp), mul_one]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

theorem onQ_commute_resetV {s : Fin 3 × Fin 7} {c : Fin 3} (hs : s.1 ≠ c) (e : Matrix F2 F2 ℂ)
    (φ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    onQ s e * resetV c φ x = resetV c φ x * onQ s e :=
  (isSupportedOn_onQ s e).commute_of_disjoint (resetV_isSupportedOn' c φ x) (by
    simp [blkSet, hs])

/-- The qubits of the column `q` of the three blocks. -/
def colQ (q : Fin 7) : Finset (Fin 3 × Fin 7) := {(0, q), (1, q), (2, q)}

theorem piKron_colQ (q : Fin 7) (B : Fin 3 × Fin 7 → Matrix F2 F2 ℂ) :
    (piKronecker fun s => if s ∈ colQ q then B s else 1) =
      onQ (0, q) (B (0, q)) * onQ (1, q) (B (1, q)) * onQ (2, q) (B (2, q)) := by
  rw [onQ, onQ, onQ, piKronecker_mul, piKronecker_mul]
  congr 1
  funext ⟨c, i⟩
  by_cases hi : i = q
  · subst hi
    fin_cases c <;> simp [colQ]
  · have h0 : ((c, i) : Fin 3 × Fin 7) ≠ (0, q) := by simp [hi]
    have h1 : ((c, i) : Fin 3 × Fin 7) ≠ (1, q) := by simp [hi]
    have h2 : ((c, i) : Fin 3 × Fin 7) ≠ (2, q) := by simp [hi]
    simp [colQ, hi]

/-- **Single-qubit operators on a column after the preparations** are single-qubit errors on the
prepared states. -/
theorem piKron_colQ_mul_R3 (q : Fin 7) (B : Fin 3 × Fin 7 → Matrix F2 F2 ℂ)
    (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2) :
    (piKronecker fun s => if s ∈ colQ q then B s else 1) * R3 φ x =
      R3 (fun c => actQ q (B (c, q)) (φ c)) x := by
  rw [piKron_colQ, R3, R3]
  have h01 := onQ_commute_resetV (s := (0, q)) (c := 1) (by simp)
  have h02 := onQ_commute_resetV (s := (0, q)) (c := 2) (by simp)
  have h12 := onQ_commute_resetV (s := (1, q)) (c := 2) (by simp)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (onQ (2, q) _), onQ_mul_resetV_self, ← Matrix.mul_assoc (onQ (1, q) _),
    h12, Matrix.mul_assoc, ← Matrix.mul_assoc (onQ (1, q) _), onQ_mul_resetV_self,
    ← Matrix.mul_assoc (onQ (0, q) _), h02, Matrix.mul_assoc,
    ← Matrix.mul_assoc (onQ (0, q) _), h01, Matrix.mul_assoc, onQ_mul_resetV_self]

/-- **An operator on the block `c` is a combination of preparations of the block.** -/
theorem eq_sum_resetV {c : Fin 3} {W : Matrix V V ℂ} (hW : ManyBody.IsSupportedOn W (blkSet c)) :
    W = ∑ x, resetV c (fun y => W (setB c 0 y) (setB c 0 x)) x := by
  ext w v
  rw [Matrix.sum_apply, Finset.sum_eq_single (fun i => v (c, i))]
  · unfold resetV
    rw [Matrix.of_apply]
    by_cases h : ∀ q : Fin 3 × Fin 7, q.1 ≠ c → w q = v q
    · rw [ite_eq_left ⟨rfl, h⟩]
      refine hW.apply_eq (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
      · have hq' : q.1 = c := by simpa [blkSet] using hq
        simp only [setB, ite_eq_left hq']
        rw [← hq']
      · have hq' : q.1 = c := by simpa [blkSet] using hq
        simp only [setB, ite_eq_left hq']
        rw [← hq']
      · have hq' : q.1 ≠ c := by simpa [blkSet] using hq
        simp [setB, hq', h q hq']
    · rw [ite_eq_right (fun h' => h h'.2)]
      push Not at h
      obtain ⟨q, hq, hne⟩ := h
      exact hW.apply_eq_zero (by simpa [blkSet] using hq) hne
  · intro x _ hx
    unfold resetV
    rw [Matrix.of_apply, ite_eq_right (fun h => hx h.1.symm)]
  · intro h
    exact absurd (mem_univ _) h

/-! ### The locations, decoded -/

theorem vGate_cxB {t : ℕ} (ht : t < 7) : vGate (3 + t) = KFam.unitFam (cxOp 0 1 (fin7 t)) := by
  rw [vGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vGate_cxC {t : ℕ} (ht : t < 7) : vGate (10 + t) = KFam.unitFam (cxOp 0 2 (fin7 t)) := by
  rw [vGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vGate_meas {t : ℕ} (ht : t < 14) :
    vGate (17 + t) = ⟨F2 × (Fin 7 → F2), fun p => zmeasOp t p.1 p.2⟩ := by
  rw [vGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem vGate_corr {t : ℕ} (ht : t < 7) : vGate (31 + t) = KFam.unitFam (vcorrOp (fin7 t)) := by
  rw [vGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vSupp_prep (c : Fin 3) : vSupp c.val = (blkSet c).disjSum ∅ := by
  fin_cases c <;> rfl

theorem vSupp_cxB {t : ℕ} (ht : t < 7) :
    vSupp (3 + t) = ({(0, fin7 t), (1, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅ := by
  rw [vSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vSupp_cxC {t : ℕ} (ht : t < 7) :
    vSupp (10 + t) = ({(0, fin7 t), (2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅ := by
  rw [vSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vSupp_meas {t : ℕ} (ht : t < 14) :
    vSupp (17 + t) = ({sV t} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => idxR q = t) := by
  rw [vSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem vSupp_corr {t : ℕ} (ht : t < 7) :
    vSupp (31 + t) = ({(0, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = fin7 t) := by
  rw [vSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem vLocSet_ideal {F : Finset ℕ} {l : ℕ} {M : Matrix Reg Reg ℂ} (h : M ∈ vLocSet F l)
    (hl : l ∉ F) : M ∈ Set.range (vGate l).op := by
  rw [vLocSet, ite_eq_right hl] at h
  exact h

theorem vLocSet_fault {F : Finset ℕ} {l : ℕ} {M : Matrix Reg Reg ℂ} (h : M ∈ vLocSet F l)
    (hl : l ∈ F) : M ∈ faultSet (vSupp l) := by
  rw [vLocSet, ite_eq_left hl] at h
  exact h

/-- The decomposition of the verification into the preparations, the two transversal `CNOT`s,
the measurements and the corrections. -/
theorem prodUpTo_38 (Y : ℕ → Matrix Reg Reg ℂ) :
    prodUpTo Y 38 = prodUpTo (fun t => Y (31 + t)) 7 * (prodUpTo (fun t => Y (17 + t)) 14 *
      (prodUpTo (fun t => Y (10 + t)) 7 * (prodUpTo (fun t => Y (3 + t)) 7 *
        (Y 2 * Y 1 * Y 0)))) := by
  rw [show prodUpTo Y 38 = prodUpTo Y (31 + 7) from rfl, prodUpTo_add,
    show prodUpTo Y 31 = prodUpTo Y (17 + 14) from rfl, prodUpTo_add,
    show prodUpTo Y 17 = prodUpTo Y (10 + 7) from rfl, prodUpTo_add,
    show prodUpTo Y 10 = prodUpTo Y (3 + 7) from rfl, prodUpTo_add]
  rw [show prodUpTo Y 3 = Y 2 * (Y 1 * (Y 0 * 1)) from rfl, Matrix.mul_one, Matrix.mul_assoc]

/-! ### The preparations and the transversal `CNOT`s -/

theorem vGate_prep (c : Fin 3) : vGate c.val = ⟨Fin 7 → F2, prepOp c zeta0⟩ := by
  fin_cases c <;> rfl

theorem kr_sum_left {ι : Type} (s : Finset ι) (A : ι → Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr (∑ i ∈ s, A i) B = ∑ i ∈ s, kr (A i) B := by
  ext σ τ
  simp only [kr_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The preparation of the block `c`, ideal unless `c` is faulty. -/
def PrepSet (F : Finset ℕ) (c : Fin 3) : Set (Matrix Reg Reg ℂ) :=
  {M | ∃ (φ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2), (c.val ∉ F → φ = zeta0) ∧
    M = kr (resetV c φ x) 1}

theorem prep_mem {F : Finset ℕ} {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) (c : Fin 3) :
    Y c.val ∈ Submodule.span ℂ (PrepSet F c) := by
  by_cases hc : c.val ∈ F
  · have h := vLocSet_fault (hY c.val (by omega)) hc
    rw [vSupp_prep] at h
    obtain ⟨B, hB⟩ := h
    simp only at hB
    rw [← hB, piKron_disjSum_empty,
      eq_sum_resetV ((show ManyBody.IsSupportedOn (piKronecker fun q ↦ if q ∈ (blkSet c) then B
          (Sum.inl q) else 1) (blkSet c) from
          ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)),
      kr_sum_left]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.subset_span ⟨_, x, fun h => absurd hc h, rfl⟩
  · have h := vLocSet_ideal (hY c.val (by omega)) hc
    rw [vGate_prep] at h
    obtain ⟨x, hx⟩ := h
    exact Submodule.subset_span ⟨zeta0, x, fun _ => rfl, hx.symm⟩

/-- **The preparation stage**: a combination of preparations of the three blocks, ideal except
the faulty one. -/
theorem prep_stage_mem {F : Finset ℕ} {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) :
    Y 2 * Y 1 * Y 0 ∈ Submodule.span ℂ {M | ∃ φ x, (∀ c : Fin 3, c.val ∉ F → φ c = zeta0) ∧
      M = kr (R3 φ x) 1} := by
  have h2 := prep_mem hY 2
  have h1 := prep_mem hY 1
  have h0 := prep_mem hY 0
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul h2 h1) h0
  rw [Submodule.span_mul_span, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨M2, ⟨φ2, x2, hφ2, rfl⟩, M1, ⟨φ1, x1, hφ1, rfl⟩, rfl⟩, M0, ⟨φ0, x0, hφ0, rfl⟩, rfl⟩
  refine ⟨![φ0, φ1, φ2], ![x0, x1, x2], fun c hc => ?_, ?_⟩
  · fin_cases c
    · exact hφ0 hc
    · exact hφ1 hc
    · exact hφ2 hc
  · change kr (resetV 2 φ2 x2) 1 * kr (resetV 1 φ1 x1) 1 * kr (resetV 0 φ0 x0) 1 = _
    rw [kr_mul, kr_mul, Matrix.mul_one, Matrix.mul_one]
    rfl

/-- **The transversal `CNOT` with one faulty qubit pair**: the fault before the ideal transversal
`CNOT`. -/
theorem cx_chunk_fault_right {c g : Fin 3} (h : c ≠ g) (Z : ℕ → Matrix Reg Reg ℂ) {t0 : ℕ}
    (ht0 : t0 < 7) (hZ : ∀ t < 7, t ≠ t0 → Z t = cxOp c g (fin7 t))
    (h0 : Z t0 ∈ faultSet ((({(c, fin7 t0), (g, fin7 t0)} : Finset (Fin 3 × Fin 7))).disjSum ∅)) :
    ∃ N : Matrix V V ℂ, ManyBody.IsSupportedOn N {(c, fin7 t0), (g, fin7 t0)} ∧
      prodUpTo Z 7 = kr (cnotMat c g * N) 1 := by
  obtain ⟨B, hB⟩ := h0
  simp only at hB
  rw [piKron_disjSum_empty] at hB
  set Xv := piKronecker fun q => if q ∈ ({(c, fin7 t0), (g, fin7 t0)} : Finset (Fin 3 × Fin 7)) then
    B (Sum.inl q) else 1
  have hXv : ManyBody.IsSupportedOn Xv {(c, fin7 t0), (g, fin7 t0)} :=
      (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
          ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  set N := cx1 c g (fin7 t0) * Xv
  have hN : ManyBody.IsSupportedOn N {(c, fin7 t0), (g, fin7 t0)} := (isSupportedOn_cx1 _).mul hXv
  refine ⟨N, hN, ?_⟩
  set U : ℕ → Matrix Reg Reg ℂ := fun t => if t < 7 then cxOp c g (fin7 t) else 1
  have hZU : ∀ t < 7, Z t = Function.update U t0 (U t0 * kr N 1) t := by
    intro t ht
    by_cases htt : t = t0
    · subst htt
      rw [Function.update_self, ← hB]
      simp only [U, ite_eq_left ht, cxOp, kr_mul, Matrix.mul_one, N, ← Matrix.mul_assoc,
        cx1_mul_self h, Matrix.one_mul]
    · rw [Function.update_of_ne htt, hZ t ht htt]
      simp [U, ht]
  rw [prodUpTo_congr hZU, prodUpTo_update_mul_right U t0 (kr N 1) (fun t htt => ?_) 7,
    ite_eq_left ht0,
    prodUpTo_congr (fun t ht => show U t = cxOp c g (fin7 t) by simp [U, ht]),
    cx_chunk_ideal h _ (fun _ _ => rfl), kr_mul, Matrix.mul_one]
  by_cases ht : t < 7
  · simp only [U, ite_eq_left ht, cxOp, kr_mul, Matrix.mul_one]
    refine congrArg (kr · 1) ?_
    refine hN.commute_of_disjoint (isSupportedOn_cx1 (fin7 t)) ?_
    have hne := fin7_ne ht0 ht (Ne.symm htt)
    simp [Finset.disjoint_left, hne]
  · simp [U, ht]

theorem colQ_sub_01 (q : Fin 7) : ({(0, q), (1, q)} : Finset (Fin 3 × Fin 7)) ⊆ colQ q := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [colQ]

theorem colQ_sub_02 (q : Fin 7) : ({(0, q), (2, q)} : Finset (Fin 3 × Fin 7)) ⊆ colQ q := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [colQ]

/-- **A fault between the two transversal `CNOT`s** moves before the first one, on the column of
its qubit pair. -/
theorem mul_cnotMat01_eq {N : Matrix V V ℂ} {t0 : ℕ} (ht0 : t0 < 7)
    (hN : ManyBody.IsSupportedOn N {(0, fin7 t0), (2, fin7 t0)}) :
    ∃ N' : Matrix V V ℂ, ManyBody.IsSupportedOn N' (colQ (fin7 t0)) ∧
      N * cnotMat 0 1 = cnotMat 0 1 * N' := by
  set U : ℕ → Matrix V V ℂ := fun t => if t < 7 then cx1 0 1 (fin7 t) else 1
  have hU : cnotMat 0 1 = prodUpTo U 7 := by
    rw [← prodUpTo_cx1 (by decide : (0 : Fin 3) ≠ 1)]
    exact prodUpTo_congr fun t ht => by simp [U, ht]
  have hUq : U t0 = cx1 0 1 (fin7 t0) := by simp [U, ht0]
  set N' := U t0 * N * U t0 with hN'def
  have hN' : ManyBody.IsSupportedOn N' (colQ (fin7 t0)) := by
    rw [hN'def, hUq]
    exact (((isSupportedOn_cx1 _).mono (colQ_sub_01 _)).mul (hN.mono (colQ_sub_02 _))).mul
      ((isSupportedOn_cx1 _).mono (colQ_sub_01 _))
  refine ⟨N', hN', ?_⟩
  have hcomm : ∀ (M : Matrix V V ℂ), ManyBody.IsSupportedOn M (colQ (fin7 t0)) →
      ∀ t, t ≠ t0 → M * U t = U t * M := by
    intro M hM t ht
    by_cases ht7 : t < 7
    · simp only [U, ite_eq_left ht7]
      refine hM.commute_of_disjoint (isSupportedOn_cx1 _) ?_
      have hne := fin7_ne ht0 ht7 (Ne.symm ht)
      simp [Finset.disjoint_left, colQ, hne]
    · simp [U, ht7]
  have hL := prodUpTo_update_mul U t0 N (hcomm N (hN.mono (colQ_sub_02 _))) 7
  have hR := prodUpTo_update_mul_right U t0 N' (hcomm N' hN') 7
  rw [ite_eq_left ht0] at hL hR
  have e : U t0 * N' = N * U t0 := by
    simp only [N', ← Matrix.mul_assoc, hUq, cx1_mul_self (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_mul]
  rw [hU, ← hL, ← hR, e]

/-- **The two transversal `CNOT`s with at most one fault**: the ideal `CNOT`s after an operator on
one column of the blocks (the identity without fault). -/
theorem x_stage {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) :
    ∃ N : Matrix V V ℂ, ((∀ l, 3 ≤ l → l < 17 → l ∉ F) → N = 1) ∧
      (N = 1 ∨ ∃ q, ManyBody.IsSupportedOn N (colQ q) ∧ ∃ l ∈ F, 3 ≤ l ∧ l < 17) ∧
      prodUpTo (fun t => Y (10 + t)) 7 * prodUpTo (fun t => Y (3 + t)) 7 =
        kr (cnotMat 0 2 * cnotMat 0 1 * N) 1 := by
  have hB : ∀ t < 7, 3 + t ∉ F → Y (3 + t) = cxOp 0 1 (fin7 t) := fun t ht h => by
    have h' := vLocSet_ideal (hY (3 + t) (by omega)) h
    rw [vGate_cxB ht] at h'
    exact eq_of_mem_range_unitFam h'
  have hC : ∀ t < 7, 10 + t ∉ F → Y (10 + t) = cxOp 0 2 (fin7 t) := fun t ht h => by
    have h' := vLocSet_ideal (hY (10 + t) (by omega)) h
    rw [vGate_cxC ht] at h'
    exact eq_of_mem_range_unitFam h'
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  by_cases hfB : ∃ t0 < 7, 3 + t0 ∈ F
  · obtain ⟨t0, ht0, hF0⟩ := hfB
    have hFt := vLocSet_fault (hY (3 + t0) (by omega)) hF0
    rw [vSupp_cxB ht0] at hFt
    obtain ⟨N, hN, he⟩ := cx_chunk_fault_right (by decide : (0 : Fin 3) ≠ 1) (fun t => Y (3 + t))
      ht0 (fun t ht htt => hB t ht (fun h => htt (by have := hone _ _ h hF0; omega))) hFt
    refine ⟨N, fun h => absurd hF0 (h _ (by omega) (by omega)),
      Or.inr ⟨_, hN.mono (colQ_sub_01 _), _, hF0, by omega, by omega⟩, ?_⟩
    rw [he, cx_chunk_ideal (by decide : (0 : Fin 3) ≠ 2) _ (fun t ht => hC t ht (fun h => by
      have := hone _ _ h hF0; omega)), kr_mul, Matrix.mul_one, Matrix.mul_assoc]
  by_cases hfC : ∃ t0 < 7, 10 + t0 ∈ F
  · obtain ⟨t0, ht0, hF0⟩ := hfC
    have hFt := vLocSet_fault (hY (10 + t0) (by omega)) hF0
    rw [vSupp_cxC ht0] at hFt
    obtain ⟨N, hN, he⟩ := cx_chunk_fault_right (by decide : (0 : Fin 3) ≠ 2) (fun t => Y (10 + t))
      ht0 (fun t ht htt => hC t ht (fun h => htt (by have := hone _ _ h hF0; omega))) hFt
    obtain ⟨N', hN', he'⟩ := mul_cnotMat01_eq ht0 hN
    refine ⟨N', fun h => absurd hF0 (h _ (by omega) (by omega)),
      Or.inr ⟨_, hN', _, hF0, by omega, by omega⟩, ?_⟩
    rw [he, cx_chunk_ideal (by decide : (0 : Fin 3) ≠ 1) _ (fun t ht => hB t ht (fun h => by
      have := hone _ _ h hF0; omega)), kr_mul, Matrix.mul_one, Matrix.mul_assoc, he',
      Matrix.mul_assoc]
  push Not at hfB hfC
  refine ⟨1, fun _ => rfl, Or.inl rfl, ?_⟩
  rw [cx_chunk_ideal (by decide : (0 : Fin 3) ≠ 2) _ (fun t ht => hC t ht (hfC t ht)),
    cx_chunk_ideal (by decide : (0 : Fin 3) ≠ 1) _ (fun t ht => hB t ht (hfB t ht)), kr_mul,
    Matrix.mul_one, Matrix.mul_one]

/-! ### The columns of the kept block -/

/-- **Membership through a linear map**: if `x` is a combination of elements of `S` mapped into `T`,
its image lies in `T`. -/
theorem mem_of_span_of_linear {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M → N) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (c : ℂ) a, f (c • a) = c • f a) {S : Set M} {T : Submodule ℂ N} {x : M}
    (hx : x ∈ Submodule.span ℂ S) (h : ∀ s ∈ S, f s ∈ T) : f x ∈ T := by
  let g : M →ₗ[ℂ] N := ⟨⟨f, hadd⟩, hsmul⟩
  have hm := Submodule.mem_map_of_mem (f := g) hx
  rw [Submodule.map_span] at hm
  exact (Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)) hm

theorem vec_two (u : Fin 7 → F2) : u + u = 0 := vec_add_self u

theorem add_add_add_self (b c u : Fin 7 → F2) : (b + u) + (c + u) = b + c := by
  rw [add_add_add_comm, vec_two, add_zero]

/-- The column of the kept block after the preparations in `φ` and the comparisons with the records
`b`, `c`. -/
def Tf (φ : Fin 3 → (Fin 7 → F2) → ℂ) (b c : Fin 7 → F2) : (Fin 7 → F2) → ℂ :=
  fun d => φ 0 d * φ 1 (b + d) * φ 2 (c + d)

theorem isSx_of_zeta0_ne {d : Fin 7 → F2} (h : zeta0 d ≠ 0) : IsSx d := by
  obtain ⟨κ, -, hκ⟩ := zeta0_eq
  rw [hκ] at h
  by_contra hd
  exact h (by simp [sxInd, hd])

theorem zeta0_add_isSx {c : Fin 7 → F2} (hc : IsSx c) (v : Fin 7 → F2) :
    zeta0 (v + c) = zeta0 v := by
  obtain ⟨κ, -, hκ⟩ := zeta0_eq
  rw [hκ]
  simp only [Pi.smul_apply, sxInd]
  by_cases hv : IsSx v
  · rw [ite_eq_left (isSx_add hv hc), ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv (by
      have := isSx_add h hc
      rwa [add_assoc, vec_two, add_zero] at this))]

/-- The preparations are ideal except on one block, or carry single-qubit errors on one column. -/
def GoodXP (φ : Fin 3 → (Fin 7 → F2) → ℂ) : Prop :=
  (∃ c : Fin 3, ∀ c', c' ≠ c → φ c' = zeta0) ∨
    ∃ (q : Fin 7) (e : Fin 3 → Matrix F2 F2 ℂ), φ = fun c => actQ q (e c) zeta0

/-- **Cases (a)–(c)**: one faulty preparation leaves the kept block in `C_X` after the corrections.
-/
theorem col_supp_of_prep {φ : Fin 3 → (Fin 7 → F2) → ℂ} {c0 : Fin 3}
    (hφ : ∀ c', c' ≠ c0 → φ c' = zeta0) (b c d : Fin 7 → F2)
    (hd : Tf φ b c (d + gfun b c) ≠ 0) : IsSx d := by
  simp only [Tf] at hd
  have h0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have h2 := right_ne_zero_of_mul hd
  fin_cases c0
  · rw [hφ 1 (by decide)] at h1
    rw [hφ 2 (by decide)] at h2
    have hb := isSx_of_zeta0_ne h1
    have hc := isSx_of_zeta0_ne h2
    have hbc : IsSx (b + c) := by
      have := isSx_add hb hc
      rwa [add_add_add_self] at this
    have hg : gfun b c = sxDec b := by rw [gfun, ite_eq_left hbc]
    have := isSx_add hb (isSx_add_sxDec b)
    convert this using 1
    rw [hg]
    funext i
    simp only [Pi.add_apply]
    have h2' : (2 : F2) = 0 := rfl
    linear_combination (-(b i + sxDec b i)) * h2'
  · rw [hφ 0 (by decide)] at h0
    rw [hφ 2 (by decide)] at h2
    have hd' := isSx_of_zeta0_ne h0
    have hc := isSx_of_add hd' (by rw [add_comm]; exact isSx_of_zeta0_ne h2)
    rw [gfun_of_isSx_right hc, add_zero] at hd'
    exact hd'
  · rw [hφ 0 (by decide)] at h0
    rw [hφ 1 (by decide)] at h1
    have hd' := isSx_of_zeta0_ne h0
    have hb := isSx_of_add hd' (by rw [add_comm]; exact isSx_of_zeta0_ne h1)
    rw [gfun_of_isSx_left hb, add_zero] at hd'
    exact hd'

/-- A word in `C_X` or in `C_X + e_q`. -/
def NearS (q : Fin 7) (v : Fin 7 → F2) : Prop := IsSx v ∨ IsSx (v + e1 q)

theorem nearS_add {q : Fin 7} {u v : Fin 7 → F2} (hu : NearS q u) (hv : NearS q v) :
    NearS q (u + v) := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (isSx_add hu hv)
  · exact Or.inr (by have := isSx_add hu hv; rwa [← add_assoc] at this)
  · exact Or.inr (by have := isSx_add hu hv; rwa [add_right_comm] at this)
  · exact Or.inl (by have := isSx_add hu hv; rwa [add_add_add_self] at this)

theorem nearS_of_actQ {q : Fin 7} {e : Matrix F2 F2 ℂ} {v : Fin 7 → F2}
    (h : actQ q e zeta0 v ≠ 0) : NearS q v := by
  simp only [actQ] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs := isSx_of_zeta0_ne (right_ne_zero_of_mul hz)
  rcases f2_eq_or' z (v q) with rfl | rfl
  · exact Or.inl (by rwa [update_self'] at hs)
  · exact Or.inr (by rwa [update_self_add_e1] at hs)

theorem actQ_zeta0_add {q : Fin 7} (e : Matrix F2 F2 ℂ) {c : Fin 7 → F2} (hc : IsSx c)
    (hcq : c q = 0) (v : Fin 7 → F2) : actQ q e zeta0 (v + c) = actQ q e zeta0 v := by
  simp only [actQ]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hu : Function.update (v + c) q z = Function.update v q z + c := by
    funext i
    by_cases hi : i = q
    · subst hi
      simp [hcq]
    · simp [Function.update_of_ne hi]
  rw [hu, zeta0_add_isSx hc, Pi.add_apply, hcq, add_zero]

theorem gfun_near {q : Fin 7} {b c : Fin 7 → F2} (hb : NearS q b) :
    gfun b c = 0 ∨ gfun b c = e1 q := by
  unfold gfun
  split_ifs
  · rcases hb with hb | hb
    · exact Or.inl (sxDec_of_isSx hb)
    · right
      have := sxDec_of_isSx_add_e1 hb q
      rwa [add_assoc, vec_two, add_zero] at this
  · exact Or.inl rfl

/-- **Case (d)**: single-qubit errors on one column of the three blocks leave a single-qubit error
on the kept block after the corrections. -/
theorem col_mem_of_actQ (q : Fin 7) (e : Fin 3 → Matrix F2 F2 ℂ) (b c : Fin 7 → F2) :
    (fun d => Tf (fun c' => actQ q (e c') zeta0) b c (d + gfun b c)) ∈ sxV1 := by
  have hsupp : ∀ d, Tf (fun c' => actQ q (e c') zeta0) b c (d + gfun b c) ≠ 0 →
      IsSx d ∨ IsSx (d + e1 q) := by
    intro d hd
    simp only [Tf] at hd
    have h0 := nearS_of_actQ (left_ne_zero_of_mul (left_ne_zero_of_mul hd))
    have h1 := nearS_of_actQ (right_ne_zero_of_mul (left_ne_zero_of_mul hd))
    have hb : NearS q b := by
      have := nearS_add h1 h0
      rwa [add_assoc, vec_two, add_zero] at this
    have hg : NearS q (gfun b c) := by
      rcases gfun_near (c := c) hb with h | h
      · exact Or.inl (h ▸ isSx_zero)
      · exact Or.inr (by rw [h, vec_two]; exact isSx_zero)
    have := nearS_add h0 hg
    rwa [add_assoc, vec_two, add_zero] at this
  have hinv : ∀ d c', IsSx c' → c' q = 0 →
      Tf (fun c' => actQ q (e c') zeta0) b c (d + c' + gfun b c) =
        Tf (fun c' => actQ q (e c') zeta0) b c (d + gfun b c) := by
    intro d c' hc' hcq
    simp only [Tf]
    rw [show d + c' + gfun b c = d + gfun b c + c' by abel,
      show b + (d + gfun b c + c') = b + (d + gfun b c) + c' by abel,
      show c + (d + gfun b c + c') = c + (d + gfun b c) + c' by abel,
      actQ_zeta0_add _ hc' hcq, actQ_zeta0_add _ hc' hcq, actQ_zeta0_add _ hc' hcq]
  obtain ⟨E, hE⟩ := eq_actQ_of_invariant q
    (fun d => Tf (fun c' => actQ q (e c') zeta0) b c (d + gfun b c)) hsupp hinv
  rw [hE]
  exact actQ_mem_sxV1 _ _

theorem col_mem_of_good {φ : Fin 3 → (Fin 7 → F2) → ℂ} (hφ : GoodXP φ) (b c : Fin 7 → F2) :
    (fun d => Tf φ b c (d + gfun b c)) ∈ sxV1 := by
  rcases hφ with ⟨c0, hc0⟩ | ⟨q, e, rfl⟩
  · exact mem_sxV1_of_supp fun d hd => col_supp_of_prep hc0 b c d hd
  · exact col_mem_of_actQ q e b c

/-- **No fault**: the kept block is `|0̄⟩`. -/
theorem col_mem_ideal (b c : Fin 7 → F2) :
    (fun d => Tf (fun _ => zeta0) b c (d + gfun b c)) ∈ Submodule.span ℂ {sxInd} := by
  obtain ⟨κ, -, hκ⟩ := zeta0_eq
  by_cases h : IsSx b ∧ IsSx c
  · have e : (fun d => Tf (fun _ => zeta0) b c (d + gfun b c)) = (κ * κ * κ) • sxInd := by
      funext d
      simp only [Tf, gfun_of_isSx_left h.1, add_zero]
      rw [add_comm b, add_comm c, zeta0_add_isSx h.1, zeta0_add_isSx h.2, hκ]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hd : IsSx d <;> simp [sxInd, hd]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · convert Submodule.zero_mem _
    rename_i d
    by_contra hd
    simp only [Tf, Pi.zero_apply] at hd
    have h0 := isSx_of_zeta0_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hd))
    have h1 := isSx_of_zeta0_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hd))
    have h2 := isSx_of_zeta0_ne (right_ne_zero_of_mul hd)
    exact h ⟨isSx_of_add h0 (by rwa [add_comm] at h1), isSx_of_add h0 (by rwa [add_comm] at h2)⟩

/-! ### The preparations and `CNOT`s combined -/

theorem kr_add_left (A A' : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr (A + A') B = kr A B + kr A' B := by
  ext σ τ
  simp only [kr_apply, Matrix.add_apply, add_mul]

theorem kr_smul_left (c : ℂ) (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    kr (c • A) B = c • kr A B := by
  ext σ τ
  simp only [kr_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- **The preparations and the transversal `CNOT`s with at most one fault**: combinations of the
ideal `CNOT`s after preparations in good states (ideal without fault). -/
theorem xp_stage_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) :
    prodUpTo (fun t => Y (10 + t)) 7 * (prodUpTo (fun t => Y (3 + t)) 7 * (Y 2 * Y 1 * Y 0)) ∈
      Submodule.span ℂ {M | ∃ φ x, GoodXP φ ∧ ((∀ l < 17, l ∉ F) → φ = fun _ => zeta0) ∧
        M = kr (XP φ x) 1} := by
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  obtain ⟨N, -, hN, hX⟩ := x_stage hF1 hY
  rw [← Matrix.mul_assoc, hX]
  refine mem_of_span_of_linear (fun M => kr (cnotMat 0 2 * cnotMat 0 1 * N) 1 * M)
    (fun a b => Matrix.mul_add _ _ _) (fun c a => Matrix.mul_smul _ _ _) (prep_stage_mem hY) ?_
  rintro _ ⟨φ, x, hφ, rfl⟩
  rcases hN with rfl | ⟨q, hq, l, hl, hl3, hl17⟩
  · refine Submodule.subset_span ⟨φ, x, ?_, ?_, ?_⟩
    · by_cases hex : ∃ c : Fin 3, c.val ∈ F
      · obtain ⟨c, hc⟩ := hex
        exact Or.inl ⟨c, fun c' hc' => hφ c' (fun h => hc' (Fin.ext (hone _ _ h hc)))⟩
      · push Not at hex
        exact Or.inl ⟨0, fun c' _ => hφ c' (hex c')⟩
    · intro h
      funext c
      exact hφ c (h c.val (by omega))
    · simp only [kr_mul, Matrix.mul_one]
      rfl
  · have hφ' : φ = fun _ => zeta0 := funext fun c => hφ c (fun h => by
      have := hone _ _ h hl
      omega)
    subst hφ'
    simp only [kr_mul, Matrix.mul_one, Matrix.mul_assoc]
    refine mem_of_span_of_linear (x := N)
      (fun A => kr (cnotMat 0 2 * (cnotMat 0 1 * (A * R3 (fun _ => zeta0) x))) 1)
      (fun a b => by simp only [Matrix.add_mul, Matrix.mul_add, kr_add_left])
      (fun c a => by simp only [Matrix.smul_mul, Matrix.mul_smul, kr_smul_left])
      (mem_span_piKron_of_isSupportedOn hq) ?_
    rintro _ ⟨B, rfl⟩
    refine Submodule.subset_span ⟨_, x, Or.inr ⟨q, fun c => B (c, q), rfl⟩,
      fun h => absurd hl (h l (by omega)), ?_⟩
    simp only
    rw [piKron_colQ_mul_R3, XP, Matrix.mul_assoc]

/-! ### The measurements and the corrections -/

/-- The outcome recorded for the qubit `q`. -/
def mmOf (m : ℕ → F2) (q : Fin 3 × Fin 7) : F2 := m (idxV q)

/-- The measured qubits, but the hole `t0`. -/
def Tm (t0 : Option ℕ) : Finset (Fin 3 × Fin 7) :=
  univ.filter fun q => idxV q < 14 ∧ some (idxV q) ≠ t0

/-- The writes of the records, but the hole `t0`. -/
noncomputable def Bm (t0 : Option ℕ) (m : ℕ → F2) (ro : ℕ → Fin 7 → F2) : Matrix Rg Rg ℂ :=
  piKronecker fun q => if some (idxR q) = t0 then 1 else wrF (m (idxR q)) (ro (idxR q) q.2.2)

theorem m_stage (Z : ℕ → Matrix Reg Reg ℂ) (m : ℕ → F2) (ro : ℕ → Fin 7 → F2) (t0 : Option ℕ)
    (hZt : ∀ t < 14, Z t = if some t = t0 then 1 else zmeasOp t (m t) (ro t)) :
    prodUpTo Z 14 = kr (projT (Tm t0) (mmOf m)) (Bm t0 m ro) := by
  rw [meas_chunk Z (fun t => if some t = t0 then 1 else hZ (m t))
    (fun t q => if some t = t0 then 1 else wrF (m t) (ro t q.2.2)) (fun t ht => ?_)]
  · refine congrArg₂ kr ?_ rfl
    · rw [projT]
      refine congrArg piKronecker ?_
      funext q
      by_cases h : idxV q < 14
      · by_cases h' : some (idxV q) = t0
        · simp [Tm, h, h']
        · simp [Tm, h, h', mmOf]
      · simp [Tm, h]
  · rw [hZt t ht]
    by_cases h : some t = t0
    · have e1 : Function.update (fun _ : Fin 3 × Fin 7 => (1 : Matrix F2 F2 ℂ)) (sV t) 1 =
          fun _ => 1 := Function.update_eq_self _ _
      simp only [h, ite_true, ite_self, e1, piKronecker_one, kr_one]
    · simp only [h, ite_false, zmeasOp]

theorem isSupportedOn_zmeasOp (t : ℕ) (m : F2) (r : Fin 7 → F2) :
    ManyBody.IsSupportedOn (zmeasOp t m r) (({sV t} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => idxR q = t)) := by
  refine kr_isSupportedOn ?_ ?_
  · rw [piKron_update_eq_ite]
    exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  · have e : (piKronecker fun q : RIdx => if idxR q = t then wrF m (r q.2.2) else 1) =
        piKronecker fun q => if q ∈ univ.filter (fun q : RIdx => idxR q = t) then
          wrF m (r q.2.2) else 1 := by
      congr 1
      funext q
      simp
    rw [e]
    exact ManyBody.piKronecker_mem_supportedOperators
      (D := univ.filter fun q : RIdx => idxR q = t) fun _ hi ↦ ite_eq_right hi

theorem isSupportedOn_of_mem_faultSet {M : Matrix Reg Reg ℂ} {T : Finset ECQ}
    (h : M ∈ faultSet T) : ManyBody.IsSupportedOn M T := by
  obtain ⟨B, rfl⟩ := h
  exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
      ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)

theorem sV_injective {t t' : ℕ} (ht : t < 14) (ht' : t' < 14) (h : sV t = sV t') : t = t' := by
  have := (sV_eq_iff ht (sV t')).1 h
  have h2 := (sV_eq_iff ht' (sV t')).1 rfl
  omega

/-- **The measurements with at most one fault.** -/
theorem m_stage_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) :
    ∃ (t0 : Option ℕ) (m : ℕ → F2) (ro : ℕ → Fin 7 → F2) (W : Matrix Reg Reg ℂ),
      prodUpTo (fun t => Y (17 + t)) 14 = W * kr (projT (Tm t0) (mmOf m)) (Bm t0 m ro) ∧
      ((t0 = none ∧ W = 1 ∧ ∀ t < 14, 17 + t ∉ F) ∨
        ∃ t, t0 = some t ∧ t < 14 ∧ 17 + t ∈ F ∧ W = Y (17 + t)) := by
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  have hlab : ∀ t, ∃ p : F2 × (Fin 7 → F2), t < 14 → 17 + t ∉ F →
      Y (17 + t) = zmeasOp t p.1 p.2 := by
    intro t
    by_cases ht : t < 14 ∧ 17 + t ∉ F
    · have h := vLocSet_ideal (hY (17 + t) (by omega)) ht.2
      rw [vGate_meas ht.1] at h
      obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ _ => hp.symm⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose P hP using hlab
  set m : ℕ → F2 := fun t => (P t).1
  set ro : ℕ → Fin 7 → F2 := fun t => (P t).2
  by_cases hf : ∃ t0 < 14, 17 + t0 ∈ F
  · obtain ⟨t0, ht0, hF0⟩ := hf
    set Z : ℕ → Matrix Reg Reg ℂ := fun t => if t < 14 then Y (17 + t) else 1
    have hsupp0 : ManyBody.IsSupportedOn (Y (17 + t0)) (vSupp (17 + t0)) :=
      isSupportedOn_of_mem_faultSet (vLocSet_fault (hY _ (by omega)) hF0)
    rw [vSupp_meas ht0] at hsupp0
    have hcomm : ∀ t, t ≠ t0 → Z t0 * Z t = Z t * Z t0 := by
      intro t ht
      by_cases ht14 : t < 14
      · simp only [Z, ite_eq_left ht14, ite_eq_left ht0]
        rw [hP t ht14 (fun h => ht (by have := hone _ _ h hF0; omega))]
        refine hsupp0.commute_of_disjoint (isSupportedOn_zmeasOp _ _ _) ?_
        rw [Finset.disjoint_left]
        rintro (s | q) h1 h2
        · simp only [Finset.inl_mem_disjSum, Finset.mem_singleton] at h1 h2
          exact ht (sV_injective ht14 ht0 (h2.symm.trans h1))
        · simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact ht (h2.symm.trans h1)
      · simp [Z, ht14]
    have h1 := prodUpTo_eq_mul_hole Z t0 hcomm 14
    rw [ite_eq_left ht0] at h1
    refine ⟨some t0, m, ro, Y (17 + t0), ?_, Or.inr ⟨t0, rfl, ht0, hF0, rfl⟩⟩
    rw [prodUpTo_congr (fun t ht => show Y (17 + t) = Z t by simp [Z, ht]), h1,
      m_stage _ m ro (some t0) fun t ht => ?_]
    · simp only [Z, ite_eq_left ht0]
    by_cases htt : t = t0
    · subst htt
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne htt, ite_eq_right (fun h => htt (Option.some_injective _ h))]
      simp only [Z, ite_eq_left ht]
      exact hP t ht (fun h => htt (by have := hone _ _ h hF0; omega))
  · push Not at hf
    refine ⟨none, m, ro, 1, ?_, Or.inl ⟨rfl, rfl, hf⟩⟩
    rw [Matrix.one_mul]
    exact m_stage _ m ro none fun t ht => by
      rw [ite_eq_right (Option.some_ne_none t)]
      exact hP t ht (hf t ht)

theorem prodUpTo_xw (w : ℕ → Fin 7 → F2) :
    ∀ n, prodUpTo (fun t => xw (w t)) n = xw (∑ t ∈ range n, w t)
  | 0 => by rw [prodUpTo_zero, Finset.sum_range_zero, xw_zero]
  | n + 1 => by
    rw [prodUpTo_succ, prodUpTo_xw w n, xw_mul_xw, Finset.sum_range_succ, add_comm]

theorem sum_single_fin7 (f : ℕ → F2) (i : Fin 7) :
    (∑ t ∈ range 7, Pi.single (fin7 t) (f t) : Fin 7 → F2) i = f i.val := by
  rw [Finset.sum_apply, Finset.sum_eq_single i.val]
  · have : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
    rw [this, Pi.single_eq_same]
  · intro t ht hne
    have ht7 := Finset.mem_range.1 ht
    have : fin7 t ≠ i := fun h => hne (by rw [← h, fin7_val_of_lt ht7])
    rw [Pi.single_eq_of_ne' this]
  · intro h
    exact absurd (Finset.mem_range.2 i.isLt) h

/-- **The corrections** with the holes `H` (the identity at the locations of `H`). -/
theorem k_stage (Z : ℕ → Matrix Reg Reg ℂ) (H : Finset ℕ)
    (hZ : ∀ t < 7, Z t = if t ∈ H then 1 else vcorrOp (fin7 t)) :
    prodUpTo Z 7 = ctrl fun ρ => lift0 (xw (gvec (univ.filter fun i : Fin 7 => i.val ∉ H) ρ)) := by
  have e : ∀ t < 7, Z t = ctrl fun ρ => lift0 (xw (Pi.single (fin7 t)
      (if t ∈ H then 0 else gbit ρ (fin7 t)))) := by
    intro t ht
    rw [hZ t ht]
    by_cases h : t ∈ H
    · simp only [ite_eq_left h, Pi.single_zero, xw_zero, lift0_one, ctrl_one]
    · simp only [ite_eq_right h, vcorrOp]
  rw [prodUpTo_congr e, prodUpTo_ctrl]
  refine congrArg ctrl ?_
  funext ρ
  rw [prodUpTo_lift0, prodUpTo_xw]
  congr 2
  funext i
  rw [sum_single_fin7]
  simp only [gvec, Finset.mem_filter, Finset.mem_univ, true_and]
  have : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  by_cases h : i.val ∈ H
  · rw [ite_eq_left h, ite_eq_right (fun h' => h' h)]
  · rw [ite_eq_right h, ite_eq_left h, this]

theorem isSupportedOn_xw_single (i : Fin 7) (b : F2) :
    ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) (xw (Pi.single i b)) {i} := by
  refine isSupportedOn_permM _ _ (fun τ q hq => ?_) (fun τ τ' h q hq => ?_)
  · have : q ≠ i := by simpa using hq
    simp [Pi.single_eq_of_ne this]
  · simp only [Pi.add_apply]
    rw [h q hq]

theorem isSupportedOn_vcorrOp (i : Fin 7) :
    ManyBody.IsSupportedOn (vcorrOp i) (({(0, i)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = i)) := by
  refine ctrl_isSupportedOn (fun ρ => lift0_isSupportedOn (isSupportedOn_xw_single _ _))
    (fun ρ ρ' h => ?_)
  have hB : rowB ρ i = rowB ρ' i := funext fun j => h (0, j, i) (by simp)
  have hC : rowC ρ i = rowC ρ' i := funext fun j => h (1, j, i) (by simp)
  simp only [gbit, hB, hC]

/-- **The corrections with at most one fault.** -/
theorem k_stage_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) :
    ∃ (H : Finset ℕ) (W : Matrix Reg Reg ℂ),
      prodUpTo (fun t => Y (31 + t)) 7 =
        W * ctrl (fun ρ => lift0 (xw (gvec (univ.filter fun i : Fin 7 => i.val ∉ H) ρ))) ∧
      ((H = ∅ ∧ W = 1 ∧ ∀ t < 7, 31 + t ∉ F) ∨
        ∃ t, H = {t} ∧ t < 7 ∧ 31 + t ∈ F ∧ W = Y (31 + t)) := by
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  have hid : ∀ t < 7, 31 + t ∉ F → Y (31 + t) = vcorrOp (fin7 t) := fun t ht h => by
    have h' := vLocSet_ideal (hY (31 + t) (by omega)) h
    rw [vGate_corr ht] at h'
    exact eq_of_mem_range_unitFam h'
  by_cases hf : ∃ t0 < 7, 31 + t0 ∈ F
  · obtain ⟨t0, ht0, hF0⟩ := hf
    set Z : ℕ → Matrix Reg Reg ℂ := fun t => if t < 7 then Y (31 + t) else 1
    have hsupp0 : ManyBody.IsSupportedOn (Y (31 + t0)) (vSupp (31 + t0)) :=
      isSupportedOn_of_mem_faultSet (vLocSet_fault (hY _ (by omega)) hF0)
    rw [vSupp_corr ht0] at hsupp0
    have hcomm : ∀ t, t ≠ t0 → Z t0 * Z t = Z t * Z t0 := by
      intro t ht
      by_cases ht7 : t < 7
      · simp only [Z, ite_eq_left ht7, ite_eq_left ht0]
        rw [hid t ht7 (fun h => ht (by have := hone _ _ h hF0; omega))]
        refine hsupp0.commute_of_disjoint (isSupportedOn_vcorrOp _) ?_
        have hne := fin7_ne ht0 ht7 (Ne.symm ht)
        rw [Finset.disjoint_left]
        rintro (s | q) h1 h2
        · simp only [Finset.inl_mem_disjSum, Finset.mem_singleton] at h1 h2
          exact hne (by rw [h1] at h2; exact (Prod.mk.inj h2).2)
        · simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      · simp [Z, ht7]
    have h1 := prodUpTo_eq_mul_hole Z t0 hcomm 7
    rw [ite_eq_left ht0] at h1
    refine ⟨{t0}, Y (31 + t0), ?_, Or.inr ⟨t0, rfl, ht0, hF0, rfl⟩⟩
    rw [prodUpTo_congr (fun t ht => show Y (31 + t) = Z t by simp [Z, ht]), h1,
      k_stage _ {t0} fun t ht => ?_]
    · simp only [Z, ite_eq_left ht0]
    by_cases htt : t = t0
    · subst htt
      rw [Function.update_self, ite_eq_left (Finset.mem_singleton_self t)]
    · rw [Function.update_of_ne htt, ite_eq_right (fun h => htt (Finset.mem_singleton.1 h))]
      simp only [Z, ite_eq_left ht]
      exact hid t ht (fun h => htt (by have := hone _ _ h hF0; omega))
  · push Not at hf
    refine ⟨∅, 1, ?_, Or.inl ⟨rfl, rfl, hf⟩⟩
    rw [Matrix.one_mul]
    exact k_stage _ ∅ fun t ht => by
      rw [ite_eq_right (Finset.notMem_empty t)]
      exact hid t ht (hf t ht)

/-! ### Slices of the stages -/

theorem rslR_ctrl_mul (r r' : Rg) (P : Rg → Matrix V V ℂ) (N : Matrix Reg Reg ℂ) :
    rslR r r' (ctrl P * N) = P r * rslR r r' N := by
  rw [rslR_mul, Finset.sum_eq_single r]
  · rw [rslR_ctrl, ite_eq_left rfl]
  · intro r'' _ h
    rw [rslR_ctrl, ite_eq_right (Ne.symm h), Matrix.zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem vsl_lift0_mul' (b c b' c' : Fin 7 → F2) (g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (W : Matrix V V ℂ) : vsl b c b' c' (lift0 g * W) = g * vsl b c b' c' W := by
  rw [vsl_lift0_mul, vsl_eq]

theorem idxR_zero (j i : Fin 7) : idxR (0, j, i) = j.val := by simp [idxR]

theorem idxR_one (j i : Fin 7) : idxR (1, j, i) = 7 + j.val := by simp [idxR]

theorem idxV_one (j : Fin 7) : idxV (1, j) = j.val := by simp [idxV]

theorem idxV_two (j : Fin 7) : idxV (2, j) = 7 + j.val := by simp [idxV]

theorem wrF_ne_zero {m r0 x y : F2} (h : wrF m r0 x y ≠ 0) : x = m ∧ y = r0 := by
  by_contra h'
  exact h (by simp only [wrF, Matrix.of_apply]; rw [ite_eq_right h'])

theorem Bm_ne_zero {t0 : Option ℕ} {m : ℕ → F2} {ro : ℕ → Fin 7 → F2} {r r' : Rg}
    (h : Bm t0 m ro r r' ≠ 0) (q : RIdx) (hq : some (idxR q) ≠ t0) : r q = m (idxR q) := by
  rw [Bm, piKronecker_apply] at h
  have h1 := (Finset.prod_ne_zero_iff.1 h) q (mem_univ q)
  rw [ite_eq_right hq] at h1
  exact (wrF_ne_zero h1).1

theorem passT_one {T : Finset (Fin 3 × Fin 7)} {mm : Fin 3 × Fin 7 → F2} {b c : Fin 7 → F2}
    (h : PassT T mm b c) (j : Fin 7) (hj : (1, j) ∈ T) : b j = mm (1, j) := h _ hj

theorem passT_two {T : Finset (Fin 3 × Fin 7)} {mm : Fin 3 × Fin 7 → F2} {b c : Fin 7 → F2}
    (h : PassT T mm b c) (j : Fin 7) (hj : (2, j) ∈ T) : c j = mm (2, j) := h _ hj

theorem mem_Tm_one (t0 : Option ℕ) (j : Fin 7) (h : some j.val ≠ t0) : (1, j) ∈ Tm t0 := by
  simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and, idxV_one]
  exact ⟨j.isLt.trans (by norm_num), h⟩

theorem mem_Tm_two (t0 : Option ℕ) (j : Fin 7) (h : some (7 + j.val) ≠ t0) :
    (2, j) ∈ Tm t0 := by
  simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and, idxV_two]
  exact ⟨by omega, h⟩

theorem colOp_mem_colSub_of_eq_zero {P : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    (s : ℂ) (f : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) (hs : s ≠ 0 → f ∈ P) :
    s • colOp f x ∈ colSub P := by
  by_cases h : s = 0
  · rw [h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (colOp_mem (hs h) x)

/-- **Slices without a fault after the `CNOT`s.** -/
theorem slice_caseA (P : Submodule ℂ ((Fin 7 → F2) → ℂ)) (m : ℕ → F2) (ro : ℕ → Fin 7 → F2)
    (φ : Fin 3 → (Fin 7 → F2) → ℂ) (x : Fin 3 → Fin 7 → F2)
    (hP : ∀ b c, (fun d => Tf φ b c (d + gfun b c)) ∈ P) (b c b' c' : Fin 7 → F2) (r r' : Rg) :
    vsl b c b' c' (rslR r r' (ctrl (fun ρ => lift0 (xw (gvec
      (univ.filter fun i : Fin 7 => i.val ∉ (∅ : Finset ℕ)) ρ))) *
      (1 * kr (projT (Tm none) (mmOf m)) (Bm none m ro) * kr (XP φ x) 1))) ∈ colSub P := by
  have hT0 : ∀ q ∈ Tm none, q.1 ≠ 0 := by
    intro q hq h0
    simp [Tm, idxV, h0] at hq
  rw [Matrix.one_mul, kr_mul, Matrix.mul_one, rslR_ctrl_mul_kr, vsl_smul, vsl_lift0_mul',
    vsl_projT_XP _ hT0, Matrix.mul_smul, xw_mul_colOp, smul_smul]
  refine colOp_mem_colSub_of_eq_zero _ _ _ fun hs => ?_
  have hB := left_ne_zero_of_mul hs
  have hT := right_ne_zero_of_mul hs
  rw [Ne, ite_eq_right_iff, not_forall] at hT
  obtain ⟨⟨hpass, -, -⟩, -⟩ := hT
  have hg : gvec (univ.filter fun i : Fin 7 => i.val ∉ (∅ : Finset ℕ)) r = gfun b c := by
    funext i
    have hrB : rowB r i = b := funext fun j => by
      rw [rowB, Bm_ne_zero hB _ (Option.some_ne_none _), idxR_zero,
        passT_one hpass j (mem_Tm_one _ j (Option.some_ne_none _))]
      rfl
    have hrC : rowC r i = c := funext fun j => by
      rw [rowC, Bm_ne_zero hB _ (Option.some_ne_none _), idxR_one,
        passT_two hpass j (mem_Tm_two _ j (Option.some_ne_none _))]
      simp [mmOf, idxV_two]
    simp [gvec, gbit, hrB, hrC]
  rw [hg]
  exact hP b c

/-! ### Slices of operators supported on few qubits -/

theorem rslR_isSupportedOn {M : Matrix Reg Reg ℂ} {SV : Finset (Fin 3 × Fin 7)}
    {SR : Finset RIdx} (hM : ManyBody.IsSupportedOn M (SV.disjSum SR)) (r r' : Rg) :
    ManyBody.IsSupportedOn (rslR r r' M) SV := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => hM.1 _ _ ⟨Sum.inl v, by simpa using hv, by simpa using hne⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  by_cases hr : ∀ q, q ∉ SR → r q = r' q
  · refine hM.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · rcases v with v | v
      · exact h1 v (by simpa using hv)
      · rfl
    · rcases v with v | v
      · exact h2 v (by simpa using hv)
      · rfl
    · rcases v with v | v
      · exact h3 v (by simpa using hv)
      · exact hr v (by simpa using hv)
    · rcases v with v | v
      · exact h4 v (by simpa using hv)
      · exact hr v (by simpa using hv)
  · push Not at hr
    obtain ⟨q, hq, hne⟩ := hr
    rw [rslR_apply, rslR_apply, hM.1 _ _ ⟨Sum.inr q, by simpa using hq, hne⟩,
      hM.1 _ _ ⟨Sum.inr q, by simpa using hq, hne⟩]

theorem rslR_eq_zero_of_ne {M : Matrix Reg Reg ℂ} {SV : Finset (Fin 3 × Fin 7)}
    {SR : Finset RIdx} (hM : ManyBody.IsSupportedOn M (SV.disjSum SR)) {r r' : Rg} {q : RIdx}
    (hq : q ∉ SR) (hne : r q ≠ r' q) : rslR r r' M = 0 := by
  ext v v'
  exact hM.1 _ _ ⟨Sum.inr q, by simpa using hq, hne⟩

theorem update_gl_anc {s : Fin 3 × Fin 7} (hs : s.1 ≠ 0) (d b c : Fin 7 → F2) (z : F2) :
    Function.update (gl d b c) s z =
      gl d (b1 (Function.update (gl 0 b c) s z)) (b2 (Function.update (gl 0 b c) s z)) := by
  rw [eq_gl_iff]
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · have : ((0 : Fin 3), j) ≠ s := fun h => hs (by rw [← h])
    simp [b0, Function.update_of_ne this]
  · simp only [b1, Function.update_apply]
    split_ifs <;> rfl
  · simp only [b2, Function.update_apply]
    split_ifs <;> rfl

/-- **An operator on one qubit of the copies**: a combination of slices at the updated records. -/
theorem vsl_mul_anc {s : Fin 3 × Fin 7} (hs : s.1 ≠ 0) {W : Matrix V V ℂ}
    (hW : ManyBody.IsSupportedOn W {s}) (N : Matrix V V ℂ) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (W * N) = ∑ z, W (gl 0 b c) (Function.update (gl 0 b c) s z) •
      vsl (b1 (Function.update (gl 0 b c) s z)) (b2 (Function.update (gl 0 b c) s z)) b' c' N := by
  ext d d'
  simp only [vsl, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, sum_eq_sum_update _ (gl d b c) s (fun u hu i hi => by
    by_contra hne
    exact hu (by rw [hW.apply_eq_zero (by simpa using hi) (Ne.symm hne), zero_mul]))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [update_gl_anc hs d b c z]
  congr 1
  rw [← update_gl_anc hs d b c z]
  refine hW.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · have : v = s := by simpa using hv
    subst this
    obtain ⟨s1, s2⟩ := v
    fin_cases s1
    · exact absurd rfl hs
    · rfl
    · rfl
  · have : v = s := by simpa using hv
    subst this
    simp
  · have : v ≠ s := by simpa using hv
    rw [Function.update_of_ne this, Function.update_of_ne this]
    simp

/-- The block-`0` part of an operator, at fixed records of the copies. -/
def blk0Op (W : Matrix V V ℂ) (b c : Fin 7 → F2) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun d d'' => W (gl d b c) (gl d'' b c)

theorem update_gl_zero (i : Fin 7) (d b c : Fin 7 → F2) (z : F2) :
    Function.update (gl d b c) (0, i) z = gl (Function.update d i z) b c := by
  funext ⟨c', j⟩
  by_cases h : (c', j) = (0, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · rw [Function.update_of_ne h]
    fin_cases c'
    · have hj : j ≠ i := fun h' => h (by rw [h']; rfl)
      simp [Function.update_of_ne hj]
    · rfl
    · rfl

theorem sum_V_blk0 (f : V → ℂ) (b c : Fin 7 → F2) (hf : ∀ v, f v ≠ 0 → b1 v = b ∧ b2 v = c) :
    ∑ v, f v = ∑ d, f (gl d b c) := by
  rw [sum_V]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single b, Finset.sum_eq_single c]
  · intro c' _ hc'
    by_contra h
    exact hc' (by simpa using (hf _ h).2)
  · intro h
    exact absurd (mem_univ _) h
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_contra h
    exact hb' (by simpa using (hf _ h).1)
  · intro h
    exact absurd (mem_univ _) h

/-- **An operator on one qubit of the kept block**, at fixed records of the copies. -/
theorem vsl_mul_blk0 {i : Fin 7} {W : Matrix V V ℂ} (hW : ManyBody.IsSupportedOn W {(0, i)})
    (N : Matrix V V ℂ) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (W * N) = blk0Op W b c * vsl b c b' c' N := by
  ext d d'
  rw [Matrix.mul_apply]
  simp only [blk0Op, vsl, Matrix.of_apply]
  rw [Matrix.mul_apply]
  refine sum_V_blk0 (fun v => W (gl d b c) v * N v (gl d' b' c')) b c fun v hv => ?_
  have hoff : ∀ q : Fin 3 × Fin 7, q.1 ≠ 0 → gl d b c q = v q := fun q hq => by
    by_contra hne
    exact hv (by rw [hW.apply_eq_zero (v := q) (by simpa using fun h => hq (by rw [h])) hne,
      zero_mul])
  exact ⟨funext fun j => (hoff (1, j) (by simp)).symm, funext fun j => (hoff (2, j) (by simp)).symm⟩

theorem isSupportedOn_blk0Op {i : Fin 7} {W : Matrix V V ℂ} (hW : ManyBody.IsSupportedOn W {(0, i)})
    (b c : Fin 7 → F2) : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) (blk0Op W b c) {i} := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · exact hW.1 _ _ ⟨(0, v), by simpa using hv, by simpa using hne⟩
  · refine hW.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · have : v = (0, i) := by simpa using hv
      subst this
      exact h1 i (by simp)
    · have : v = (0, i) := by simpa using hv
      subst this
      exact h2 i (by simp)
    · obtain ⟨c', j⟩ := v
      fin_cases c'
      · exact h3 j (by simpa using hv)
      · rfl
      · rfl
    · obtain ⟨c', j⟩ := v
      fin_cases c'
      · exact h4 j (by simpa using hv)
      · rfl
      · rfl

theorem actQ_smul (q : Fin 7) (e : Matrix F2 F2 ℂ) (k : ℂ) (φ : (Fin 7 → F2) → ℂ) :
    actQ q e (k • φ) = k • actQ q e φ := by
  funext d
  simp only [actQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **A single-qubit operator on the kept block acts on the columns.** -/
theorem mul_colOp_of_isSupportedOn {E : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {i : Fin 7}
    (hE : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) E {i}) :
    ∃ e : Matrix F2 F2 ℂ, ∀ f x, E * colOp f x = colOp (actQ i e f) x := by
  set e : Matrix F2 F2 ℂ := Matrix.of fun x y => E (Function.update 0 i x) (Function.update 0 i y)
  have hEq : E = piKronecker (Function.update (fun _ => 1) i e) := eq_piKron_update_of_isSupportedOn
      hE
  refine ⟨e, fun f x => ?_⟩
  ext d d'
  rw [Matrix.mul_apply, sum_eq_sum_update _ d i (fun u hu j hj => by
    by_contra hne
    exact hu (by rw [hE.apply_eq_zero (by simpa using hj) (Ne.symm hne), zero_mul]))]
  simp only [colOp, Matrix.of_apply, actQ]
  by_cases hd : d' = x
  · simp only [ite_eq_left hd]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hEq, piKronecker_update_apply, Finset.prod_eq_one (fun j hj => by
      rw [Function.update_of_ne (by simpa using hj)]
      simp), mul_one, Function.update_self]
  · simp [hd]

/-- Operators all of whose columns vanish off `C_X`. -/
theorem mem_colSub_of_supp {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (h : ∀ d x, M d x ≠ 0 → IsSx d) : M ∈ colSub sxV1 :=
  fun x => mem_sxV1_of_supp fun d hd => h d x hd

theorem Tf_const_eq {b c : Fin 7 → F2} (hb : IsSx b) (hc : IsSx c) :
    ∃ k : ℂ, Tf (fun _ => zeta0) b c = k • sxInd := by
  obtain ⟨κ, -, hκ⟩ := zeta0_eq
  refine ⟨κ * κ * κ, funext fun d => ?_⟩
  simp only [Tf]
  rw [add_comm b, add_comm c, zeta0_add_isSx hb, zeta0_add_isSx hc, hκ]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hd : IsSx d <;> simp [sxInd, hd]

theorem Tf_const_ne {b c d : Fin 7 → F2} (h : Tf (fun _ => zeta0) b c d ≠ 0) :
    IsSx d ∧ IsSx b ∧ IsSx c := by
  simp only [Tf] at h
  have h0 := isSx_of_zeta0_ne (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h1 := isSx_of_zeta0_ne (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h2 := isSx_of_zeta0_ne (right_ne_zero_of_mul h)
  exact ⟨h0, isSx_of_add h0 (by rwa [add_comm] at h1), isSx_of_add h0 (by rwa [add_comm] at h2)⟩

theorem Tm_ne_zero (t0 : Option ℕ) : ∀ q ∈ Tm t0, q.1 ≠ 0 := by
  rintro ⟨c, i⟩ hq h0
  simp only at h0
  subst h0
  have : idxV ((0 : Fin 3), i) = 14 := by simp [idxV]
  simp only [Tm, Finset.mem_filter, this] at hq
  omega

theorem sV_fst_ne_zero (t0 : ℕ) : (sV t0).1 ≠ 0 := by
  simp only [sV]
  split_ifs <;> decide

/-- **A fault on a measurement of a copy**: the other copy agrees with `C_X`, so no correction is
applied, and the kept block stays in `C_X`. -/
theorem slice_caseB {t0 : ℕ} (ht0 : t0 < 14) {W : Matrix Reg Reg ℂ}
    (hW : ManyBody.IsSupportedOn W (({sV t0} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => idxR q = t0)))
    (m : ℕ → F2) (ro : ℕ → Fin 7 → F2) (x : Fin 3 → Fin 7 → F2) (b c b' c' : Fin 7 → F2)
    (r r' : Rg) :
    vsl b c b' c' (rslR r r' (ctrl (fun ρ => lift0 (xw (gvec
      (univ.filter fun i : Fin 7 => i.val ∉ (∅ : Finset ℕ)) ρ))) *
      (W * kr (projT (Tm (some t0)) (mmOf m)) (Bm (some t0) m ro) *
        kr (XP (fun _ => zeta0) x) 1))) ∈ colSub sxV1 := by
  rw [rslR_ctrl_mul, Matrix.mul_assoc, kr_mul, Matrix.mul_one, rslR_mul, vsl_lift0_mul', vsl_sum]
  refine mem_colSub_of_supp fun d x' hne => ?_
  rw [xw_mul_apply, Matrix.sum_apply] at hne
  obtain ⟨r'', -, hr''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [rslR_kr, Matrix.mul_smul, vsl_smul,
    vsl_mul_anc (sV_fst_ne_zero t0) (rslR_isSupportedOn hW r r''), Matrix.smul_apply,
    Matrix.sum_apply] at hr''
  have hB := left_ne_zero_of_mul hr''
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hr'')
  rw [Matrix.smul_apply, vsl_projT_XP _ (Tm_ne_zero _), Matrix.smul_apply] at hz
  have hw := left_ne_zero_of_mul hz
  have hz2 := right_ne_zero_of_mul hz
  have hpass := left_ne_zero_of_mul hz2
  rw [Ne, ite_eq_right_iff, not_forall] at hpass
  obtain ⟨⟨hpass, -, -⟩, -⟩ := hpass
  have hcol := right_ne_zero_of_mul hz2
  simp only [colOp, Matrix.of_apply] at hcol
  rw [Ne, ite_eq_right_iff, not_forall] at hcol
  obtain ⟨-, hT⟩ := hcol
  obtain ⟨hd, hbz, hcz⟩ := Tf_const_ne hT
  set U := Function.update (gl 0 b c) (sV t0) z
  have hr : ∀ q : RIdx, idxR q ≠ t0 → r q = r'' q := fun q hq => by
    by_contra h
    apply hw
    rw [rslR_eq_zero_of_ne hW (q := q) (by simpa using hq) h]
    rfl
  have hr'' : ∀ q : RIdx, idxR q ≠ t0 → r'' q = m (idxR q) := fun q hq =>
    Bm_ne_zero hB q (fun h => hq (Option.some_injective _ h))
  have hg : gvec (univ.filter fun i : Fin 7 => i.val ∉ (∅ : Finset ℕ)) r = 0 := by
    funext i
    simp only [gvec, gbit, Pi.zero_apply]
    split_ifs
    · by_cases ht7 : t0 < 7
      · have hC : rowC r i = b2 U := funext fun j => by
          have hq : idxR (1, j, i) ≠ t0 := by rw [idxR_one]; omega
          rw [rowC, hr _ hq, hr'' _ hq, idxR_one,
            passT_two hpass j (mem_Tm_two _ j (fun h => by
              have := Option.some_injective _ h; omega))]
          simp [mmOf, idxV_two]
        rw [hC, gfun_of_isSx_right hcz]
        rfl
      · have hB' : rowB r i = b1 U := funext fun j => by
          have hq : idxR (0, j, i) ≠ t0 := by rw [idxR_zero]; omega
          rw [rowB, hr _ hq, hr'' _ hq, idxR_zero,
            passT_one hpass j (mem_Tm_one _ j (fun h => by
              have := Option.some_injective _ h; omega))]
          simp [mmOf, idxV_one]
        rw [hB', gfun_of_isSx_left hbz]
        rfl
    · rfl
  rwa [hg, add_zero] at hd

/-- **A fault on a correction of the kept block**: the records are consistent and in `C_X`, the
other corrections are trivial, and the faulty one is a single-qubit operator on `|0̄⟩`. -/
theorem slice_caseC {t0 : ℕ} {W : Matrix Reg Reg ℂ}
    (hW : ManyBody.IsSupportedOn W (({(0, fin7 t0)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = fin7 t0)))
    (m : ℕ → F2) (ro : ℕ → Fin 7 → F2) (x : Fin 3 → Fin 7 → F2) (b c b' c' : Fin 7 → F2)
    (r r' : Rg) :
    vsl b c b' c' (rslR r r' (W * ctrl (fun ρ => lift0 (xw (gvec
      (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) ρ))) *
      (1 * kr (projT (Tm none) (mmOf m)) (Bm none m ro) * kr (XP (fun _ => zeta0) x) 1))) ∈
      colSub sxV1 := by
  rw [Matrix.one_mul, kr_mul, Matrix.mul_one, Matrix.mul_assoc W, rslR_mul, vsl_sum]
  refine Submodule.sum_mem _ fun r'' _ => ?_
  rw [rslR_ctrl_mul_kr, Matrix.mul_smul, vsl_smul, vsl_mul_blk0 (rslR_isSupportedOn hW r r''),
    vsl_lift0_mul', vsl_projT_XP _ (Tm_ne_zero _), Matrix.mul_smul (xw _), xw_mul_colOp,
    Matrix.mul_smul, smul_smul]
  obtain ⟨e, he⟩ := mul_colOp_of_isSupportedOn
    (isSupportedOn_blk0Op (rslR_isSupportedOn hW r r'') b c)
  rw [he]
  refine colOp_mem_colSub_of_eq_zero _ _ _ fun hs => ?_
  have hB := left_ne_zero_of_mul hs
  have hT := right_ne_zero_of_mul hs
  rw [Ne, ite_eq_right_iff, not_forall] at hT
  obtain ⟨⟨hpass, -, -⟩, -⟩ := hT
  have hrB : ∀ i, rowB r'' i = b := fun i => funext fun j => by
    rw [rowB, Bm_ne_zero hB _ (Option.some_ne_none _), idxR_zero,
      passT_one hpass j (mem_Tm_one _ j (Option.some_ne_none _))]
    rfl
  by_cases hbc : IsSx b ∧ IsSx c
  · have hg : gvec (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) r'' = 0 := by
      funext i
      simp only [gvec, gbit, Pi.zero_apply]
      split_ifs
      · rw [hrB i, gfun_of_isSx_left hbc.1]
        rfl
      · rfl
    obtain ⟨k, hk⟩ := Tf_const_eq hbc.1 hbc.2
    have hf : (fun d => Tf (fun _ => zeta0) b c (d + gvec
        (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) r'')) = k • sxInd := by
      rw [hg, ← hk]
      simp only [add_zero]
    change actQ (fin7 t0) e (fun d => Tf (fun _ => zeta0) b c (d + gvec
        (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) r'')) ∈ sxV1
    rw [hf, actQ_smul]
    exact Submodule.smul_mem _ _ (actQ_mem_sxV1 _ _)
  · have h0 : (fun d => Tf (fun _ => zeta0) b c (d + gvec
        (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) r'')) = 0 := by
      funext d
      by_contra h
      obtain ⟨-, hb, hc⟩ := Tf_const_ne h
      exact hbc ⟨hb, hc⟩
    change actQ (fin7 t0) e (fun d => Tf (fun _ => zeta0) b c (d + gvec
        (univ.filter fun i : Fin 7 => i.val ∉ ({t0} : Finset ℕ)) r'')) ∈ sxV1
    rw [h0]
    convert Submodule.zero_mem sxV1
    funext d
    simp [actQ]

/-! ### The verified preparation -/

/-- **The verified preparation of `|0̄⟩` without post-selection** (one comparison of the kept block
with each of two copies, and a correction when the two records agree): for every product of one
operator per location, ideal outside the fault path `F` and arbitrary on the qubits of the faulty
locations, with at most one faulty location, the slices between configurations of the copies and
the records are operators on the kept block whose columns are single-qubit errors on `|0̄⟩`
(columns in `sxV1`); without fault the columns are multiples of `|0̄⟩`. -/
theorem ver_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ l < 38, Y l ∈ vLocSet F l) (b c b' c' : Fin 7 → F2) (r r' : Rg) :
    vsl b c b' c' (rslR r r' (prodUpTo Y 38)) ∈ colSub sxV1 ∧
      ((∀ l < 38, l ∉ F) →
        vsl b c b' c' (rslR r r' (prodUpTo Y 38)) ∈ colSub (Submodule.span ℂ {sxInd})) := by
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  obtain ⟨H, WK, hK, hKcase⟩ := k_stage_mem hF1 hY
  obtain ⟨t0, m, ro, WM, hM, hMcase⟩ := m_stage_mem hF1 hY
  have hXP := xp_stage_mem hF1 hY
  rw [prodUpTo_38, hK, hM]
  set Kc := ctrl (fun ρ => lift0 (xw (gvec (univ.filter fun i : Fin 7 => i.val ∉ H) ρ)))
  set Mc := kr (projT (Tm t0) (mmOf m)) (Bm t0 m ro)
  have hlin : ∀ (P : Submodule ℂ (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)),
      (∀ φ x, GoodXP φ → ((∀ l < 17, l ∉ F) → φ = fun _ => zeta0) →
        vsl b c b' c' (rslR r r' (WK * Kc * (WM * Mc * kr (XP φ x) 1))) ∈ P) →
      vsl b c b' c' (rslR r r' (WK * Kc * (WM * Mc * (prodUpTo (fun t => Y (10 + t)) 7 *
        (prodUpTo (fun t => Y (3 + t)) 7 * (Y 2 * Y 1 * Y 0)))))) ∈ P := by
    intro P hP
    refine mem_of_span_of_linear
      (fun N => vsl b c b' c' (rslR r r' (WK * Kc * (WM * Mc * N))))
      (fun N N' => by simp only [Matrix.mul_add, rslR_add, vsl_add])
      (fun k N => by simp only [Matrix.mul_smul, rslR_smul, vsl_smul]) hXP ?_
    rintro _ ⟨φ, x, hφ, hφ0, rfl⟩
    exact hP φ x hφ hφ0
  rcases hKcase with ⟨rfl, rfl, hKF⟩ | ⟨tk, rfl, htk, hFk, rfl⟩
  · rcases hMcase with ⟨rfl, rfl, hMF⟩ | ⟨tm, rfl, htm, hFm, rfl⟩
    · refine ⟨hlin _ fun φ x hφ _ => ?_, fun hF => hlin _ fun φ x _ hφ0 => ?_⟩
      · rw [Matrix.one_mul]
        exact slice_caseA _ m ro φ x (col_mem_of_good hφ) b c b' c' r r'
      · rw [hφ0 (fun l hl => hF l (by omega)), Matrix.one_mul]
        exact slice_caseA _ m ro _ x col_mem_ideal b c b' c' r r'
    · refine ⟨hlin _ fun φ x _ hφ0 => ?_, fun hF => absurd hFm (hF _ (by omega))⟩
      rw [hφ0 (fun l hl hlF => by have := hone _ _ hlF hFm; omega), Matrix.one_mul]
      have hW := isSupportedOn_of_mem_faultSet (vLocSet_fault (hY _ (by omega)) hFm)
      rw [vSupp_meas htm] at hW
      exact slice_caseB htm hW m ro x b c b' c' r r'
  · rcases hMcase with ⟨rfl, rfl, hMF⟩ | ⟨tm, rfl, htm, hFm, rfl⟩
    · refine ⟨hlin _ fun φ x _ hφ0 => ?_, fun hF => absurd hFk (hF _ (by omega))⟩
      rw [hφ0 (fun l hl hlF => by have := hone _ _ hlF hFk; omega)]
      have hW := isSupportedOn_of_mem_faultSet (vLocSet_fault (hY _ (by omega)) hFk)
      rw [vSupp_corr htk] at hW
      exact slice_caseC hW m ro x b c b' c' r r'
    · have := hone _ _ hFk hFm
      omega

end SteaneCh

end HilbertMB
