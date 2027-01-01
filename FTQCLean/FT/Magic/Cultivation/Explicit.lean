/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.CultivationColor
import FTQCLean.FT.Magic.Cultivation.Ideal
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.Tri49

/-!
# Checks with one verification: cost and color codes

For a stabilizer code with one logical qubit whose generators lie in sets of at most `w` qubits,
with every qubit in at most `Δ` of these sets, we give an explicit check of any product operator
`∏ U_q X_q U_q†` that fixes the encoded state. Each cat qubit takes part in at most `Δ (w - 1)`
verified parities, each measured once, and the whole check has at most `(5 + 4 Δ (w - 1)) n`
locations. It keeps the full distance of the code, for any number of repetitions
(`VerifiedCat.exists_check`). The bounds do not depend on the distance.

For the self-dual, doubly even color codes the check of the encoded `T` state is
`H_XY^{⊗ n} = T^{⊗ n} X^{⊗ n} T†^{⊗ n}`, with real `T` gates (`VerifiedCat.colorCode_check`). We
state the instances of distance `3`, `5` and `9`.

The bound on the number of parities is linear in `n`. The check of Corollary 37 of arXiv:2611.24852
measures `(d - 1) (n - 1)` parities.

## Main statements

* `VerifiedCat.exists_check`: a check with a bounded number of parities for each qubit.
* `VerifiedCat.colorCode_check`: the check of an encoded `T` state in a color code.
* `VerifiedCat.tri7_check`, `VerifiedCat.tri17_check`, `VerifiedCat.tri49_check`.
-/

open Matrix

namespace VerifiedCat

/-! ### The verified pairs -/

section Pairs

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The pairs of qubits that lie in a common set of `F`. -/
abbrev Pairs (F : Finset (Finset ι)) : Type :=
  {e : ι × ι // e.1 < e.2 ∧ ∃ f ∈ F, e.1 ∈ f ∧ e.2 ∈ f}

/-- The number of verified parities in which one cat qubit takes part. -/
theorem card_pairs_le (F : Finset (Finset ι)) {w Δ : ℕ} (hw : ∀ f ∈ F, f.card ≤ w)
    (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ) (q : ι) :
    (Finset.univ.filter fun e : Pairs F => e.val.1 = q ∨ e.val.2 = q).card ≤ Δ * (w - 1) := by
  let other : Pairs F → ι := fun e => if e.val.1 = q then e.val.2 else e.val.1
  have hcard : ((F.filter (q ∈ ·)).biUnion fun f => f.erase q).card ≤ Δ * (w - 1) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (w - 1) fun f hf => ?_).trans
      (Nat.mul_le_mul_right _ (hΔ q))
    rw [Finset.mem_filter] at hf
    rw [Finset.card_erase_of_mem hf.2]
    exact Nat.sub_le_sub_right (hw f hf.1) 1
  refine le_trans (Finset.card_le_card_of_injOn other ?_ ?_) hcard
  · rintro ⟨⟨a, b⟩, hab, f, hf, ha, hb⟩ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    simp only [other, Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_erase, Finset.coe_filter]
    by_cases h : a = q
    · subst h
      exact ⟨f, ⟨hf, ha⟩, by simpa using ⟨hb, hab.ne'⟩⟩
    · obtain rfl := he.resolve_left h
      exact ⟨f, ⟨hf, hb⟩, by simpa [h] using ha⟩
  · rintro ⟨⟨a, b⟩, hab, h₁⟩ he ⟨⟨a', b'⟩, hab', h₂⟩ he' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    simp only [other] at h
    rw [Subtype.mk.injEq, Prod.mk.injEq]
    dsimp only at hab hab'
    by_cases h1 : a = q <;> by_cases h2 : a' = q
    · simp only [h1, h2, ↓reduceIte] at h
      exact ⟨h1.trans h2.symm, h⟩
    · obtain rfl := he'.resolve_left h2
      simp only [h1, h2, ↓reduceIte] at h
      subst h1 h
      exact absurd hab' (lt_asymm hab)
    · obtain rfl := he.resolve_left h1
      simp only [h1, h2, ↓reduceIte] at h
      subst h2 h
      exact absurd hab' (lt_asymm hab)
    · simp only [h1, h2, ↓reduceIte] at h
      exact ⟨h, (he.resolve_left h1).trans (he'.resolve_left h2).symm⟩

theorem card_pairs_univ_le (F : Finset (Finset ι)) {w Δ : ℕ} (hw : ∀ f ∈ F, f.card ≤ w)
    (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ) :
    Fintype.card (Pairs F) ≤ Fintype.card ι * (Δ * (w - 1)) := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun e : Pairs F => e.val.1)
    (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine (Finset.sum_le_card_nsmul _ _ (Δ * (w - 1)) fun q _ => ?_).trans (by simp)
  refine (Finset.card_le_card fun e he => ?_).trans (card_pairs_le F hw hΔ q)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.1 he).2⟩

end Pairs

/-! ### A check with a bounded number of parities for each qubit -/

/-- **A check with one verification and the full distance.** Let a stabilizer code with one logical
qubit have distance at least `d` and generators supported in the sets `F`, each of at most `w`
qubits, with each qubit in at most `Δ` of them. Let `ψ` be a code state fixed by the product
`M = ∏ U_q X_q U_q†` of single-qubit operators. There is a check of `M` that

1. verifies the parity of each of its pairs of cat qubits once, with at most `Δ (w - 1)` pairs at
   each cat qubit, and has at most `(5 + 4 Δ (w - 1)) n` locations;
2. without faults leaves data in the state `v` in a nonzero multiple of `v + M v`, for every value
   `m` of the cat qubits after the readout and ancillas in `|0⟩`, and rejects other values;
3. repeated any number of times on `ψ`, with fewer than `d` faulty locations in all, leaves for
   every outcome a data state whose projection onto the code is a multiple of `ψ`. -/
theorem exists_check {ι : Type} [Fintype ι] [LinearOrder ι] {S : StabCode ι}
    (hk : S.numLogical = 1) {d : ℕ} (hd : S.DistGE d) {gens : Set (Symp ι F2)}
    (hgens : S.hat = Submodule.span F2 gens) (F : Finset (Finset ι))
    (hF : ∀ g ∈ gens, ∃ f ∈ F, Symp.support g ⊆ f) {w Δ : ℕ} (hw : ∀ f ∈ F, f.card ≤ w)
    (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ) (U : ι → Matrix F2 F2 ℂ)
    (hU : ∀ q, U q * (U q)ᴴ = 1) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (hM : piKron (fun q => U q * xpow 1 * (U q)ᴴ) *ᵥ ψ = ψ) :
    ∃ c : Check ι (Pairs F), c.U = U ∧
      c.measured = piKron (fun q => U q * xpow 1 * (U q)ᴴ) ∧
      (∀ q, (Finset.univ.filter fun e => (c.ends e).1 = q ∨ (c.ends e).2 = q).card ≤
        Δ * (w - 1)) ∧
      c.circuit.length ≤ (5 + 4 * (Δ * (w - 1))) * Fintype.card ι ∧
      (∃ a : (ι ⊕ Pairs F → F2) → ℂ, (∀ m, (∀ e, m (Sum.inr e) = 0) → a m ≠ 0) ∧
        ∀ v m, slice (c.ideal c.circuit *ᵥ input v) m =
          (if ∀ e, m (Sum.inr e) = 0 then a m else 0) • (v + c.measured *ᵥ v)) ∧
      ∀ r s w', s < d → Runs (List.replicate r c) s ψ w' →
        ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w' = z * (star φ ⬝ᵥ ψ) := by
  have hne : Nonempty ι := by
    rw [← Fintype.card_pos_iff]
    have := S.rank_add_numLogical
    omega
  obtain ⟨r⟩ := hne
  set l : List ι := (Finset.univ.erase r).toList with hl
  have hrl : (r :: l).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [hl], Finset.nodup_toList _⟩
  have hmem : ∀ q, q ∈ r :: l := fun q => by
    by_cases h : q = r <;> simp [hl, h]
  have hlen : (r :: l).length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hrl, Finset.card_eq_iff_eq_univ]
    ext q
    simpa using hmem q
  set es : List (Pairs F) := Finset.univ.toList with hes
  let c : Check ι (Pairs F) := Check.std U hU (fun e => e.val) 0 r l hrl Finset.univ
    (fun q _ => hmem q) es (Finset.nodup_toList _) fun e => by simp [hes]
  have hmeas : c.measured = piKron (fun q => U q * xpow 1 * (U q)ᴴ) := by
    rw [Check.measured]
    congr 1
    funext q
    simp [Check.factor, c, Check.std]
  refine ⟨c, rfl, hmeas, card_pairs_le F hw hΔ, ?_, ?_, fun r' s w' hs hrun => ?_⟩
  · have h1 : c.circuit.length = 5 * (r :: l).length + 4 * es.length := by
      simp [c, Check.circuit, Check.std, List.length_flatMap, verifyLocs, coupleLocs]
      ring
    have h2 : es.length = Fintype.card (Pairs F) := by
      rw [hes, Finset.length_toList, Finset.card_univ]
    have h3 := card_pairs_univ_le F hw hΔ
    rw [h1, hlen, h2]
    calc _ ≤ 5 * Fintype.card ι + 4 * (Fintype.card ι * (Δ * (w - 1))) := by omega
      _ = _ := by ring
  · have hiff : ∀ m : ι ⊕ Pairs F → F2,
        (∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0) ↔ ∀ e, m (Sum.inr e) = 0 := by
      intro m
      constructor
      · exact fun h e => h (Sum.inr e) (by simp)
      · rintro h (q | e) hj
        · exact absurd rfl (hj q (hmem q))
        · exact h e
    have hid := Check.std_ideal U hU (fun e : Pairs F => e.val) 0 r l hrl Finset.univ
      (fun q _ => hmem q) es (Finset.nodup_toList _) (fun e => by simp [hes])
      (fun e => ⟨hmem _, hmem _⟩)
    simp only [hiff, Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_smul] at hid
    exact hid
  · refine full_distance hk hd hgens (cs := List.replicate r' c) (fun c' hc' => ?_) hψ
      (fun c' hc' => ?_) hs hrun
    · rw [List.eq_of_mem_replicate hc']
      refine Or.inl fun g hg u hu v hv huv => ?_
      obtain ⟨f, hf, hgf⟩ := hF g hg
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨(u, v), h, f, hf, hgf hu, hgf hv⟩, Or.inl rfl⟩
      · exact ⟨⟨(v, u), h, f, hf, hgf hv, hgf hu⟩, Or.inr rfl⟩
    · rw [List.eq_of_mem_replicate hc', hmeas]
      exact ⟨1, by rw [hM, one_smul]⟩

/-! ### Color codes with real `T` gates -/

section Color

open Cultivation

/-- The `T` gate `diag(1, e^{iπ/4})`. -/
noncomputable def tGate : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else omega) else 0

private theorem conj_omega : (starRingEnd ℂ) omega = omega⁻¹ := star_omega

theorem tGate_unitary : tGate * tGateᴴ = 1 := by
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [tGate, Matrix.mul_apply, conjTranspose_apply, conj_omega, omega_ne_zero]

/-- `T X T† = H_XY`. -/
theorem tGate_conj : tGate * xpow 1 * tGateᴴ = hxy := by
  have h : (1 : F2) + 1 = 0 := rfl
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [tGate, xpow, hxy, Matrix.mul_apply, F2.sum_eq, conjTranspose_apply, conj_omega,
      h]

variable {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

/-- The classes of the `X` and `Z` stabilizers of the faces. -/
def faceGens (K : ColorComplex2D (Fin n) Φ) : Set (Symp (Fin n) F2) :=
  {g | ∃ f, g = Symp.mk (K.checkMatrix.row f) 0 ∨ g = Symp.mk 0 (K.checkMatrix.row f)}

theorem hat_eq_span_faceGens (K : ColorComplex2D (Fin n) Φ) :
    K.toStabCode.hat = Submodule.span F2 (faceGens K) := by
  have hC : ∀ (L : (Fin n → F2) →ₗ[F2] Symp (Fin n) F2),
      (∀ f, L (K.checkMatrix.row f) ∈ faceGens K) → ∀ x ∈ K.toCSSCode.C_X,
        L x ∈ Submodule.span F2 (faceGens K) := by
    intro L hL x hx
    rw [ColorComplex2D.toCSSCode_C_X, LinearCode.ofGenerator] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      exact Submodule.subset_span (hL f)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  let LX : (Fin n → F2) →ₗ[F2] Symp (Fin n) F2 :=
    { toFun := fun x => Symp.mk x 0
      map_add' := fun x y => by funext j; rcases j with j | j <;> simp [Symp.mk]
      map_smul' := fun a x => by funext j; rcases j with j | j <;> simp [Symp.mk] }
  let LZ : (Fin n → F2) →ₗ[F2] Symp (Fin n) F2 :=
    { toFun := fun x => Symp.mk 0 x
      map_add' := fun x y => by funext j; rcases j with j | j <;> simp [Symp.mk]
      map_smul' := fun a x => by funext j; rcases j with j | j <;> simp [Symp.mk] }
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode] at hv
    have hv' : v = LX (Symp.x v) + LZ (Symp.z v) := by
      funext j
      rcases j with j | j <;> simp [LX, LZ, Symp.mk, Symp.x, Symp.z]
    rw [hv']
    exact Submodule.add_mem _ (hC LX (fun f => ⟨f, Or.inl rfl⟩) _ hv.1)
      (hC LZ (fun f => ⟨f, Or.inr rfl⟩) _ hv.2)
  · rintro g ⟨f, rfl | rfl⟩
    · rw [SetLike.mem_coe, ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode]
      exact ⟨LinearCode.row_mem_ofGenerator K.checkMatrix f, Submodule.zero_mem _⟩
    · rw [SetLike.mem_coe, ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode]
      exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator K.checkMatrix f⟩

theorem support_faceGens (K : ColorComplex2D (Fin n) Φ) {g : Symp (Fin n) F2}
    (hg : g ∈ faceGens K) : ∃ f ∈ Finset.univ.image K.face, Symp.support g ⊆ f := by
  obtain ⟨f, hf⟩ := hg
  refine ⟨K.face f, Finset.mem_image_of_mem _ (Finset.mem_univ f), fun q hq => ?_⟩
  by_contra hqf
  refine Symp.notMem_support.2 ?_ hq
  rcases hf with rfl | rfl <;> simp [Symp.mk, ColorComplex2D.checkMatrix, Matrix.row, hqf]

/-- **Checking a `T` state in a color code with real `T` gates.** On a self-dual, doubly even color
code with one logical qubit and distance at least `d`, with faces of at most `w` qubits and at most
`Δ` faces at a qubit, there is a check of `H_XY^{⊗ n}`, made of the
layers `T†` and `T` around a coupling to a cat state, that verifies at most `Δ (w - 1)` parities at
each cat qubit, each once, has at most `(5 + 4 Δ (w - 1)) n` locations, and, repeated any number of
times on the encoded magic state `|0̄⟩ + ω^n |1̄⟩` with fewer than `d` faults, never lets a wrong
state pass the ideal decoder. -/
theorem colorCode_check (K : ColorComplex2D (Fin n) Φ) (hDE : K.toCSSCode.IsDoublyEven)
    (hk : K.toStabCode.numLogical = 1) {d : ℕ} (hd : K.toStabCode.DistGE d)
    {w Δ : ℕ} (hw : ∀ f, (K.face f).card ≤ w)
    (hΔ : ∀ q, ((Finset.univ.image K.face).filter (q ∈ ·)).card ≤ Δ) :
    ∃ c : Check (Fin n) (Pairs (Finset.univ.image K.face)), c.U = (fun _ => tGate) ∧
      c.measured = hxyN (Fin n) ∧
      (∀ q, (Finset.univ.filter fun e => (c.ends e).1 = q ∨ (c.ends e).2 = q).card ≤
        Δ * (w - 1)) ∧
      c.circuit.length ≤ (5 + 4 * (Δ * (w - 1))) * n ∧
      ∀ r s w', s < d → Runs (List.replicate r c) s (magic K.toCSSCode) w' →
        ∃ z : ℂ, ∀ φ ∈ K.toStabCode.codeSpace,
          star φ ⬝ᵥ w' = z * (star φ ⬝ᵥ magic K.toCSSCode) := by
  have hmeas : piKron (fun _ : Fin n => tGate * xpow 1 * tGateᴴ) = hxyN (Fin n) := by
    simp only [tGate_conj]
    rfl
  have hψ : magic K.toCSSCode ∈ K.toStabCode.codeSpace := by
    refine Submodule.add_mem _ (CSSCode.cosetState_mem_codeSpace (Submodule.zero_mem _))
      (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace
        (one_mem_dual_C_Z K.toCSSCode K.isSelfDual hDE)))
  obtain ⟨c, hcU, hc, h1, h2, -, h3⟩ := exists_check hk hd (hat_eq_span_faceGens K)
    (Finset.univ.image K.face) (fun g hg => support_faceGens K hg)
    (fun f hf => by
      obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hf
      exact hw f') hΔ (fun _ => tGate) (fun _ => tGate_unitary) hψ
    (by
      rw [hmeas, magic, Matrix.mulVec_add, Matrix.mulVec_smul,
        hxyN_mulVec_cosetState_zero K.toCSSCode hDE,
        hxyN_mulVec_cosetState_one K.toCSSCode hDE, smul_smul, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_smul, add_comm])
  exact ⟨c, hcU, hc.trans hmeas, h1, by simpa using h2, h3⟩

/-- The conclusion of `VerifiedCat.colorCode_check` for a code of distance `d` with faces `K` on
`n` qubits: a check of the encoded `T` state with real `T` gates, at most `p` parities at each cat
qubit, each verified once, and at most `N` locations, that keeps the fault distance `d`. -/
def HasCheck (K : ColorComplex2D (Fin n) Φ) (d p N : ℕ) : Prop :=
  ∃ c : Check (Fin n) (Pairs (Finset.univ.image K.face)), c.U = (fun _ => tGate) ∧
    c.measured = hxyN (Fin n) ∧
    (∀ q, (Finset.univ.filter fun e => (c.ends e).1 = q ∨ (c.ends e).2 = q).card ≤ p) ∧
    c.circuit.length ≤ N ∧
    ∀ r s w', s < d → Runs (List.replicate r c) s (magic K.toCSSCode) w' →
      ∃ z : ℂ, ∀ φ ∈ K.toStabCode.codeSpace,
        star φ ⬝ᵥ w' = z * (star φ ⬝ᵥ magic K.toCSSCode)

open ColorCode2D

/-- The `[[7, 1, 3]]` color code. -/
theorem tri7_check : HasCheck tri7 3 9 287 :=
  colorCode_check (w := 4) (Δ := 3) tri7 tri7_isDoublyEven tri7_numLogical
    (StabCode.le_distance_iff.1 (by rw [tri7_distance]; rfl)) (by decide) (by decide)

/-- The `[[17, 1, 5]]` color code. -/
theorem tri17_check : HasCheck tri17 5 21 1513 :=
  colorCode_check (w := 8) (Δ := 3) tri17 tri17_isDoublyEven tri17_numLogical
    (StabCode.le_distance_iff.1 (by rw [tri17_distance]; rfl)) (by decide +kernel)
    (by decide +kernel)

/-- The `[[49, 1, 9]]` color code. -/
theorem tri49_check : HasCheck tri49 9 21 4361 :=
  colorCode_check (w := 8) (Δ := 3) tri49
    (ColorComplex2D.isDoublyEven tri49 (by unfold ColorComplex2D.IsDoublyEvenFaces; decide +kernel))
    tri49_numLogical
    (StabCode.le_distance_iff.1 (by rw [tri49_distance]; rfl)) (by decide +kernel)
    (by decide +kernel)

end Color

end VerifiedCat
