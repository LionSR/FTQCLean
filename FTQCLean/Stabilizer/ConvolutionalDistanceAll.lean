/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConvolutionalGeneral
import FTQCLean.Stabilizer.Bounds
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.PrimePowerCodes
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Proposition 9.3 for every code `Q_j` with `j ≥ 2`, and its failure for `Q_1`

Proposition 9.3 of Gottesman (p. 151) claims that every code `Q_j` of a quantum convolutional
code (Definition 9.3, p. 146) has distance less than `c = r ⌈(3t + r)/s⌉`. The module
`FTQCLean.Stabilizer.ConvolutionalGeneral` proves this for `j ≥ ⌊2(t - r)/s⌋ + 3`. Here the
remaining codes are treated.

**The codes `Q_j`, `j ≥ 2`.** The codewords of `Q_{j+2}` are
`Σ_{m₁} W(p, m₁) G_y(·, m₁)`, where `p` is the configuration of the first `a` qubits, `m₁` the
memory after `W`, and `G_y` the amplitude of the steps `U_2, …, U_{j+2}`, `V_{j+2}` on the
emitted blocks and the memory for the logical inputs `y` of these steps
(`Encoder.codeword_succ_eq`). The family `G_y(·, m₁)` is orthonormal in `(y, m₁)`
(`Encoder.sum_star_tailAmp_mul`). The operator `Σ_{m₁} |G_y(m₁)⟩⟨G_{y'}(m₁)|`, acting on all qubits
except the first `a`, maps the codeword of `(0, y')` to the codeword of `(0, y)`
(`Encoder.tailOp_mulVec_codeword`), so it is not detectable when `y ≠ y'`. Hence the distance of
`Q_{j+2}` is at most `(j + 1) r + (t - r)` (`Encoder.distance_code_le_tail`), and combining with
the bound for large `j` gives `d(Q_j) < c` for all `j ≥ 2` (`Encoder.distance_code_lt_of_pos`).

**The code `Q_1`.** `Q_1` is the block code produced by the arbitrary unitary `W`: every code of
the right dimension arises (`exists_encoder_code_zero_eq`). Taking a `((15, 2, ≥ 4))` stabilizer
code from the quantum Gilbert–Varshamov bound with `r = s = t = 1` (so `c = 4`) shows that the
claim fails for `Q_1` (`exists_encoder_distance_code_zero`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definition 9.3 (p. 146) and Proposition 9.3 (p. 151).

## Main statements

* `Convolutional.General.Encoder.not_distGE_code_tail`,
  `Convolutional.General.Encoder.distance_code_le_tail`: `d(Q_{j+2}) ≤ (j + 1) r + (t - r)`.
* `Convolutional.General.Encoder.distance_code_lt_of_pos`: **Proposition 9.3** for every `Q_j`,
  `j ≥ 2`.
* `Convolutional.General.exists_encoder_code_zero_eq`: `Q_1` is an arbitrary block code.
* `Convolutional.General.exists_encoder_distance_code_zero`: Proposition 9.3 fails for `Q_1`.

## Book errata

* Proposition 9.3 claims `d(Q_j) < c` for all `j`; it fails for `j = 1`
  (`exists_encoder_distance_code_zero`) and holds for every `j ≥ 2`
  (`Encoder.distance_code_lt_of_pos`).
-/

open Matrix Finset

noncomputable section

namespace Convolutional.General

/-- If the family `g(·, n)` is orthonormal, then `Σ_b (Σ_n A_n g(b, n)^*) (Σ_n w_n g(b, n)) =
Σ_n A_n w_n`. -/
theorem sum_sum_mul_sum_eq {B M N : Type*} [Fintype B] [Fintype M] [Fintype N] [DecidableEq N]
    (A w : N → ℂ) (g : B → M → N → ℂ)
    (hg : ∀ n n', ∑ β, ∑ m, star (g β m n) * g β m n' = if n = n' then 1 else 0) :
    ∑ β, ∑ m, (∑ n, A n * star (g β m n)) * (∑ n', w n' * g β m n') = ∑ n, A n * w n := by
  set F : B → M → N → N → ℂ := fun β m n n' => A n * w n' * (star (g β m n) * g β m n')
  calc _ = ∑ β, ∑ m, ∑ n, ∑ n', F β m n n' := by
        simp only [Finset.sum_mul_sum, F]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ β, ∑ n, ∑ m, ∑ n', F β m n n' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n, ∑ β, ∑ m, ∑ n', F β m n n' := Finset.sum_comm
    _ = ∑ n, ∑ β, ∑ n', ∑ m, F β m n n' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n, ∑ n', ∑ β, ∑ m, F β m n n' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n, A n * w n := by
        simp only [F, ← Finset.mul_sum, hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

namespace Encoder

variable {r s t a k : ℕ} (E : Encoder r s t a k)

/-- The emitted blocks and the memory: all qubits of `Q_{j+1}` except the first `a`. -/
def regionTail (j : ℕ) : Finset (Site a r (t - r) j) := univ.image Sum.inr

/-- The emitted blocks and the memory of `Q_{j+1}` are `j r + (t - r)` qubits. -/
theorem card_regionTail (j : ℕ) :
    (regionTail (a := a) (r := r) (t := t) j).card = j * r + (t - r) := by
  rw [regionTail, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_sum,
    card_bSite, Fintype.card_fin]

/-- **The transfer amplitudes are isometric**: for fixed logical inputs, the transfer amplitudes
of the memory states `m₁` after `W` are orthonormal. -/
theorem sum_star_transfer_mul : ∀ (j : ℕ) (y : LIn s j) (m₁ m₁' : Qb (t - r)),
    ∑ β, ∑ m, star (E.transfer j y β m₁ m) * E.transfer j y β m₁' m =
      if m₁ = m₁' then 1 else 0
  | 0, y, m₁, m₁' => by
    by_cases h : m₁ = m₁' <;> simp [transfer, h]
  | j + 1, y, m₁, m₁' => by
    simp only [transfer]
    rw [sum_bSite_succ]
    simp only [init_snoc, last_snoc]
    have h := sum_star_sum_mul_input (P₁ := Unit) (E.U (j + 2)) (E.U_unitary _)
      (fun _ β m' => E.transfer j y.1 β m₁ m') (fun _ β m' => E.transfer j y.1 β m₁' m')
      (y.2, (0 : Qb (r - s))) (y.2, 0)
    simp only [Fintype.sum_unique, ite_true] at h
    rw [h, sum_star_transfer_mul j]

/-- The amplitude of the steps `U_2, …, U_{j+2}` and `V_{j+2}` on the emitted blocks `β` and
the memory `m`, from the memory `m₁` after `W`, for the logical inputs `y` of these steps. -/
def tailAmp (j : ℕ) (y : LIn s (j + 1)) (β : BSite r (j + 1) → ZMod 2) (m m₁ : Qb (t - r)) :
    ℂ :=
  ∑ o', ∑ m', E.V (j + 2) (last β, m) (o', m') * E.transfer (j + 1) y (snoc (init β) o') m₁ m'

/-- **The tail amplitudes are isometric**: for fixed logical inputs, the tail amplitudes of the
memory states `m₁` after `W` are orthonormal. -/
theorem sum_star_tailAmp_mul (j : ℕ) (y : LIn s (j + 1)) (m₁ m₁' : Qb (t - r)) :
    ∑ β, ∑ m, star (E.tailAmp j y β m m₁) * E.tailAmp j y β m m₁' =
      if m₁ = m₁' then 1 else 0 := by
  rw [sum_bSite_succ]
  simp only [tailAmp, init_snoc, last_snoc]
  have h := sum_star_sum_mul (P₁ := Unit) (E.V (j + 2)) (E.V_unitary _)
    (fun _ β c => E.transfer (j + 1) y (snoc β c.1) m₁ c.2)
    (fun _ β c => E.transfer (j + 1) y (snoc β c.1) m₁' c.2)
  simp only [Fintype.sum_unique, Fintype.sum_prod_type] at h
  rw [h, ← E.sum_star_transfer_mul (j + 1) y m₁ m₁']
  conv_rhs => rw [sum_bSite_succ]

/-- The codewords of `Q_{j+2}` factor through the memory after `W`. -/
theorem codeword_succ_eq (j : ℕ) (x : Qb k × LIn s (j + 1))
    (σ : Site a r (t - r) (j + 1) → ZMod 2) :
    E.codeword (j + 1) x σ =
      ∑ m₁, E.W (pa σ, m₁) (x.1, 0) * E.tailAmp j x.2 (pb σ) (pm σ) m₁ := by
  simp only [codeword, state_eq_sum_transfer, pa_cfg, pb_cfg, pm_cfg, tailAmp, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring))

/-- The operator `1 ⊗ Σ_{m₁} |G_y(m₁)⟩⟨G_{y'}(m₁)|`, identity on the first `a` qubits. -/
def tailOp (j : ℕ) (y y' : LIn s (j + 1)) :
    Matrix (Site a r (t - r) (j + 1) → ZMod 2) (Site a r (t - r) (j + 1) → ZMod 2) ℂ :=
  fun σ τ => if pa σ = pa τ then
    ∑ m₁, E.tailAmp j y (pb σ) (pm σ) m₁ * star (E.tailAmp j y' (pb τ) (pm τ) m₁) else 0

/-- The operator `tailOp j y y'` acts only on the emitted blocks and the memory. -/
theorem isSupportedOn_tailOp (j : ℕ) (y y' : LIn s (j + 1)) :
    (E.tailOp j y y').IsSupportedOn (regionTail (j + 1)) := by
  have hin : ∀ v, Sum.inr v ∈ regionTail (a := a) (r := r) (t := t) (j + 1) :=
    fun v => mem_image_of_mem _ (mem_univ v)
  have hout : ∀ q, Sum.inl q ∉ regionTail (a := a) (r := r) (t := t) (j + 1) := fun q => by
    simp [regionTail]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rcases v with q | v
    · have : pa σ ≠ pa τ := fun h => hne (congrFun h q)
      simp [tailOp, this]
    · exact absurd (hin v) hv
  · have e1 : pb σ = pb σ' := funext fun b => h1 _ (hin _)
    have e2 : pm σ = pm σ' := funext fun b => h1 _ (hin _)
    have e3 : pb τ = pb τ' := funext fun b => h2 _ (hin _)
    have e4 : pm τ = pm τ' := funext fun b => h2 _ (hin _)
    have e5 : pa σ = pa τ := funext fun q => h3 _ (hout q)
    have e6 : pa σ' = pa τ' := funext fun q => h4 _ (hout q)
    simp only [tailOp, e1, e2, e3, e4, e5, e6, ite_true]

/-- The operator `tailOp j y y'` maps the codeword of `(p, y')` to the codeword of `(p, y)`. -/
theorem tailOp_mulVec_codeword (j : ℕ) (y y' : LIn s (j + 1)) (p : Qb k) :
    E.tailOp j y y' *ᵥ E.codeword (j + 1) (p, y') = E.codeword (j + 1) (p, y) := by
  funext σ
  simp only [mulVec, dotProduct]
  rw [sum_site, Fintype.sum_eq_single (pa σ) fun p' hp => by simp [tailOp, Ne.symm hp]]
  simp only [tailOp, codeword_succ_eq, pa_cfg, pb_cfg, pm_cfg, ite_true]
  rw [sum_sum_mul_sum_eq _ _ _ (E.sum_star_tailAmp_mul j y')]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The codes `Q_{j+2}` have distance at most `(j + 1) r + (t - r)`**: some operator on the
emitted blocks and the memory is not detected (Gottesman, Proposition 9.3, p. 151, for the
codes not covered by `Encoder.not_distGE_code`). -/
theorem not_distGE_code_tail (j : ℕ) :
    ¬ QCode.DistGE (E.code (j + 1)) ((j + 1) * r + (t - r) + 1) := by
  classical
  intro hD
  obtain ⟨y, y', hyy'⟩ : ∃ y y' : LIn s (j + 1), y ≠ y' :=
    Fintype.exists_pair_of_one_lt_card (by
      rw [card_lIn]; exact Nat.one_lt_two_pow (Nat.mul_ne_zero E.s_pos.ne' (Nat.succ_ne_zero j)))
  have hdet : E.tailOp j y y' ∈ QCode.detectable (E.code (j + 1)) :=
    hD (regionTail (j + 1)) (by rw [card_regionTail]; omega)
      (mem_supportedOperators_iff.2 (E.isSupportedOn_tailOp j y y'))
  obtain ⟨c, hc⟩ := QCode.mem_detectable_iff.1 hdet
  have hmem : ∀ x, E.codeword (j + 1) x ∈ E.code (j + 1) := fun x =>
    Submodule.subset_span ⟨x, rfl⟩
  have h := hc _ (hmem (0, y)) _ (hmem (0, y'))
  rw [E.tailOp_mulVec_codeword, E.inner_codeword, E.inner_codeword] at h
  simp [hyy'] at h

/-- The distance of `Q_{j+2}` is at most `(j + 1) r + (t - r)`. -/
theorem distance_code_le_tail (j : ℕ) :
    QCode.distance (E.code (j + 1)) ≤ (((j + 1) * r + (t - r) : ℕ) : ℕ∞) := by
  by_contra h
  rw [not_le] at h
  have h' : (((j + 1) * r + (t - r) + 1 : ℕ) : ℕ∞) ≤ QCode.distance (E.code (j + 1)) := by
    rw [Nat.cast_succ]; exact Order.add_one_le_of_lt h
  exact E.not_distGE_code_tail j (QCode.le_distance_iff.1 h')

/-- `r (⌊2(t - r)/s⌋ + 1) + (t - r) < r ⌈(3t + r)/s⌉` when `0 < s ≤ r ≤ t`. -/
theorem bLen_mul_add_lt (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t) :
    bLen r s t * r + (t - r) < r * ((3 * t + r + s - 1) / s) := by
  set c := (3 * t + r + s - 1) / s
  set q := 2 * (t - r) / s
  have h1 : 3 * t + r ≤ s * c := by
    have := Nat.div_add_mod (3 * t + r + s - 1) s
    have := Nat.mod_lt (3 * t + r + s - 1) hs
    generalize s * c = A at *
    omega
  have h2 : s * q ≤ 2 * (t - r) := Nat.mul_div_le _ _
  have hqc : q < c := Nat.lt_of_mul_lt_mul_left (a := s) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, c = q + d := ⟨c - q, by omega⟩
  have h3 : s * c = s * q + s * d := by rw [hd, mul_add]
  have h4 : s * d ≤ r * d := Nat.mul_le_mul_right _ hsr
  have h5 : r * c = r * q + r * d := by rw [hd, mul_add]
  rw [bLen, add_mul, one_mul, mul_comm q r, h5]
  omega

/-- **Proposition 9.3 for every `Q_j` with `j ≥ 2`** (Gottesman, p. 151): the code
`E.code j` (the book's `Q_{j+1}`) has distance less than `c = r ⌈(3t + r)/s⌉` for every
`j ≥ 1`.

**Book erratum:** the book claims the bound for all `j`; it fails for `Q_1`, the arbitrary
block code produced by `W` (`exists_encoder_distance_code_zero`). -/
theorem distance_code_lt_of_pos {j : ℕ} (hj : 1 ≤ j) :
    QCode.distance (E.code j) < (r * ((3 * t + r + s - 1) / s) : ℕ) := by
  rcases le_or_gt (bLen r s t + 1) j with h | h
  · exact E.distance_code_lt h
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine (E.distance_code_le_tail i).trans_lt (Nat.cast_lt.2 ?_)
  have := bLen_mul_add_lt E.s_pos E.s_le_r E.r_le_t
  have : (i + 1) * r ≤ bLen r s t * r := Nat.mul_le_mul_right _ (by omega)
  omega

end Encoder

/-- A matrix whose columns are distinct standard basis vectors is an isometry. -/
theorem conjTranspose_submatrix_one_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] {f : n → m} (hf : Function.Injective f) :
    ((1 : Matrix m m ℂ).submatrix id f)ᴴ * (1 : Matrix m m ℂ).submatrix id f = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]

/-- **`Q_1` is an arbitrary block code** (Gottesman, Definition 9.3, p. 146): every code on the
`n_1 = a + (t - r)` qubits of dimension `2 ^ k` is the first code of some quantum convolutional
code with parameters `s ≤ r ≤ t`. -/
theorem exists_encoder_code_zero_eq {r s t a k : ℕ} (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t)
    (Q : QCode (Site a r (t - r) 0 → ZMod 2)) (hQ : Module.finrank ℂ Q = 2 ^ k) :
    ∃ E : Encoder r s t a k, E.code 0 = Q := by
  classical
  have hcard : Fintype.card (Site a r (t - r) 0 → ZMod 2) = 2 ^ (a + (t - r)) := by
    rw [Fintype.card_fun, ZMod.card, Encoder.card_site, mul_zero, add_zero]
  have hk : k ≤ a + (t - r) := by
    have := Submodule.finrank_le Q
    rw [hQ, Module.finrank_fintype_fun_eq_card, hcard] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  obtain ⟨V, hV, hVQ⟩ := QCode.exists_isometry_range_eq_of_card (k := Qb k) Q (by simp [hQ])
  have hcfg : ∀ σ : Site a r (t - r) 0 → ZMod 2, cfg (pa σ) (fun _ => 0) (pm σ) = σ := fun σ => by
    conv_rhs => rw [← cfg_parts σ]
    congr 1
    funext b
    exact isEmptyElim b
  let e : Qb a × Qb (t - r) ≃ (Site a r (t - r) 0 → ZMod 2) :=
    { toFun := fun q => cfg q.1 (fun _ => 0) q.2
      invFun := fun σ => (pa σ, pm σ)
      left_inv := fun _ => rfl
      right_inv := hcfg }
  set V' : Matrix (Qb a × Qb (t - r)) (Qb k) ℂ := V.submatrix e id with hV'_def
  have hV' : V'ᴴ * V' = 1 := by
    rw [hV'_def, conjTranspose_submatrix, submatrix_mul_equiv, hV, submatrix_id_id]
  obtain ⟨φ⟩ : Nonempty ((Qb k × Qb (a + (t - r) - k)) ≃ (Qb a × Qb (t - r))) :=
    Fintype.card_eq.1 (by simp [Fintype.card_prod, ← pow_add, Nat.add_sub_cancel' hk])
  set P : Matrix (Qb a × Qb (t - r)) (Qb k × Qb (a + (t - r) - k)) ℂ :=
    (1 : Matrix _ _ ℂ).submatrix id φ with hP_def
  have hP : Pᴴ * P = 1 := conjTranspose_submatrix_one_mul φ.injective
  set J : Matrix (Qb a × Qb (t - r)) (Qb k) ℂ :=
    (1 : Matrix _ _ ℂ).submatrix id (fun x => φ (x, 0)) with hJ_def
  have hJ : Jᴴ * J = 1 :=
    conjTranspose_submatrix_one_mul fun x x' h => congrArg Prod.fst (φ.injective h)
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq V' J (hV'.trans hJ.symm)
  set Um : Matrix (Qb a × Qb (t - r)) (Qb a × Qb (t - r)) ℂ := U.val
  have hUU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.1 U.property
  obtain ⟨ψ⟩ : Nonempty ((Qb (t - r) × (Qb s × Qb (r - s))) ≃ (Qb r × Qb (t - r))) :=
    Fintype.card_eq.1 (by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
      congr 1; omega)
  refine ⟨⟨hs, hsr, hrt, hk, Um * P, fun _ => (1 : Matrix _ _ ℂ).submatrix id ψ,
    fun _ => 1, ?_, fun _ => conjTranspose_submatrix_one_mul ψ.injective, fun _ => by simp⟩, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ, hUU, Matrix.one_mul, hP]
  · have hcol : ∀ (x : Qb k) (σ : Site a r (t - r) 0 → ZMod 2),
        (Um * P) (pa σ, pm σ) (x, 0) = V σ x := fun x σ => by
      have := congrFun (congrFun hU (pa σ, pm σ)) x
      simp only [hV'_def, submatrix_apply, id_eq] at this
      rw [show e (pa σ, pm σ) = σ from hcfg σ] at this
      rw [this]
      simp [hP_def, hJ_def, Matrix.mul_apply]
    rw [Encoder.code, ← hVQ, Matrix.range_mulVecLin]
    congr 1
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, funext fun σ => (hcol x.1 σ).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, default), funext fun σ => hcol x σ⟩

/-- **Proposition 9.3 fails for `Q_1`** (Gottesman, p. 151): for `r = s = t = 1` the constant is
`c = 4`, and some quantum convolutional code has as `Q_1` a `((15, 2))` code of distance at least
`4`.

**Book erratum:** Proposition 9.3 claims `d(Q_j) < c` for all `j`. -/
theorem exists_encoder_distance_code_zero :
    ∃ E : Encoder 1 1 1 15 1, Module.finrank ℂ (E.code 0) = 2 ∧
      ((1 * ((3 * 1 + 1 + 1 - 1) / 1) : ℕ) : ℕ∞) ≤ QCode.distance (E.code 0) := by
  classical
  have hcard : Fintype.card (Site 15 1 (1 - 1) 0) = 15 := Encoder.card_site 0
  obtain ⟨S, hS, hd⟩ := StabCode.exists_distGE_of_gilbertVarshamov (ι := Site 15 1 (1 - 1) 0)
    (k := 1) (d := 4) (by rw [hcard]; norm_num) (by rw [hcard]; decide)
  have hQ : Module.finrank ℂ S.codeSpace = 2 ^ 1 := by rw [S.finrank_codeSpace, hS]
  obtain ⟨E, hE⟩ := exists_encoder_code_zero_eq (by norm_num) le_rfl le_rfl S.codeSpace hQ
  refine ⟨E, by rw [hE, hQ]; rfl, ?_⟩
  rw [hE]
  exact QCode.le_distance_iff.2 (StabCode.distGE_codeSpace_iff.2 hd)

end Convolutional.General
