/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyMagic

/-!
# The transversal Fourier transform on polynomial sharings

Gottesman's book, Chapter 21 (multiparty quantum computation; the chapter text lists section
titles only), after Ben-Or, Crépeau, Gottesman, Hassidim and Smith (2006). The Clifford gates
are transversal on polynomial sharings, and so is the Fourier transform once its coefficient on
each share is chosen correctly. That is what reduces the degree after the multiplication gadget
and turns the CCZ magic state of `FTQCLean.Crypto.MultipartyMagic` into a Toffoli gate.

## Model

A sharing has evaluation points `α : Fin n → F` (injective, nonzero) and threshold `k`:
`shareState α k s` is the uniform superposition of the share vectors of the polynomials of
degree `< k` with constant term `s` (`PolynomialSharing.shareState`). The extended nodes
`β = (0, α)` carry the **dual weights** `u_o = 1 / ∏_{o' ≠ o} (β_o - β_{o'})`. These are the
weights of the dual Reed-Solomon code: `∑_o u_o P(β_o) = 0` whenever `deg P < n`.

## Main results

* `PolynomialSharing.sum_nodeWeight_mul_eval`: `∑_o u_o P(β_o)` is the coefficient of `X^n`
  (Lagrange); `PolynomialSharing.exists_isShare_of_dualMoment_eq_zero` gives the converse, that
  vanishing dual moments characterise the share words of degree `< k`.
* `PolynomialSharing.transversalFourier_mulVec_shareState` (**degree swap**): for `k + k' = n + 1`
  and `λ ≠ 0`, the transversal Fourier transform with coefficient `λ u_i` on share `i` maps the
  threshold-`k` sharing of `s` to `q^(k-1) ∑_t χ(-(λ u_0) s t) · (threshold-k' sharing of t)`.
  So it acts as the logical Fourier transform with coefficient `-λ u_0`, and a degree `2k - 2`
  sharing (after a product) comes back as a degree `n - 2k + 2` sharing.
* `PolynomialSharing.blockOp_transversalFourier_mul_encoder`: in the self-dual case
  `n = 2k - 1` the same holds blockwise, for the logical Fourier gate on one block of a
  multi-block encoder.
* `PolynomialSharing.blockOp_logicalFourier_mul_cczPhase_mul`: `F_{-c} · CCZ_γ · F_c` on the
  third qudit is `q` times the permutation `Toffoli_{γ/c} : (s₀, s₁, s₂) ↦ (s₀, s₁,
  s₂ + (γ/c) s₀ s₁)`.
* `PolynomialSharing.toffoli_mulVec_encoder` (**honest-player Toffoli gadget**): apply the
  transversal Fourier with weights `u_i` to block 2, inject the encoded CCZ magic state with the
  measured corrections of `MultipartyMagic`, then apply the transversal Fourier with weights
  `-u_i`. This applies the encoded Toffoli `Toffoli_{γ / (-u_0)}`, up to a global phase and
  normalisation, for every measurement outcome.

## Restrictions

* The block-level statements assume the self-dual threshold `n = 2k - 1`. The mixed-threshold
  version (inject a degree `k` magic state into a degree `k'` data block) is not formalised.
* Honest players only. Verification of the magic state, and cheaters beyond the frame picture,
  are treated in `FTQCLean.Crypto.VerifiableSharingDecoding` at the level of binding, not
  composed with this gadget.
-/

open Matrix Polynomial Finset

namespace PolynomialSharing

/-! ### The dual weights of the evaluation nodes -/

section Dual

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F}

/-- The evaluation nodes of a sharing together with the node `0` of the secret. -/
def extNode (α : ι → F) : Option ι → F := fun o => o.elim 0 α

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem extNode_none (α : ι → F) : extNode α none = 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem extNode_some (α : ι → F) (i : ι) : extNode α (some i) = α i := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem extNode_injective (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) :
    Function.Injective (extNode α) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (h0 j)
  · exact absurd h (h0 i)
  · exact congrArg some (hα h)

/-- The **dual weight** `1 / ∏_{o' ≠ o} (β_o - β_{o'})` of the node `β_o` among the nodes
`β = (0, α)`: the weights of the dual of the extended Reed-Solomon code. -/
noncomputable def nodeWeight (α : ι → F) (o : Option ι) : F :=
  (∏ o' ∈ univ.erase o, (extNode α o - extNode α o'))⁻¹

/-- **The leading-coefficient formula**: for a polynomial of degree at most `n`, the weighted sum
of its values at the `n + 1` nodes is its coefficient of `X^n`. -/
theorem sum_nodeWeight_mul_eval (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {P : F[X]}
    (hP : P.degree < ((Fintype.card ι + 1 : ℕ) : WithBot ℕ)) :
    ∑ o, nodeWeight α o * P.eval (extNode α o) = P.coeff (Fintype.card ι) := by
  have h := Lagrange.coeff_eq_sum (s := (univ : Finset (Option ι))) (v := extNode α)
    (extNode_injective hα h0).injOn (P := P) (by rwa [card_univ, Fintype.card_option])
  rw [card_univ, Fintype.card_option, Nat.add_sub_cancel] at h
  rw [h]
  refine sum_congr rfl fun o _ => ?_
  rw [nodeWeight, div_eq_mul_inv, mul_comm]

theorem sum_nodeWeight_mul_eval_eq_zero (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {P : F[X]} (hP : P.degree < Fintype.card ι) :
    ∑ o, nodeWeight α o * P.eval (extNode α o) = 0 := by
  rw [sum_nodeWeight_mul_eval hα h0 (hP.trans (by exact_mod_cast Nat.lt_succ_self _)),
    coeff_eq_zero_of_degree_lt hP]

/-- **Orthogonality of the sharings of complementary degrees**: for `f` of degree less than `k`
and `h` of degree less than `k'` with `k + k' ≤ n + 1`, the weighted sum of `f h` over the share
nodes is `-u₀ f(0) h(0)`. -/
theorem sum_nodeWeight_mul_eval_mul_eval (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {k k' : ℕ} (hkk : k + k' ≤ Fintype.card ι + 1) {f h : F[X]} (hf : f ∈ degreeLT F k)
    (hh : h ∈ degreeLT F k') :
    ∑ i, nodeWeight α (some i) * (f.eval (α i) * h.eval (α i)) =
      -(nodeWeight α none * (f.eval 0 * h.eval 0)) := by
  have hdeg : (f * h).degree < Fintype.card ι := by
    by_cases hf0 : f = 0
    · simp [hf0]
    by_cases hh0 : h = 0
    · simp [hh0]
    rw [mem_degreeLT] at hf hh
    have h1 := (natDegree_lt_iff_degree_lt hf0).2 hf
    have h2 := (natDegree_lt_iff_degree_lt hh0).2 hh
    rw [degree_mul, degree_eq_natDegree hf0, degree_eq_natDegree hh0]
    exact_mod_cast (show f.natDegree + h.natDegree < Fintype.card ι by omega)
  have hs := sum_nodeWeight_mul_eval_eq_zero hα h0 hdeg
  rw [Fintype.sum_option] at hs
  simp only [extNode_none, extNode_some, eval_mul] at hs
  exact eq_neg_of_add_eq_zero_right hs

/-- The weighted moment `∑ᵢ uᵢ αᵢ^j yᵢ` of a word `y`. -/
noncomputable def dualMoment (α : ι → F) (y : ι → F) (j : ℕ) : F :=
  ∑ i, nodeWeight α (some i) * (α i ^ j * y i)

/-- **The degree bound from vanishing moments**: if `P` has degree less than `n` and the
moments `1, …, m` of its values vanish, then `P` has degree less than `n - m`. -/
theorem degree_lt_of_dualMoment_eq_zero (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {P : F[X]} (hP : P.degree < Fintype.card ι) {m : ℕ} (hm : m ≤ Fintype.card ι)
    (hsum : ∀ j, 1 ≤ j → j ≤ m → dualMoment α (fun i => P.eval (α i)) j = 0) :
    P.degree < ((Fintype.card ι - m : ℕ) : WithBot ℕ) := by
  induction m with
  | zero => simpa using hP
  | succ m ih =>
    have ih' := ih (by omega) fun j hj hjm => hsum j hj (by omega)
    have hQ : (X ^ (m + 1) * P).degree < ((Fintype.card ι + 1 : ℕ) : WithBot ℕ) := by
      by_cases hP0 : P = 0
      · simp [hP0]
      have h1 := (natDegree_lt_iff_degree_lt hP0).2 ih'
      rw [degree_mul, degree_X_pow, degree_eq_natDegree hP0]
      exact_mod_cast (show m + 1 + P.natDegree < Fintype.card ι + 1 by omega)
    have hc := sum_nodeWeight_mul_eval hα h0 hQ
    rw [Fintype.sum_option, coeff_X_pow_mul',
      ite_eq_left (show m + 1 ≤ Fintype.card ι by omega)] at hc
    simp only [extNode_none, extNode_some, eval_mul, eval_pow, eval_X,
      zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero, zero_add] at hc
    have hc' : P.coeff (Fintype.card ι - (m + 1)) = 0 := by
      rw [← hc]
      exact hsum (m + 1) (by omega) le_rfl
    rw [degree_lt_iff_coeff_zero] at ih' ⊢
    intro d hd
    rcases eq_or_lt_of_le hd with h | h
    · rw [← h, hc']
    · exact ih' d (by omega)

/-- **The dual of the sharing of threshold `k`**: a word whose moments `1, …, k - 1` vanish is a
share vector for the threshold `n + 1 - k`. -/
theorem exists_isShare_of_dualMoment_eq_zero (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι + 1) {y : ι → F}
    (hy : ∀ j, 1 ≤ j → j < k → dualMoment α y j = 0) :
    ∃ t, IsShare α (Fintype.card ι + 1 - k) t y := by
  set P := Lagrange.interpolate univ α y
  have hev : ∀ i, P.eval (α i) = y i := fun i =>
    Lagrange.eval_interpolate_at_node _ hα.injOn (mem_univ i)
  have hP : P.degree < Fintype.card ι := by
    have := Lagrange.degree_interpolate_lt (s := univ) (r := y) hα.injOn
    rwa [card_univ] at this
  have hfun : (fun i => P.eval (α i)) = y := funext hev
  have hdeg := degree_lt_of_dualMoment_eq_zero hα h0 hP (m := k - 1) (by omega)
    fun j hj hjk => by rw [hfun]; exact hy j hj (by omega)
  refine ⟨P.eval 0, P, mem_degreeLT.2 ?_, rfl, hev⟩
  convert hdeg using 2
  omega

end Dual

/-! ### The transversal Fourier transform -/

section Fourier

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

/-- The (unnormalized) **transversal Fourier transform** with the site coefficients `c`: player
`i` applies the single-qudit Fourier gate `|x⟩ ↦ ∑_y χ (c_i x y) |y⟩` to its share
(`PolynomialSharing.transversalFourier_apply`). -/
noncomputable def transversalFourier (χ : AddChar F ℂ) (c : ι → F) :
    Matrix (ι → F) (ι → F) ℂ :=
  of fun y x => χ (∑ i, c i * x i * y i)

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The transversal Fourier transform is a product of single-site gates. -/
theorem transversalFourier_apply (χ : AddChar F ℂ) (c : ι → F) (y x : ι → F) :
    transversalFourier χ c y x = ∏ i, χ (c i * x i * y i) := by
  rw [transversalFourier, of_apply, addChar_sum]

/-- The (unnormalized) **logical Fourier gate** `|s⟩ ↦ ∑_t χ (c s t) |t⟩` on one qudit. -/
noncomputable def logicalFourier (χ : AddChar F ℂ) (c : F) : Matrix F F ℂ :=
  of fun t s => χ (c * s * t)

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficient vectors of the polynomials of degree less than `k` with constant term `s`. -/
def secretCoeffs (k : ℕ) (s : F) : Finset (Fin k → F) :=
  univ.filter fun c => ∀ (j : Fin k) (h : (j : ℕ) < 1), c j = (fun _ : Fin 1 => s) ⟨j, h⟩

omit [Field F] [Fintype ι] [DecidableEq ι] in
theorem mem_secretCoeffs {k : ℕ} {s : F} {c : Fin k → F} :
    c ∈ secretCoeffs k s ↔ ∀ j : Fin k, (j : ℕ) = 0 → c j = s := by
  simp only [secretCoeffs, mem_filter, mem_univ, true_and]
  exact ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩

omit [Field F] [Fintype ι] [DecidableEq ι] in
theorem card_secretCoeffs {k : ℕ} (hk : 1 ≤ k) (s : F) :
    #(secretCoeffs k s) = Fintype.card F ^ (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : secretCoeffs (k + 1) s = univ.map
      ⟨Fin.cons s, Fin.cons_right_injective (α := fun _ : Fin (k + 1) => F) s⟩ := by
    ext c
    rw [mem_secretCoeffs, mem_map]
    refine ⟨fun h => ⟨Fin.tail c, mem_univ _, ?_⟩, ?_⟩
    · change Fin.cons s (Fin.tail c) = c
      rw [← h 0 rfl]
      exact Fin.cons_self_tail c
    · rintro ⟨c', -, rfl⟩ j hj
      obtain rfl : j = 0 := Fin.ext hj
      rfl
  rw [this, card_map, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel]

/-- The amplitudes of an operator applied to `|s̄⟩`: the sum over the polynomials with constant
term `s`. -/
theorem mulVec_shareState_apply (M : Matrix (ι → F) (ι → F) ℂ) (k : ℕ) (s : F) (y : ι → F) :
    (M *ᵥ shareState α k s) y =
      ∑ c ∈ secretCoeffs k s, M y (LinearCode.evalWord α c) := by
  rw [shareState, LinearCode.polyCodeword, mulVec_sum, Finset.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [mulVec_single_one]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem sum_mul_evalWord_mul (lam : F) {k : ℕ} (c : Fin k → F) (y : ι → F) :
    ∑ i, lam * nodeWeight α (some i) * LinearCode.evalWord α c i * y i =
      lam * ∑ j : Fin k, c j * dualMoment α y j := by
  simp only [LinearCode.evalWord, dualMoment, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- On a share vector of the complementary threshold, the exponent is `-u₀ s t`. -/
theorem sum_mul_dualMoment_of_isShare (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {k k' : ℕ} (hk : 1 ≤ k) (hkk : k + k' ≤ Fintype.card ι + 1) {s t : F} {c : Fin k → F}
    (hc : c ∈ secretCoeffs k s) {y : ι → F} (hy : IsShare α k' t y) :
    ∑ j : Fin k, c j * dualMoment α y j = -(nodeWeight α none * (s * t)) := by
  obtain ⟨h, hh, hh0, hhy⟩ := hy
  have hf0 : (LinearCode.coeffPoly c).eval 0 = s := by
    rw [← coeff_zero_eq_eval_zero, LinearCode.coeff_coeffPoly,
      dite_eq_left (show 0 < k by omega)]
    exact mem_secretCoeffs.1 hc _ rfl
  rw [← hf0, ← hh0, ← sum_nodeWeight_mul_eval_mul_eval hα h0 hkk
    (mem_degreeLT.2 (LinearCode.degree_coeffPoly_lt c)) hh]
  simp only [dualMoment, LinearCode.eval_coeffPoly, ← hhy, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- **Character sums over the secret-`s` polynomials**: if a coefficient of positive degree
appears in the exponent, the sum vanishes. -/
theorem sum_secretCoeffs_addChar_eq_zero {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (s : F)
    {m : Fin k → F} (j : Fin k) (hj : (j : ℕ) ≠ 0) (hm : m j ≠ 0) :
    ∑ c ∈ secretCoeffs k s, χ (∑ l, c l * m l) = 0 := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hχ
  set e : Fin k → F := Pi.single j (a / m j)
  have hmem : ∀ c, c + e ∈ secretCoeffs k s ↔ c ∈ secretCoeffs k s := by
    intro c
    simp only [mem_secretCoeffs, Pi.add_apply]
    refine forall_congr' fun l => imp_congr_right fun hl => ?_
    have : e l = 0 := Pi.single_eq_of_ne (fun h => hj (by rw [← h]; exact hl)) _
    rw [this, add_zero]
  have hshift : ∀ c, χ (∑ l, (c + e) l * m l) = χ a * χ (∑ l, c l * m l) := by
    intro c
    have : ∑ l, (c + e) l * m l = a + ∑ l, c l * m l := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e, Pi.single_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, div_mul_cancel₀ _ hm]
      ring
    rw [this, AddChar.map_add_eq_mul]
  have h1 : ∑ c ∈ secretCoeffs k s, χ (∑ l, (c + e) l * m l) =
      ∑ c ∈ secretCoeffs k s, χ (∑ l, c l * m l) :=
    Finset.sum_nbij' (· + e) (· - e) (fun c hc => (hmem c).2 hc)
      (fun c hc => (hmem (c - e)).1 (by rwa [sub_add_cancel]))
      (fun c _ => add_sub_cancel_right c e) (fun c _ => sub_add_cancel c e) fun _ _ => rfl
  simp only [hshift, ← Finset.mul_sum] at h1
  have h2 : (χ a - 1) * ∑ c ∈ secretCoeffs k s, χ (∑ l, c l * m l) = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ha)

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The secret of a share vector is unique when there are at least `k` distinct nodes. -/
theorem IsShare.secret_eq (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {s s' : F} {x : ι → F} (h : IsShare α k s x) (h' : IsShare α k s' x) : s = s' := by
  obtain ⟨r, hr⟩ := exists_isRecombination hα hk
  rw [← h.sum_mul_eq hr, h'.sum_mul_eq hr]

/-- **The transversal Fourier transform changes the threshold `k` into `n + 1 - k`**
(Crépeau-Gottesman-Smith 2002; Gottesman, Section 21.3). With the site coefficients
`λ u_i`, where `u` are the dual weights of the nodes `(0, α)` (`PolynomialSharing.nodeWeight`),
the transversal Fourier transform maps the encoded state `|s̄⟩` of threshold `k` to
`|F|^{k-1} ∑_t χ (-λ u₀ s t) |t̄⟩` of threshold `k' = n + 1 - k`: it is the logical Fourier gate
with the coefficient `-λ u₀`, between the two codes. Thus the Fourier transform, the gate needed
with `CCZ` for the Toffoli gate, is transversal up to the change of the degree, and for `n = 2k - 1`
(the self-dual case of the CGS protocol) it is a logical gate of the code itself. -/
theorem transversalFourier_mulVec_shareState (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hkk : k + k' = Fintype.card ι + 1) {lam : F} (hlam : lam ≠ 0) (s : F) :
    transversalFourier χ (fun i => lam * nodeWeight α (some i)) *ᵥ shareState α k s =
      ((Fintype.card F : ℂ) ^ (k - 1)) •
        ∑ t, χ (-(lam * nodeWeight α none) * s * t) • shareState α k' t := by
  funext y
  rw [mulVec_shareState_apply]
  simp only [transversalFourier, of_apply, sum_mul_evalWord_mul, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  by_cases hy : ∃ t, IsShare α k' t y
  · obtain ⟨t, ht⟩ := hy
    have hterm : ∀ c ∈ secretCoeffs k s, χ (lam * ∑ j, c j * dualMoment α y j) =
        χ (lam * -(nodeWeight α none * (s * t))) := fun c hc => by
      rw [sum_mul_dualMoment_of_isShare hα h0 hk hkk.le hc ht]
    rw [sum_congr rfl hterm, sum_const, card_secretCoeffs hk, nsmul_eq_mul,
      Finset.sum_eq_single t]
    · rw [shareState_apply_of_isShare hα (by omega) ht, mul_one]
      push_cast
      congr 2
      ring
    · intro t' _ ht'
      rw [shareState_apply_of_not_isShare hk' fun h => ht' (h.secret_eq hα (by omega) ht),
        mul_zero]
    · simp
  · push Not at hy
    obtain ⟨j, hj1, hjk, hjm⟩ : ∃ j, 1 ≤ j ∧ j < k ∧ dualMoment α y j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht⟩ := exists_isShare_of_dualMoment_eq_zero hα h0 hk (by omega)
        fun j hj hjk => hcon j hj hjk
      exact hy t (by rwa [show k' = Fintype.card ι + 1 - k by omega])
    have hsum := sum_secretCoeffs_addChar_eq_zero hχ (k := k) s
      (m := fun l => lam * dualMoment α y l) ⟨j, hjk⟩ (by simp; omega)
      (mul_ne_zero hlam hjm)
    have hl : ∀ c : Fin k → F, lam * ∑ l : Fin k, c l * dualMoment α y l =
        ∑ l : Fin k, c l * (lam * dualMoment α y l) := fun c => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun l _ => by ring
    simp only [hl, hsum]
    rw [Finset.sum_eq_zero fun t _ => by
      rw [shareState_apply_of_not_isShare hk' (hy t), mul_zero], mul_zero]

end Fourier

/-! ### Operators on one block -/

section Blocks

variable {Y : Type} [DecidableEq Y] {B : Type} [Fintype B] [DecidableEq B]

/-- The operator `M` on the block `b₀` and the identity on the other blocks. -/
def blockOp (b₀ : B) (M : Matrix Y Y ℂ) : Matrix (B → Y) (B → Y) ℂ :=
  of fun y x => if ∀ b, b ≠ b₀ → y b = x b then M (y b₀) (x b₀) else 0

theorem blockOp_smul (b₀ : B) (a : ℂ) (M : Matrix Y Y ℂ) :
    blockOp b₀ (a • M) = a • blockOp b₀ M := by
  ext y x
  simp only [blockOp, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- A row of a block operator: the sum runs over the block `b₀`. -/
theorem sum_blockOp_mul [Fintype Y] (b₀ : B) (M : Matrix Y Y ℂ) (y : B → Y) (g : (B → Y) → ℂ) :
    ∑ x, blockOp b₀ M y x * g x = ∑ z, M (y b₀) z * g (Function.update y b₀ z) := by
  simp only [blockOp, of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => x b₀) (fun z : Y => Function.update y b₀ z)
    (fun _ _ => mem_univ _) (fun z _ => ?_) (fun x hx => ?_) (fun z _ => ?_) (fun x hx => ?_)
  · rw [mem_filter]
    exact ⟨mem_univ _, fun b hb => (Function.update_of_ne hb _ _).symm⟩
  · have h := (mem_filter.1 hx).2
    funext b
    by_cases hb : b = b₀
    · subst hb
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hb, h b hb]
  · exact Function.update_self _ _ _
  · have h := (mem_filter.1 hx).2
    congr 2
    funext b
    by_cases hb : b = b₀
    · subst hb
      rw [Function.update_self]
    · rw [Function.update_of_ne hb, h b hb]

/-- A column of a block operator: the sum runs over the block `b₀`. -/
theorem sum_mul_blockOp [Fintype Y] (b₀ : B) (M : Matrix Y Y ℂ) (x : B → Y) (g : (B → Y) → ℂ) :
    ∑ y, g y * blockOp b₀ M y x = ∑ z, g (Function.update x b₀ z) * M z (x b₀) := by
  have h : ∀ y, blockOp b₀ M y x = blockOp b₀ Mᵀ x y := fun y => by
    simp only [blockOp, of_apply, transpose_apply, eq_comm]
  simp only [h, mul_comm (g _), sum_blockOp_mul, transpose_apply]

omit [DecidableEq Y] in
theorem prod_apply_update {Z : Type} (φ : B → Z → ℂ) (y : B → Z) (b₀ : B) (z : Z) :
    ∏ b, φ b (Function.update y b₀ z b) = φ b₀ z * ∏ b ∈ univ.erase b₀, φ b (y b) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ b₀), Function.update_self]
  congr 1
  exact prod_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]

end Blocks

/-! ### Logical gates on one block of the encoded data -/

section Encoded

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F} {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq ι] [DecidableEq B] in
variable (α) in
/-- The (unnormalized) **encoder of blocks with the thresholds `κ b`**: the column of the
logical basis vector `s` is `⨂ b, |(s b)‾⟩` with the block `b` shared with threshold `κ b`. -/
noncomputable def encoderMixed (κ : B → ℕ) : Matrix (B → ι → F) (B → F) ℂ :=
  of fun x s => ∏ b, shareState α (κ b) (s b) (x b)

omit [DecidableEq ι] [DecidableEq B] in
theorem encoderMixed_const (k : ℕ) : encoderMixed (B := B) α (fun _ => k) = encoder α k := rfl

/-- **A transversal operator on one block changes that block's code**: if `M` maps every
threshold-`κ b₀` encoded state `|s̄⟩` to `∑_t L t s |t̄⟩` in the threshold-`k'` code, then `M` on
the shares of the block `b₀` acts as `L` on the logical block `b₀`, from the encoder with the
thresholds `κ` to the encoder with the threshold of `b₀` replaced by `k'`. -/
theorem blockOp_mul_encoderMixed {κ : B → ℕ} {k' : ℕ} {M : Matrix (ι → F) (ι → F) ℂ}
    {L : Matrix F F ℂ} (b₀ : B)
    (hML : ∀ s, M *ᵥ shareState α (κ b₀) s = ∑ t, L t s • shareState α k' t) :
    blockOp b₀ M * encoderMixed α κ = encoderMixed α (Function.update κ b₀ k') * blockOp b₀ L := by
  ext y s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [encoderMixed, of_apply]
  rw [sum_blockOp_mul, sum_mul_blockOp]
  simp only [prod_apply_update (fun b w => shareState α (κ b) (s b) w),
    prod_apply_update (fun b w => shareState α (Function.update κ b₀ k' b) w (y b)),
    Function.update_self]
  have hrest : ∏ b ∈ univ.erase b₀, shareState α (Function.update κ b₀ k' b) (s b) (y b) =
      ∏ b ∈ univ.erase b₀, shareState α (κ b) (s b) (y b) :=
    Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]
  rw [hrest]
  have h := congrFun (hML (s b₀)) (y b₀)
  rw [mulVec, dotProduct, Finset.sum_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  calc ∑ z, M (y b₀) z * (shareState α (κ b₀) (s b₀) z *
          ∏ b ∈ univ.erase b₀, shareState α (κ b) (s b) (y b))
      = (∑ z, M (y b₀) z * shareState α (κ b₀) (s b₀) z) *
          ∏ b ∈ univ.erase b₀, shareState α (κ b) (s b) (y b) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun z _ => by ring
    _ = _ := by
        rw [h, Finset.sum_mul]
        exact sum_congr rfl fun t _ => by ring

/-- **The transversal Fourier transform on one block of a mixed-threshold encoding** changes the
threshold of that block from `κ b₀` to `k' = n + 1 - κ b₀` and acts as the logical Fourier gate
with the coefficient `-λ u₀` on it, up to the factor `|F|^{κ b₀ - 1}`. -/
theorem blockOp_transversalFourier_mul_encoderMixed (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {κ : B → ℕ} {b₀ : B} {k' : ℕ}
    (hk : 1 ≤ κ b₀) (hk' : 1 ≤ k') (hkk : κ b₀ + k' = Fintype.card ι + 1) {lam : F}
    (hlam : lam ≠ 0) :
    blockOp b₀ (transversalFourier χ fun i => lam * nodeWeight α (some i)) * encoderMixed α κ =
      ((Fintype.card F : ℂ) ^ (κ b₀ - 1)) •
        (encoderMixed α (Function.update κ b₀ k') *
          blockOp b₀ (logicalFourier χ (-(lam * nodeWeight α none)))) := by
  rw [← Matrix.mul_smul, ← blockOp_smul]
  refine blockOp_mul_encoderMixed b₀ (fun s => ?_)
  rw [transversalFourier_mulVec_shareState hα h0 hχ hk hk' hkk hlam s, Finset.smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_apply, logicalFourier, of_apply, smul_smul, smul_eq_mul]

/-- **The transversal Fourier transform on one block of a self-dual sharing** (`n = 2k - 1`, the
CGS parameters `n = 4t + 1`, `k = 2t + 1`): it acts on the encoded blocks as the logical Fourier
gate with the coefficient `-λ u₀` on that block, up to the factor `|F|^{k-1}`. -/
theorem blockOp_transversalFourier_mul_encoder (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    (hkk : k + k = Fintype.card ι + 1) {lam : F} (hlam : lam ≠ 0) (b₀ : B) :
    blockOp b₀ (transversalFourier χ fun i => lam * nodeWeight α (some i)) * encoder α k =
      ((Fintype.card F : ℂ) ^ (k - 1)) •
        (encoder α k * blockOp b₀ (logicalFourier χ (-(lam * nodeWeight α none)))) := by
  have h := blockOp_transversalFourier_mul_encoderMixed (κ := fun _ : B => k) (b₀ := b₀) hα h0 hχ
    hk hk hkk hlam
  rwa [Function.update_eq_self b₀ fun _ : B => k] at h

end Encoded

/-! ### The Toffoli gate from the Fourier transform and `CCZ` -/

section Toffoli

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The (generalized) **Toffoli gate** `|s₀, s₁, s₂⟩ ↦ |s₀, s₁, s₂ + e s₀ s₁⟩`. -/
def toffoliPerm (e : F) : Equiv.Perm (Fin 3 → F) where
  toFun s := ![s 0, s 1, s 2 + e * s 0 * s 1]
  invFun s := ![s 0, s 1, s 2 - e * s 0 * s 1]
  left_inv s := by
    funext i
    fin_cases i <;> simp
  right_inv s := by
    funext i
    fin_cases i <;> simp

omit [Fintype F] [DecidableEq F] in
theorem eq_toffoliPerm_iff {e : F} {y x : Fin 3 → F} :
    y = toffoliPerm e x ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 + e * x 0 * x 1 := by
  constructor
  · rintro rfl
    simp [toffoliPerm]
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [toffoliPerm, h0, h1, h2]

/-- **The Toffoli gate is the `CCZ`-type gate conjugated by the Fourier transform on the
target** (Gottesman, Section 21.3; the qudit form): for a nontrivial character `χ` and `c ≠ 0`,
`F_{-c} · CCZ_γ · F_c = |F| · Toffoli_{γ/c}` with the (unnormalized) logical Fourier gates
`F_c = logicalFourier χ c` on the third qudit (`F_{-c} F_c = |F|`). -/
theorem blockOp_logicalFourier_mul_cczPhase_mul {χ : AddChar F ℂ} (hχ : χ ≠ 1) {c : F}
    (hc : c ≠ 0) (γ : F) :
    blockOp 2 (logicalFourier χ (-c)) * cczPhase χ γ * blockOp 2 (logicalFourier χ c) =
      (Fintype.card F : ℂ) • Qudit.permMatrix (toffoliPerm (γ / c)) := by
  ext y x
  have hterm : ∀ z, (blockOp 2 (logicalFourier χ (-c)) * cczPhase χ γ :
      Matrix (Fin 3 → F) (Fin 3 → F) ℂ) y z *
      blockOp 2 (logicalFourier χ c) z x = blockOp 2 (logicalFourier χ (-c)) y z *
        (χ (γ * z 0 * z 1 * z 2) * blockOp 2 (logicalFourier χ c) z x) := fun z => by
    rw [cczPhase, mul_diagonal, mul_assoc]
  have hu0 : ∀ w : F, Function.update y 2 w 0 = y 0 := fun w =>
    Function.update_of_ne (by decide) _ _
  have hu1 : ∀ w : F, Function.update y 2 w 1 = y 1 := fun w =>
    Function.update_of_ne (by decide) _ _
  have hcond : ∀ w : F, (∀ b, b ≠ 2 → Function.update y 2 w b = x b) ↔
      (y 0 = x 0 ∧ y 1 = x 1) := fun w => by
    refine ⟨fun h => ⟨by simpa [hu0] using h 0 (by decide), by simpa [hu1] using h 1 (by decide)⟩,
      fun ⟨h0, h1⟩ b hb => ?_⟩
    fin_cases b
    · simpa [hu0] using h0
    · simpa [hu1] using h1
    · exact absurd rfl hb
  rw [Matrix.mul_apply, sum_congr rfl fun z _ => hterm z, sum_blockOp_mul]
  simp only [blockOp, of_apply, hcond, Function.update_self, hu0, hu1, logicalFourier]
  rw [Matrix.smul_apply, Qudit.permMatrix_apply, smul_eq_mul]
  simp only [eq_toffoliPerm_iff]
  by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
  · have hsum : ∀ w : F, χ (-c * w * y 2) * (χ (γ * y 0 * y 1 * w) * χ (c * x 2 * w)) =
        χ (w * (c * x 2 + γ * y 0 * y 1 - c * y 2)) := fun w => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [ite_eq_left h01, hsum]
    rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hχ)]
    have hZ : c * (x 2 + γ / c * x 0 * x 1) = c * x 2 + γ * y 0 * y 1 := by
      rw [h01.1, h01.2]
      field_simp
    have hkey : c * x 2 + γ * y 0 * y 1 - c * y 2 = 0 ↔
        (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 + γ / c * x 0 * x 1) := by
      rw [sub_eq_zero, ← hZ, eq_comm, mul_right_inj' hc]
      exact ⟨fun h => ⟨h01.1, h01.2, h⟩, fun h => h.2.2⟩
    by_cases h2 : c * x 2 + γ * y 0 * y 1 - c * y 2 = 0
    · rw [ite_eq_left h2, ite_eq_left (hkey.1 h2), mul_one]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 (hkey.2 h), mul_zero, Nat.cast_zero]
  · rw [ite_eq_right fun h => h01 ⟨h.1, h.2.1⟩, mul_zero]
    exact Finset.sum_eq_zero fun w _ => by rw [ite_eq_right h01, mul_zero, mul_zero]

end Toffoli

/-! ### The Toffoli gate on polynomial sharings -/

section Gadget

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

omit [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem injectPost_smul_left {X : Type} [AddGroup X] [Fintype X] [DecidableEq X] (a : ℂ)
    (v w : X → ℂ) (m : X) : injectPost (a • v) w m = a • injectPost v w m := by
  funext x
  simp only [injectPost_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype F] [DecidableEq F] in
theorem nodeWeight_ne_zero (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) (o : Option ι) :
    nodeWeight α o ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.2 fun _ ho' =>
    sub_ne_zero.2 ((extNode_injective hα h0).ne (ne_of_mem_erase ho').symm))

/-- **Secure evaluation of the Toffoli gate on self-dual polynomial sharings, honest players**
(Crépeau-Gottesman-Smith 2002; Gottesman, Section 21.3). Take `n = 2k - 1` players with distinct
nonzero nodes (the CGS parameters `n = 4t + 1`, `k = 2t + 1`), and three encoded data blocks
`encoder α k *ᵥ v`. The players

1. apply the transversal Fourier transform with the coefficients `u_i` to their shares of the
   target block (logical Fourier gate `F_c`, `c = -u₀`);
2. inject the `CCZ`-type gate with the encoded magic state, measuring and broadcasting the magic
   shares `y` (share vectors of the outcome `m`) and applying the transversal diagonal Clifford
   correction (`PolynomialSharing.transversalQuad_mulVec_injectPost`);
3. apply the transversal Fourier transform with the coefficients `-u_i` to the target block
   (logical `F_{-c}`).

The result is the encoded output of the **Toffoli gate** `|s₀, s₁, s₂⟩ ↦ |s₀, s₁, s₂ + (γ/c) s₀ s₁⟩`
(`PolynomialSharing.blockOp_logicalFourier_mul_cczPhase_mul`), up to the factor
`|F|^{2k-1} χ (γ m₀ m₁ m₂)` of the unnormalized gates. -/
theorem toffoli_mulVec_encoder (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (hkk : k + k = Fintype.card ι + 1)
    {r r' : ι → F} (hr : IsRecombination α k r) (hr' : IsRecombination α (k + k - 1) r')
    (γ : F) {m : Fin 3 → F} {y : Fin 3 → ι → F} (hy : IsShareVec α k m y)
    (v : (Fin 3 → F) → ℂ) :
    blockOp 2 (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
        (transversalQuad χ r r' (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
              (encoder α k *ᵥ v))
            (encoder α k *ᵥ cczMagic χ γ) y) =
      ((Fintype.card F : ℂ) ^ (2 * k - 1) * χ (γ * m 0 * m 1 * m 2)) •
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  have hc : -(1 * nodeWeight α none) ≠ 0 :=
    neg_ne_zero.2 (by rw [one_mul]; exact nodeWeight_ne_zero hα h0 none)
  have h1 := blockOp_transversalFourier_mul_encoder hα h0 hχ hk hkk (lam := 1) one_ne_zero
    (2 : Fin 3)
  have h2 := blockOp_transversalFourier_mul_encoder hα h0 hχ hk hkk (lam := -1)
    (neg_ne_zero.2 one_ne_zero) (2 : Fin 3)
  simp only [one_mul, neg_one_mul, neg_neg] at h1 h2
  have hT := blockOp_logicalFourier_mul_cczPhase_mul hχ (c := -nodeWeight α none)
    (by simpa using hc) γ
  rw [neg_neg] at hT
  have s1 : ∀ w : (Fin 3 → F) → ℂ,
      blockOp (2 : Fin 3) (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
      (encoder α k *ᵥ w) = ((Fintype.card F : ℂ) ^ (k - 1)) • (encoder α k *ᵥ
        (blockOp 2 (logicalFourier χ (-nodeWeight α none)) *ᵥ w)) := fun w => by
    rw [mulVec_mulVec, h1, smul_mulVec, ← mulVec_mulVec]
  have s3 : ∀ w : (Fin 3 → F) → ℂ,
      blockOp (2 : Fin 3) (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
      (encoder α k *ᵥ w) = ((Fintype.card F : ℂ) ^ (k - 1)) • (encoder α k *ᵥ
        (blockOp 2 (logicalFourier χ (nodeWeight α none)) *ᵥ w)) := fun w => by
    rw [mulVec_mulVec, h2, smul_mulVec, ← mulVec_mulVec]
  have hlog : blockOp 2 (logicalFourier χ (nodeWeight α none)) *ᵥ (cczPhase χ γ *ᵥ
      (blockOp 2 (logicalFourier χ (-nodeWeight α none)) *ᵥ v)) =
      (Fintype.card F : ℂ) • (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, hT, smul_mulVec]
  rw [s1, injectPost_smul_left, mulVec_smul,
    transversalQuad_mulVec_injectPost hα hk (by omega) hr hr' χ γ hy, mulVec_smul, mulVec_smul,
    s3, hlog, mulVec_smul]
  simp only [smul_smul]
  congr 1
  rw [show 2 * k - 1 = (k - 1) + (k - 1) + 1 by omega, pow_add, pow_add, pow_one]
  ring

end Gadget

end PolynomialSharing
