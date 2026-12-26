/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordStatDist
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The purification of independent noise

Gottesman's independent error model (Section 15.8.2) purifies the quantum operation of every
location with an environment of its own (eq. (15.33)). This file carries out the purification for
the quantum Clifford circuits of `FTQCLean.FT.Tower.PhaseCircuit`, with a bath shared by all
locations, and builds from it the coherent noise `QCoh.QNoise` of every independent model: noise
in Kraus form with environment amplitudes that may depend on the recorded bit, pure locations
with an idle bath, and channels close to ideal in diamond norm.

## Main definitions

* `QCoh.Bath K`: the Hilbert space `ℓ²` of the finite words of Kraus labels, with the isometries
  `QCoh.bathS k` (prepend `k`) of pairwise orthogonal ranges (`QCoh.inner_bathS`).
* `QCoh.slotSum`: a location whose Kraus operators carry a label, recorded in the bath.
* `QCoh.QNoise.ofKraus`: **the coherent noise of independent noise**: the location `l` acts by
  `∑_k M_{l k} ⊗ S_k` for isometries `S_k` of the bath with orthogonal ranges, its ideal part is
  the ideal location with the bath operators `∑_k c_{l k b} S_k`.

## Main statements

* `QCoh.QNoise.ofKraus_isIsometric`: the purified noise is isometric.
* `QCoh.QNoise.norm_sq_ofKraus_evolution_apply`, `QCoh.QNoise.outDistQ_ofKraus`: tracing out the
  bath gives the Born rule over Kraus labels and records.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.38).
-/

open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### The bath: a Hilbert space with isometries of orthogonal ranges -/

section Bath

/-- **The bath** of independent noise with Kraus labels in `K`: the Hilbert space `ℓ²(K*)` of
the finite words of labels, the record of the Kraus labels of the locations so far. -/
abbrev Bath (K : Type) : Type := lp (fun _ : List K => ℂ) 2

/-- The bath is not trivial: it contains the empty word. -/
instance (K : Type) : Nontrivial (Bath K) := by
  classical
  exact ⟨⟨lp.single 2 [] 1, 0, fun h => by
    have := congrArg (fun f : Bath K => f []) h
    simp at this⟩⟩

variable {K : Type} [DecidableEq K]

/-- Prepending the label `k` to the words: `(consFun k f) (k w) = f w`, zero elsewhere. -/
def consFun (k : K) (f : List K → ℂ) : List K → ℂ
  | [] => 0
  | k' :: w => if k' = k then f w else 0

/-- Prepending `k` and reading the word `k w` gives back the value at `w`. -/
theorem consFun_cons (k : K) (f : List K → ℂ) (w : List K) : consFun k f (k :: w) = f w := by
  simp [consFun]

/-- Prepending `k` gives zero on the words that do not start with `k`. -/
theorem consFun_eq_zero (k : K) (f : List K → ℂ) {w : List K}
    (hw : w ∉ Set.range (List.cons k)) :
    consFun k f w = 0 := by
  cases w with
  | nil => rfl
  | cons k' w =>
    have : k' ≠ k := fun h => hw ⟨w, by rw [h]⟩
    simp [consFun, this]

/-- Prepending a label keeps a square-summable family square summable. -/
theorem memℓp_consFun (k : K) (f : Bath K) : Memℓp (consFun k f) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have h := (memℓp_gen_iff hp).mp f.property
  refine ((List.cons_injective (a := k)).summable_iff fun w hw => ?_).mp ?_
  · rw [consFun_eq_zero k f hw]; simp
  · convert h using 1
    funext w
    simp [consFun_cons]

/-- The isometry `|w⟩ ↦ |k w⟩` of the bath. -/
noncomputable def consL (k : K) : Bath K →ₗ[ℂ] Bath K where
  toFun f := ⟨consFun k f, memℓp_consFun k f⟩
  map_add' f g := by
    ext w
    change consFun k (⇑(f + g)) w = consFun k f w + consFun k g w
    rw [lp.coeFn_add]
    cases w with
    | nil => simp [consFun]
    | cons k' w => by_cases h : k' = k <;> simp [consFun, h]
  map_smul' c f := by
    ext w
    change consFun k (⇑(c • f)) w = c • consFun k f w
    rw [lp.coeFn_smul]
    cases w with
    | nil => simp [consFun]
    | cons k' w => by_cases h : k' = k <;> simp [consFun, h]

/-- The values of the prepending map. -/
theorem consL_apply (k : K) (f : Bath K) (w : List K) : consL k f w = consFun k f w := rfl

/-- Prepending a label preserves inner products, and prepending distinct labels gives
orthogonal vectors. -/
theorem inner_consL (k k' : K) (f g : Bath K) :
    ⟪consL k f, consL k' g⟫_ℂ = if k = k' then ⟪f, g⟫_ℂ else 0 := by
  rw [lp.inner_eq_tsum]
  split_ifs with h
  · subst h
    rw [lp.inner_eq_tsum, ← (List.cons_injective (a := k)).tsum_eq]
    · simp [consL_apply, consFun_cons]
    · intro w hw
      by_contra hr
      exact hw (by dsimp only; rw [consL_apply, consFun_eq_zero k f hr, inner_zero_left])
  · convert tsum_zero with w
    cases w with
    | nil => simp [consL_apply, consFun]
    | cons a w =>
      by_cases ha : a = k
      · subst ha; simp [consL_apply, consFun, h]
      · simp [consL_apply, consFun, ha]

/-- The isometries `S k` of the bath, with pairwise orthogonal ranges. -/
noncomputable def bathS (k : K) : Bath K →ₗᵢ[ℂ] Bath K :=
  (consL k).isometryOfInner fun f g => by simp [inner_consL]

/-- **The isometries of the bath have pairwise orthogonal ranges.** -/
theorem inner_bathS (k k' : K) (f g : Bath K) :
    ⟪bathS k f, bathS k' g⟫_ℂ = if k = k' then ⟪f, g⟫_ℂ else 0 :=
  inner_consL k k' f g

end Bath

/-! ### Gram identities -/

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product of two combinations of the same vectors. -/
theorem inner_sum_smul_sum_smul {n : Type} [Fintype n] (a a' : n → ℂ) (v : n → H) :
    ⟪∑ y, a y • v y, ∑ y', a' y' • v y'⟫_ℂ =
      ∑ y, ∑ y', star (a y) * a' y' * ⟪v y, v y'⟫_ℂ := by
  rw [sum_inner]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [inner_smul_right, ← mul_assoc]
  rfl

/-- **The Gram identity of a Kraus family on vectors of a Hilbert space**: if
`∑_j X_jᴴ X_j = c`, then `∑_j ∑_x ‖∑_y (X_j)_{xy} v_y‖² = c ∑_y ‖v_y‖²`. -/
theorem sum_norm_sq_sum_smul_eq {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]
    {X : J → Matrix n n ℂ} {c : ℝ} (hX : ∑ j, (X j)ᴴ * X j = (c : ℂ) • 1) (v : n → H) :
    ∑ j, ∑ x, ‖∑ y, X j x y • v y‖ ^ 2 = c * ∑ y, ‖v y‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  simp only [e, inner_sum_smul_sum_smul]
  have hent : ∀ y y', ∑ j, ∑ x, star (X j x y) * X j x y' = if y = y' then (c : ℂ) else 0 := by
    intro y y'
    have := congrFun (congrFun hX y) y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  have hswap : ∀ f : J → n → n → n → ℂ,
      ∑ j, ∑ x, ∑ y, ∑ y', f j x y y' = ∑ y, ∑ y', ∑ j, ∑ x, f j x y y' := by
    intro f
    have h1 : ∀ j, ∑ x, ∑ y, ∑ y', f j x y y' = ∑ y, ∑ y', ∑ x, f j x y y' := fun j => by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  rw [hswap]
  simp only [← sum_mul, hent, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]

/-- **The Gram inequality of a sub-normalized Kraus family**: if `c - ∑_j X_jᴴ X_j` is positive
semidefinite, then `∑_j ∑_x ‖∑_y (X_j)_{xy} v_y‖² ≤ c ∑_y ‖v_y‖²`. -/
theorem sum_norm_sq_sum_smul_le {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]
    {X : J → Matrix n n ℂ} {c : ℝ} (hX : ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j).PosSemidef)
    (v : n → H) :
    ∑ j, ∑ x, ‖∑ y, X j x y • v y‖ ^ 2 ≤ c * ∑ y, ‖v y‖ ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R : Matrix n n ℂ, (c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j = Rᴴ * R := by
    refine ⟨CFC.sqrt ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j), ?_⟩
    have hs := (CFC.sqrt_nonneg ((c : ℂ) • 1 - ∑ j, (X j)ᴴ * X j)).posSemidef.isHermitian.eq
    rw [hs, CFC.sqrt_mul_sqrt_self _ hX.nonneg]
  have h := sum_norm_sq_sum_smul_eq (X := fun o : Option J => o.elim R X) (c := c) (by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← hR]
    abel) v
  rw [Fintype.sum_option] at h
  have h0 : 0 ≤ ∑ x, ‖∑ y, R x y • v y‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  simp only [Option.elim] at h
  linarith

/-- The squared norm of a sum of images under isometries with pairwise orthogonal ranges. -/
theorem norm_sq_sum_isometry {J : Type} [Fintype J] (S : J → H →ₗᵢ[ℂ] H)
    (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0) (w : J → H) :
    ‖∑ j, S j (w j)‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  simp only [e]
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum, sum_eq_single j (fun j' _ hj' => horth j j' (Ne.symm hj') _ _)
    (fun h => absurd (mem_univ j) h), LinearIsometry.inner_map_map]

end Gram

section Slot

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

/-- A location whose Kraus operators carry a label `j`, the label being recorded in the bath by
the isometry `S j`: `∑_j slotOp l (X j) (S j)`. -/
noncomputable def slotSum (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) : CoherentTower.Op (Cfg L Q) H :=
  ∑ j, slotOp l (X j) fun _ => (S j).toContinuousLinearMap

/-- The components of a labelled location. -/
theorem slotSum_apply (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    slotSum l X S Ψ p =
      ∑ j, S j (∑ y, X j (p.1 l) p.2 y • Ψ (Function.update p.1 l false, y)) := by
  rw [slotSum, _root_.sum_apply, sum_apply']
  refine sum_congr rfl fun j _ => ?_
  rw [slotOp_apply, map_sum]
  simp only [map_smul, LinearIsometry.coe_toContinuousLinearMap]

/-- Regrouping a triple sum over bits, configurations and labels by label-bit pairs. -/
theorem sum_bool_sum_sum_comm {n : Type} [Fintype n] (f : J → Bool → n → ℝ) :
    ∑ b : Bool, ∑ x : n, ∑ j : J, f j b x = ∑ p : J × Bool, ∑ x : n, f p.1 p.2 x := by
  rw [Fintype.sum_prod_type]
  calc ∑ b : Bool, ∑ x : n, ∑ j : J, f j b x = ∑ b : Bool, ∑ j : J, ∑ x : n, f j b x :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The squared norm of a labelled location, register by register. -/
theorem norm_sq_slotSum (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (S : J → H →ₗᵢ[ℂ] H) (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    (Ψ : StateSp (Cfg L Q) H) :
    ‖slotSum l X S Ψ‖ ^ 2 = ∑ s, if s l = false then
      ∑ p : J × Bool, ∑ x, ‖∑ y, X p.1 p.2 x y • Ψ (s, y)‖ ^ 2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_update_split l]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · have e : ∀ b, Function.update (Function.update s l b) l false = s := fun b => by
      rw [Function.update_idem, ← hs, Function.update_eq_self]
    simp only [slotSum_apply, Function.update_self, e, norm_sq_sum_isometry S horth]
    exact sum_bool_sum_sum_comm _
  · rfl

/-- **A sub-normalized labelled location has norm at most `√c`**: if
`c - ∑_{j, b} X_{j b}ᴴ X_{j b}` is positive semidefinite. -/
theorem norm_slotSum_le (l : L) {X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {S : J → H →ₗᵢ[ℂ] H} (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0) {c : ℝ}
    (hc : 0 ≤ c) (hX : ((c : ℂ) • 1 - ∑ j, ∑ b, (X j b)ᴴ * X j b).PosSemidef) :
    ‖slotSum l X S‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun Ψ => ?_
  have hX' : ((c : ℂ) • 1 - ∑ p : J × Bool, (X p.1 p.2)ᴴ * X p.1 p.2).PosSemidef := by
    rwa [Fintype.sum_prod_type]
  have hsq : ‖slotSum l X S Ψ‖ ^ 2 ≤ c * ‖Ψ‖ ^ 2 := by
    rw [norm_sq_slotSum l X S horth, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact sum_norm_sq_sum_smul_le hX' _
    · exact mul_nonneg hc (sum_nonneg fun _ _ => by positivity)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- **A normalized labelled location is isometric on the states whose cell is clear.** -/
theorem norm_slotSum_eq (l : L) {X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {S : J → H →ₗᵢ[ℂ] H} (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    (hX : ∑ j, ∑ b, (X j b)ᴴ * X j b = 1) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    ‖slotSum l X S Ψ‖ = ‖Ψ‖ := by
  have hX' : ∑ p : J × Bool, (X p.1 p.2)ᴴ * X p.1 p.2 = ((1 : ℝ) : ℂ) • 1 := by
    rw [Fintype.sum_prod_type, hX, Complex.ofReal_one, one_smul]
  have hsq : ‖slotSum l X S Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_slotSum l X S horth, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      sum_update_split l (fun s => ∑ y, ‖Ψ (s, y)‖ ^ 2)]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [sum_norm_sq_sum_smul_eq hX', one_mul, Fintype.sum_bool]
      have h0 : ∑ y, ‖Ψ (Function.update s l true, y)‖ ^ 2 = 0 :=
        sum_eq_zero fun y _ => by
          rw [hΨ _ (Function.update_self _ _ _), norm_zero]
          norm_num
      rw [h0, zero_add, ← hs, Function.update_eq_self]
    · rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end Slot

/-! ### The expansion of the evolution in Kraus labels -/

section Expansion

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type}

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A function of the records of the locations of `P` does not see the cell of a label outside
`P`. -/
theorem map_update_of_notMem {α : Type*} (f : L × Op Q → Bool → α) {P : List (L × Op Q)}
    {l : L} (hl : l ∉ P.map Prod.fst) (s : L → Bool) (b : Bool) :
    P.map (fun x => f x (Function.update s l b x.1)) = P.map fun x => f x (s x.1) :=
  List.map_congr_left fun x hx => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The time-ordered product of a program with one more location. -/
theorem prod_map_snoc {α : Type*} [Monoid α] (f : L × Op Q → α) (P : List (L × Op Q))
    (x : L × Op Q) : ((P ++ [x]).map f).reverse.prod = f x * (P.map f).reverse.prod := by
  simp

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A register is clear outside `P` and its last location exactly when, with the cell of that
location cleared, it is clear outside `P`. -/
theorem forall_notMem_snoc_iff {P : List (L × Op Q)} {x : L × Op Q} (s : L → Bool) :
    (∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false) ↔
      ∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false := by
  simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
  constructor
  · intro h l hl
    by_cases hlx : l = x.1
    · rw [hlx, Function.update_self]
    · rw [Function.update_of_ne hlx]
      exact h l ⟨hl, hlx⟩
  · intro h l hl
    have := h l hl.1
    rwa [Function.update_of_ne hl.2] at this

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The product of two operators is their composition. -/
theorem clm_mul_apply (f g : H →L[ℂ] H) (v : H) : (f * g) v = f (g v) := rfl

/-- **The evolution with fixed Kraus labels on a product input**: along a program `P` of
distinct locations, every location `x` acting with the Kraus operators `M x.1 (κ x.1)` and the
bath operator `E (κ x.1)`, the vector `|0⟩ ⊗ φ ⊗ h₀` is sent to the vector whose component at a
register clear outside `P` is `(K_{κ, s} φ)_y E_κ h₀`, `K_{κ, s}` the time-ordered product of
the Kraus operators and `E_κ` that of the bath operators. -/
theorem prod_slotOp_vec_apply (M : L → K → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (E : K → H →L[ℂ] H) (κ : L → K) (φ : (Q → F2) → ℂ) (h₀ : H) :
    ∀ P : List (L × Op Q), (P.map Prod.fst).Nodup → ∀ p : Cfg L Q,
      ((P.map fun x => slotOp x.1 (M x.1 (κ x.1)) fun _ => E (κ x.1)).reverse.prod
          (vec 0 φ h₀)) p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then
          ((P.map fun x => M x.1 (κ x.1) (p.1 x.1)).reverse.prod *ᵥ φ) p.2 •
            (P.map fun x => E (κ x.1)).reverse.prod h₀
        else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ p
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, List.not_mem_nil,
      not_false_eq_true, forall_const, one_mulVec]
    rw [one_apply_eq_self, vec_apply, one_apply_eq_self]
    have e : (p.1 = 0) ↔ ∀ l, p.1 l = false := funext_iff
    by_cases h : p.1 = 0
    · rw [ite_eq_left h, ite_eq_left (e.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mpr h'))]
  | append_singleton P x ih =>
    intro hnd p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    rw [prod_map_snoc, clm_mul_apply, slotOp_apply]
    simp only [ih hnd', map_update_of_notMem (fun x b => M x.1 (κ x.1) b) hx]
    have hiff := forall_notMem_snoc_iff (P := P) (x := x) p.1
    split_ifs with h1 h2 h2
    · rw [prod_map_snoc, prod_map_snoc, clm_mul_apply, ← mulVec_mulVec]
      simp only [map_smul, smul_smul, ← sum_smul]
      rfl
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · simp

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- **The bath vectors of distinct label sequences are orthogonal**: if the bath operators are
isometries with pairwise orthogonal ranges, the bath vectors `E_κ h` and `E_κ' h` along `P` are
orthogonal unless `κ` and `κ'` agree on `P`. -/
theorem inner_prod_bath [DecidableEq K] (E : K → H →L[ℂ] H)
    (hE : ∀ k k' u u', ⟪E k u, E k' u'⟫_ℂ = if k = k' then ⟪u, u'⟫_ℂ else 0) (κ κ' : L → K)
    (h : H) : ∀ P : List (L × Op Q),
      ⟪(P.map fun x => E (κ x.1)).reverse.prod h, (P.map fun x => E (κ' x.1)).reverse.prod h⟫_ℂ =
        if ∀ x ∈ P, κ x.1 = κ' x.1 then ⟪h, h⟫_ℂ else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P x ih =>
    rw [prod_map_snoc, prod_map_snoc, clm_mul_apply, clm_mul_apply, hE, ih]
    have hiff : (∀ y ∈ P ++ [x], κ y.1 = κ' y.1) ↔ (∀ y ∈ P, κ y.1 = κ' y.1) ∧ κ x.1 = κ' x.1 :=
      by simp only [List.forall_mem_append, List.forall_mem_singleton]
    by_cases hx : κ x.1 = κ' x.1
    · by_cases hP : ∀ y ∈ P, κ y.1 = κ' y.1
      · rw [ite_eq_left hx, ite_eq_left hP, ite_eq_left (hiff.mpr ⟨hP, hx⟩)]
      · rw [ite_eq_left hx, ite_eq_right hP, ite_eq_right fun h => hP (hiff.mp h).1]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (hiff.mp h).2]

/-- The squared norm of a combination of orthonormal vectors. -/
theorem norm_sq_sum_smul_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (v : ι → H) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) :
    ‖∑ i, a i • v i‖ ^ 2 = ∑ i, Complex.normSq (a i) := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = ⟪w, w⟫_ℂ := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  rw [e, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  simp only [inner_sum, inner_smul_left, inner_smul_right, hv, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true, Complex.normSq_eq_conj_mul_self]
  ring

end Expansion

/-! ### Labelled locations with a common ideal part -/

section SlotSub

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

/-- **The faulty part of a labelled location, with outcome-dependent amplitudes**: subtracting
the ideal location with the bath operators `∑_j c_{j b} S_j` leaves the labelled location of the
Kraus operators `X_{j b} - c_{j b} K_b`. -/
theorem slotSum_sub_slotOp (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : J → Bool → ℂ) (S : J → H →ₗᵢ[ℂ] H) :
    slotSum l X S - slotOp l Kb (fun b => ∑ j, c j b • (S j).toContinuousLinearMap) =
      slotSum l (fun j b => X j b - c j b • Kb b) S := by
  ext Ψ p
  rw [_root_.sub_apply, PiLp.sub_apply, slotSum_apply, slotSum_apply, slotOp_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul, sum_sub_distrib,
    map_sub, _root_.sum_apply, _root_.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_sum, map_sum, map_smul, mul_smul]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun y j => Kb (p.1 l) p.2 y • c j (p.1 l) • _)]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  rw [smul_comm]

end SlotSub

/-! ### The coherent noise of independent noise -/

section Model

variable {Out : Type}

/-- Distinct labels give orthogonal bath vectors. -/
theorem bathS_orth {K : Type} [DecidableEq K] (k k' : K) (hk : k ≠ k') (u u' : Bath K) :
    ⟪bathS k u, bathS k' u'⟫_ℂ = 0 := by
  rw [inner_bathS, ite_eq_right hk]

/-- Every label is the label of a location of the program. -/
theorem exists_mem_prog (D : STower.Circuit Out) (l : D.L) : ∃ x ∈ D.prog, x.1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  exact ⟨x, hx, rfl⟩

namespace QNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coherent noise with its location operators and their ideal parts in another form. -/
def copy (N : QNoise D H q) (V G : D.L → CoherentTower.Op (Cfg D.L D.Q) H) (hV : V = N.V)
    (hG : G = N.G) : QNoise D H q where
  V := V
  G := G
  norm_V_le := hV ▸ N.norm_V_le
  ideal := hG ▸ N.ideal
  local_fault := hV ▸ hG ▸ N.local_fault
  norm_sub_le := hV ▸ hG ▸ N.norm_sub_le

/-- **The purification of independent noise** (eq. (15.33)): the location `l` performs an
instrument with the Kraus operators `M l k b` on its qubits (`k` a Kraus label, `b` the recorded
bit), trace preserving and within `q` of the ideal instrument for the amplitudes `c l k b`. It
acts on register, qubits and bath by `V_l = ∑_k slotOp l (M l k) (S k)`, writing its label into
the bath with the isometry `S k`; its ideal part is the ideal location with the bath operators
`∑_k c l k b S k`. This is coherent noise of amplitude `q`. -/
noncomputable def ofKraus (hq : 0 ≤ q) (M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (c : D.L → K → Bool → ℂ) (S : K → H →ₗᵢ[ℂ] H)
    (horth : ∀ k k', k ≠ k' → ∀ u u', ⟪S k u, S k' u'⟫_ℂ = 0)
    (hloc : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b))
    (hsum : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1)
    (hclose : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
      ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
        (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef) : QNoise D H q where
  V l := slotSum l (M l) S
  G l := slotOp l (idealK D (l, opOf D l))
    fun b => ∑ k, c l k b • (S k).toContinuousLinearMap
  norm_V_le l := by
    have h := norm_slotSum_le l horth (c := 1) zero_le_one (by
      rw [hsum l, Complex.ofReal_one, one_smul, sub_self]
      exact PosSemidef.zero)
    rwa [Real.sqrt_one] at h
  ideal x hx := ⟨_, by rw [opOf_eq D hx]⟩
  local_fault x hx := by
    let e := (Fintype.equivFin K).symm
    refine ⟨Fintype.card K, fun i b => M x.1 (e i) b - c x.1 (e i) b • idealK D x b,
      fun i _ => (S (e i)).toContinuousLinearMap, fun i b =>
        (hloc x hx (e i) b).sub ((isLocalMat_skraus _ _ _ _ _ _).smul _), ?_⟩
    change slotSum x.1 (M x.1) S - slotOp x.1 (idealK D (x.1, opOf D x.1)) _ = _
    rw [slotSum_sub_slotOp, opOf_eq D hx, slotSum]
    exact (e.sum_comp fun k => slotOp x.1 _ fun _ => (S k).toContinuousLinearMap).symm
  norm_sub_le l := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_prog D l
    rw [slotSum_sub_slotOp, opOf_eq D hx]
    have h := norm_slotSum_le x.1 horth (sq_nonneg q) (hclose x hx)
    rwa [Real.sqrt_sq hq] at h

variable {hq : 0 ≤ q} {M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
  {c : D.L → K → Bool → ℂ} {S : K → H →ₗᵢ[ℂ] H}
  {horth : ∀ k k', k ≠ k' → ∀ u u', ⟪S k u, S k' u'⟫_ℂ = 0}
  {hloc : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b)}
  {hsum : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1}
  {hclose : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
    ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
      (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef}

/-- **The purified noise is isometric**: every location preserves the norm of the states whose
cell is clear. -/
theorem ofKraus_isIsometric : (ofKraus hq M c S horth hloc hsum hclose).IsIsometric :=
  fun l _ hΨ => norm_slotSum_eq l horth (hsum l) hΨ

/-- The evolution of the purified noise, expanded in the Kraus labels of all locations. -/
theorem ofKraus_evolution : (ofKraus hq M c S horth hloc hsum hclose).evolution =
    ∑ κ : D.L → K, (D.prog.map fun x => slotOp x.1 (M x.1 (κ x.1))
      fun _ => (S (κ x.1)).toContinuousLinearMap).reverse.prod := by
  change evolS D _ (fun l => ∑ k, slotOp l (M l k) fun _ => (S k).toContinuousLinearMap) = _
  classical
  rw [MultilinearMap.map_sum]
  simp only [evolS_apply]

/-- **The final state of the purified noise on an input**: its component at the configuration
`p` is `∑_κ (K_{κ, s} φ)_y S_κ h₀`, `K_{κ, s}` the time-ordered product of the Kraus operators
and `S_κ` that of the bath isometries. -/
theorem ofKraus_evolution_apply (φ : (D.Q → F2) → ℂ) (h₀ : H) (p : Cfg D.L D.Q) :
    (ofKraus hq M c S horth hloc hsum hclose).evolution (vec 0 φ h₀) p = ∑ κ : D.L → K,
      ((D.prog.map fun x => M x.1 (κ x.1) (p.1 x.1)).reverse.prod *ᵥ φ) p.2 •
        (D.prog.map fun x => (S (κ x.1)).toContinuousLinearMap).reverse.prod h₀ := by
  rw [ofKraus_evolution, _root_.sum_apply, sum_apply']
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_slotOp_vec_apply M (fun k => (S k).toContinuousLinearMap) κ φ h₀ D.prog D.nodup p,
    ite_eq_left (fun l hl => absurd (D.complete l) hl)]

/-- **The weights of the purified noise**: the squared norm of the component of the final state
at the configuration `p` is the total weight of the runs with the register of `p`, at the qubit
configuration of `p`: the bath states of distinct label sequences are orthogonal. -/
theorem norm_sq_ofKraus_evolution_apply (φ : (D.Q → F2) → ℂ) {h₀ : H} (hn : ‖h₀‖ = 1)
    (p : Cfg D.L D.Q) :
    ‖(ofKraus hq M c S horth hloc hsum hclose).evolution (vec 0 φ h₀) p‖ ^ 2 =
      ∑ κ : D.L → K, Complex.normSq
        (((D.prog.map fun x => M x.1 (κ x.1) (p.1 x.1)).reverse.prod *ᵥ φ) p.2) := by
  classical
  have hE : ∀ (k k' : K) (u u' : H), ⟪(S k).toContinuousLinearMap u,
      (S k').toContinuousLinearMap u'⟫_ℂ = if k = k' then ⟪u, u'⟫_ℂ else 0 := by
    intro k k' u u'
    by_cases h : k = k'
    · subst h
      rw [ite_eq_left rfl]
      exact (S k).inner_map_map u u'
    · rw [ite_eq_right h]
      exact horth k k' h u u'
  rw [ofKraus_evolution_apply]
  refine norm_sq_sum_smul_orthonormal _ _ fun κ κ' => ?_
  rw [inner_prod_bath _ hE κ κ' h₀ D.prog]
  have hiff : (∀ x ∈ D.prog, κ x.1 = κ' x.1) ↔ κ = κ' :=
    ⟨fun h => funext fun l => by
      obtain ⟨x, hx, rfl⟩ := exists_mem_prog D l
      exact h x hx, fun h _ _ => h ▸ rfl⟩
  by_cases h : κ = κ'
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, inner_self_eq_norm_sq_to_K, hn]
    simp
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- **The outcome distribution of the purified noise is the outcome law of the independent
noise**, on every input and for every readout of the register: the Born rule over the Kraus
labels `κ` and the records `s`. -/
theorem outDistQ_ofKraus [DecidableEq Out] (φ : (D.Q → F2) → ℂ) {h₀ : H} (hn : ‖h₀‖ = 1)
    (f : (D.L → Bool) → Out) (o : Out) :
    outDistQ (fun p : Cfg D.L D.Q => f p.1)
        ((ofKraus hq M c S horth hloc hsum hclose).evolution (vec 0 φ h₀)) o =
      ∑ κ : D.L → K, ∑ s with f s = o, ∑ y, Complex.normSq
        (((D.prog.map fun x => M x.1 (κ x.1) (s x.1)).reverse.prod *ᵥ φ) y) := by
  rw [outDistQ]
  simp only [norm_sq_ofKraus_evolution_apply φ hn]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : f s = o
  · rw [ite_eq_left h]
    exact sum_congr rfl fun y _ => ite_eq_left h
  · rw [ite_eq_right h]
    exact sum_eq_zero fun y _ => ite_eq_right h

end QNoise

end Model

end QCoh
