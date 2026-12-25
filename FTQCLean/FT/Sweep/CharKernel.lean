/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.PairKernel
import FTQCLean.FT.SignMonomials
import FTQCLean.FT.CoverWeights

/-!
# Kernels that are combinations of sign characters

A kernel on the words of the circuit is `CharBounded τ` if it is a combination
`∑_i t_i χ'_i(w') χ_i(w)` of products of real characters `χ_i` of the ket and `χ'_i` of the bra
(letters evaluated to `±1`), with `∑ |t_i| ≤ τ`. Such kernels are closed under sums and products
(`CharBounded.add`, `CharBounded.mul`). The factor `E_e = e^{u_e} − 1` of an edge is
`CharBounded` with `τ = ∑_σ |E_e(σ)|` over the signs at its ends (`charBounded_edge`), so the sum
over the sets of edges touching `Q` that cover `Q` is `CharBounded ((q e^{q²})^#Q)` when the
couplings satisfy `160 ∑_m |⟨f_l, f_m⟩| ≤ q²` (`charBounded_cover`;
`docs/research/noncommuting_bath_proof.md`, Lemmas 3 and 6, with the constant `160` in place of
`96`: the bound of the exponent here does not use the cancellation of the Feynman–Vernon form).
-/

open Finset Matrix Complex HistoryState
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ}

/-- **A combination of products of real characters of the ket and the bra**, with coefficients
of total modulus at most `τ`, on the words of the circuit. -/
def CharBounded (τ : ℝ) (K : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → ℂ) (c c' : ι → Letter L T → ℂ),
    (∀ i a, star (c i a) = c i a ∧ c i a * c i a = 1) ∧
    (∀ i a, star (c' i a) = c' i a ∧ c' i a * c' i a = 1) ∧ ∑ i, ‖t i‖ ≤ τ ∧
    ∀ w w', IsCanon w → IsCanon w' →
      K w w' = ∑ i, t i * FreeMonoid.lift (c' i) w' * FreeMonoid.lift (c i) w

theorem lift_mul_pointwise {α : Type*} (c d : α → ℂ) (w : FreeMonoid α) :
    FreeMonoid.lift (fun a => c a * d a) w = FreeMonoid.lift c w * FreeMonoid.lift d w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih => simp only [map_mul, FreeMonoid.lift_eval_of, ih]; ring

namespace CharBounded

theorem nonneg {τ : ℝ} {K : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : CharBounded τ K) : 0 ≤ τ := by
  obtain ⟨ι, _, t, -, -, -, -, h, -⟩ := h
  exact (sum_nonneg fun i _ => norm_nonneg (t i)).trans h

theorem mono {τ τ' : ℝ} {K : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : CharBounded τ K) (hτ : τ ≤ τ') : CharBounded τ' K := by
  obtain ⟨ι, hι, t, c, c', hc, hc', ht, hK⟩ := h
  exact ⟨ι, hι, t, c, c', hc, hc', ht.trans hτ, hK⟩

theorem congr {τ : ℝ} {K K' : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : CharBounded τ K) (e : ∀ w w', IsCanon w → IsCanon w' → K w w' = K' w w') :
    CharBounded τ K' := by
  obtain ⟨ι, hι, t, c, c', hc, hc', ht, hK⟩ := h
  exact ⟨ι, hι, t, c, c', hc, hc', ht, fun w w' hw hw' => (e w w' hw hw').symm.trans
    (hK w w' hw hw')⟩

theorem one : CharBounded (L := L) (T := T) 1 fun _ _ => 1 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => by simp,
    fun _ _ => by simp, by simp, fun w w' _ _ => by simp [FreeMonoid.lift_apply]⟩

theorem zero : CharBounded (L := L) (T := T) 0 fun _ _ => 0 :=
  ⟨Empty, inferInstance, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun i => i.elim,
    fun i => i.elim, by simp, fun w w' _ _ => by simp⟩

theorem add {τ τ' : ℝ} {K K' : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : CharBounded τ K) (h' : CharBounded τ' K') :
    CharBounded (τ + τ') fun w w' => K w w' + K' w w' := by
  obtain ⟨ι, hι, t, c, c', hc, hc', ht, hK⟩ := h
  obtain ⟨κ, hκ, s, d, d', hd, hd', hs, hK'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim t s, fun i => Sum.elim c d i, fun i => Sum.elim c' d' i,
    ?_, ?_, ?_, fun w w' hw hw' => ?_⟩
  · rintro (i | i) a
    · exact hc i a
    · exact hd i a
  · rintro (i | i) a
    · exact hc' i a
    · exact hd' i a
  · rw [Fintype.sum_sum_type]
    exact add_le_add ht hs
  · beta_reduce
    rw [hK w w' hw hw', hK' w w' hw hw', Fintype.sum_sum_type]
    rfl

theorem mul {τ τ' : ℝ} {K K' : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : CharBounded τ K) (h' : CharBounded τ' K') :
    CharBounded (τ * τ') fun w w' => K w w' * K' w w' := by
  have h0 := h.nonneg
  obtain ⟨ι, hι, t, c, c', hc, hc', ht, hK⟩ := h
  obtain ⟨κ, hκ, s, d, d', hd, hd', hs, hK'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun i => t i.1 * s i.2, fun i a => c i.1 a * d i.2 a,
    fun i a => c' i.1 a * d' i.2 a, fun i a => ?_, fun i a => ?_, ?_, fun w w' hw hw' => ?_⟩
  · rw [star_mul', (hc i.1 a).1, (hd i.2 a).1]
    refine ⟨rfl, ?_⟩
    calc c i.1 a * d i.2 a * (c i.1 a * d i.2 a) = (c i.1 a * c i.1 a) * (d i.2 a * d i.2 a) := by
          ring
      _ = 1 := by rw [(hc i.1 a).2, (hd i.2 a).2, one_mul]
  · rw [star_mul', (hc' i.1 a).1, (hd' i.2 a).1]
    refine ⟨rfl, ?_⟩
    calc c' i.1 a * d' i.2 a * (c' i.1 a * d' i.2 a) =
        (c' i.1 a * c' i.1 a) * (d' i.2 a * d' i.2 a) := by ring
      _ = 1 := by rw [(hc' i.1 a).2, (hd' i.2 a).2, one_mul]
  · rw [Fintype.sum_prod_type]
    simp only [norm_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul ht hs (sum_nonneg fun _ _ => norm_nonneg _) h0
  · beta_reduce
    rw [hK w w' hw hw', hK' w w' hw hw', sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [lift_mul_pointwise]
    ring

theorem sum {ι : Type*} (s : Finset ι) {τ : ι → ℝ}
    {K : ι → FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : ∀ i ∈ s, CharBounded (τ i) (K i)) :
    CharBounded (∑ i ∈ s, τ i) fun w w' => ∑ i ∈ s, K i w w' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine ((h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun w w' _ _ => ?_
    rw [sum_insert hi]

theorem prod {ι : Type*} (s : Finset ι) {τ : ι → ℝ}
    {K : ι → FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (h : ∀ i ∈ s, CharBounded (τ i) (K i)) :
    CharBounded (∏ i ∈ s, τ i) fun w w' => ∏ i ∈ s, K i w w' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [prod_insert hi]
    refine ((h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun w w' _ _ => ?_
    rw [prod_insert hi]

end CharBounded

section Edge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The signs at the ends of an edge: an end and the ket (`false`) or the bra (`true`). -/
abbrev Side (e : Finset (Fin T × Slot L)) := {x // x ∈ e} × Bool

/-- The bits of the ket (`b = false`) or of the bra (`b = true`) given at the ends of `e`. -/
def extBits (e : Finset (Fin T × Slot L)) (σ : Side e → Bool) (b : Bool) :
    Fin T × Slot L → Bool := fun l => if h : l ∈ e then σ (⟨l, h⟩, b) else false

/-- **The factor `E_e = e^{u_e} − 1` of an edge as a function of the signs at its ends.** -/
noncomputable def edgeFn (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (σ : Side e → Bool) : ℂ :=
  cexp (edgeExp f e (extBits e σ false) (extBits e σ true)) - 1

/-- The signs at the ends of `e` of the bits `z` of the ket and `z'` of the bra. -/
def toSig (e : Finset (Fin T × Slot L)) (z z' : Fin T × Slot L → Bool) : Side e → Bool :=
  fun v => if v.2 then z' v.1.val else z v.1.val

/-- The ends of `e` on the side `b`, in a set of signs. -/
def sideSet {e : Finset (Fin T × Slot L)} (C : Finset (Side e)) (b : Bool) :
    Finset (Fin T × Slot L) :=
  (C.filter (·.2 = b)).image (·.1.val)

theorem mem_ends {e : Finset (Fin T × Slot L)} {p : (Fin T × Slot L) × (Fin T × Slot L)}
    (hp : p ∈ ends e) : p.1 ∈ e ∧ p.2 ∈ e := by
  have he := (mem_filter.1 hp).2
  rw [← he]
  simp

theorem edgeExp_congr (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    {z z' y y' : Fin T × Slot L → Bool} (h : ∀ l ∈ e, z l = y l) (h' : ∀ l ∈ e, z' l = y' l) :
    edgeExp f e z z' = edgeExp f e y y' := by
  unfold edgeExp
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_ends hp
  rw [h _ h1, h _ h2, h' _ h1, h' _ h2]

theorem edgeFn_toSig (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (z z' : Fin T × Slot L → Bool) :
    edgeFn f e (toSig e z z') = cexp (edgeExp f e z z') - 1 := by
  unfold edgeFn
  rw [edgeExp_congr f e (y := z) (y' := z') (fun l hl => by simp [extBits, toSig, hl])
    (fun l hl => by simp [extBits, toSig, hl])]

theorem prod_side {e : Finset (Fin T × Slot L)} (C : Finset (Side e)) (b : Bool)
    (z : Fin T × Slot L → Bool) :
    ∏ v ∈ C with v.2 = b, SignExpansion.sgn (z v.1.val) =
      ∏ l ∈ sideSet C b, SignExpansion.sgn (z l) := by
  rw [sideSet, prod_image]
  intro v hv u hu h
  exact Prod.ext (Subtype.ext h) (((mem_filter.1 hv).2).trans (mem_filter.1 hu).2.symm)

theorem chi_toSig {e : Finset (Fin T × Slot L)} (C : Finset (Side e))
    (z z' : Fin T × Slot L → Bool) :
    SignExpansion.chi C (toSig e z z') = (∏ l ∈ sideSet C true, SignExpansion.sgn (z' l)) *
      ∏ l ∈ sideSet C false, SignExpansion.sgn (z l) := by
  rw [SignExpansion.chi, ← prod_filter_mul_prod_filter_not C (·.2 = true), ← prod_side,
    ← prod_side]
  congr 1
  · exact prod_congr rfl fun v hv => by simp [toSig, (mem_filter.1 hv).2]
  · rw [show (C.filter fun v => ¬ v.2 = true) = C.filter (·.2 = false) from
      filter_congr fun v _ => by simp]
    exact prod_congr rfl fun v hv => by simp [toSig, (mem_filter.1 hv).2]

theorem monoChar_real (C : Finset (Fin T × Slot L)) (a : Letter L T) :
    star (monoChar C a) = monoChar C a ∧ monoChar C a * monoChar C a = 1 := by
  refine ⟨?_, monoChar_mul_self C a⟩
  rw [monoChar, star_prod]
  exact prod_congr rfl fun s _ => by cases a.2.2 s <;> simp [SignExpansion.sgn]

/-- **The factor of an edge is a combination of sign characters** with coefficients of total
modulus at most `∑_σ |E_e(σ)|` (`docs/research/noncommuting_bath_proof.md`, Lemma 3). -/
theorem charBounded_edge (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L)) :
    CharBounded (∑ σ, ‖edgeFn f e σ‖)
      fun w w' => cexp (edgeExp f e (bitsOf w) (bitsOf w')) - 1 := by
  classical
  refine ⟨Finset (Side e), inferInstance, SignExpansion.coef (edgeFn f e),
    fun C => monoChar (sideSet C false), fun C => monoChar (sideSet C true),
    fun C a => monoChar_real _ a, fun C a => monoChar_real _ a,
    SignExpansion.sum_norm_coef_le _, fun w w' hw hw' => ?_⟩
  beta_reduce
  rw [← edgeFn_toSig, SignExpansion.expand (edgeFn f e)]
  refine sum_congr rfl fun C _ => ?_
  rw [chi_toSig, lift_monoChar (canon_distinct hw), lift_monoChar (canon_distinct hw'), mul_assoc]

theorem norm_edgeFn_le (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (he : 5 / 2 * gsum f e ≤ 1) (σ : Side e → Bool) : ‖edgeFn f e σ‖ ≤ 5 * gsum f e := by
  have h := norm_edgeExp_le f e (extBits e σ false) (extBits e σ true)
  refine (Complex.norm_exp_sub_one_le (h.trans he)).trans ?_
  linarith

theorem sum_edgeFn_le (f : Fin T × Slot L → H) {e : Finset (Fin T × Slot L)} (he2 : e.card ≤ 2)
    (he : 5 / 2 * gsum f e ≤ 1) : ∑ σ, ‖edgeFn f e σ‖ ≤ 80 * gsum f e := by
  have hg : 0 ≤ gsum f e := sum_nonneg fun _ _ => norm_nonneg _
  refine (sum_le_sum fun σ _ => norm_edgeFn_le f e he σ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_bool]
  have h16 : ((2 ^ (e.card * 2) : ℕ) : ℝ) ≤ 16 := by
    have : 2 ^ (e.card * 2) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans (by norm_num)
  nlinarith

/-- The weights of the edges at a location: at most `2 ∑_m |⟨f_x, f_m⟩|`. -/
theorem sum_gsum_le (f : Fin T × Slot L → H) (x : Fin T × Slot L) :
    ∑ e ∈ edges L T with x ∈ e, gsum f e ≤ 2 * ∑ m, ‖⟪f x, f m⟫_ℂ‖ := by
  classical
  have h1 : ∑ e ∈ edges L T with x ∈ e, gsum f e = ∑ p ∈ univ.filter
      (fun p : (Fin T × Slot L) × (Fin T × Slot L) =>
        ({p.1, p.2} : Finset (Fin T × Slot L)) ∈ (edges L T).filter (x ∈ ·)),
        ‖⟪f p.1, f p.2⟫_ℂ‖ := by
    unfold gsum ends
    exact sum_fiberwise_eq_sum_filter _ _ _ _
  rw [h1]
  have h2 : univ.filter (fun p : (Fin T × Slot L) × (Fin T × Slot L) =>
      ({p.1, p.2} : Finset (Fin T × Slot L)) ∈ (edges L T).filter (x ∈ ·)) ⊆
      univ.filter (fun p : (Fin T × Slot L) × (Fin T × Slot L) => p.1 = x) ∪
        univ.filter (fun p => p.2 = x) := by
    intro p hp
    have hx := (mem_filter.1 (mem_filter.1 hp).2).2
    rcases mem_insert.1 hx with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, (mem_singleton.1 h).symm⟩)
  set g : (Fin T × Slot L) × (Fin T × Slot L) → ℝ := fun p => ‖⟪f p.1, f p.2⟫_ℂ‖
  have hu := sum_union_inter (s₁ := univ.filter fun p : (Fin T × Slot L) × (Fin T × Slot L) =>
    p.1 = x) (s₂ := univ.filter fun p => p.2 = x) (f := g)
  have hi : 0 ≤ ∑ p ∈ (univ.filter fun p : (Fin T × Slot L) × (Fin T × Slot L) => p.1 = x) ∩
      univ.filter (fun p => p.2 = x), g p := sum_nonneg fun _ _ => norm_nonneg _
  have h3 : ∑ p ∈ univ.filter fun p : (Fin T × Slot L) × (Fin T × Slot L) => p.1 = x, g p =
      ∑ m, ‖⟪f x, f m⟫_ℂ‖ := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp [g]
  have h4 : ∑ p ∈ univ.filter fun p : (Fin T × Slot L) × (Fin T × Slot L) => p.2 = x, g p =
      ∑ m, ‖⟪f x, f m⟫_ℂ‖ := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true, g]
    exact sum_congr rfl fun m _ => norm_inner_symm _ _
  have h5 := sum_le_sum_of_subset_of_nonneg h2 fun p _ _ => norm_nonneg (⟪f p.1, f p.2⟫_ℂ)
  change _ ≤ ∑ p ∈ _, g p at h5
  linarith

theorem gsum_le (f : Fin T × Slot L → H) {e : Finset (Fin T × Slot L)} (he : e ∈ edges L T)
    {x : Fin T × Slot L} (hx : x ∈ e) : gsum f e ≤ 2 * ∑ m, ‖⟪f x, f m⟫_ℂ‖ :=
  (single_le_sum (f := gsum f) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (mem_filter.2 ⟨he, hx⟩)).trans (sum_gsum_le f x)

/-- The edges that touch `Q`. -/
noncomputable def touchEdges (Q : Finset (Fin T × Slot L)) : Finset (Finset (Fin T × Slot L)) :=
  (edges L T).filter fun e => ¬ Disjoint e Q

/-- **The kernel of the sets of edges touching `Q` that cover `Q`.** -/
noncomputable def coverKernel (f : Fin T × Slot L → H) (Q : Finset (Fin T × Slot L))
    (w w' : FreeMonoid (Letter L T)) : ℂ :=
  ∑ S ∈ (touchEdges Q).powerset with Q ⊆ S.biUnion id,
    ∏ e ∈ S, (cexp (edgeExp f e (bitsOf w) (bitsOf w')) - 1)

/-- **The kernel of the covering sets of edges is a combination of sign characters of total
weight at most `(q e^{q²})^#Q`** (`docs/research/noncommuting_bath_proof.md`, Lemmas 3 and 6). -/
theorem charBounded_cover (f : Fin T × Slot L → H) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hf : ∀ x, 160 * ∑ m, ‖⟪f x, f m⟫_ℂ‖ ≤ q ^ 2) (Q : Finset (Fin T × Slot L)) :
    CharBounded ((q * Real.exp (q ^ 2)) ^ #Q) (coverKernel f Q) := by
  classical
  set wt : Finset (Fin T × Slot L) → ℝ := fun e => 80 * gsum f e
  have hw0 : ∀ e, 0 ≤ wt e := fun e => mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => norm_nonneg _)
  have hsx : ∀ x, ∑ e ∈ edges L T with x ∈ e, wt e ≤ q ^ 2 := fun x => by
    rw [← mul_sum]
    nlinarith [sum_gsum_le f x, hf x]
  have hsmall : ∀ e ∈ edges L T, 5 / 2 * gsum f e ≤ 1 := by
    intro e he
    have hne : e.Nonempty := by
      rcases (mem_filter.1 he).2 with h | h <;> exact card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hne
    have := gsum_le f he hx
    nlinarith [hf x, pow_le_one₀ hq0 hq1 (n := 2)]
  have hedge : ∀ e ∈ edges L T, CharBounded (wt e)
      fun w w' => cexp (edgeExp f e (bitsOf w) (bitsOf w')) - 1 := fun e he =>
    (charBounded_edge f e).mono (sum_edgeFn_le f (by rcases (mem_filter.1 he).2 with h | h <;>
      omega) (hsmall e he))
  have h1 := CharBounded.sum ((touchEdges Q).powerset.filter fun S => Q ⊆ S.biUnion id)
    (τ := fun S => ∏ e ∈ S, wt e) fun S hS => CharBounded.prod S fun e he =>
      hedge e (mem_filter.1 (mem_powerset.1 (mem_filter.1 hS).1 he)).1
  refine h1.mono ?_
  -- the covering bound
  set tr : Finset (Fin T × Slot L) → Finset (Fin T × Slot L) := fun e =>
    if e.card ≤ 2 then e else ∅
  have htr : ∀ e ∈ edges L T, tr e = e := fun e he => by
    simp only [tr]
    rw [ite_eq_left_iff.2 fun h => absurd (by rcases (mem_filter.1 he).2 with h' | h' <;> omega) h]
  have hends : ∀ e, #(tr e) ≤ 2 := fun e => by
    simp only [tr]
    split_ifs with h
    · exact h
    · simp
  have hcov := CoverWeights.sum_cover_le hends hw0 hq0 hq1 #Q Q rfl (touchEdges Q) fun x _ =>
    (sum_le_sum_of_subset_of_nonneg (fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      have he' := (mem_filter.1 h1).1
      exact mem_filter.2 ⟨he', htr e he' ▸ h2⟩) fun e _ _ => hw0 e).trans (hsx x)
  have e1 : ((touchEdges Q).powerset.filter fun S => Q ⊆ S.biUnion tr) =
      (touchEdges Q).powerset.filter fun S => Q ⊆ S.biUnion id := by
    refine filter_congr fun S hS => ?_
    have : S.biUnion tr = S.biUnion id := biUnion_congr rfl fun e he =>
      htr e (mem_filter.1 (mem_powerset.1 hS he)).1
    rw [this]
  rw [e1] at hcov
  refine hcov.trans ?_
  have hT : ∑ e ∈ touchEdges Q, wt e ≤ #Q * q ^ 2 := by
    have h1 : ∀ e ∈ touchEdges Q, wt e ≤ ∑ x ∈ Q, if x ∈ e then wt e else 0 := by
      intro e he
      obtain ⟨x, hx, hxQ⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 he).2
      have := single_le_sum (f := fun x => if x ∈ e then wt e else 0)
        (fun y _ => by split_ifs <;> simp [hw0 e]) hxQ
      simpa [hx] using this
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine (sum_le_sum fun x _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul] :
      ∑ _x ∈ Q, q ^ 2 = #Q * q ^ 2))
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.2
      ⟨(mem_filter.1 (mem_filter.1 he).1).1, (mem_filter.1 he).2⟩) fun e _ _ => hw0 e).trans
      (hsx x)
  have hP : ∏ e ∈ touchEdges Q, (1 + wt e) ≤ Real.exp (#Q * q ^ 2) := by
    refine (prod_le_prod₀ (fun e _ => by linarith [hw0 e]) fun e _ => ?_).trans
      (le_of_eq (Real.exp_sum _ _).symm) |>.trans (Real.exp_le_exp.2 hT)
    linarith [Real.add_one_le_exp (wt e)]
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hP (pow_nonneg hq0 _)

end Edge

end LocalDecoder.Sweep.Circuit
