/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157

/-!
# Lemma 15.7: a record-respecting decoder from two periodic Gram forms

The linear algebra behind the decoder of Gottesman's Lemma 15.7, eq. (15.63), with no circuit.
Let `f` and `g` assign records to two finite sets `X` and `Y`, let `T` be a group of record
shifts, `R` a space of amplitude vectors on `X` whose Gram forms by record are invariant under
`T`, and `F` a space of amplitude vectors on `Y` closed under restriction to the classes of `T`
and with the same invariance. If every record that `R` reaches is reached by `F`, there is an
isometry from the amplitude vectors on `X` to the amplitude vectors on `Y` with junk `X` that
respects the records and sends `R` into `F` tensored with the junk space.

The isometry is the sum over the records `r` of `φ_r ⊗ L_r`, with `L_r` an isometry of the
sector `r` of `X` into the junk space, equal on `R` along a class of `T`, and `φ_r` the sector
`r` of a vector of `F` supported on the class of `r`, with sectors of norm one.

## Main statements

* `QHam.exists_sector_isometries`: the isometries `L_r`.
* `QHam.exists_sector_reference`: the reference vectors of `F`.
* `QHam.exists_recDecoder_of_gram`: the decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63).
-/

open Finset

namespace QHam

open QCoh CoherentTower

variable {X Y Rc : Type} [Fintype X] [Fintype Y] [AddCommGroup Rc] [DecidableEq Rc]

/-! ### Auxiliary linear algebra -/

omit [DecidableEq Rc] in
/-- A choice of a representative in every class of a subgroup `T`: `rep r` differs from `r` by
an element of `T` and is unchanged by the shifts of `T`. -/
theorem exists_classRep (T : AddSubgroup Rc) :
    ∃ rep : Rc → Rc, (∀ r, rep r - r ∈ T) ∧ ∀ r, ∀ t ∈ T, rep (r + t) = rep r := by
  refine ⟨fun r => (QuotientAddGroup.mk r : Rc ⧸ T).out, fun r => ?_, fun r t ht => ?_⟩
  · obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add T r
    simp [hh]
  · have : (QuotientAddGroup.mk (r + t) : Rc ⧸ T) = QuotientAddGroup.mk r := by
      rw [QuotientAddGroup.eq]
      simpa using T.neg_mem ht
    simp only [this]

/-- **Two linear maps with the same norms differ by an isometry.** If `Ψ` and `Φ` map a space
into a finite-dimensional inner product space `V` with `‖Φ x‖ = ‖Ψ x‖` for all `x`, some linear
isometry of `V` carries `Ψ x` to `Φ x` for all `x`. -/
theorem exists_linearIsometry_comp_eq {M V : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Ψ Φ : M →ₗ[ℂ] V) (h : ∀ x, ‖Φ x‖ = ‖Ψ x‖) : ∃ U : V →ₗᵢ[ℂ] V, ∀ x, U (Ψ x) = Φ x := by
  have hk : LinearMap.ker Ψ ≤ LinearMap.ker Φ := fun x hx => by
    rw [LinearMap.mem_ker, ← norm_eq_zero, h, norm_eq_zero]
    exact hx
  let Θ : LinearMap.range Ψ →ₗ[ℂ] V :=
    (LinearMap.ker Ψ).liftQ Φ hk ∘ₗ Ψ.quotKerEquivRange.symm.toLinearMap
  have hΘ : ∀ x, Θ ⟨Ψ x, LinearMap.mem_range_self Ψ x⟩ = Φ x := fun x => by
    simp [Θ]
  let U₀ : LinearMap.range Ψ →ₗᵢ[ℂ] V :=
    { toLinearMap := Θ
      norm_map' := by
        rintro ⟨_, x, rfl⟩
        rw [hΘ, h]
        rfl }
  exact ⟨U₀.extend, fun x => by
    rw [show Ψ x = ((⟨Ψ x, LinearMap.mem_range_self Ψ x⟩ : LinearMap.range Ψ) : V) from rfl,
      LinearIsometry.extend_apply]
    exact hΘ x⟩

/-- The inner product of `EuclideanSpace ℂ X` as the sum `∑ j, star (a j) * b j`. -/
theorem inner_euclideanSpace_eq_sum (a b : EuclideanSpace ℂ X) :
    inner ℂ a b = ∑ j, star (WithLp.ofLp a j) * WithLp.ofLp b j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact sum_congr rfl fun j _ => mul_comm _ _

open scoped ComplexOrder in
/-- A complex vector whose squared norm `∑ j, star (v j) * v j` vanishes is zero. -/
theorem eq_zero_of_sum_star_mul_self {v : X → ℂ} (h : ∑ j, star (v j) * v j = 0) : v = 0 :=
  dotProduct_star_self_eq_zero.mp h

omit [Fintype X] [AddCommGroup Rc] in
/-- **The sector `r`** of an amplitude vector: its restriction to the points of record `r`. -/
def recSector (f : X → Rc) (r : Rc) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun ξ p := if f p = r then ξ p else 0
  map_add' ξ ξ' := funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c ξ := funext fun p => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype X] [AddCommGroup Rc] in
/-- The sector `r` agrees with the vector at the points of record `r` and vanishes elsewhere. -/
theorem recSector_apply (f : X → Rc) (r : Rc) (ξ : X → ℂ) (p : X) :
    recSector f r ξ p = if f p = r then ξ p else 0 :=
  rfl

omit [AddCommGroup Rc] in
/-- The Gram form on the record `r` is the inner product of the sectors `r`. -/
theorem gramQ_eq_sum_recSector (f : X → Rc) (ξ ξ' : X → ℂ) (r : Rc) :
    gramQ f ξ ξ' r = ∑ p, star (recSector f r ξ p) * recSector f r ξ' p := by
  rw [gramQ_eq_sum_ite]
  refine sum_congr rfl fun p _ => ?_
  simp only [recSector_apply]
  split_ifs <;> simp

/-- **A normalized sector from a witness.** If a vector `η` of `F` does not vanish at `q₀`, its
restriction to the class of `g q₀`, rescaled, is a vector of `F` supported on that class whose
sector `g q₀` has norm one. -/
theorem exists_normed_of_witness (g : Y → Rc) (T : AddSubgroup Rc) (F : Submodule ℂ (Y → ℂ))
    (hres : ∀ η ∈ F, ∀ r₀, Set.indicator {q | g q - r₀ ∈ T} η ∈ F) {η : Y → ℂ} (hη : η ∈ F)
    {q₀ : Y} (hq₀ : η q₀ ≠ 0) :
    ∃ ψ ∈ F, (∀ q, ψ q ≠ 0 → g q - g q₀ ∈ T) ∧ gramQ g ψ ψ (g q₀) = 1 := by
  set η' := Set.indicator {q | g q - g q₀ ∈ T} η
  have hη' : η' q₀ = η q₀ := Set.indicator_of_mem (by simp [T.zero_mem]) η
  set n : ℝ := ∑ p with g p = g q₀, Complex.normSq (η' p)
  have hN : gramQ g η' η' (g q₀) = n := by
    simp only [gramQ, n, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hn : 0 < n := sum_pos' (fun p _ => Complex.normSq_nonneg _)
    ⟨q₀, by simp, by rw [hη']; exact Complex.normSq_pos.mpr hq₀⟩
  refine ⟨(((√n)⁻¹ : ℝ) : ℂ) • η', F.smul_mem _ (hres η hη _), fun q hq => ?_, ?_⟩
  · have : η' q ≠ 0 := fun h => hq (by simp [h])
    exact (Set.indicator_apply_ne_zero.mp this).1
  · rw [gramQ_smul_left, gramQ_smul_right, hN, ← mul_assoc, Complex.star_def,
      Complex.conj_ofReal]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']

/-! ### The sector isometries, the reference vectors and the decoder -/

/-- **The sector isometries.** If the Gram forms by record of a space `R` are invariant under
the shifts of `T`, there are linear maps `L r`, isometric on the sector `r` and zero on the other
sectors, that agree on `R` along every class of `T`. -/
theorem exists_sector_isometries (f : X → Rc) (T : AddSubgroup Rc) (R : Submodule ℂ (X → ℂ))
    (hR : ∀ ξ ∈ R, ∀ ξ' ∈ R, ∀ t ∈ T, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r) :
    ∃ L : Rc → (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ r ξ ξ', ∑ j, star (L r ξ j) * L r ξ' j = gramQ f ξ ξ' r) ∧
        ∀ ξ ∈ R, ∀ t ∈ T, ∀ r, L (r + t) ξ = L r ξ := by
  obtain ⟨rep, hrep, hrepT⟩ := exists_classRep T
  let e := WithLp.linearEquiv 2 ℂ (X → ℂ)
  let Ψ : Rc → R →ₗ[ℂ] EuclideanSpace ℂ X := fun r =>
    e.symm.toLinearMap ∘ₗ recSector f r ∘ₗ R.subtype
  let Φ : Rc → R →ₗ[ℂ] EuclideanSpace ℂ X := fun r =>
    e.symm.toLinearMap ∘ₗ recSector f (rep r) ∘ₗ R.subtype
  have hinner : ∀ r (ξ ξ' : X → ℂ), inner ℂ (e.symm (recSector f r ξ))
      (e.symm (recSector f r ξ')) = gramQ f ξ ξ' r := fun r ξ ξ' => by
    rw [inner_euclideanSpace_eq_sum, gramQ_eq_sum_recSector]
    rfl
  have hn : ∀ r x, ‖Φ r x‖ = ‖Ψ r x‖ := fun r x => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    refine congrArg (fun z : ℂ => √z.re) ?_
    simp only [Φ, Ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, hinner]
    have := hR x x.property x x.property (rep r - r) (hrep r) r
    rwa [add_sub_cancel] at this
  choose U hU using fun r => exists_linearIsometry_comp_eq (Ψ r) (Φ r) (hn r)
  refine ⟨fun r => e.toLinearMap ∘ₗ (U r).toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ recSector f r,
    fun r ξ ξ' => ?_, fun ξ hξ t ht r => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometry.coe_toLinearMap]
    rw [← hinner, ← LinearIsometry.inner_map_map (U r), inner_euclideanSpace_eq_sum]
    rfl
  · have hL : ∀ r, (U r) (e.symm (recSector f r ξ)) = e.symm (recSector f (rep r) ξ) :=
      fun r => hU r ⟨ξ, hξ⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometry.coe_toLinearMap, hL, hrepT r t ht]

/-- **The reference vectors.** If `F` is closed under restriction to the classes of `T`, has
sector norms invariant under `T`, and reaches every record of `S`, there are vectors `φ r` of
`F`, depending only on the class of `r`, supported on the class of `r`, whose sector `r` has
norm one for `r` in `S`. -/
theorem exists_sector_reference (g : Y → Rc) (T : AddSubgroup Rc) (F : Submodule ℂ (Y → ℂ))
    (hF : ∀ η ∈ F, ∀ t ∈ T, ∀ r, gramQ g η η (r + t) = gramQ g η η r)
    (hres : ∀ η ∈ F, ∀ r₀, Set.indicator {q | g q - r₀ ∈ T} η ∈ F) (S : Set Rc)
    (hS : ∀ r ∈ S, ∃ η ∈ F, ∃ q, g q = r ∧ η q ≠ 0) :
    ∃ φ : Rc → Y → ℂ, (∀ r, φ r ∈ F) ∧ (∀ r, ∀ t ∈ T, φ (r + t) = φ r) ∧
      (∀ r q, φ r q ≠ 0 → g q - r ∈ T) ∧ ∀ r ∈ S, gramQ g (φ r) (φ r) r = 1 := by
  classical
  obtain ⟨rep, hrep, hrepT⟩ := exists_classRep T
  let P : Rc → (Y → ℂ) → Prop := fun c ψ => ψ ∈ F ∧ (∀ q, ψ q ≠ 0 → g q - c ∈ T) ∧
    ∃ r₁ ∈ S, r₁ - c ∈ T ∧ gramQ g ψ ψ r₁ = 1
  refine ⟨fun r => if h : ∃ ψ, P (rep r) ψ then h.choose else 0, fun r => ?_,
    fun r t ht => by simp only [hrepT r t ht], fun r q hq => ?_, fun r hr => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [h.choose_spec.1, F.zero_mem]
  · dsimp only at hq
    split_ifs at hq with h
    · have e : g q - r = (g q - rep r) + (rep r - r) := by abel
      rw [e]
      exact T.add_mem (h.choose_spec.2.1 q hq) (hrep r)
    · exact absurd rfl hq
  · have h : ∃ ψ, P (rep r) ψ := by
      obtain ⟨η, hη, q, rfl, hηq⟩ := hS r hr
      obtain ⟨ψ, hψF, hψs, hψn⟩ := exists_normed_of_witness g T F hres hη hηq
      refine ⟨ψ, hψF, fun q' hq' => ?_, g q, hr, ?_, hψn⟩
      · have e : g q' - rep (g q) = (g q' - g q) - (rep (g q) - g q) := by abel
        rw [e]
        exact T.sub_mem (hψs q' hq') (hrep _)
      · rw [← neg_sub]
        exact T.neg_mem (hrep _)
    dsimp only
    rw [dite_eq_left h]
    obtain ⟨hF', -, r₁, -, hr₁, hn⟩ := h.choose_spec
    have ht : r - r₁ ∈ T := by
      have e : r - r₁ = -(rep r - r) - (r₁ - rep r) := by abel
      rw [e]
      exact T.sub_mem (T.neg_mem (hrep r)) hr₁
    have e := hF _ hF' _ ht r₁
    rwa [add_sub_cancel, hn] at e

/-- **A record-respecting decoder from two periodic Gram forms.** Under the hypotheses of the
module docstring there is an isometry from the amplitude vectors on `X` to those on `Y × X`
that respects the records and sends `R` into the vectors whose slices lie in `F`. -/
theorem exists_recDecoder_of_gram [DecidableEq X] (f : X → Rc) (g : Y → Rc) (T : AddSubgroup Rc)
    (R : Submodule ℂ (X → ℂ)) (F : Submodule ℂ (Y → ℂ))
    (hR : ∀ ξ ∈ R, ∀ ξ' ∈ R, ∀ t ∈ T, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r)
    (hF : ∀ η ∈ F, ∀ t ∈ T, ∀ r, gramQ g η η (r + t) = gramQ g η η r)
    (hres : ∀ η ∈ F, ∀ r₀, Set.indicator {q | g q - r₀ ∈ T} η ∈ F)
    (hsupp : ∀ ξ ∈ R, ∀ p, ξ p ≠ 0 → ∃ η ∈ F, ∃ q, g q = f p ∧ η q ≠ 0)
    (hrange : ∀ p, ∃ q, g q = f p) :
    ∃ D : (X → ℂ) →ₗ[ℂ] (Y × X → ℂ), IsRecDecoder f g D ∧ ∀ ξ ∈ R, D ξ ∈ slices X F := by
  classical
  obtain ⟨L, hLg, hLT⟩ := exists_sector_isometries f T R hR
  have hL0 : ∀ r ξ, gramQ f ξ ξ r = 0 → L r ξ = 0 := fun r ξ h =>
    eq_zero_of_sum_star_mul_self ((hLg r ξ ξ).trans h)
  set S : Set Rc := {r | ∃ ξ ∈ R, gramQ f ξ ξ r ≠ 0}
  have hS : ∀ r ∈ S, ∃ η ∈ F, ∃ q, g q = r ∧ η q ≠ 0 := by
    rintro r ⟨ξ, hξ, h⟩
    obtain ⟨p, hp, hξp⟩ : ∃ p, f p = r ∧ ξ p ≠ 0 := by
      by_contra hc
      push Not at hc
      refine h (sum_eq_zero fun p hp => ?_)
      rw [hc p (mem_filter.mp hp).2, star_zero, zero_mul]
    obtain ⟨η, hη, q, hq, hηq⟩ := hsupp ξ hξ p hξp
    exact ⟨η, hη, q, hq.trans hp, hηq⟩
  obtain ⟨φ, hφF, hφT, hφs, hφn⟩ := exists_sector_reference g T F hF hres S hS
  let ψ : Rc → Y → ℂ := fun r => if r ∈ S then φ r else
    if h : ∃ q, g q = r then Pi.single h.choose 1 else 0
  have hψ : ∀ p, gramQ g (ψ (f p)) (ψ (f p)) (f p) = 1 := fun p => by
    by_cases hp : f p ∈ S
    · simp only [ψ, ite_eq_left hp]
      exact hφn _ hp
    · have h : ∃ q, g q = f p := hrange p
      simp only [ψ, ite_eq_right hp, dite_eq_left h]
      rw [gramQ_eq_sum_ite, sum_eq_single h.choose]
      · simp [h.choose_spec]
      · intro q _ hq
        simp [hq]
      · simp
  let D : (X → ℂ) →ₗ[ℂ] (Y × X → ℂ) :=
    { toFun := fun ξ x => ψ (g x.1) x.1 * L (g x.1) ξ x.2
      map_add' := fun ξ ξ' => funext fun x => by simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun c ξ => funext fun x => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hD : ∀ ξ x, D ξ x = ψ (g x.1) x.1 * L (g x.1) ξ x.2 := fun _ _ => rfl
  refine ⟨D, ⟨fun ξ ξ' => ?_, fun p x hx => ?_⟩, fun ξ hξ j => ?_⟩
  · calc ∑ x, star (D ξ x) * D ξ' x
        = ∑ q, ∑ j, star (ψ (g q) q) * ψ (g q) q * (star (L (g q) ξ j) * L (g q) ξ' j) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
          rw [hD, hD, star_mul']
          ring
      _ = ∑ q, star (ψ (g q) q) * ψ (g q) q * gramQ f ξ ξ' (g q) := by
          simp only [← mul_sum, hLg]
      _ = ∑ p, gramQ g (ψ (f p)) (ψ (f p)) (f p) * (star (ξ p) * ξ' p) := by
          simp only [gramQ_eq_sum_ite, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
          by_cases h : g q = f p
          · simp [h]
          · simp [h, Ne.symm h]
      _ = ∑ p, star (ξ p) * ξ' p := by simp only [hψ, one_mul]
  · by_contra hne
    refine hx ?_
    rw [hD, hL0 _ _ ?_, Pi.zero_apply, mul_zero]
    rw [gramQ_eq_sum_ite]
    refine sum_eq_zero fun p' _ => ?_
    split_ifs with h
    · have : p' ≠ p := fun e => hne (e ▸ h).symm
      simp [this]
    · rfl
  · obtain ⟨rep, hrep, hrepT⟩ := exists_classRep T
    have hrep2 : ∀ r, rep (rep r) = rep r := fun r => by
      conv_rhs => rw [← hrepT r _ (hrep r), add_sub_cancel]
    have e : (fun q => D ξ (q, j)) =
        ∑ c ∈ univ.image fun q => rep (g q), L c ξ j • φ c := by
      funext q
      simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_eq_single (rep (g q))]
      · have hs : g q + (rep (g q) - g q) = rep (g q) := add_sub_cancel _ _
        rw [← hs, hLT ξ hξ _ (hrep _), hφT _ _ (hrep _), mul_comm]
        by_cases h : g q ∈ S
        · simp only [ψ, ite_eq_left h]
        · have h0 : L (g q) ξ = 0 := hL0 _ _ (by_contra fun h' => h ⟨ξ, hξ, h'⟩)
          simp [h0]
      · intro c hc hne
        obtain ⟨q', -, rfl⟩ := mem_image.mp hc
        refine mul_eq_zero_of_right _ (by_contra fun hz => hne ?_)
        have ht := hφs _ _ hz
        calc rep (g q') = rep (rep (g q') + (g q - rep (g q'))) := by
              rw [hrepT _ _ ht, hrep2]
          _ = rep (g q) := by rw [add_sub_cancel]
      · exact fun h => absurd (mem_image_of_mem _ (mem_univ q)) h
    rw [e]
    exact F.sum_mem fun c _ => F.smul_mem _ (hφF c)

end QHam
