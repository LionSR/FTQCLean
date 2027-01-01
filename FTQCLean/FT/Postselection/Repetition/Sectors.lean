/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Repetition.Round
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The repetition-code round in the sector form of `MemorylessPostselection`

The amplitudes `f` of the data are rewritten as a graded vector `sect f`: sector `w` is
`ℓ²(syndromes of junk weight w) ⊗ ℓ²(logical bit)`, with component `f (gam s b)` at `(s, b)`
(`RepetitionMemory.gam` is a bijection). A configuration of the round acts on sectors by the
block operators `pmap`, which carry the logical flip `cflip`; below the distance they are
`qmap ⊗ 1` (`pmap_eq_liftT`).

* `RepetitionSectors.sect_round`: the round in sector form is `Σ_σ amp σ • act (pmap σ)`.
* `RepetitionSectors.norm_qmap_le`, `norm_pmap_le`: each block has norm at most the largest check
  factor.
-/

open Finset GradedCone GradedContraction GradedLeakage

namespace RepetitionSectors

open RepetitionMemory RepetitionRound

variable {N : ℕ}

theorem jw_lt (s : Fin N → ZMod 2) : jw s < N + 2 := by have := two_jw_le s; omega

/-- The syndromes of junk weight `w`. -/
abbrev Sec (N : ℕ) (w : Fin (N + 2)) := {s : Fin N → ZMod 2 // jw s = w.val}

/-- The junk sector of weight `w`. -/
abbrev V (N : ℕ) (w : Fin (N + 2)) := EuclideanSpace ℂ (Sec N w)

/-- The full sector of weight `w`: junk tensor the logical bit. -/
abbrev F (N : ℕ) (w : Fin (N + 2)) := PiLp 2 (fun _ : ZMod 2 => V N w)

/-- **The sector form** of the data amplitudes. -/
def sect (f : (Fin (N + 1) → ZMod 2) → ℂ) : ∀ w, F N w :=
  fun _ => WithLp.toLp 2 fun b => WithLp.toLp 2 fun s => f (gam s.val b)

theorem syn_gam (s : Fin N → ZMod 2) (b : ZMod 2) : syn (gam s b) = s := by
  rw [gam, syn_add, syn_rep]
  have : syn (b • ones (N := N)) = 0 := by
    funext j; simp only [syn, Pi.smul_apply, ones, smul_eq_mul, mul_one, Pi.zero_apply]; exact zz b
  rw [this, add_zero]

/-- The weight of a syndrome as a sector index. -/
def wsec (t : Fin N → ZMod 2) : Fin (N + 2) := ⟨jw t, jw_lt t⟩

theorem sum_sec (w : Fin (N + 2)) (g : (Fin N → ZMod 2) → ℝ) :
    ∑ s : Sec N w, g s.val = ∑ t, if jw t = w.val then g t else 0 := by
  rw [← sum_filter, ← Finset.sum_subtype (univ.filter fun t => jw t = w.val) (by simp)]

/-- The junk block of a configuration with flip `e` and check factor `χ`, from weight `w` to
weight `w'`. -/
noncomputable def qmap (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) (w' w : Fin (N + 2)) :
    V N w →L[ℂ] V N w' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun s' =>
        if h : jw (s'.val + syn e) = w.val then χ s'.val * f ⟨s'.val + syn e, h⟩ else 0
      map_add' := fun f g => by ext s'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c f => by
        ext s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- The full block of a configuration: the junk block, with the logical flip `cflip`. -/
noncomputable def pmap (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) (w' w : Fin (N + 2)) :
    F N w →L[ℂ] F N w' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun b' => WithLp.toLp 2 fun s' =>
        if h : jw (s'.val + syn e) = w.val then
          χ s'.val * X (b' + cflip s'.val e) ⟨s'.val + syn e, h⟩ else 0
      map_add' := fun X Y => by
        ext b' s'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c X => by
        ext b' s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- **Below the distance the logical bit is untouched**: the full block is `qmap ⊗ 1`. -/
theorem pmap_eq_liftT (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) (w' w : Fin (N + 2))
    (hgood : ∀ s' : Sec N w', jw (s'.val + syn e) = w.val → cflip s'.val e = 0) :
    pmap χ e w' w = liftT (qmap χ e w' w) := by
  ext X b' s'
  simp only [pmap, qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, liftT_apply]
  split_ifs with h
  · rw [hgood s' h, add_zero]
  · rfl

/-- The `ℓ²` bound behind the norms of the blocks. -/
theorem sum_shift_le (w' w : Fin (N + 2)) (e : Fin (N + 1) → ZMod 2) (G : Sec N w → ℝ)
    (hG : ∀ s, 0 ≤ G s) :
    ∑ s' : Sec N w', (if h : jw (s'.val + syn e) = w.val then G ⟨s'.val + syn e, h⟩ else 0) ≤
      ∑ s, G s := by
  set H : (Fin N → ZMod 2) → ℝ := fun t => if h : jw t = w.val then G ⟨t, h⟩ else 0
  have hH : ∀ t, 0 ≤ H t := fun t => by simp only [H]; split_ifs <;> simp [hG]
  calc ∑ s' : Sec N w', (if h : jw (s'.val + syn e) = w.val then G ⟨s'.val + syn e, h⟩ else 0)
      = ∑ s' : Sec N w', H (s'.val + syn e) := rfl
    _ = ∑ t, if jw t = w'.val then H (t + syn e) else 0 := sum_sec w' (fun t => H (t + syn e))
    _ ≤ ∑ t, H (t + syn e) := sum_le_sum fun t _ => by split_ifs <;> simp [hH]
    _ = ∑ t, H t := Fintype.sum_equiv (Equiv.addRight (syn e)) _ _ (fun _ => rfl)
    _ = ∑ t, if jw t = w.val then H t else 0 :=
        sum_congr rfl fun t _ => by by_cases h : jw t = w.val <;> simp [H, h]
    _ = ∑ s : Sec N w, H s.val := (sum_sec w H).symm
    _ = ∑ s : Sec N w, G s := sum_congr rfl fun s _ => by simp [H, s.property]

/-- **The junk block has norm at most `M`**, the bound on the check factor. -/
theorem norm_qmap_le (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) (w' w : Fin (N + 2))
    {M : ℝ} (hM : 0 ≤ M) (hχ : ∀ s, ‖χ s‖ ≤ M) : ‖qmap χ e w' w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine le_trans ?_ (sum_shift_le w' w e (fun s => M ^ 2 * ‖f s‖ ^ 2) fun s => by positivity)
  refine sum_le_sum fun s' _ => ?_
  simp only [qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  split_ifs with h
  · rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2) (by positivity)
  · simp

/-- **The full block has norm at most `M`.** -/
theorem norm_pmap_le (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) (w' w : Fin (N + 2))
    {M : ℝ} (hM : 0 ≤ M) (hχ : ∀ s, ‖χ s‖ ≤ M) : ‖pmap χ e w' w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun X => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [EuclideanSpace.norm_sq_eq]
  calc ∑ b', ∑ s', ‖pmap χ e w' w X b' s'‖ ^ 2 = ∑ s', ∑ b', ‖pmap χ e w' w X b' s'‖ ^ 2 :=
        sum_comm
    _ ≤ ∑ s' : Sec N w', (if h : jw (s'.val + syn e) = w.val then
          ∑ b, M ^ 2 * ‖X b ⟨s'.val + syn e, h⟩‖ ^ 2 else 0) := by
        refine sum_le_sum fun s' _ => ?_
        simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.toLp_apply]
        split_ifs with h
        · calc ∑ b', ‖χ s'.val * X (b' + cflip s'.val e) ⟨s'.val + syn e, h⟩‖ ^ 2
              ≤ ∑ b', M ^ 2 * ‖X (b' + cflip s'.val e) ⟨s'.val + syn e, h⟩‖ ^ 2 :=
                sum_le_sum fun b' _ => by
                  rw [norm_mul, mul_pow]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2)
                    (by positivity)
            _ = ∑ b, M ^ 2 * ‖X b ⟨s'.val + syn e, h⟩‖ ^ 2 :=
                Fintype.sum_equiv (Equiv.addRight (cflip s'.val e)) _ _ (fun _ => rfl)
        · simp
    _ ≤ ∑ s : Sec N w, ∑ b, M ^ 2 * ‖X b s‖ ^ 2 :=
        sum_shift_le w' w e _ fun s => sum_nonneg fun _ _ => by positivity
    _ = M ^ 2 * ∑ b, ∑ s, ‖X b s‖ ^ 2 := by rw [sum_comm, mul_sum]; simp_rw [mul_sum]

/-- **The glue.** One configuration term of the round, `y ↦ χ(syn y) f(y + e)`, is the block
operator `pmap χ e` in sector form. -/
theorem act_pmap (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2)
    (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    act (pmap χ e) (sect f) = sect (fun y => χ (syn y) * f (y + e)) := by
  funext w'
  ext b' s'
  simp only [act, sect]
  rw [← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : ZMod 2 => V N w'), map_sum,
    ← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : Sec N w' => ℂ), map_sum]
  simp only [PiLp.proj_apply, pmap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_eq_single (wsec (s'.val + syn e)) fun w hw => by
    rw [dite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hw]
  split_ifs with h
  · rw [syn_gam, gam_add]
  · exact absurd rfl h

theorem sect_add (f g : (Fin (N + 1) → ZMod 2) → ℂ) : sect (f + g) = sect f + sect g := by
  funext w; ext b s; simp [sect]

theorem sect_smul (c : ℂ) (f : (Fin (N + 1) → ZMod 2) → ℂ) : sect (c • f) = c • sect f := by
  funext w; ext b s; simp [sect]

theorem sect_sum {ι : Type*} (t : Finset ι) (f : ι → (Fin (N + 1) → ZMod 2) → ℂ) :
    sect (∑ i ∈ t, f i) = ∑ i ∈ t, sect (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => funext w; ext b s; simp [sect]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, sect_add, ih]

/-- **The round in sector form**: `Σ_σ amp σ • pmap (chi σ) (flips σ)`. -/
theorem sect_round (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    sect (round P f) = ∑ σ : Cfg N, amp P σ • act (pmap (chi P σ) (flips σ)) (sect f) := by
  have : round P f = ∑ σ : Cfg N, amp P σ • fun y => chi P σ (syn y) * f (y + flips σ) := by
    funext y; simp only [RepetitionRound.round, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [this, sect_sum]
  exact sum_congr rfl fun σ _ => by rw [sect_smul, act_pmap]

end RepetitionSectors
