/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Decomposition
import FTQCLean.FT.Postselection.GradedLeakage

/-!
# Junk sectors of a stabilizer code, graded by weight

The graded spaces of `MemorylessPostselection.memoryless_bound`, built for any stabilizer code.

The starting point is a frame `F` of a stabilizer `S`: a basis `gen`, logical operators, and a
table `dec s` of coset representatives. `StabCode.Frame.embed` identifies the physical space
with functions on `(logical strings) × (syndromes)`, and turns a Pauli operator `E` into
`decodedMatrix E` (`StabCode.Frame.toMatrix_mul_embed`). This file adds the following.

* **The grading.** The junk weight of a syndrome is `jw s = wt (dec s)`. The sector of weight
  `w` is `V w = ℓ² {s | jw s = w}`, and the full sector is `ℓ² (logical strings) ⊗ V w`.
  `sect` cuts a vector in decoded coordinates into these sectors.
* **The blocks of a Pauli operator.** For check factors `χ` that depend on the output
  syndrome, the blocks of `χ · decodedMatrix E` from weight `w` to weight `w'` are `pmap`.
  They have norm at most `sup |χ|` (`norm_pmap_le`), and `act_pmap` is the glue.
* **(FD1)** (`jw_dist_le`). If the table has least weight, a Pauli `E` changes the junk weight
  by at most `wt E`, so `pmap` vanishes below the weight change (`pmap_eq_zero`).
* **(FD2)** (`logicalAction_toSymp_eq_zero_of_lt`). If moreover `S` has distance at least `d`,
  and `jw s + wt E + jw (s + syndrome E) < d`, then `E` acts on the logical qubits as a
  phase. The block is then `qmap ⊗ 1` (`pmap_eq_liftT`).

The phase may depend on the syndrome; it is absorbed into `qmap`. This is the generalization
of `RepetitionSectors` and `RepetitionMemory` from the repetition code and `X` faults to any
stabilizer code and any Pauli fault.

Source: the decomposition is D. Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Sections 3.4.1–3.4.2, as formalized in `FTQCLean.Stabilizer.Hilbert.Decomposition`.
The grading and (FD1), (FD2) are those of `docs/research/memoryless_postselection.md`, §5
and §9.
-/

open Finset Matrix GradedCone GradedLeakage

namespace StabilizerSectors

open Pauli StabCode

/-! ### Characteristic two -/

@[simp] theorem add_add_cancel {κ : Type*} (a b : κ → F2) : a + b + b = a := by
  funext i; simp only [Pi.add_apply]
  rw [add_assoc]
  have : ∀ x : F2, x + x = 0 := by decide
  rw [this, add_zero]

theorem eq_add_iff {κ : Type*} (a b c : κ → F2) : a = b + c ↔ b = a + c := by
  constructor <;> rintro rfl <;> rw [add_add_cancel]

/-! ### The grading -/

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam] {S : StabCode ι}

/-- The weight index. -/
abbrev Wt (ι : Type*) [Fintype ι] := Fin (Fintype.card ι + 1)

/-- **The junk weight** of a syndrome: the weight of its coset representative. -/
def jw (F : S.Frame lam κ) (s : κ → F2) : ℕ := (F.dec s).weight

theorem jw_lt (F : S.Frame lam κ) (s : κ → F2) : jw F s < Fintype.card ι + 1 :=
  Nat.lt_succ_of_le (GenPauli.weight_le_card _)

/-- The sector of a syndrome. -/
def wsec (F : S.Frame lam κ) (s : κ → F2) : Wt ι := ⟨jw F s, jw_lt F s⟩

/-- The syndromes of junk weight `w`. -/
abbrev Sec (F : S.Frame lam κ) (w : Wt ι) := {s : κ → F2 // jw F s = w.val}

/-- The junk sector of weight `w`. -/
abbrev V (F : S.Frame lam κ) (w : Wt ι) := EuclideanSpace ℂ (Sec F w)

/-- The full sector of weight `w`: logical strings times junk. -/
abbrev Fs (F : S.Frame lam κ) (w : Wt ι) := PiLp 2 (fun _ : lam → F2 => V F w)

variable (F : S.Frame lam κ)

variable [Fintype κ] [DecidableEq κ]

/-- A vector in decoded coordinates, cut into sectors. -/
def sect (v : (lam → F2) × (κ → F2) → ℂ) : ∀ w, Fs F w :=
  fun _ => WithLp.toLp 2 fun x => WithLp.toLp 2 fun s => v (x, s.val)

omit [Fintype κ] [DecidableEq κ] in
theorem jw_zero : jw F 0 = 0 := by simp [jw, F.dec_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem eq_zero_of_jw {s : κ → F2} (h : jw F s = 0) : s = 0 := by
  rw [← F.syndrome_dec s, GenPauli.weight_eq_zero.1 h]
  exact syndrome_scalar _ _

/-! ### The logical action, read from the output -/

variable [DecidableEq lam]

/-- The logical action of `E` on the coset that it maps to `s'`. -/
noncomputable def la (E : Pauli ι) (s' : κ → F2) : Pauli lam :=
  F.logicalAction E (s' + F.syndrome E)

/-- Its matrix entry at the output string `x'`. -/
noncomputable def lph (E : Pauli ι) (s' : κ → F2) (x' : lam → F2) : ℂ :=
  toMatrix (la F E s') x' (x' + (la F E s').x)

omit [Fintype κ] [DecidableEq κ] in
theorem norm_lph_le (E : Pauli ι) (s' : κ → F2) (x' : lam → F2) : ‖lph F E s' x'‖ ≤ 1 := by
  rw [lph, toMatrix_apply]
  split_ifs
  · rw [norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_neg, norm_one, one_pow, one_pow,
      mul_one]
  · simp

/-- **A Pauli operator in decoded coordinates**: it moves the syndrome by its own and acts on
the logical string by a shift and a phase. -/
theorem decodedMatrix_mulVec (E : Pauli ι) (v : (lam → F2) × (κ → F2) → ℂ)
    (x' : lam → F2) (s' : κ → F2) :
    (F.decodedMatrix E *ᵥ v) (x', s') =
      lph F E s' x' * v (x' + (la F E s').x, s' + F.syndrome E) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [StabCode.Frame.decodedMatrix_apply]
  rw [sum_comm, Fintype.sum_eq_single (s' + F.syndrome E) fun s hs =>
    sum_eq_zero fun x _ => by
      split_ifs with h
      · exact absurd ((eq_add_iff _ _ _).1 h) hs
      · exact zero_mul _]
  simp only [add_add_cancel, ↓reduceIte]
  change ∑ x, toMatrix (la F E s') x' x * v (x, s' + F.syndrome E) = _
  rw [Fintype.sum_eq_single (x' + (la F E s').x) fun x hx => by
    rw [toMatrix_apply]
    split_ifs with h
    · exact absurd (by rw [h, add_add_cancel]) hx
    · exact zero_mul _]
  rfl

/-- The same in the physical space, through the unitary `embed`. -/
theorem toMatrix_mulVec_embed [DecidableEq ι] (z : F.ZeroState) (E : Pauli ι)
    (v : (lam → F2) × (κ → F2) → ℂ) :
    toMatrix E *ᵥ (F.embed z *ᵥ v) = F.embed z *ᵥ (F.decodedMatrix E *ᵥ v) := by
  rw [mulVec_mulVec, F.toMatrix_mul_embed, ← mulVec_mulVec]

/-! ### Blocks -/

/-- The junk block with coefficient `μ` of the output syndrome. -/
noncomputable def qmap (μ : (κ → F2) → ℂ) (E : Pauli ι) (w' w : Wt ι) : V F w →L[ℂ] V F w' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun s' =>
        if h : jw F (s'.val + F.syndrome E) = w.val then μ s'.val * f ⟨_, h⟩ else 0
      map_add' := fun f g => by ext s'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c f => by
        ext s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- **The full block of `χ · E`** from weight `w` to weight `w'`. -/
noncomputable def pmap (χ : (κ → F2) → ℂ) (E : Pauli ι) (w' w : Wt ι) : Fs F w →L[ℂ] Fs F w' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun x' => WithLp.toLp 2 fun s' =>
        if h : jw F (s'.val + F.syndrome E) = w.val then
          χ s'.val * lph F E s'.val x' * X (x' + (la F E s'.val).x) ⟨_, h⟩ else 0
      map_add' := fun X Y => by ext x' s'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c X => by
        ext x' s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

omit [DecidableEq lam] in
theorem sum_sec (w : Wt ι) (g : (κ → F2) → ℝ) :
    ∑ s : Sec F w, g s.val = ∑ t, if jw F t = w.val then g t else 0 := by
  rw [← sum_filter, ← Finset.sum_subtype (univ.filter fun t => jw F t = w.val) (by simp)]

omit [DecidableEq lam] in
/-- The `ℓ²` bound behind the norms of the blocks. -/
theorem sum_shift_le (w' w : Wt ι) (e : κ → F2) (G : Sec F w → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ s' : Sec F w', (if h : jw F (s'.val + e) = w.val then G ⟨s'.val + e, h⟩ else 0) ≤
      ∑ s, G s := by
  set H : (κ → F2) → ℝ := fun t => if h : jw F t = w.val then G ⟨t, h⟩ else 0
  have hH : ∀ t, 0 ≤ H t := fun t => by simp only [H]; split_ifs <;> simp [hG]
  calc ∑ s' : Sec F w', (if h : jw F (s'.val + e) = w.val then G ⟨s'.val + e, h⟩ else 0)
      = ∑ s' : Sec F w', H (s'.val + e) := rfl
    _ = ∑ t, if jw F t = w'.val then H (t + e) else 0 := sum_sec F w' (fun t => H (t + e))
    _ ≤ ∑ t, H (t + e) := sum_le_sum fun t _ => by split_ifs <;> simp [hH]
    _ = ∑ t, H t := Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
    _ = ∑ t, if jw F t = w.val then H t else 0 :=
        sum_congr rfl fun t _ => by by_cases h : jw F t = w.val <;> simp [H, h]
    _ = ∑ s : Sec F w, H s.val := (sum_sec F w H).symm
    _ = ∑ s : Sec F w, G s := sum_congr rfl fun s _ => by simp [H, s.property]

omit [DecidableEq lam] in
/-- **The junk block has norm at most `M`.** -/
theorem norm_qmap_le (μ : (κ → F2) → ℂ) (E : Pauli ι) (w' w : Wt ι) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ s, ‖μ s‖ ≤ M) : ‖qmap F μ E w' w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine le_trans ?_ (sum_shift_le F w' w (F.syndrome E) (fun s => M ^ 2 * ‖f s‖ ^ 2)
    fun s => by positivity)
  refine sum_le_sum fun s' _ => ?_
  simp only [qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  split_ifs with h
  · rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hμ _) 2) (by positivity)
  · simp

/-- **The full block has norm at most `M`.** -/
theorem norm_pmap_le (χ : (κ → F2) → ℂ) (E : Pauli ι) (w' w : Wt ι) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ s, ‖χ s‖ ≤ M) : ‖pmap F χ E w' w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun X => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ (s' : κ → F2) (x' : lam → F2) (c : ℂ),
      ‖χ s' * lph F E s' x' * c‖ ^ 2 ≤ M ^ 2 * ‖c‖ ^ 2 := fun s' x' c => by
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ‖χ s'‖ ^ 2 * ‖lph F E s' x'‖ ^ 2 ≤ M ^ 2 * 1 ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_lph_le F E s' x') 2) (by positivity)
            (by positivity)
      _ = M ^ 2 := by ring
  calc ∑ x', ∑ s', ‖pmap F χ E w' w X x' s'‖ ^ 2 = ∑ s', ∑ x', ‖pmap F χ E w' w X x' s'‖ ^ 2 :=
        sum_comm
    _ ≤ ∑ s' : Sec F w', (if h : jw F (s'.val + F.syndrome E) = w.val then
          ∑ x, M ^ 2 * ‖X x ⟨s'.val + F.syndrome E, h⟩‖ ^ 2 else 0) := by
        refine sum_le_sum fun s' _ => ?_
        simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.toLp_apply]
        split_ifs with h
        · calc ∑ x', ‖χ s'.val * lph F E s'.val x' *
                X (x' + (la F E s'.val).x) ⟨s'.val + F.syndrome E, h⟩‖ ^ 2
              ≤ ∑ x', M ^ 2 * ‖X (x' + (la F E s'.val).x) ⟨s'.val + F.syndrome E, h⟩‖ ^ 2 :=
                sum_le_sum fun x' _ => hterm _ _ _
            _ = ∑ x, M ^ 2 * ‖X x ⟨s'.val + F.syndrome E, h⟩‖ ^ 2 :=
                Fintype.sum_equiv (Equiv.addRight (la F E s'.val).x) _ _ (fun _ => rfl)
        · simp
    _ ≤ ∑ s : Sec F w, ∑ x, M ^ 2 * ‖X x s‖ ^ 2 :=
        sum_shift_le F w' w _ _ fun s => sum_nonneg fun _ _ => by positivity
    _ = M ^ 2 * ∑ x, ∑ s, ‖X x s‖ ^ 2 := by rw [sum_comm, mul_sum]; simp_rw [mul_sum]

/-- **The glue.** The blocks of `χ · E` act on sectors as `χ · decodedMatrix E` acts on decoded
coordinates. -/
theorem act_pmap (χ : (κ → F2) → ℂ) (E : Pauli ι) (v : (lam → F2) × (κ → F2) → ℂ) :
    act (pmap F χ E) (sect F v) = sect F (fun p => χ p.2 * (F.decodedMatrix E *ᵥ v) p) := by
  funext w'
  ext x' s'
  simp only [act, sect]
  rw [← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : lam → F2 => V F w'), map_sum,
    ← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : Sec F w' => ℂ), map_sum]
  simp only [PiLp.proj_apply, pmap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_eq_single (wsec F (s'.val + F.syndrome E)) fun w hw => by
    rw [dite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hw]
  split_ifs with h
  · rw [decodedMatrix_mulVec]; ring
  · exact absurd rfl h

/-! ### (FD1) and (FD2) -/

omit [Fintype κ] [DecidableEq κ] [DecidableEq lam] in
/-- **(FD1).** With a table of least weight, a Pauli operator changes the junk weight by at
most its weight. -/
theorem jw_dist_le (hF : F.IsMinWeight) (E : Pauli ι) (s : κ → F2) :
    Nat.dist (jw F s) (jw F (s + F.syndrome E)) ≤ E.weight := by
  have h1 : jw F (s + F.syndrome E) ≤ E.weight + jw F s := by
    have := hF (E * F.dec s)
    rw [StabCode.Frame.syndrome, syndrome_mul, F.syndrome_dec, add_comm] at this
    exact this.trans (GenPauli.weight_mul_le _ _)
  have h2 : jw F s ≤ E.weight + jw F (s + F.syndrome E) := by
    have := hF (E⁻¹ * F.dec (s + F.syndrome E))
    rw [StabCode.Frame.syndrome, syndrome_mul, F.syndrome_dec, syndrome_inv, add_comm,
      ← StabCode.Frame.syndrome, add_add_cancel] at this
    exact this.trans ((GenPauli.weight_mul_le _ _).trans_eq (by rw [GenPauli.weight_inv]; rfl))
  unfold Nat.dist; omega

omit [Fintype κ] [DecidableEq κ] in
/-- **(FD2).** With distance at least `d`, a Pauli operator acts on the logical qubits as a
phase between two syndromes whose junk weights, with its own weight, sum below `d`. -/
theorem logicalAction_toSymp_eq_zero_of_lt {d : ℕ} (hd : S.DistGE d) (E : Pauli ι)
    (s : κ → F2) (h : jw F s + E.weight + jw F (s + F.syndrome E) < d) :
    (F.logicalAction E s).toSymp = 0 := by
  have hval : (F.transition E s : Pauli ι) = (F.dec (s + F.syndrome E))⁻¹ * E * F.dec s := rfl
  have hw : (F.transition E s : Pauli ι).weight < d := by
    rw [hval]
    have h1 := GenPauli.weight_mul_le ((F.dec (s + F.syndrome E))⁻¹ * E) (F.dec s)
    have h2 := GenPauli.weight_mul_le (F.dec (s + F.syndrome E))⁻¹ E
    rw [GenPauli.weight_inv] at h2
    unfold jw at h; omega
  have hNhat : (F.transition E s : Pauli ι).toSymp ∈ S.hat := hd _ (F.transition E s).property hw
  have hS := toSymp_mem_hat (F.toHom_logicalHom_inv_mul_mem (F.transition E s))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hS
  have hmem : (F.toHom (F.logicalAction E s)).toSymp ∈ S.hat := by
    have heq : (F.toHom (F.logicalAction E s)).toSymp =
        (F.transition E s : Pauli ι).toSymp -
          (-(F.toHom (F.logicalAction E s)).toSymp + (F.transition E s : Pauli ι).toSymp) := by
      abel
    rw [heq]
    exact sub_mem hNhat hS
  exact F.toSymp_toHom_mem_hat_iff.1 hmem

/-- Below the weight change the block vanishes. -/
theorem pmap_eq_zero (hF : F.IsMinWeight) (χ : (κ → F2) → ℂ) (E : Pauli ι) {w' w : Wt ι}
    (h : E.weight < Nat.dist w'.val w.val) : pmap F χ E w' w = 0 := by
  ext X x' s'
  simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, zero_apply, PiLp.zero_apply]
  split_ifs with hs
  · exfalso
    have := jw_dist_le F hF E (s'.val + F.syndrome E)
    rw [add_add_cancel, hs, s'.property, Nat.dist_comm] at this
    omega
  · rfl

/-- **The good blocks are junk blocks tensor the identity**: when `E` acts as a phase on the
logical qubits between all the syndromes of the block. -/
theorem pmap_eq_liftT (χ : (κ → F2) → ℂ) (E : Pauli ι) (w' w : Wt ι)
    (hgood : ∀ s' : Sec F w', jw F (s'.val + F.syndrome E) = w.val →
      (la F E s'.val).toSymp = 0) :
    pmap F χ E w' w = liftT (qmap F (fun s' => χ s' * lph F E s' 0) E w' w) := by
  ext X x' s'
  simp only [pmap, qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, liftT_apply]
  split_ifs with h
  · have hs := GenPauli.toSymp_eq_zero_iff.1 (hgood s' h)
    have hx : (la F E s'.val).x = 0 := by rw [hs]; rfl
    have hl : lph F E s'.val x' = lph F E s'.val 0 := by
      simp only [lph, hx, add_zero, toMatrix_apply]
      rw [hs]; simp
    rw [hx, add_zero, hl]
  · rfl

end StabilizerSectors
