/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.CoolingSchedule
import FTQCLean.FT.MeasurementFree.Universal.Wires.Loc
import FTQCLean.FT.ExRec.Hilbert.LocalNoise
import FTQCLean.FT.ExRec.KrausBridge

/-!
# The gates of a circuit without measurement on a pool of cooled registers (Section 15.4.3)

Gottesman, Section 15.4.3: with only unitary gates and a non-unital noise, the ancillas come from a
pool in which used ancillas wait and are cooled again. This file gives the gates for the locations
of a circuit without measurement on the pool of `FTQCLean.FT.Noise.FreshAncillas.CoolingSchedule`. A
location that is a unitary gate acts on its wires. A location that erases its wire, a preparation or
a reset, exchanges the wire with the root of the register at its disposal, which has just been
cooled, and applies a one-qubit gate; the qubit with the old contents goes to the register, waits
and is cooled again. If the root has just been reset, the gate acts as the location without fault on
the wires, whatever the registers contain.

## Main definitions

* `NonUnitalQubit.coolEquiv`: the configurations of the qubits as those of the wires and of the
  registers of every wire; `NonUnitalQubit.onBlocks`: a channel in these coordinates.
* `NonUnitalQubit.IsUnitaryLoc`, `NonUnitalQubit.IsEraseLoc`: the two sorts of locations.

## Main statements

* `NonUnitalQubit.IsUnitaryLoc.exists_gate`, `NonUnitalQubit.IsEraseLoc.exists_gate`: the gates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open HilbertStrip
open HilbertMB.SteaneCh (liftI liftI_mul liftI_one liftI_conjTranspose
    isSupportedOn_liftI
  isSupportedOn_permM)
open BravyiKoenig (IsLayer layerMat)
open scoped Kronecker ComplexOrder

namespace NonUnitalQubit

section Blocks

variable {W : Type} [Fintype W] [DecidableEq W] {N L : ℕ}

/-! ### The registers as the environment of the wires -/

/-- The configurations of the registers of a wire. -/
abbrev RegEnv (N L : ℕ) : Type := Fin (N + 1) × CIdx L → ZMod 2

/-- **The configurations of the qubits** as those of the wires and of the registers of every
wire. -/
def coolEquiv (W : Type) (N L : ℕ) :
    (CoolQ W N L → ZMod 2) ≃ (W → F2) × (W → RegEnv N L) where
  toFun σ := (fun w => σ (Sum.inl w), fun w y => σ (Sum.inr (w, y)))
  invFun p := Sum.elim p.1 fun y => p.2 y.1 y.2
  left_inv σ := by
    funext x
    rcases x with w | y <;> rfl
  right_inv _ := rfl

/-- **A channel of the qubits in the coordinates of the wires and their registers.** -/
noncomputable def onBlocks (F : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)) :
    KFam ((W → F2) × (W → RegEnv N L)) :=
  ⟨F.Index, fun i => (F.op i).submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm⟩

theorem map_onBlocks (F : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)) :
    (onBlocks F).toKraus.map = reindexConj (coolEquiv W N L).symm (coolEquiv W N L).symm F.map := by
  refine LinearMap.ext fun X => ?_
  rw [reindexConj_apply, KrausFamily.map_apply, KrausFamily.map_apply]
  ext p p'
  rw [reindex_apply, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun (i : F.Index) _ => ?_
  have h : X = (reindex (coolEquiv W N L).symm (coolEquiv W N L).symm X).submatrix
      (coolEquiv W N L).symm (coolEquiv W N L).symm := by
    ext x y
    simp
  have h1 : (onBlocks F).toKraus.op i * X * ((onBlocks F).toKraus.op i)ᴴ =
      (F.op i * reindex (coolEquiv W N L).symm (coolEquiv W N L).symm X * (F.op i)ᴴ).submatrix
        (coolEquiv W N L).symm (coolEquiv W N L).symm := by
    change (F.op i).submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm * X *
      ((F.op i).submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm)ᴴ = _
    rw [← submatrix_mul_equiv _ _ _ (coolEquiv W N L).symm, ← submatrix_mul_equiv _ _ _
      (coolEquiv W N L).symm, ← h, conjTranspose_submatrix]
  rw [h1]
  rfl

theorem onBlocks_isTP {F : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)}
    (hF : F.IsTP) : (onBlocks F).IsTP := by
  change ∑ i : F.Index, ((F.op i).submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm)ᴴ *
    (F.op i).submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm = 1
  simp only [conjTranspose_submatrix, submatrix_mul_equiv]
  have h : ∑ i : F.Index, ((F.op i)ᴴ * F.op i).submatrix (coolEquiv W N L).symm
      (coolEquiv W N L).symm = (∑ i : F.Index, (F.op i)ᴴ * F.op i).submatrix
        (coolEquiv W N L).symm (coolEquiv W N L).symm := by
    ext p p'
    simp only [Matrix.sum_apply, submatrix_apply]
  rw [h]
  exact (congrArg (fun M : QubitOp (CoolQ W N L) => M.submatrix (coolEquiv W N L).symm
    (coolEquiv W N L).symm) hF).trans (submatrix_one_equiv _)

theorem diamondNorm_onBlocks_sub_le
    (F G : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)) :
    diamondNorm ((onBlocks F).toKraus.map - (onBlocks G).toKraus.map) ≤
      diamondNorm (F.map - G.map) := by
  have h : (onBlocks F).toKraus.map - (onBlocks G).toKraus.map =
      reindexConj (coolEquiv W N L).symm (coolEquiv W N L).symm (F.map - G.map) := by
    rw [map_onBlocks, map_onBlocks]
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply, reindexConj_apply, reindexConj_apply, reindexConj_apply,
      LinearMap.sub_apply]
    rfl
  rw [h]
  exact diamondNorm_reindexConj_le _ _ _

/-- The product of the channels in the coordinates of the wires and their registers. -/
theorem prod_onBlocks (X : Matrix ((W → F2) × (W → RegEnv N L)) ((W → F2) × (W → RegEnv N L)) ℂ) :
    ∀ Fs : List (KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)),
      (Fs.map fun F => ((onBlocks F).toKraus.map : Module.End ℂ _)).prod X =
        (((Fs.map fun F => (F.map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod
          (X.submatrix (coolEquiv W N L) (coolEquiv W N L))).submatrix (coolEquiv W N L).symm
            (coolEquiv W N L).symm)
  | [] => by
    ext p p'
    simp
  | F :: Fs => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, prod_onBlocks X Fs, map_onBlocks, reindexConj_apply]
    simp only [reindex_apply, Equiv.symm_symm, submatrix_submatrix, Equiv.symm_comp_self,
      submatrix_id_id]

/-- The wires of `S` with all their registers. -/
def blockQ (S : Finset W) : Finset (CoolQ W N L) :=
  univ.filter fun x => Sum.elim id Prod.fst x ∈ S

theorem inl_mem_blockQ {S : Finset W} {w : W} : (Sum.inl w : CoolQ W N L) ∈ blockQ S ↔ w ∈ S := by
  simp [blockQ]

theorem inr_mem_blockQ {S : Finset W} {y : W × Fin (N + 1) × CIdx L} :
    (Sum.inr y : CoolQ W N L) ∈ blockQ S ↔ y.1 ∈ S := by
  simp [blockQ]

/-- An operator on the wires of `S` and their registers is an operator on the blocks `S`. -/
theorem isBlockLocal_of_blockQ {M : QubitOp (CoolQ W N L)} {S : Finset W}
    (h : M.IsSupportedOn (blockQ S)) :
    IsBlockLocal (M.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm) S := by
  refine ⟨fun g g' ⟨v, hv, hne⟩ => ?_, fun g g' f f' h1 h2 h3 h4 => ?_⟩
  · by_contra hM
    refine hne (Prod.ext ?_ (funext fun y => ?_))
    · by_contra h'
      exact hM (h.1 _ _ ⟨Sum.inl v, fun hm => hv (inl_mem_blockQ.1 hm), h'⟩)
    · by_contra h'
      exact hM (h.1 _ _ ⟨Sum.inr (v, y), fun hm => hv (inr_mem_blockQ.1 hm), h'⟩)
  · refine h.2 _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_ <;>
      rcases x with w | ⟨w, y⟩
    · exact congrArg Prod.fst (h1 w (inl_mem_blockQ.1 hx))
    · exact congrFun (congrArg Prod.snd (h1 w (inr_mem_blockQ.1 hx))) y
    · exact congrArg Prod.fst (h2 w (inl_mem_blockQ.1 hx))
    · exact congrFun (congrArg Prod.snd (h2 w (inr_mem_blockQ.1 hx))) y
    · exact congrArg Prod.fst (h3 w fun hw => hx (inl_mem_blockQ.2 hw))
    · exact congrFun (congrArg Prod.snd (h3 w fun hw => hx (inr_mem_blockQ.2 hw))) y
    · exact congrArg Prod.fst (h4 w fun hw => hx (inl_mem_blockQ.2 hw))
    · exact congrFun (congrArg Prod.snd (h4 w fun hw => hx (inr_mem_blockQ.2 hw))) y

/-- The qubits of all registers. -/
def regQ (W : Type) [Fintype W] [DecidableEq W] (N L : ℕ) : Finset (CoolQ W N L) :=
  univ.map ⟨Sum.inr, Sum.inr_injective⟩

theorem inl_notMem_regQ (w : W) : (Sum.inl w : CoolQ W N L) ∉ regQ W N L := fun h => by
  obtain ⟨y, -, hy⟩ := mem_map.1 h
  exact Sum.inr_ne_inl hy

theorem inr_mem_regQ (y : W × Fin (N + 1) × CIdx L) : (Sum.inr y : CoolQ W N L) ∈ regQ W N L :=
  mem_map_of_mem _ (mem_univ y)

/-- An operator on the registers is an operator of the environment. -/
theorem exists_env_of_regQ {M : QubitOp (CoolQ W N L)} (h : M.IsSupportedOn (regQ W N L)) :
    ∃ R : Matrix (W → RegEnv N L) (W → RegEnv N L) ℂ,
      M.submatrix (coolEquiv W N L).symm (coolEquiv W N L).symm = 1 ⊗ₖ R := by
  refine ⟨Matrix.of fun r r' =>
    M ((coolEquiv W N L).symm (0, r)) ((coolEquiv W N L).symm (0, r')), ?_⟩
  ext ⟨x, r⟩ ⟨x', r'⟩
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, of_apply]
  by_cases hx : x = x'
  · subst hx
    rw [ite_eq_left rfl, one_mul]
    refine h.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_ <;>
      rcases v with w | y
    · exact absurd hv (inl_notMem_regQ w)
    · rfl
    · exact absurd hv (inl_notMem_regQ w)
    · rfl
    · rfl
    · exact absurd (inr_mem_regQ y) hv
    · rfl
    · exact absurd (inr_mem_regQ y) hv
  · rw [ite_eq_right hx, zero_mul]
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hx
    exact h.1 _ _ ⟨Sum.inl w, inl_notMem_regQ w, hw⟩

/-- Channels of the registers before a location without fault leave it without fault. -/
theorem cohIdealOn_comp {G : KFam (W → F2)}
    {F R : KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2)}
    (hF : KFam.CohIdealOn G (onBlocks F)) (hR : ∀ i, (R.op i).IsSupportedOn (regQ W N L)) :
    KFam.CohIdealOn G (onBlocks (F.comp R)) := by
  rintro ⟨i, i'⟩
  obtain ⟨A, hA⟩ := hF i
  obtain ⟨B, hB⟩ := exists_env_of_regQ (hR i')
  refine ⟨fun a => A a * B, ?_⟩
  change (F.op i * R.op i').submatrix _ _ = _
  rw [← submatrix_mul_equiv _ _ _ (coolEquiv W N L).symm, hB]
  refine (congrArg (· * _) hA).trans ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun a _ => by rw [← mul_kronecker_mul, Matrix.mul_one]

end Blocks

/-! ### The gates of the locations -/

section Locations

variable {W : Type} [Fintype W] [DecidableEq W] {N L : ℕ}

/-- **A location that is a unitary gate**, whose Kraus operators read some of its wires. -/
def IsUnitaryLoc (k : WLoc W) : Prop :=
  ∃ (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W), k.fam = Wire.labFam U D ∧ Uᴴ * U = 1 ∧
    Matrix.IsSupportedOn (X := fun _ : W => F2) U k.supp

/-- **A location that erases its wire** and prepares it in a pure state. -/
def IsEraseLoc (k : WLoc W) : Prop :=
  ∃ (q : W) (ζ : Wire.Lab {q} → ℂ), k.supp = {q} ∧ k.fam = Wire.eraseFam {q} ζ ∧
    ∑ s, Complex.normSq (ζ s) = 1

/-- **The gate of a unitary location** acts on its wires; the registers at its disposal wait. -/
theorem IsUnitaryLoc.exists_gate {k : WLoc W} (hk : IsUnitaryLoc k) (t : ℕ) :
    ∃ g : BravyiKoenig.Gate (CoolQ W N L), g.supp = useSites k.supp t ∧
      KFam.CohIdealOn k.fam (onBlocks (KrausFamily.single g.mat)) := by
  obtain ⟨U, D, hf, hU, hs⟩ := hk
  have hi : Function.Injective (Sum.inl : W → CoolQ W N L) := Sum.inl_injective
  refine ⟨⟨liftI Sum.inl U, useSites k.supp t, ?_, ?_⟩, rfl, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, liftI_conjTranspose, ← liftI_mul hi, hU,
      liftI_one]
  · exact (isSupportedOn_liftI hi hs).mono subset_union_left
  · rw [hf]
    intro _
    refine ⟨fun _ => 1, ?_⟩
    ext ⟨x, r⟩ ⟨x', r'⟩
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply, Wire.labFam]
    rw [← Finset.sum_mul, ← Matrix.sum_apply, ← Matrix.mul_sum]
    refine Eq.trans ?_ (congrArg (fun M => (U * M) x x' * _) (Wire.sum_projOn D).symm)
    rw [Matrix.mul_one, Matrix.one_apply]
    change (if F2.EqOffRange Sum.inl ((coolEquiv W N L).symm (x, r)) ((coolEquiv W N L).symm (x',
        r'))
      then U x x' else 0) = _
    by_cases hr : r = r'
    · rw [ite_eq_left hr, mul_one, ite_eq_left]
      rintro (w | y) hb
      · exact absurd rfl (hb w)
      · exact congrFun (congrFun hr y.1) y.2
    · rw [ite_eq_right hr, mul_zero, ite_eq_right]
      exact fun h => hr (funext fun w => funext fun y => h (Sum.inr (w, y)) fun _ => Sum.inl_ne_inr)

/-- A normalized state of a qubit is a column of a unitary. -/
theorem exists_unitary_col (z : ZMod 2 → ℂ) (hz : ∑ x, Complex.normSq (z x) = 1) :
    ∃ u : QubitMat, uᴴ * u = 1 ∧ ∀ y, u y 0 = z y := by
  have h : star (z 0) * z 0 + star (z 1) * z 1 = 1 := by
    have h1 : (∑ x, Complex.normSq (z x) : ℝ) = Complex.normSq (z 0) + Complex.normSq (z 1) :=
      Fin.sum_univ_two fun x : ZMod 2 => Complex.normSq (z x)
    rw [h1] at hz
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hz
  refine ⟨Matrix.of fun y x => if x = 0 then z y else if y = 0 then -star (z 1) else star (z 0),
    ?_, fun y => by simp⟩
  ext x x'
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.one_apply]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x' with rfl | rfl <;>
    simp only [conjTranspose_apply, of_apply, ite_true, one_ne_zero, zero_ne_one, ite_false,
      star_neg, star_star]
  · exact h
  · ring
  · ring
  · linear_combination h

/-- The reset of the root of a register, on all qubits. -/
theorem placeFam_resetRoot_apply (κ : CIdx L ↪ CoolQ W N L) (a : ZMod 2)
    (σ τ : CoolQ W N L → ZMod 2) : (placeFam κ (resetRoot L)).op a σ τ =
      if σ = Function.update τ (κ (root L)) 0 ∧ τ (κ (root L)) = a then 1 else 0 := by
  change (if F2.EqOffRange κ σ τ then (if σ ∘ κ = Function.update (τ ∘ κ) (root L) 0 ∧
    (τ ∘ κ) (root L) = a then (1 : ℂ) else 0) else 0) = _
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · funext x
    by_cases hx : ∃ c, κ c = x
    · obtain ⟨c, rfl⟩ := hx
      have h1 := congrFun h.2 c
      by_cases hc : c = root L
      · subst hc
        rw [Function.update_self] at h1 ⊢
        exact h1
      · rw [Function.update_of_ne hc] at h1
        rw [Function.update_of_ne fun e => hc (κ.injective e)]
        exact h1
    · rw [Function.update_of_ne fun e => hx ⟨_, e.symm⟩]
      exact h.1 x fun c hc => hx ⟨c, hc⟩
  · subst h
    refine ⟨fun x hx => Function.update_of_ne (fun e => hx _ e.symm) _ _, funext fun c => ?_⟩
    by_cases hc : c = root L
    · subst hc
      rw [Function.comp_apply, Function.update_self, Function.update_self]
    · rw [Function.comp_apply, Function.update_of_ne fun e => hc (κ.injective e),
        Function.update_of_ne hc]
      rfl

/-- **The gate of an erasing location** (Gottesman, Section 15.4.3): the wire is exchanged with the
root of the register at its disposal, and a one-qubit gate takes `|0⟩` to the desired state. If the
root has just been reset, this is the location without fault. -/
theorem IsEraseLoc.exists_gate {k : WLoc W} (hk : IsEraseLoc k) (t : ℕ) :
    ∃ g : BravyiKoenig.Gate (CoolQ W N L), ∃ q : W, k.supp = {q} ∧ g.supp = useSites k.supp t ∧
      KFam.CohIdealOn k.fam (onBlocks ((KrausFamily.single g.mat).comp
        (placeFam (regEmb q (phase N t)) (resetRoot L)))) := by
  obtain ⟨q, ζ, hs, hf, hζ⟩ := hk
  let z : ZMod 2 → ℂ := fun x => ζ (Wire.labOf {q} fun _ => x)
  have hlab : ∀ σ : W → F2, Wire.labOf {q} σ = Wire.labOf {q} fun _ => σ q := fun σ =>
    Wire.labOf_eq_labOf_iff.2 fun w hw => by rw [mem_singleton.1 hw]
  have hval : ∀ σ : W → F2, (Wire.labOf {q} σ).val q = σ q := fun σ =>
    ite_eq_left (mem_singleton_self q)
  have hz : ∑ x, Complex.normSq (z x) = 1 := by
    rw [← hζ]
    refine Fintype.sum_equiv ⟨fun x => Wire.labOf {q} fun _ => x, fun s => s.val q, fun x =>
      hval _, fun s => ?_⟩ _ _ fun x => rfl
    refine Subtype.ext (funext fun w => ?_)
    by_cases hw : w ∈ ({q} : Finset W)
    · rw [mem_singleton.1 hw]
      exact hval _
    · exact (ite_eq_right hw).trans (s.property w hw).symm
  obtain ⟨u, hu, hu0⟩ := exists_unitary_col z hz
  -- the wire and the root of the register
  let a : CoolQ W N L := Sum.inl q
  let b : CoolQ W N L := Sum.inr (q, phase N t, root L)
  let f : (CoolQ W N L → F2) → CoolQ W N L → F2 := fun σ x => σ (Equiv.swap a b x)
  have hab : a ≠ b := Sum.inl_ne_inr
  have hff : ∀ σ, f (f σ) = σ := fun σ => funext fun x => by
    change σ (Equiv.swap a b (Equiv.swap a b x)) = σ x
    rw [Equiv.swap_apply_self]
  have ha : a ∈ (useSites k.supp t : Finset (CoolQ W N L)) := by
    rw [inl_mem_useSites, hs]
    exact mem_singleton_self q
  have hb : b ∈ (useSites k.supp t : Finset (CoolQ W N L)) := by
    rw [inr_mem_useSites, hs]
    exact ⟨mem_singleton_self q, rfl⟩
  have hon : Matrix.IsSupportedOn (X := fun _ : CoolQ W N L => F2) (Wire.on1 a u)
      (useSites k.supp t) := by
    rw [Wire.on1_eq_ctl1]
    exact Wire.isSupportedOn_ctl1 ha (empty_subset _)
  refine ⟨⟨Wire.on1 a u * DepthOne.permM f, useSites k.supp t, ?_, ?_⟩, q, hs, rfl, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Wire.on1 a u), Wire.on1_eq_ctl1,
      Wire.conjTranspose_ctl1_mul_self (notMem_empty a) fun _ => hu, Matrix.one_mul]
    exact Wire.conjTranspose_permM_mul_self (Function.Involutive.injective hff)
  · refine hon.mul
      (isSupportedOn_permM _ _ (fun σ x hx => ?_) fun σ σ' h x hx => ?_)
    · exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ ha)) fun e => hx (e ▸ hb))
    · refine h _ ?_
      by_cases hxa : x = a
      · rw [hxa, Equiv.swap_apply_left]
        exact hb
      · by_cases hxb : x = b
        · rw [hxb, Equiv.swap_apply_right]
          exact ha
        · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · rw [hf]
    rintro ⟨-, (c : ZMod 2)⟩
    refine ⟨fun s => Matrix.of fun r r' => if r = Function.update r' q (Function.update (r' q)
      (phase N t, root L) (s.val q)) ∧ r' q (phase N t, root L) = c then 1 else 0, ?_⟩
    ext ⟨x, r⟩ ⟨x', r'⟩
    -- the operator of the gate after the reset
    have h1 : ∀ σ τ : CoolQ W N L → F2, (Wire.on1 a u * DepthOne.permM f *
        (placeFam (regEmb q (phase N t)) (resetRoot L)).op c) σ τ =
          if (∀ w, w ≠ a → σ w = f (Function.update τ b 0) w) ∧ τ b = c then z (σ a) else 0 := by
      intro σ τ
      have h2 : ∀ ω, (Wire.on1 a u * DepthOne.permM f) σ ω = Wire.on1 a u σ (f ω) := by
        intro ω
        rw [Matrix.mul_apply, sum_eq_single (f ω) (fun y _ hy => by
          rw [DepthOne.permM_apply, ite_eq_right hy, mul_zero]) fun h => absurd (mem_univ _) h,
          DepthOne.permM_apply, ite_eq_left rfl, mul_one]
      rw [Matrix.mul_apply, sum_eq_single (Function.update τ b 0) (fun ω _ hω => by
        rw [placeFam_resetRoot_apply, ite_eq_right fun h => hω h.1, mul_zero])
        fun h => absurd (mem_univ _) h, placeFam_resetRoot_apply, h2]
      change (if ∀ w, w ≠ a → σ w = f (Function.update τ b 0) w then
        u (σ a) (f (Function.update τ b 0) a) else 0) * _ = _
      have h3 : f (Function.update τ b 0) a = 0 := by
        change Function.update τ b 0 (Equiv.swap a b a) = 0
        rw [Equiv.swap_apply_left, Function.update_self]
      have h4 : (Function.update τ b 0 = Function.update τ (regEmb q (phase N t) (root L)) 0 ∧
          τ (regEmb q (phase N t) (root L)) = c) ↔ τ b = c := and_iff_right rfl
      rw [h3, hu0, if_congr h4 rfl rfl]
      by_cases h5 : τ b = c <;> by_cases h6 : ∀ w, w ≠ a → σ w = f (Function.update τ b 0) w
      · rw [ite_eq_left h5, ite_eq_left h6, ite_eq_left ⟨h6, h5⟩, mul_one]
      · rw [ite_eq_right h6, zero_mul, ite_eq_right fun h => h6 h.1]
      · rw [ite_eq_right h5, mul_zero, ite_eq_right fun h => h5 h.2]
      · rw [ite_eq_right h5, mul_zero, ite_eq_right fun h => h5 h.2]
    refine (h1 _ _).trans ?_
    rw [Matrix.sum_apply]
    change _ = ∑ s : Wire.Lab {q}, _
    rw [sum_eq_single (Wire.labOf {q} x') (fun s _ hs' => ?_) fun h => absurd (mem_univ _) h]
    · rw [kroneckerMap_apply]
      change _ = (if (∀ w, w ∉ ({q} : Finset W) → x w = x' w) ∧
        Wire.labOf {q} x' = Wire.labOf {q} x' then ζ (Wire.labOf {q} x) else 0) *
          (if r = Function.update r' q (Function.update (r' q) (phase N t, root L)
            ((Wire.labOf {q} x').val q)) ∧ r' q (phase N t, root L) = c then 1 else 0)
      rw [hval, hlab x]
      have h2 : (∀ w, w ≠ a → (coolEquiv W N L).symm (x, r) w =
          f (Function.update ((coolEquiv W N L).symm (x', r')) b 0) w) ↔
          (∀ w, w ∉ ({q} : Finset W) → x w = x' w) ∧ r = Function.update r' q
            (Function.update (r' q) (phase N t, root L) (x' q)) := by
        have hfb : ∀ σ : CoolQ W N L → F2, f (Function.update σ b 0) b = σ a := fun σ => by
          change Function.update σ b 0 (Equiv.swap a b b) = σ a
          rw [Equiv.swap_apply_right, Function.update_of_ne hab]
        have hfw : ∀ (σ : CoolQ W N L → F2) (w), w ≠ a → w ≠ b →
            f (Function.update σ b 0) w = σ w := fun σ w h h' => by
          change Function.update σ b 0 (Equiv.swap a b w) = σ w
          rw [Equiv.swap_apply_of_ne_of_ne h h', Function.update_of_ne h']
        have hup : ∀ (v : W) (y : Fin (N + 1) × CIdx L), Function.update r' q
            (Function.update (r' q) (phase N t, root L) (x' q)) v y =
              if v = q ∧ y = (phase N t, root L) then x' q else r' v y := by
          intro v y
          by_cases hv : v = q
          · subst hv
            rw [Function.update_self, Function.update_apply]
            exact if_congr (and_iff_right rfl).symm rfl rfl
          · rw [Function.update_of_ne hv, ite_eq_right fun h => hv h.1]
        constructor
        · refine fun h => ⟨fun w hw => ?_, funext fun v => funext fun y => ?_⟩
          · have hwa : (Sum.inl w : CoolQ W N L) ≠ a := fun e =>
              hw (mem_singleton.2 (Sum.inl_injective e))
            exact (h _ hwa).trans (hfw _ _ hwa Sum.inl_ne_inr)
          · rw [hup]
            split_ifs with hy
            · obtain ⟨rfl, rfl⟩ := hy
              exact (h b hab.symm).trans (hfb _)
            · refine (h (Sum.inr (v, y)) Sum.inr_ne_inl).trans (hfw _ _ Sum.inr_ne_inl fun e => ?_)
              have h3 := Sum.inr_injective e
              exact hy ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
        · rintro ⟨h3, h4⟩ (w | ⟨v, y⟩) hw
          · refine (h3 w fun hm => hw (congrArg Sum.inl (mem_singleton.1 hm))).trans ?_
            exact (hfw ((coolEquiv W N L).symm (x', r')) _ hw Sum.inl_ne_inr).symm
          · have h5 : (coolEquiv W N L).symm (x, r) (Sum.inr (v, y)) = r v y := rfl
            rw [h5, h4, hup]
            split_ifs with hy
            · obtain ⟨rfl, rfl⟩ := hy
              exact (hfb ((coolEquiv W N L).symm (x', r'))).symm
            · refine (hfw ((coolEquiv W N L).symm (x', r')) _ hw fun e => hy ?_).symm
              have h3 := Sum.inr_injective e
              exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
      have h3 : ((coolEquiv W N L).symm (x', r') b = c) ↔ r' q (phase N t, root L) = c := Iff.rfl
      have h4 : z ((coolEquiv W N L).symm (x, r) a) = ζ (Wire.labOf {q} fun _ => x q) := rfl
      rw [h4, if_congr (and_congr h2 h3) rfl rfl]
      by_cases h5 : ∀ w, w ∉ ({q} : Finset W) → x w = x' w
      · rw [ite_eq_left (⟨h5, rfl⟩ : _ ∧ Wire.labOf {q} x' = Wire.labOf {q} x')]
        rw [mul_ite, mul_one, mul_zero]
        exact if_congr (by rw [and_assoc, and_iff_right h5]) rfl rfl
      · rw [ite_eq_right fun h => h5 h.1.1, ite_eq_right fun h => h5 h.1, zero_mul]
    · rw [kroneckerMap_apply]
      refine mul_eq_zero_of_left ?_ _
      exact ite_eq_right fun h => hs' h.2.symm

end Locations

end NonUnitalQubit
