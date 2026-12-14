/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalOps
import FTQCLean.FT.SurfaceGrowthNoisy

/-!
# Magic-state delivery derived from noisy growth and Hilbert-space 15-to-1 rounds

`SurfaceComputation.universal_surgery_threshold` (`FTQCLean.FT.SurfaceUniversalOps`) feeds the
register with magic states from 15-to-1 factory slots, but it **assumes** their meaning: the
slots are classical labels (`IsFactorySlot`, whose rounds are the ideal round
`Distillation.combine`, a Pauli-error model of the inputs), and a good label is *declared* to
deliver the encoded magic state (`ReadOp.deliver`). This file replaces both by Hilbert-space
statements about the patch states that are actually delivered.

## The factory

A slot carries the **state of a `surfaceCode m` patch** on every run, and a label.

* **Level 0** (`GrownLeaf`): a distance-`2` patch encoded by a non-fault-tolerant circuit and
  grown by noisy merges (`SurfaceGrowth.NoisyGrowth.linear`, `X` and `Z` faults, `K` stages)
  to the `m × m` patch; its state is the output of the noisy growth on the encoded input.
* **Level `k + 1`** (`IsQSlot.step`): `K` candidates; candidate `c` reads the logical content
  of its `15` input patches (`Round.rd`, any linear readout that is exact on code states), runs
  Protocol 13.2 (`DistillationHilbert.protocol132Kraus`) on the product of those logical states
  when it accepts and delivers the encoded output, and leaves a discarded register
  `rej (pre-projection state)` when it rejects, where `rej` is any operator killing the code
  space of the 15-qubit code (a nontrivial-syndrome branch). This is the **only** semantic
  hypothesis (`Round.Law`), required only on the runs on which the round's Clifford gadgets do
  not fail (witnessed with weight `δ`, as in `IsFactorySlot`). The slot delivers the first
  accepted output (`stepState`); a run on which some discarded register vanishes has amplitude
  `0` and delivers `0`.
* The **label** is read off from the delivered state (`stepLabel`, `GrownLeaf.label`): good iff
  the state is a multiple of the encoded magic state `|T̄⟩` (`IsMagic`), rejected if every
  candidate rejected.

The bad inputs are **arbitrary** patch states (no twirl, no Pauli-error assumption): any two
bad inputs never spoil an accepted output (`DistillationHilbert.protocol132Kraus_mulVec_of_local`).

## Main results

* `SurfaceDelivery.rect_space_le`, `magicPatch_mem`: the code space of the rectangular patch
  `rect m m` of `FTQCLean.FT.SurfaceGrowthMerge` lies in that of `surfaceCode m`, so the grown
  magic state is a code state of a register patch. `exists_readout`: exact logical readouts
  exist; `Round.ideal`, `Round.ideal_law`: the round law is satisfiable;
  `GrownLeaf.sound_of_noiseless`: so are the growth hypotheses.
* `StageEmb`, `GrownLeaf.witnessed`: the injection bound of `SurfaceGrowth.linear_witnessed`
  with only the stages that are run embedded in the locations (`NoisyGrowth.Embedding` embeds
  all stages `k ∈ ℕ`, which no finite set of locations admits, so `linear_witnessed` cannot be
  applied to a computation with finitely many locations).
* `prodVec_eq_transversalT`: a product of 15 one-qubit states that are `|T⟩` off a set `E` is
  `T^{⊗ 15} ξ` with `ξ` depending only on the coordinates in `E`.
* `Round.outA_magic`: an accepted round with at most two bad inputs outputs the magic state;
  `Round.junk_eq_zero`: a rejected round with only good inputs has amplitude `0`.
* **`IsQSlot.good_imp`**: a good slot delivers a multiple of the encoded magic state; this is
  `ReadOp.deliver`, now a theorem.
* **`IsQSlot.slotBound`**: every level-`k` slot has slot bound
  `factoryBound 15 3 K ε₀ δ k` with the injection weight
  `ε₀ = (N₀ + 1152 (2 e · 20)² / (e · 20)) p` of noisy growth (`injWeight`): the same doubly
  exponential factory recursion as `IsFactorySlot`, for non-Pauli bad states.
* `threshold_choice`: the choice of `d ≥ 2` and `r` of `surface_threshold`, as a numerical
  statement.
* `SurfaceComputation.ReadOpQ`, `SurgeryOpF`: readouts whose delivered state **is** the state of
  a quantum factory slot (`ReadOpQ.toReadOp` proves `ReadOp.deliver`).
* **`SurfaceComputation.universal_surgery_threshold_grown`**: §17.3.5 for universal register
  programs with magic states delivered by grown-and-distilled factories: there are `a`, `b`
  such that for every `N`, `ε` some `d ≥ 2` and `r`, both `O(log (N / ε))`, make every program
  of `≤ cG N` operations with `≤ N` factory slots fail **or abort** (some slot not good) with
  probability `≤ ε`. No delivery hypothesis and no classical round hypothesis remain.

## Restrictions

The physical implementation of a distillation round by lattice surgery on the register is not
built: its Clifford gadgets enter through their witnessed failure event and the Hilbert-space
law `Round.Law` (the logical circuit of Protocol 13.2 on the logical content of the inputs,
with a fresh encoded output patch). Growth uses phenomenological noise with a perfect readout
after each merge (`FTQCLean.FT.SurfaceGrowthNoisy`). The register operations are those of
`universal_surgery_threshold` (the Hadamard still uses the transpose relabelling).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 (Protocol 17.7), §17.3.5, §13.5.1 (Protocol 13.2).
-/

open Finset Matrix
open LatticeSurgery.Seam.Persistent (shift)
open ZFrame (zph)

namespace SurfaceDelivery

open SurfaceComputation SurfaceGrowth CodeGrowth GateTeleportation DistillationHilbert MagicTwirl
  Distillation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### The rectangular patch and the register patch -/

section Bridge

variable {m : ℕ}

theorem mem_C_X_iff (v : RQ m m → F2) :
    v ∈ (surfaceCode m).C_X ↔ ∃ g, (HX m m)ᵀ *ᵥ g = v := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  simp only [Matrix.mulVec_transpose]

theorem mem_C_Z_iff (v : RQ m m → F2) :
    v ∈ (surfaceCode m).C_Z ↔ ∃ g, (HZ m m)ᵀ *ᵥ g = v := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  simp only [Matrix.mulVec_transpose]

/-- **The code space of `rect m m` lies in that of `surfaceCode m`.** -/
theorem rect_space_le : (rect m m).space ≤ (surfaceCode m).toStabCode.codeSpace := by
  intro ψ hψ
  rw [StabCode.mem_codeSpace]
  intro g hg
  obtain ⟨hx, hz, hph⟩ := CSSCode.mem_toStabCode.1 hg
  obtain ⟨gx, hgx⟩ := (mem_C_X_iff g.x).1 hx
  obtain ⟨gz, hgz⟩ := (mem_C_Z_iff g.z).1 hz
  rw [SurfaceDual.toMatrix_eq_ofX_mul_ofZ g hph, ← hgx, ← hgz]
  rw [(rect m m).mem_space] at hψ
  conv_lhs => rw [← hψ]
  rw [Matrix.mulVec_mulVec]
  change (shift ((rect m m).HXᵀ *ᵥ gx) * zph ((rect m m).HZᵀ *ᵥ gz) * (rect m m).proj) *ᵥ ψ = _
  rw [Matrix.mul_assoc, (rect m m).zph_stab_mul_proj, (rect m m).shift_stab_mul_proj, hψ]

/-- The logical encoder of the patch: `|v⟩ ↦ v₀ |0̄⟩ + v₁ |1̄⟩`. -/
noncomputable def enc (m : ℕ) (v : F2 → ℂ) : (RQ m m → F2) → ℂ := (rect m m).magic (v 0) (v 1)

/-- The encoded magic state `|T̄⟩` of the patch. -/
noncomputable def magicPatch (m : ℕ) : (RQ m m → F2) → ℂ := enc m magicStateT

theorem enc_mem (v : F2 → ℂ) : enc m v ∈ (surfaceCode m).toStabCode.codeSpace :=
  rect_space_le ((rect m m).magic_mem _ _)

theorem magicPatch_mem : magicPatch m ∈ (surfaceCode m).toStabCode.codeSpace := enc_mem _

theorem enc_smul (c : ℂ) (v : F2 → ℂ) : enc m (c • v) = c • enc m v := by
  simp only [enc, Code.magic, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]

/-- A patch state is **magic**: a multiple of the encoded magic state. -/
def IsMagic (m : ℕ) (ψ : (RQ m m → F2) → ℂ) : Prop := ∃ κ : ℂ, ψ = κ • magicPatch m

theorem isMagic_zero : IsMagic m 0 := ⟨0, (zero_smul ℂ _).symm⟩

theorem isMagic_smul {ψ : (RQ m m → F2) → ℂ} (h : IsMagic m ψ) (c : ℂ) : IsMagic m (c • ψ) := by
  obtain ⟨κ, rfl⟩ := h
  exact ⟨c * κ, by rw [smul_smul]⟩

theorem ket0_xL : (rect m m).ket0 (xL m m) = 0 := by
  rw [(rect m m).apply_eq_of_mem (rect m m).ket0_mem (rect m m).zph_zL_ket0]
  have : (rect m m).zL ⬝ᵥ (rect m m).xL = 1 := by
    rw [dotProduct_comm]
    exact (rect m m).cross
  exact ite_eq_right fun h => one_ne_zero ((this : zL m m ⬝ᵥ xL m m = 1).symm.trans h.2)

theorem enc_apply_zero (v : F2 → ℂ) : enc m v 0 = v 0 * (rect m m).ket0 0 := by
  simp only [enc, Code.magic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Code.shift_mulVec_apply,
    zero_add]
  rw [show (rect m m).xL = xL m m from rfl, ket0_xL, mul_zero, add_zero]

theorem enc_apply_xL (v : F2 → ℂ) : enc m v (xL m m) = v 1 * (rect m m).ket0 0 := by
  simp only [enc, Code.magic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Code.shift_mulVec_apply]
  rw [show (rect m m).xL = xL m m from rfl, ket0_xL, F2.vec_add_self, mul_zero, zero_add]

/-- **Exact logical readouts exist**: evaluation at `0` and at `X̄`, normalized. -/
theorem exists_readout (m : ℕ) :
    ∃ L : Matrix F2 (RQ m m → F2) ℂ, ∀ v : F2 → ℂ, L *ᵥ enc m v = v := by
  classical
  refine ⟨Matrix.of fun a w => if w = a • xL m m then ((rect m m).ket0 0)⁻¹ else 0, fun v => ?_⟩
  have h0 := (rect m m).ket0_zero_ne
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [zero_smul, enc_apply_zero]
    field_simp
  · rw [one_smul, enc_apply_xL]
    field_simp

end Bridge

/-! ### Products of one-qubit states and transversal `T` -/

section Product

/-- The product state `⊗_i v_i` of 15 one-qubit states. -/
noncomputable def prodVec (v : Q15 → F2 → ℂ) : (Q15 → F2) → ℂ := fun x => ∏ i, v i (x i)

theorem piKron_mulVec_prodVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix F2 F2 ℂ) (w : ι → F2 → ℂ) :
    Matrix.piKronecker A *ᵥ (fun x : ι → F2 => ∏ i, w i (x i)) =
      fun x => ∏ i, (A i *ᵥ w i) (x i) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- **A product of states that are `|T⟩` off `E` is `T^{⊗ 15} ξ`**, with `ξ` depending only on
the coordinates in `E`. -/
theorem prodVec_eq_transversalT (v : Q15 → F2 → ℂ) (E : Finset Q15)
    (hv : ∀ i ∉ E, ∃ κ : ℂ, v i = κ • magicStateT) :
    ∃ ξ : (Q15 → F2) → ℂ, (∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') ∧
      prodVec v = Clifford.transversalT Q15 *ᵥ ξ := by
  classical
  choose! κ hκ using hv
  set w : Q15 → F2 → ℂ := fun i => if i ∈ E then Qubit.rot (-(Real.pi / 8)) *ᵥ v i
    else κ i • ketPlus with hw
  refine ⟨fun x => ∏ i, w i (x i), fun y y' h => ?_, ?_⟩
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ E
    · rw [h i hi]
    · simp only [hw, hi, ↓reduceIte, Pi.smul_apply, ketPlus]
  · rw [Clifford.transversalT, piKron_mulVec_prodVec]
    funext x
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ E
    · simp only [hw, hi, ↓reduceIte, Matrix.mulVec_mulVec, rot_mul_rot_neg, Matrix.one_mulVec]
    · simp only [hw, hi, ↓reduceIte, Matrix.mulVec_smul, rot_mulVec_ketPlus, hκ i hi]

end Product

/-! ### One candidate round -/

section Round

open QRM15

/-- The state of the data block of Protocol 13.2 before the syndrome projection (steps 2–4:
encoded `|+̄⟩`, compressed teleportation of `T^{⊗ 15}` with outcome `b`, transversal
`R_{-π/4}`). -/
noncomputable def preProj (b : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  transversalSdg Q15 * extractData b * onData (diagCorr (Clifford.transversalT Q15) b) *
    ancProj b * blockCNOT Q15 * attachData (encoder *ᵥ ketPlus)

/-- Protocol 13.2 is the syndrome projection and decoding of `preProj`. -/
theorem protocol132Kraus_eq (b : Q15 → F2) :
    protocol132Kraus b = decoder * QRM15.toStabCode.projector * preProj b := by
  simp only [protocol132Kraus, preProj, Matrix.mul_assoc]

/-- With perfect magic states the state before the projection is a code state. -/
theorem preProj_magic (b : Q15 → F2) :
    preProj b *ᵥ magicState (Clifford.transversalT Q15) =
      telNorm Q15 • (encoder *ᵥ magicStateT) := by
  have h := protocol132_data b (plusState Q15)
  have e : (fun x => plusState Q15 (x + b) * (encoder *ᵥ ketPlus) x) =
      telNorm Q15 • (encoder *ᵥ ketPlus) := by
    funext x
    rw [plusState_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, Matrix.mulVec_smul] at h
  simp only [preProj, ← Matrix.mulVec_mulVec, attachData_mulVec]
  rw [magicState]
  rw [h, Matrix.mulVec_smul, transversalSdg_mulVec_transversalT_mulVec_plusBar]

variable {Ω : Type*} {m : ℕ}

/-- **A candidate round of a level-`k + 1` slot.** On run `ω` it accepts or rejects (`acc`),
has teleportation outcome `b`, reads the logical content of its inputs with `rd` (exact on code
states), outputs the patch `outA` when it accepts, and leaves the discarded register `junk`
when it rejects; `rej` is the Kraus operator of the observed nontrivial syndrome (it kills the
code space). -/
structure Round (Ω : Type*) (m : ℕ) where
  acc : Ω → Bool
  b : Ω → Q15 → F2
  rd : Ω → Q15 → Matrix F2 (RQ m m → F2) ℂ
  hrd : ∀ ω i v, rd ω i *ᵥ enc m v = v
  rej : Ω → Matrix (Q15 → F2) (Q15 → F2) ℂ
  hrej : ∀ ω, rej ω * QRM15.toStabCode.projector = 0
  outA : Ω → (RQ m m → F2) → ℂ
  junk : Ω → (Q15 → F2) → ℂ

namespace Round

variable (R : Round Ω m)

/-- The logical input of the round: the product of the readouts of the input patches. -/
noncomputable def input (child : Q15 → Ω → (RQ m m → F2) → ℂ) (ω : Ω) : (Q15 → F2) → ℂ :=
  prodVec fun i => R.rd ω i *ᵥ child i ω

/-- **The Hilbert-space law of a round whose Clifford gadgets do not fail**: an accepted round
delivers the encoding of the Protocol 13.2 output on the logical input, a rejected one leaves
`rej` applied to the pre-projection state, up to one scalar. -/
def Law (nodeFail : Ω → Prop) (child : Q15 → Ω → (RQ m m → F2) → ℂ) : Prop :=
  ∀ ω, ¬ nodeFail ω → ∃ κ : ℂ,
    (R.acc ω = true → R.outA ω = κ • enc m (protocol132Kraus (R.b ω) *ᵥ R.input child ω)) ∧
    (R.acc ω = false → R.junk ω = κ • (R.rej ω *ᵥ (preProj (R.b ω) *ᵥ R.input child ω)))

theorem rd_magic {ω : Ω} {i : Q15} {ψ : (RQ m m → F2) → ℂ} (h : IsMagic m ψ) :
    ∃ κ : ℂ, R.rd ω i *ᵥ ψ = κ • magicStateT := by
  obtain ⟨κ, rfl⟩ := h
  exact ⟨κ, by rw [Matrix.mulVec_smul, magicPatch, R.hrd]⟩

/-- **An accepted round with at most two bad inputs delivers the magic state**, whatever the
bad inputs are. -/
theorem outA_magic {nodeFail : Ω → Prop} {child : Q15 → Ω → (RQ m m → F2) → ℂ}
    (hlaw : R.Law nodeFail child) {ω : Ω} (hn : ¬ nodeFail ω) (hacc : R.acc ω = true)
    (E : Finset Q15) (hE : E.card ≤ 2) (hgood : ∀ i ∉ E, IsMagic m (child i ω)) :
    IsMagic m (R.outA ω) := by
  obtain ⟨κ, hA, -⟩ := hlaw ω hn
  obtain ⟨ξ, hξ, hprod⟩ := prodVec_eq_transversalT (fun i => R.rd ω i *ᵥ child i ω) E
    fun i hi => R.rd_magic (hgood i hi)
  obtain ⟨c, hc⟩ := protocol132Kraus_mulVec_of_local (R.b ω) hE hξ
  refine ⟨κ * c, ?_⟩
  rw [hA hacc, input, hprod, hc, enc_smul, smul_smul]
  rfl

theorem input_magic {child : Q15 → Ω → (RQ m m → F2) → ℂ} {ω : Ω}
    (hgood : ∀ i, IsMagic m (child i ω)) :
    ∃ κ : ℂ, R.input child ω = κ • magicState (Clifford.transversalT Q15) := by
  classical
  obtain ⟨ξ, hξ, hprod⟩ := prodVec_eq_transversalT (fun i => R.rd ω i *ᵥ child i ω) ∅
    fun i _ => R.rd_magic (hgood i)
  refine ⟨ξ 0 / plusState Q15 0, ?_⟩
  have hc : ξ = (ξ 0 / plusState Q15 0) • plusState Q15 := by
    funext y
    rw [hξ y 0 (by simp), Pi.smul_apply, smul_eq_mul, plusState_apply, plusState_apply]
    field_simp [telNorm]
  rw [input, hprod]
  conv_lhs => rw [hc]
  rw [Matrix.mulVec_smul, magicState]

/-- **A rejected round with only good inputs has amplitude `0`.** -/
theorem junk_eq_zero {nodeFail : Ω → Prop} {child : Q15 → Ω → (RQ m m → F2) → ℂ}
    (hlaw : R.Law nodeFail child) {ω : Ω} (hn : ¬ nodeFail ω) (hacc : R.acc ω = false)
    (hgood : ∀ i, IsMagic m (child i ω)) : R.junk ω = 0 := by
  obtain ⟨κ, -, hJ⟩ := hlaw ω hn
  obtain ⟨c, hc⟩ := R.input_magic hgood
  have hcode : QRM15.toStabCode.projector *ᵥ (encoder *ᵥ magicStateT) = encoder *ᵥ magicStateT := by
    have h := projector_mulVec_ofZ_encoder 0 magicStateT
    have h0 : (0 : Q15 → F2) ∈ QRM15.C_X.dual := Submodule.zero_mem _
    rw [ite_eq_left h0, zero_dotProduct, xzMat_zero_zero, Matrix.one_mulVec] at h
    have hz0 : Pauli.toMatrix (Pauli.ofZ (0 : Q15 → F2)) *ᵥ (encoder *ᵥ magicStateT) =
        encoder *ᵥ magicStateT := by
      funext x
      rw [SurfaceUniversal.toMatrix_ofZ_mulVec_apply, zero_dotProduct, CodeDeformation.sgn_zero,
        one_mul]
    rwa [hz0] at h
  have hz : R.rej ω *ᵥ (encoder *ᵥ magicStateT) = 0 := by
    rw [← hcode, Matrix.mulVec_mulVec, R.hrej, Matrix.zero_mulVec]
  rw [hJ hacc, hc, Matrix.mulVec_smul, preProj_magic, Matrix.mulVec_smul, Matrix.mulVec_smul, hz,
    smul_zero, smul_zero, smul_zero]

/-- **The ideal round** (the law holds with no failure): exact readouts, `rej = 0`, and the
encoded output of Protocol 13.2. Its existence shows that `Round.Law` is satisfiable. -/
noncomputable def ideal (child : Q15 → Ω → (RQ m m → F2) → ℂ) (acc : Ω → Bool)
    (b : Ω → Q15 → F2) : Round Ω m where
  acc := acc
  b := b
  rd _ _ := (exists_readout m).choose
  hrd _ _ := (exists_readout m).choose_spec
  rej _ := 0
  hrej _ := Matrix.zero_mul _
  outA ω := enc m (protocol132Kraus (b ω) *ᵥ
    prodVec fun i => (exists_readout m).choose *ᵥ child i ω)
  junk _ := 0

theorem ideal_law (child : Q15 → Ω → (RQ m m → F2) → ℂ) (acc : Ω → Bool) (b : Ω → Q15 → F2) :
    (ideal child acc b).Law (fun _ => False) child :=
  fun _ _ => ⟨1, fun _ => (one_smul ℂ _).symm, fun _ => by simp [ideal]⟩

end Round

end Round

/-! ### Slots -/

section Slots

variable {Ω : Type*} {m K : ℕ}

/-- The output of the first accepted candidate (`0` if none). -/
def selOut {V : Type*} [Zero V] : List (Bool × V) → V
  | [] => 0
  | (a, v) :: l => if a then v else selOut l

theorem selOut_spec {V : Type*} [Zero V] :
    ∀ l : List (Bool × V), (∃ q ∈ l, q.1 = true) → ∃ q ∈ l, q.1 = true ∧ selOut l = q.2
  | [], h => by simp at h
  | (a, v) :: l, h => by
    by_cases ha : a = true
    · exact ⟨(a, v), List.mem_cons_self, ha, by simp [selOut, ha]⟩
    · have h' : ∃ q ∈ l, q.1 = true := by
        obtain ⟨q, hq, hq1⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hq1 ha
        · exact ⟨q, hq, hq1⟩
      obtain ⟨q, hq, hq1, hsel⟩ := selOut_spec l h'
      refine ⟨q, List.mem_cons_of_mem _ hq, hq1, ?_⟩
      simp only [selOut, Bool.not_eq_true] at ha ⊢
      simp [ha, hsel]

/-- Some discarded register vanishes: the run has amplitude `0`. -/
def ZeroBranch (R : Fin K → Round Ω m) (ω : Ω) : Prop :=
  ∃ c, (R c).acc ω = false ∧ (R c).junk ω = 0

/-- Some candidate accepted. -/
def AnyAcc (R : Fin K → Round Ω m) (ω : Ω) : Prop := ∃ c, (R c).acc ω = true

open scoped Classical in
/-- **The state delivered by a slot**: the output of the first accepted candidate, or `0` on a
run of amplitude `0`. -/
noncomputable def stepState (R : Fin K → Round Ω m) (ω : Ω) : (RQ m m → F2) → ℂ :=
  if ZeroBranch R ω then 0 else selOut (List.ofFn fun c => ((R c).acc ω, (R c).outA ω))

open scoped Classical in
/-- **The label of a slot, read off from its state**: good if it is magic, rejected if every
candidate rejected, bad otherwise. -/
noncomputable def stepLabel (R : Fin K → Round Ω m) (ω : Ω) : Outcome :=
  if ZeroBranch R ω then .good
  else if AnyAcc R ω then (if IsMagic m (stepState R ω) then .good else .bad) else .reject

theorem stepState_eq_outA {R : Fin K → Round Ω m} {ω : Ω} (hz : ¬ ZeroBranch R ω)
    (ha : AnyAcc R ω) : ∃ c, (R c).acc ω = true ∧ stepState R ω = (R c).outA ω := by
  classical
  obtain ⟨c₀, hc₀⟩ := ha
  obtain ⟨q, hq, hq1, hsel⟩ := selOut_spec (List.ofFn fun c => ((R c).acc ω, (R c).outA ω))
    ⟨_, List.mem_ofFn.mpr ⟨c₀, rfl⟩, hc₀⟩
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨c, hq1, by rw [stepState]; simp only [hz, ↓reduceIte]; exact hsel⟩

/-- The fault locations of stage `k` of a linear growth, embedded in the locations of the
computation. (`SurfaceGrowth.NoisyGrowth.Embedding` embeds **every** stage, which no finite set
of locations allows; here only the stages that are run are embedded.) -/
structure StageEmb (Loc : Type*) (k : ℕ) where
  eX₁ : FrameDem.Fault (RQ (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (k + 1) ↪ Loc
  eZ₁ : FrameDem.Fault (RQ (k + 2) (k + 1)) (RX (k + 2) (k + 1)) (k + 1) ↪ Loc
  eX₂ : FrameDem.Fault (RQ (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (k + 1) ↪ Loc
  eZ₂ : FrameDem.Fault (RQ (k + 2) (k + 2)) (RX (k + 2) (k + 2)) (k + 1) ↪ Loc

/-- The region of a stage. -/
def StageEmb.region {Loc : Type*} [DecidableEq Loc] {k : ℕ} (e : StageEmb Loc k) : Finset Loc :=
  (univ.map e.eX₁ ∪ univ.map e.eZ₁) ∪ (univ.map e.eX₂ ∪ univ.map e.eZ₂)

/-- **A slot grown by noisy merges**: a distance-`2` patch encoded on `Renc`, grown by `K`
noisy linear stages (`SurfaceGrowth.NoisyGrowth.linear`) to the `m × m` patch, `m = K + 1`. -/
structure GrownLeaf (Ω Loc : Type*) (m : ℕ) where
  K : ℕ
  hK : K + 1 = m
  stage : (k : ℕ) → Stage Ω (k + 1) (k + 2) (k + 1) (by omega)
  emb : (k : Fin K) → StageEmb Loc k
  Renc : Finset Loc
  input : Ω → (RQ 1 1 → F2) → ℂ

namespace GrownLeaf

variable {Loc : Type*} (L : GrownLeaf Ω Loc m)

/-- The region of the growth: the encoding circuit and the merges. -/
def region [DecidableEq Loc] : Finset Loc := L.Renc ∪ univ.biUnion fun k => (L.emb k).region

/-- The grown patch on run `ω`. -/
noncomputable def state (ω : Ω) : (RQ m m → F2) → ℂ :=
  L.hK ▸ ((NoisyGrowth.linear L.stage).op L.K ω *ᵥ L.input ω)

open scoped Classical in
/-- Its label: good iff the grown patch is magic. -/
noncomputable def label (ω : Ω) : Outcome := if IsMagic m (L.state ω) then .good else .bad

/-- The physical hypotheses of the growth: the faults of each stage sit on faulty locations,
the encoding circuit has at most `N₀` locations and is exact when none of them is faulty. -/
def Sound (path : Ω → Finset Loc) (N₀ : ℝ) : Prop :=
  (∀ (k : Fin L.K) ω, ((L.stage k).locX₁ ω).map (L.emb k).eX₁ ⊆ path ω ∧
      ((L.stage k).locZ₁ ω).map (L.emb k).eZ₁ ⊆ path ω ∧
      ((L.stage k).locX₂ ω).map (L.emb k).eX₂ ⊆ path ω ∧
      ((L.stage k).locZ₂ ω).map (L.emb k).eZ₂ ⊆ path ω) ∧ (#L.Renc : ℝ) ≤ N₀ ∧
    ∀ ω, (∀ l ∈ L.Renc, l ∉ path ω) → L.input ω = (rect 1 1).magic (magicStateT 0) (magicStateT 1)

theorem isMagic_state_iff (ω : Ω) :
    IsMagic m (L.state ω) ↔ ∃ c : ℂ, (NoisyGrowth.linear L.stage).op L.K ω *ᵥ L.input ω =
      c • (rect (L.K + 1) (L.K + 1)).magic (magicStateT 0) (magicStateT 1) := by
  obtain ⟨K, hK, stage, e, Renc, input⟩ := L
  subst hK
  rfl

/-- **The hypotheses are satisfiable**: in a run without faults, with stages that have no
faulty location and an exact encoder, the leaf is sound. -/
theorem sound_of_noiseless (L : GrownLeaf Ω Loc m) {N₀ : ℝ} (hN₀ : (#L.Renc : ℝ) ≤ N₀)
    (hst : ∀ (k : Fin L.K) ω, (L.stage k).locX₁ ω = ∅ ∧ (L.stage k).locZ₁ ω = ∅ ∧
      (L.stage k).locX₂ ω = ∅ ∧ (L.stage k).locZ₂ ω = ∅)
    (hin : ∀ ω, L.input ω = (rect 1 1).magic (magicStateT 0) (magicStateT 1)) :
    L.Sound (fun _ => ∅) N₀ := by
  refine ⟨fun k ω => ?_, hN₀, fun ω _ => hin ω⟩
  obtain ⟨h1, h2, h3, h4⟩ := hst k ω
  simp [h1, h2, h3, h4]

end GrownLeaf

/-- The injection weight of a grown magic patch (`SurfaceGrowth.linear_witnessed`). -/
noncomputable def injWeight (N₀ p : ℝ) : ℝ :=
  (N₀ + 3 * 384 * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20)) * p

variable {Loc : Type*} [DecidableEq Loc]

/-- **A quantum factory slot of level `k`** with `K` candidates per slot, for `surfaceCode m`
patches: its region, delivered state and label. Level `0`: a grown patch. Level `k + 1`:
candidates whose inputs are level-`k` slots in pairwise disjoint regions, whose Clifford gadgets
fail on a witnessed event of weight `δ`, in pairwise disjoint regions, and which satisfy the
Hilbert-space law `Round.Law` when their gadgets do not fail. -/
inductive IsQSlot (path : Ω → Finset Loc) (p N₀ δ : ℝ) (K m : ℕ) :
    ℕ → Finset Loc → (Ω → (RQ m m → F2) → ℂ) → (Ω → Outcome) → Prop
  | leaf (L : GrownLeaf Ω Loc m) (hL : L.Sound path N₀) :
      IsQSlot path p N₀ δ K m 0 L.region L.state L.label
  | step {k : ℕ} {child : Fin K → Q15 → Ω → (RQ m m → F2) → ℂ}
      {clab : Fin K → Q15 → Ω → Outcome} {Rc : Fin K → Q15 → Finset Loc}
      {nodeFail : Fin K → Ω → Prop} {Rn : Fin K → Finset Loc} (R : Fin K → Round Ω m)
      (hchild : ∀ c i, IsQSlot path p N₀ δ K m k (Rc c i) (child c i) (clab c i))
      (hnode : ∀ c, Witnessed path (fun _ => p) (Rn c) (nodeFail c) δ)
      (disjChild : ∀ c i j, i ≠ j → Disjoint (Rc c i) (Rc c j))
      (disjCand : ∀ c c', c ≠ c' →
        Disjoint (Rn c ∪ univ.biUnion (Rc c)) (Rn c' ∪ univ.biUnion (Rc c')))
      (law : ∀ c, (R c).Law (nodeFail c) (child c)) :
      IsQSlot path p N₀ δ K m (k + 1) (univ.biUnion fun c => Rn c ∪ univ.biUnion (Rc c))
        (stepState R) (stepLabel R)

variable {path : Ω → Finset Loc} {p N₀ δ : ℝ}

/-- **A good slot delivers the magic state** (`ReadOp.deliver`, now a theorem). -/
theorem IsQSlot.good_imp {k : ℕ} {R : Finset Loc} {st : Ω → (RQ m m → F2) → ℂ}
    {lab : Ω → Outcome} (h : IsQSlot path p N₀ δ K m k R st lab) (ω : Ω)
    (hg : lab ω = .good) : IsMagic m (st ω) := by
  classical
  cases h with
  | leaf L hL =>
    unfold GrownLeaf.label at hg
    split_ifs at hg with h
    exact h
  | step Rd hchild hnode disjChild disjCand law =>
    unfold stepLabel at hg
    by_cases hz : ZeroBranch Rd ω
    · rw [stepState]
      simp only [hz, ↓reduceIte]
      exact isMagic_zero
    · simp only [hz, ↓reduceIte] at hg
      split_ifs at hg with ha hm
      exact hm

/-- **The leaf bound**: a grown patch is not good with weight `injWeight N₀ p`, independent of
the number of stages (`SurfaceGrowth.NoisyGrowth.bad_imp`, `SurfaceGrowth.growth_sum_le`). -/
theorem GrownLeaf.witnessed (L : GrownLeaf Ω Loc m) (hL : L.Sound path N₀) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed path (fun _ => p) L.region (fun ω => L.label ω ≠ .good) (injWeight N₀ p) := by
  classical
  obtain ⟨he, hN, henc⟩ := hL
  have hr' : 2 * Real.exp 1 * (20 : ℕ) * Real.sqrt p < 1 := by push_cast; linarith
  have h1 : Witnessed path (fun _ => p) L.Renc (fun ω => ∃ l ∈ L.Renc, l ∈ path ω)
      (∑ _l ∈ L.Renc, p) := Witnessed.ofAnyFault L.Renc fun _ h => h
  have h2 := Witnessed.biUnion (path := path) (ρ := fun _ => p) (fun _ => hp) univ
    (R := fun k : Fin L.K => (L.emb k).region) (E := fun k => (L.stage k).gadget.fails)
    (b := fun k => clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p)
    fun k _ => (L.stage k).witnessed (L.emb k).eX₁ (L.emb k).eZ₁ (L.emb k).eX₂ (L.emb k).eZ₂ hp
      (by exact_mod_cast hr') (fun ω => (he k ω).1) (fun ω => (he k ω).2.1)
      (fun ω => (he k ω).2.2.1) (fun ω => (he k ω).2.2.2)
  refine (h1.or (fun _ => hp) h2).mono subset_rfl (fun ω hω => ?_) ?_
  · have hbad : (NoisyGrowth.linear L.stage).Bad L.K L.input (magicStateT 0) (magicStateT 1) ω :=
      fun hgood => hω (by
        unfold GrownLeaf.label
        simp only [(L.isMagic_state_iff ω).2 hgood, ↓reduceIte])
    rcases (NoisyGrowth.linear L.stage).bad_imp L.K L.input _ _ L.Renc henc ω hbad with h | h
    · exact Or.inl h
    · obtain ⟨k, hk, hf⟩ := h
      exact Or.inr ⟨⟨k, mem_range.mp hk⟩, mem_univ _, hf⟩
  · rw [sum_const, nsmul_eq_mul]
    have ha := growth_sum_le L.K (N₀ := N₀) 20 (by norm_num)
      (fun k => (Stage.vol (k + 1) (k + 2) (k + 1) : ℝ)) (fun k => k + 1 + 1) hp
      (by norm_num : (0 : ℝ) ≤ 384) (by exact_mod_cast hr) (fun k _ => vol_linear k)
      (fun k _ => le_rfl)
    have hsum : ∑ k : Fin L.K, clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p =
        ∑ k ∈ range L.K, clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p :=
      Fin.sum_univ_eq_sum_range (fun k => clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20
        (k + 1 + 1) p) L.K
    have : (#L.Renc : ℝ) * p ≤ N₀ * p := mul_le_mul_of_nonneg_right hN hp
    unfold injWeight
    push_cast at ha hsum ⊢
    linarith

/-- At most two inputs are not good unless three of them are. -/
theorem card_bad_le {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (h : ¬ ∃ S ∈ (univ : Finset ι).powersetCard 3, ∀ i ∈ S, P i) : #(univ.filter P) ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := univ.filter P) (n := 3) (by omega)
  exact h ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hcard⟩, fun i hi => (mem_filter.mp (hS hi)).2⟩

/-- **The slot bound of a quantum factory slot.** A level-`k` slot is bad, and not good, only on
witnessed events of weight `factoryBound 15 3 K ε₀ δ k`, where `ε₀ = injWeight N₀ p` is the
injection weight of noisy growth. -/
theorem IsQSlot.slotBound (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) {k : ℕ}
    {R : Finset Loc} {st : Ω → (RQ m m → F2) → ℂ} {lab : Ω → Outcome}
    (h : IsQSlot path p N₀ δ K m k R st lab) :
    SlotBound path (fun _ => p) R lab (factoryBound 15 3 K (injWeight N₀ p) δ k) := by
  classical
  have hρ : ∀ _ : Loc, (0 : ℝ) ≤ p := fun _ => hp
  suffices hng : Witnessed path (fun _ => p) R (fun ω => lab ω ≠ .good)
      (factoryBound 15 3 K (injWeight N₀ p) δ k) by
    refine ⟨hng.mono subset_rfl (fun ω hb => ?_) le_rfl, hng⟩
    rw [hb]
    decide
  induction h with
  | leaf L hL => exact L.witnessed hL hp hr
  | @step k child clab Rc nodeFail Rn Rd hchild hnode disjChild disjCand law ih =>
    set u := factoryBound 15 3 K (injWeight N₀ p) δ k
    have W1 := Witnessed.biUnion hρ univ fun c _ =>
      (hnode c).or hρ (Witnessed.atLeast hρ 3 (disjChild c) fun i => ih c i)
    have W2 := Witnessed.biInter hρ univ (fun c _ c' _ hcc => disjCand c c' hcc) fun c _ =>
      (hnode c).or hρ (Witnessed.biUnion hρ univ fun i _ => ih c i)
    refine (W1.or hρ W2).mono (by rw [union_self]) (fun ω hω => ?_) ?_
    · unfold stepLabel at hω
      by_cases hz : ZeroBranch Rd ω
      · simp [hz] at hω
      simp only [hz, ↓reduceIte] at hω
      by_cases ha : AnyAcc Rd ω
      · left
        simp only [ha, ↓reduceIte] at hω
        have hnm : ¬ IsMagic m (stepState Rd ω) := fun hm => hω (by simp [hm])
        obtain ⟨c, hc, hst⟩ := stepState_eq_outA hz ha
        refine ⟨c, mem_univ _, ?_⟩
        by_contra hno
        push Not at hno
        obtain ⟨hn, h3⟩ := hno
        apply hnm
        rw [hst]
        refine (Rd c).outA_magic (law c) hn hc (univ.filter fun i => clab c i ω ≠ .good)
          (card_bad_le _ fun ⟨S, hS, hall⟩ => ?_) fun i hi => ?_
        · obtain ⟨i, hi, hi'⟩ := h3 S hS
          exact hall i hi hi'
        · have hgi : clab c i ω = .good := by
            by_contra hgi
            exact hi (mem_filter.mpr ⟨mem_univ _, hgi⟩)
          exact (hchild c i).good_imp ω hgi
      · right
        intro c _
        by_contra hno
        push Not at hno
        obtain ⟨hn, hall⟩ := hno
        have hacc : (Rd c).acc ω = false := by
          by_contra hacc
          exact ha ⟨c, Bool.eq_true_of_ne_false hacc⟩
        exact hz ⟨c, hacc, (Rd c).junk_eq_zero (law c) hn hacc fun i =>
          (hchild c i).good_imp ω (hall i (mem_univ _))⟩
    · have hcard : Fintype.card Q15 = 15 := QRM15.card
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, prod_const, hcard]
      rfl

end Slots

/-! ### Choosing the distance and the number of levels -/

section Choice

/-- `exists_distance_le_log` with `d ≥ 2` (so that a grown patch of size `d - 1 ≥ 1` exists). -/
theorem exists_distance_le_log_two {c ρ η : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    ∃ d : ℕ, 2 ≤ d ∧ c * (d : ℝ) ^ 3 * ρ ^ d ≤ η ∧
      (d : ℝ) ≤ max 2 (2 / Real.log ρ⁻¹ * Real.log (48 * c / (Real.log ρ⁻¹ ^ 3 * η)) + 1) := by
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)
  set K := 48 * c / (s ^ 3 * η) with hK
  set x := 2 / s * Real.log K with hx
  refine ⟨max 2 ⌈x⌉₊, le_max_left _ _, ?_, ?_⟩
  · set d := max 2 ⌈x⌉₊
    have hd : x ≤ d := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
    have hcube : (d : ℝ) ^ 3 ≤ 48 / s ^ 3 * Real.exp (s * d / 2) := by
      have h := Real.pow_div_factorial_le_exp (x := s * d / 2) (by positivity) 3
      have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf, div_le_iff₀ (by norm_num)] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [h]
    have hρd : ρ ^ d = Real.exp (-(s * d)) := by
      have hsl : s = -Real.log ρ := by rw [hs, Real.log_inv]
      rw [hsl, show -(-Real.log ρ * d) = d * Real.log ρ by ring, Real.exp_natCast_mul,
        Real.exp_log hρ0]
    have hexp : Real.exp (s * d / 2) * Real.exp (-(s * d)) = Real.exp (-(s * d / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hmain : c * (d : ℝ) ^ 3 * ρ ^ d ≤ c * (48 / s ^ 3) * Real.exp (-(s * d / 2)) := by
      rw [hρd, ← hexp]
      have := mul_le_mul_of_nonneg_left hcube hc
      have h2 : 0 ≤ Real.exp (-(s * d)) := (Real.exp_pos _).le
      calc c * (d : ℝ) ^ 3 * Real.exp (-(s * d))
          ≤ c * (48 / s ^ 3 * Real.exp (s * d / 2)) * Real.exp (-(s * d)) :=
            mul_le_mul_of_nonneg_right this h2
        _ = _ := by ring
    refine hmain.trans ?_
    rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0]; simp [hη.le]
    · have hK0 : 0 < K := by positivity
      have hKe : c * (48 / s ^ 3) = K * η := by
        rw [hK]; field_simp
      rw [hKe]
      have hlog : Real.log K ≤ s * d / 2 := by
        have : Real.log K = s * x / 2 := by rw [hx]; field_simp
        rw [this]
        have := mul_le_mul_of_nonneg_left hd hs0.le
        linarith
      have : K * Real.exp (-(s * d / 2)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
          _ ≤ Real.exp (s * d / 2) := Real.exp_le_exp.mpr hlog
          _ = 1 * Real.exp (s * d / 2) := (one_mul _).symm
      calc K * η * Real.exp (-(s * ↑d / 2)) = η * (K * Real.exp (-(s * d / 2))) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left this hη.le
        _ = η := mul_one η
  · push_cast
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Nat.ceil_eq_zero.mpr hx0]
      simp
    · exact le_max_of_le_right (Nat.ceil_lt_add_one hx0.le).le

/-- **The choice of `d` and `r` of `surface_threshold`, as a numerical statement**, with
`d ≥ 2`: for gadget weights `uniformBound c Δ p d` and level-`r` factories with injection weight
`ε₀` and round weight `cR · uniformBound c Δ p d`, `G` gadgets and `nT` slots with `G ≤ cG N`,
`nT ≤ N` give a total weight `≤ ε`. -/
theorem threshold_choice {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀)
    (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ G nT : ℕ, (G : ℝ) ≤ cG * N → nT ≤ N →
          G * uniformBound c Δ p d +
            nT * factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r ≤ ε := by
  set ρ := 2 * Real.exp 1 * Δ * Real.sqrt p with hρdef
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < ρ := by have := Real.sqrt_pos.2 hp; positivity
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hr)
  set c' := c / (Real.exp 1 * Δ * (1 - ρ)) with hc'def
  have hc' : 0 ≤ c' := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set M := 2 * (cG + 8 * cR) + 2800 * cR + 1 with hMdef
  have hM : 0 < M := by positivity
  set X := 48 * c' * M / s ^ 3 with hX
  set q := 4 * 14865 * ε₀ ^ 2 with hqdef
  have hq0 : 0 < q := by positivity
  set Lq := Real.log q⁻¹ with hLq
  have hLq0 : 0 < Lq := Real.log_pos ((one_lt_inv₀ hq0).mpr hq)
  have hlq : Real.log q = -Lq := by rw [hLq, Real.log_inv, neg_neg]
  refine ⟨max (2 / s) (6 / Lq),
    max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9), ?_⟩
  intro N ε hN hε hε1
  set Y := (N : ℝ) / ε with hYdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hY : 1 ≤ Y := by rw [hYdef, le_div_iff₀ hε]; linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have ha1 : 2 / s ≤ max (2 / s) (6 / Lq) := le_max_left _ _
  have ha2 : 6 / Lq ≤ max (2 / s) (6 / Lq) := le_max_right _ _
  have hb1 : 2 / s * |Real.log X| + 2 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_left _ _
  have hb2 : 6 * |Real.log (2 * ε₀)| / Lq + 9 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_right _ _
  set η := ε / (N * M) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨d, hd1, hdβ, hdlog⟩ := exists_distance_le_log_two hc' hρ0 hr hη
  have hXY : 48 * c' / (Real.log ρ⁻¹ ^ 3 * η) = X * Y := by
    rw [hX, hYdef, hηdef, ← hs]
    field_simp
  have hlogXY : Real.log (X * Y) ≤ |Real.log X| + Real.log Y := by
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0, zero_mul, Real.log_zero]
      positivity
    · rw [Real.log_mul h0 (by positivity)]
      linarith [le_abs_self (Real.log X)]
  set β := uniformBound c Δ p d with hβdef
  have hβeq : β = c' * (d : ℝ) ^ 3 * ρ ^ d := uniformBound_eq c hΔ d hr
  have hβ : β ≤ η := hβeq ▸ hdβ
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  set x := ε / (2 * N * ε₀) with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨j, hqj, hjlog⟩ := exists_pow_le_of_log hq0 hq hx
  obtain ⟨r, hr1, hr2⟩ := exists_three_pow j
  have hlogx : Real.log x / Real.log q ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq := by
    have hxe : x = (2 * ε₀ * Y)⁻¹ := by
      rw [hxdef, hYdef]
      field_simp
    rw [hxe, Real.log_inv, Real.log_mul (by positivity) (by positivity), hlq, neg_div_neg_eq]
    apply div_le_div_of_nonneg_right _ hLq0.le
    linarith [le_abs_self (Real.log (2 * ε₀))]
  have hj : (j : ℝ) ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1 := by
    refine hjlog.trans ?_
    gcongr
    exact max_le (by positivity) hlogx
  refine ⟨d, r, hd1, ?_, ?_, ?_⟩
  · rw [hXY] at hdlog
    refine hdlog.trans (max_le ?_ ?_)
    · have : 0 ≤ max (2 / s) (6 / Lq) * Real.log Y := by
        have := le_trans (by positivity : (0 : ℝ) ≤ 2 / s) ha1
        positivity
      linarith [hb1, (by positivity : (0 : ℝ) ≤ 2 / s * |Real.log X|)]
    · have h1 : 2 / s * Real.log (X * Y) ≤ 2 / s * (|Real.log X| + Real.log Y) := by
        gcongr
      have h2 : 2 / s * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
        mul_le_mul_of_nonneg_right ha1 hlogY
      nlinarith
  · have h3 : (3 : ℝ) ^ r ≤ 3 * (2 * j + 1) := by exact_mod_cast hr2
    have h4 : (3 : ℝ) * (2 * j + 1) ≤
        6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
      have e : (6 : ℝ) * ((Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1) + 3 =
          6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
        ring
      have e2 : (3 : ℝ) * (2 * j + 1) = 6 * j + 3 := by ring
      linarith
    have h5 : 6 / Lq * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
      mul_le_mul_of_nonneg_right ha2 hlogY
    linarith
  · intro G nT hG hT
    set δ := cR * β with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hδs : δ ≤ 1 / 2800 := by
      have h1 : δ ≤ cR * η := mul_le_mul_of_nonneg_left hβ hcR
      have h2 : η ≤ 1 / M := by
        rw [hηdef, div_le_div_iff₀ (by positivity) hM, one_mul]
        exact mul_le_mul_of_nonneg_right (hε1.trans hN1) hM.le
      have h3 : cR * (1 / M) ≤ 1 / 2800 := by
        rw [mul_one_div, div_le_div_iff₀ hM (by norm_num)]
        linarith
      calc δ ≤ cR * η := h1
        _ ≤ cR * (1 / M) := mul_le_mul_of_nonneg_left h2 hcR
        _ ≤ 1 / 2800 := h3
    have hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
        have e : δ ^ 3 = δ * δ ^ 2 := by ring
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hsq hδ0]
      have : (3 * δ + 4 * δ ^ 3) ^ 2 ≤ (4 / 2800) ^ 2 := by
        apply pow_le_pow_left₀ h0
        linarith
      calc 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 32 * 14865 * (4 / 2800) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have e : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hsq hδ0]
    have hfb : factoryBound 15 3 3 ε₀ δ r ≤
        ε₀ * q ^ ((3 ^ r - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3) := factoryBound_le hε₀.le hδ0 hD r
    have hqJ : q ^ ((3 ^ r - 1) / 2) ≤ q ^ j :=
      pow_le_pow_of_le_one hq0.le hq.le (by omega)
    have hslotb : factoryBound 15 3 3 ε₀ δ r ≤ ε / (2 * N) + 8 * δ := by
      have h1 : ε₀ * q ^ ((3 ^ r - 1) / 2) ≤ ε₀ * x :=
        mul_le_mul_of_nonneg_left (hqJ.trans hqj) hε₀.le
      have h2 : ε₀ * x = ε / (2 * N) := by rw [hxdef]; field_simp
      linarith
    have hu0 : 0 ≤ ε / (2 * N) + 8 * δ := by positivity
    have hGβ : (G : ℝ) * β ≤ cG * N * β := mul_le_mul_of_nonneg_right hG hβ0
    have hTu : (nT : ℝ) * factoryBound 15 3 3 ε₀ δ r ≤ N * (ε / (2 * N) + 8 * δ) := by
      have hT' : (nT : ℝ) ≤ N := by exact_mod_cast hT
      have hfb0 : 0 ≤ factoryBound 15 3 3 ε₀ δ r := factoryBound_nonneg hε₀.le hδ0 r
      calc (nT : ℝ) * factoryBound 15 3 3 ε₀ δ r
          ≤ nT * (ε / (2 * N) + 8 * δ) := mul_le_mul_of_nonneg_left hslotb (by positivity)
        _ ≤ N * (ε / (2 * N) + 8 * δ) := mul_le_mul_of_nonneg_right hT' hu0
    have hfin : cG * N * β + N * (ε / (2 * N) + 8 * δ) ≤ ε := by
      have e1 : (N : ℝ) * (ε / (2 * N)) = ε / 2 := by field_simp
      have e2 : (cG + 8 * cR) * N * η ≤ ε / 2 := by
        rw [hηdef]
        have : (cG + 8 * cR) * N * (ε / (N * M)) = (cG + 8 * cR) / M * ε := by
          field_simp
        rw [this]
        have : (cG + 8 * cR) / M ≤ 1 / 2 := by
          rw [div_le_iff₀ hM]
          linarith
        calc (cG + 8 * cR) / M * ε ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right this hε.le
          _ = ε / 2 := by ring
      have e3 : (cG + 8 * cR) * N * β ≤ (cG + 8 * cR) * N * η :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      calc cG * N * β + N * (ε / (2 * N) + 8 * δ)
          = (cG + 8 * cR) * N * β + N * (ε / (2 * N)) := by rw [hδdef]; ring
        _ ≤ (cG + 8 * cR) * N * η + ε / 2 := by rw [e1]; linarith
        _ ≤ ε := by linarith
    linarith

end Choice

end SurfaceDelivery

/-! ### Register programs fed by quantum factories -/

namespace SurfaceComputation

open SurfaceDelivery LatticeSurgery

section Abort

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)} {Loc : Type*}

/-- `Computation.ofSteps` with an **abort** counted as a failure: the run is wrong if it does
not implement the ideal operation or if some slot is not good (rejected or bad). -/
def Computation.ofStepsAbort (l : List (Step Ω V S)) (region : Fin l.length → Finset Loc)
    (nT : ℕ) (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω) : Computation Loc Ω where
  G := l.length
  region := region
  fails i := (l.get i).fails
  nT := nT
  slotRegion := slotRegion
  slot := slot
  wrong ω := RunWrong l ω ∨ ∃ j, slot j ω ≠ .good
  sound ω hw := by
    rcases hw with hw | hj
    · exact (Computation.ofSteps l region nT slotRegion slot hneeds).sound ω hw
    · exact Or.inr hj

end Abort

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

open scoped Classical in
/-- **A register program fails or aborts with probability `≤ |prog| β + nT u`.** -/
theorem register_prob_wrong_or_abort_le {n m : ℕ} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
    {ρ : Loc → ℝ} (hρ : ∀ l, 0 ≤ ρ l) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) ρ) (prog : List (PairStep Ω n m)) {nT : ℕ}
    (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ prog, ∀ ω, (∀ j, slot j ω = .good) → g.step.needs ω)
    (region : Fin prog.length → Finset Loc) {β u : ℝ}
    (hW : ∀ k, Witnessed path ρ (region k) (prog.get k).step.fails β)
    (hslot : ∀ j, SlotBound path ρ (slotRegion j) (slot j) u) :
    ∑ ω with (RunWrong (prog.map PairStep.lift) ω ∨ ∃ j, slot j ω ≠ .good), μ ω ≤
      prog.length * β + nT * u := by
  let P := Computation.ofStepsAbort (prog.map PairStep.lift)
    (fun k => region (Fin.cast (List.length_map _) k)) nT slotRegion slot
    (fun g hg ω hω => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact hneeds g' hg' ω hω)
  have hgad : ∀ k : Fin (prog.map PairStep.lift).length,
      Witnessed path ρ (region (Fin.cast (List.length_map _) k))
        ((prog.map PairStep.lift).get k).fails β := fun k => by
    rw [PairStep.get_lift]
    exact hW _
  have h := P.prob_wrong_le hρ hμ noise (β := β) (u := u) hgad hslot
  simpa [P, Computation.ofStepsAbort] using h

variable [DecidableEq Loc] {n d nT r : ℕ} {p N₀ δ : ℝ}

/-- **A magic-state factory slot of the register**: a quantum factory slot (`IsQSlot`, growth
leaves and Hilbert-space 15-to-1 rounds with three candidates) of `surfaceCode m` patches. -/
structure QFactory (Ω Loc : Type*) [DecidableEq Loc] (path : Ω → Finset Loc) (p N₀ δ : ℝ)
    (m r : ℕ) where
  region : Finset Loc
  state : Ω → (SurfaceQubit m → F2) → ℂ
  label : Ω → Distillation.Outcome
  isQSlot : IsQSlot path p N₀ δ 3 m r region state label

/-- **A readout followed by the delivery of the state of a factory slot**: the data of a
`ReadOp` without its delivery hypothesis; the delivered state is the slot's state. -/
structure ReadOpQ (Ω Loc : Type*) [DecidableEq Loc] (n d : ℕ) (path : Ω → Finset Loc)
    {p N₀ δ : ℝ} {r nT : ℕ} (F : Fin nT → QFactory Ω Loc path p N₀ δ (d - 1) r) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  emb : SurfaceQubit (d - 1) ↪ Loc
  loc : Ω → Finset (SurfaceQubit (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  y : Ω → SurfaceQubit (d - 1) → F2
  k : Fin nT

variable {F : Fin nT → QFactory Ω Loc path p N₀ δ (d - 1) r}

/-- **The delivery hypothesis is a theorem**: the readout of `ReadOpQ` is a `ReadOp` delivering
the encoded magic state, with `ReadOp.deliver` proved by `IsQSlot.good_imp`. -/
noncomputable def ReadOpQ.toReadOp (g : ReadOpQ Ω Loc n d path F) :
    ReadOp Ω Loc n d path fun j => (F j).label :=
  ⟨g.i, g.j, g.ne, g.emb, g.loc, g.hloc, g.y, magicPatch (d - 1), magicPatch_mem,
    (F g.k).state, g.k, fun ω hg => (F g.k).isQSlot.good_imp ω hg⟩

/-- Basic operations fed by quantum factories. -/
abbrev BasicOpF (Ω Loc : Type*) [DecidableEq Loc] (n d : ℕ) (path : Ω → Finset Loc)
    (F : Fin nT → QFactory Ω Loc path p N₀ δ (d - 1) r) :=
  SurgeryOpXX Ω Loc n d path ⊕ HadOp Ω Loc n d path ⊕ ReadOpQ Ω Loc n d path F

/-- The corresponding operation of `universal_surgery_threshold`. -/
noncomputable def BasicOpF.toBasic :
    BasicOpF Ω Loc n d path F → BasicOp Ω Loc n d path fun j => (F j).label
  | .inl g => .inl g
  | .inr (.inl g) => .inr (.inl g)
  | .inr (.inr g) => .inr (.inr g.toReadOp)

/-- Conditional operations fed by quantum factories. -/
structure CondOpF (Ω Loc : Type*) [DecidableEq Loc] (n d : ℕ) (path : Ω → Finset Loc)
    (F : Fin nT → QFactory Ω Loc path p N₀ δ (d - 1) r) where
  c : Ω → Prop
  dec : DecidablePred c
  a : BasicOpF Ω Loc n d path F
  b : BasicOpF Ω Loc n d path F
  hi : a.toBasic.toPairStep.i = b.toBasic.toPairStep.i
  hj : a.toBasic.toPairStep.j = b.toBasic.toPairStep.j

/-- **The operations of a universal computation fed by quantum factories**: smooth and rough
merges-with-split, memory, logical Hadamards, readouts delivering factory states, and
conditional versions of these. -/
abbrev SurgeryOpF (Ω Loc : Type*) [DecidableEq Loc] (n d : ℕ) (path : Ω → Finset Loc)
    (F : Fin nT → QFactory Ω Loc path p N₀ δ (d - 1) r) :=
  BasicOpF Ω Loc n d path F ⊕ CondOpF Ω Loc n d path F

/-- The corresponding operation of `universal_surgery_threshold`. -/
noncomputable def SurgeryOpF.toU :
    SurgeryOpF Ω Loc n d path F → SurgeryOpU Ω Loc n d path fun j => (F j).label
  | .inl g => .inl g.toBasic
  | .inr g => .inr ⟨g.c, g.dec, g.a.toBasic, g.b.toBasic, g.hi, g.hj⟩

theorem injWeight_pos (hN₀ : 0 ≤ N₀) (hp : 0 < p) : 0 < injWeight N₀ p := by
  unfold injWeight
  have : 0 < 3 * 384 * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20) := by positivity
  positivity

open scoped Classical in
/-- **§17.3.5 for universal surface-code computations whose magic states are grown and
distilled in Hilbert space.** Under local stochastic noise of rate `p` below the cluster
threshold (`2 e Δ √p < 1`, `Δ ≥ 10`) and the growth threshold (`2 e · 20 √p ≤ 1/4`), with the
injection weight `ε₀ = injWeight N₀ p` of a grown patch (`N₀` bounds the locations of the
non-fault-tolerant encoder) satisfying `4 A ε₀² < 1`, there are constants `a`, `b` such that
for every `N` and `ε` there are a distance `d ≥ 2` and a factory level `r`, both
`O(log (N / ε))`, such that every program of at most `cG N` operations (smooth and rough
merges-with-split, memory, logical Hadamards, readouts delivering factory states, conditional
versions) on any `n`-patch register, with at most `N` slots of level-`r` quantum factories
whose rounds fail with weight `cR · uniformBound (2 c) Δ p d`, **fails to implement the
composite ideal operation or aborts** with probability at most `ε`. The delivered states are
the actual outputs of noisy growth and of the Hilbert-space rounds; no delivery hypothesis and
no classical round hypothesis remain. -/
theorem universal_surgery_threshold_grown {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR : ℝ} (hc : 36 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hN₀ : 0 ≤ N₀) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hr20 : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)
    (hq : 4 * 14865 * injWeight N₀ p ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ)
            (F : Fin nT → QFactory Ω Loc path p N₀ (cR * uniformBound (2 * c) Δ p d) (d - 1) r)
            (prog : List (SurgeryOpF Ω Loc n d path F)),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          ∑ ω with (RunWrong (((prog.map SurgeryOpF.toU).map SurgeryOpU.toPairStep).map
              PairStep.lift) ω ∨ ∃ j, (F j).label ω ≠ .good), μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := threshold_choice (Δ := Δ) (c := 2 * c) (cG := cG) (cR := cR)
    (ε₀ := injWeight N₀ p) (by omega) (by linarith) hcG hcR hp hr (injWeight_pos hN₀ hp) hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT F prog hG hT
  set progU := prog.map SurgeryOpF.toU with hprogU
  have hlen : progU.length = prog.length := List.length_map _
  have hbound := register_prob_wrong_or_abort_le (fun _ => hp.le) hμ noise
    (progU.map SurgeryOpU.toPairStep) (fun j => (F j).region) (fun j => (F j).label)
    (fun g hg ω hω => by
      obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      exact g'.needs_of_good ω hω)
    (fun k => (progU.get (Fin.cast (List.length_map _) k)).region)
    (β := uniformBound (2 * c) Δ p d)
    (u := factoryBound 15 3 3 (injWeight N₀ p) (cR * uniformBound (2 * c) Δ p d) r)
    (fun k => by
      have := SurgeryOpU.witnessed (by omega) hΔ hc hp.le hr
        (progU.get (Fin.cast (List.length_map _) k))
      simpa using this)
    (fun j => (F j).isQSlot.slotBound hp.le hr20)
  refine hbound.trans ?_
  have hfin := hall (progU.map SurgeryOpU.toPairStep).length nT
    (by rw [List.length_map, hlen]; exact hG) hT
  exact hfin

end SurfaceComputation
