/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.Prepared

/-!
# Magic states injected into the compact `[[25, 1, 5]]` block

Gottesman, Section 15.2.2 (p. 284) with Section 13.4: on a single line of qubits the non-Clifford
resources cannot be supplied as noiseless encoded states; they are raw physical states, encoded
by noisy, non-fault-tolerant encoders. `BS5Inj.injC` (the encoders of a register followed by
`FT(C)`) uses one ancilla qubit per check of every error correction gadget. This file puts the
injected circuit on the blocks of 26 sites of `BS5Line.ftC` (25 data sites and one ancilla site
per block), the form that the conversion to a line needs, with its physical input: the raw
states at the input sites of their blocks, `|0⟩` on every other site.

## Main definitions

* `BS5Line.injCc`: the injected circuit with one ancilla site per block.
* `BS5Line.inS`, `BS5Line.liftVc`, `BS5Line.liftMc`: the input site of a block, and a vector or a
  density matrix placed at the input sites.

## Main statements

* `BS5Line.liftMc_vecMulVec`, `BS5Line.isDensity_liftMc`: the physical input of a pure state is
  pure; that of a density matrix is a density matrix.
* `BS5Line.liftMc_ppoB`: the physical input of the phase point `A(x, z)` is the average of the
  phase points with `(x, z)` at the input sites, `X` bits `0` and arbitrary `Z` bits elsewhere.
* `BS5Line.grecord_injCc`: the compact injected circuit has the records of `BS5Inj.injC`, from
  the point pulled back along the site map (the occupancy relation `BS5Line.RelO`).
* `BS5Line.bornLawI_injCc` (**Lemma 14.5 with noisy encoders, compact blocks**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix BS5Tower BS5Inj
open CSSTower (Circuit Op Fault PF PSt run lawOf lawOf_comp_add toF ppoB ppo_apply
  sum_sg_dot)
open CSSInput (bornLawI bornLawI_eq_wtr grecord ppCoef sum_ppCoef_smul wtr wtr_finsum wtr_ppoB
  wtr_smul wtr_sum)

set_option synthInstance.maxSize 1024

namespace BS5Line

/-! ### The input site and the physical input -/

section Input

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The input site of a block**: the site of the position `(0, 0)`, where the injection
encoder of the block takes its input. -/
def inS : Fin 26 := (idx (0, 0)).succ

/-- The bits away from the input sites. -/
def offC (U : Q × Fin 26 → F2) : Q × Fin 26 → F2 := fun x => if x.2 = inS then 0 else U x

/-- The bits at the input sites. -/
def atC (U : Q × Fin 26 → F2) : Q → F2 := fun q => U (q, inS)

/-- **A vector placed at the input sites**: the amplitude of `v` at the bits of the input sites
when every other site is in `|0⟩`. -/
noncomputable def liftVc (v : (Q → F2) → ℂ) : (Q × Fin 26 → F2) → ℂ :=
  fun U => if offC U = 0 then v (atC U) else 0

/-- **The physical input of the compact injected circuit**: the input `M` of the circuit, the
qubit `q` at the input site of its block, every other site in `|0⟩`. -/
noncomputable def liftMc (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q × Fin 26 → F2) (Q × Fin 26 → F2) ℂ :=
  Matrix.of fun U V => if offC U = 0 ∧ offC V = 0 then M (atC U) (atC V) else 0

omit [DecidableEq Q] in
/-- **The physical input of a pure state is pure.** -/
theorem liftMc_vecMulVec (v : (Q → F2) → ℂ) :
    liftMc (vecMulVec v (star v)) = vecMulVec (liftVc v) (star (liftVc v)) := by
  ext U V
  simp only [liftMc, liftVc, Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
  by_cases hU : offC U = 0 <;> by_cases hV : offC V = 0 <;> simp [hU, hV]

omit [Fintype Q] [DecidableEq Q] in
/-- A configuration of the input sites placed at the input sites, `0` elsewhere. -/
def placeCc (u : Q → F2) : Q × Fin 26 → F2 := fun x => if x.2 = inS then u x.1 else 0

omit [Fintype Q] [DecidableEq Q] in
/-- A configuration vanishes off the input sites and carries `u` on them iff it is the placed
configuration of `u`. -/
theorem placeCc_spec (u : Q → F2) (U : Q × Fin 26 → F2) :
    (offC U = 0 ∧ atC U = u) ↔ U = placeCc u := by
  constructor
  · rintro ⟨h1, rfl⟩
    funext ⟨q, i⟩
    by_cases hi : i = inS
    · subst hi
      simp [placeCc, atC]
    · have := congrFun h1 (q, i)
      simp only [offC, hi, ↓reduceIte, Pi.zero_apply] at this
      simp [placeCc, hi, this]
  · rintro rfl
    refine ⟨funext fun x => ?_, funext fun q => by simp [atC, placeCc]⟩
    by_cases hi : x.2 = inS <;> simp [offC, placeCc, hi]

/-- **Placing a vector at the input sites preserves its norm.** -/
theorem sum_norm_liftVc (v : (Q → F2) → ℂ) : ∑ U, ‖liftVc v U‖ ^ 2 = ∑ u, ‖v u‖ ^ 2 := by
  have e : ∀ U, ‖liftVc v U‖ ^ 2 = ∑ u, if U = placeCc u then ‖v u‖ ^ 2 else 0 := by
    intro U
    simp only [← placeCc_spec, liftVc, ite_and]
    by_cases h : offC U = 0 <;> simp [h]
  rw [Finset.sum_congr rfl fun U _ => e U, Finset.sum_comm]
  simp

/-- The isometry placing a state of the input sites at the input sites, `|0⟩` elsewhere. -/
noncomputable def liftJc : Matrix (Q × Fin 26 → F2) (Q → F2) ℂ :=
  Matrix.of fun U u => if offC U = 0 ∧ atC U = u then 1 else 0

/-- The placing map `liftJc` is an isometry. -/
theorem liftJc_isometry : (liftJc (Q := Q))ᴴ * liftJc (Q := Q) = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftJc, Matrix.of_apply, placeCc_spec]
  rw [Finset.sum_eq_single (placeCc u)]
  · by_cases huv : u = v
    · subst huv
      simp
    · have : placeCc u ≠ placeCc v := fun h => huv (funext fun q => by
        simpa [placeCc] using congrFun h (q, inS))
      simp [this, huv]
  · intro U _ hU
    simp [hU]
  · simp

/-- The physical input is the conjugation of the input by the placing isometry. -/
theorem liftMc_eq_conj (ρ : Matrix (Q → F2) (Q → F2) ℂ) : liftMc ρ = liftJc * ρ * liftJcᴴ := by
  ext U V
  simp only [liftMc, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, liftJc]
  by_cases hU : offC U = 0 <;> by_cases hV : offC V = 0
  · simp only [hU, hV, true_and, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (atC V)]
    · rw [Finset.sum_eq_single (atC U)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  all_goals simp [hU, hV]

open scoped ComplexOrder in
/-- **The physical input of a density matrix is a density matrix.** -/
theorem isDensity_liftMc {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (liftMc ρ) where
  psd := by
    rw [liftMc_eq_conj]
    exact hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [liftMc_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, liftJc_isometry,
      Matrix.one_mul, hρ.trace_eq]

omit [Fintype Q] [DecidableEq Q] in
/-- A point of the input sites placed at the input sites, `0` elsewhere. -/
def liftBc (x : Q → Bool) : Q × Fin 26 → Bool := fun y => decide (y.2 = inS) && x y.1

omit [Fintype Q] [DecidableEq Q] in
/-- A point with `z` at the input sites and `w` elsewhere. -/
def extZc (z : Q → Bool) (w : Q × Fin 26 → Bool) : Q × Fin 26 → Bool :=
  fun y => if y.2 = inS then z y.1 else w y

omit [Fintype Q] [DecidableEq Q] in
/-- The placed point is the placed configuration. -/
theorem toF_liftBc (x : Q → Bool) : toF (liftBc x) = placeCc (toF x) := by
  funext y
  by_cases hy : y.2 = inS <;> simp [liftBc, placeCc, hy]

omit [Fintype Q] [DecidableEq Q] in
/-- Splitting a configuration off and at the input sites is additive. -/
theorem offC_add (U V : Q × Fin 26 → F2) : offC (U + V) = offC U + offC V := by
  funext y
  by_cases hy : y.2 = inS <;> simp [offC, hy]

omit [DecidableEq Q] in
/-- The pairing with a point that is `z` at the input sites and `w` elsewhere splits into the
pairings at and off the input sites. -/
theorem dot_extZc (z : Q → Bool) (w : Q × Fin 26 → Bool) (D : Q × Fin 26 → F2) :
    toF (extZc z w) ⬝ᵥ D = toF z ⬝ᵥ atC D + toF w ⬝ᵥ offC D := by
  simp only [dotProduct]
  have e : ∀ y : Q × Fin 26, toF (extZc z w) y * D y =
      (if y.2 = inS then toF z y.1 * D y else 0) + toF w y * offC D y := by
    intro y
    by_cases hy : y.2 = inS <;> simp [extZc, offC, hy]
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp [atC]

/-- **A lifted phase point**: the lift of `A(x, z)` is the average of the phase points
`A(x↑, z↑ + w)`, `x` and `z` at the input sites, `w` arbitrary elsewhere. -/
theorem liftMc_ppoB (x z : Q → Bool) :
    liftMc (ppoB x z) = ((2 : ℂ) ^ Fintype.card (Q × Fin 26))⁻¹ •
      ∑ w : Q × Fin 26 → Bool, ppoB (liftBc x) (extZc z w) := by
  ext U V
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [liftMc, Matrix.of_apply, ppoB, ppo_apply, smul_eq_mul]
  by_cases hV : V = toF (liftBc x)
  · obtain ⟨hV1, hV2⟩ := (placeCc_spec (toF x) V).mpr (hV.trans (toF_liftBc x))
    simp only [hV, ↓reduceIte]
    have e : ∀ w : Q × Fin 26 → Bool, F2.sign ℂ (toF (extZc z w) ⬝ᵥ (U + toF (liftBc x))) =
        F2.sign ℂ (toF z ⬝ᵥ (atC U + toF x)) * F2.sign ℂ (toF w ⬝ᵥ offC U) := by
      intro w
      rw [dot_extZc, F2.sign_add, offC_add, toF_liftBc, ((placeCc_spec _ _).mpr rfl).1, add_zero]
      congr 3
    simp only [e]
    rw [← Finset.mul_sum, sum_sg_dot, toF_liftBc, ((placeCc_spec _ _).mpr rfl).1,
      ((placeCc_spec _ _).mpr rfl).2]
    simp only [and_true, ↓reduceIte]
    split_ifs with h0
    · field_simp
    · simp
  · have hne : ¬ (offC U = 0 ∧ offC V = 0 ∧ atC V = toF x) := fun h =>
      hV ((placeCc_spec _ _).mp h.2 |>.trans (toF_liftBc x).symm)
    simp only [hV, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h1.2, h2⟩ hne
    · rfl
    · rfl

/-- The lift of the phase-point expansion of `ρ`. -/
theorem liftMc_sum (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    liftMc ρ = ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z • liftMc (ppoB x z) := by
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  ext U V
  simp only [liftMc, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

end Input

/-! ### The compact injected circuit -/

section Compact

variable {Out : Type}

/-- **The injected circuit with one ancilla site per block**: the noisy injection encoders of
the register `R` on the data sites of their blocks (inputs at `BS5Line.inS`), followed by the
compact `FT(C)` (`BS5Line.ftC`), every check preparing the ancilla site of its block anew. The
locations, bases and readout are those of `BS5Inj.injC`. -/
noncomputable def injCc (C : Circuit Out) (R : Finset C.Q) : Circuit Out where
  Q := C.Q × Fin 26
  L := IL C R
  prog := (injProg C R).map fun x => (x.1, cmap (σB C.prog) x.2)
  nodup := by
    rw [List.map_map]
    exact nodup_injProg C R
  complete := by
    intro l
    rw [List.map_map]
    exact complete_injProg C R l
  basis := injBasis C R
  readout r := (ftR false C).readout fun s => r (.inr s)

/-- **The initial state of the compact blocks** read as the initial state of the blocks of
`FT(C)`: a point on the sites, pulled back along the site map. -/
theorem relO_occ₀_comp {Q L L' : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (X : Q × Fin 26 → Bool) :
    RelO (σB P) (occ₀ (P := P)) (⟨X, 0⟩ : PSt (Q × Fin 26) L') ⟨X ∘ σB P, 0⟩ := by
  refine ⟨rfl, fun b a h => ?_⟩
  have hσ : σB P a = b := ((relO_occ₀ (P := P)).2 b a h).1
  exact ⟨hσ, by simp [hσ]⟩

/-- A list of locations each of which keeps the data on their sites keeps them. -/
theorem goodOps_of_forall {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} :
    ∀ ops : List (Op (BQ P)), (∀ op ∈ ops, GoodOps (P := P) [op]) → GoodOps ops
  | [], _ => goodOps_nil
  | op :: ops, h => goodOps_append (A := [op]) (h op List.mem_cons_self)
      (goodOps_of_forall ops fun o ho => h o (List.mem_cons_of_mem _ ho))

section Records

variable (C : Circuit Out) (R : Finset C.Q)

/-- **A location of an injection encoder keeps the data on their sites** and acts on
occupants. -/
theorem goodOps_blk (q : C.Q) (op : Op Pos) :
    GoodOps (P := C.prog) [op.map (blk C q) (blk_inj C q)] := by
  intro o ho
  cases op with
  | prep p =>
    refine ⟨⟨trivial, trivial⟩, fun q' p' => ?_⟩
    simp only [CSSTower.Op.map, blk, occAfter, nextOcc, σB, Function.update_apply,
      Prod.mk.injEq]
    split_ifs with h
    · obtain ⟨rfl, h2⟩ := h
      rw [Fin.succ_inj, idx.injective.eq_iff] at h2
      rw [h2]
    · exact ho q' p'
  | cnot a c h => exact ⟨⟨⟨ho q a, ho q c⟩, trivial⟩, ho⟩
  | meas p => exact ⟨⟨ho q p, trivial⟩, ho⟩
  | wait p => exact ⟨⟨ho q p, trivial⟩, ho⟩

/-- **The injected program acts on occupants** of the compact blocks. -/
theorem okList_injProg : OKList (σB C.prog) occ₀ ((injProg C R).map Prod.snd) := by
  have henc : GoodOps (P := C.prog) ((encAll C R).map Prod.snd) := by
    refine goodOps_of_forall _ fun op hop => ?_
    simp only [encAll, encR, List.map_flatMap, List.mem_flatMap, List.map_map,
      List.mem_map] at hop
    obtain ⟨r, -, x, -, rfl⟩ := hop
    exact goodOps_blk C r.val x.2
  have h := goodOps_append henc (goodOps_ftProg (P := C.prog))
  rw [injProg, List.map_append, List.map_map, List.map_map]
  exact (h _ invD_occ₀).1

/-- **The compact injected circuit has the records of the injected circuit**, from the point
pulled back along the site map. -/
theorem grecord_injCc (X Z : C.Q × Fin 26 → Bool) (F : (injCc C R).L → Fault)
    (ω : (injCc C R).L → Bool) :
    grecord (injCc C R) X Z F ω = grecord (injC C R) (X ∘ σB C.prog) (Z ∘ σB C.prog) F ω := by
  have h : ∀ (β : IL C R → Bool) (F' : IL C R → PF) (Y : C.Q × Fin 26 → Bool),
      (run β ((injProg C R).map fun x => (x.1, cmap (σB C.prog) x.2)) F' ω ⟨Y, 0⟩).r =
        (run β (injProg C R) F' ω ⟨Y ∘ σB C.prog, 0⟩).r :=
    fun β F' Y => (relO_run (σB C.prog) β F' ω (injProg C R) (okList_injProg C R)
      (relO_occ₀_comp Y)).1
  funext l
  exact congrArg₂ (fun a b => if injBasis C R l then a l else b l) (h _ _ Z) (h _ _ X)

end Records

/-- **Lemma 14.5 with noisy encoders, on compact blocks, in the Born rule** (Gottesman,
Section 13.4 and Lemma 14.5 for the `[[25, 1, 5]]` code): for Pauli faults `F` of the compact
injected circuit confined to `Φ` there are Pauli faults `G` of `C` confined to the bad locations
of `phiS Φ` (the faulty sites of `FT(C)` and the first waits of the register qubits with a
faulty encoder) such that, for every input `ρ`, the compact injected circuit on the physical
input `liftMc ρ` has the Born law of `C` on `ρ`. -/
theorem bornLawI_injCc [DecidableEq Out] (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) {Φ : Finset (injCc C R).L} {F : (injCc C R).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → G l = 0) ∧
      ∀ ρ, bornLawI (injCc C R) (liftMc ρ) F = bornLawI C ρ G := by
  obtain ⟨G, hG, h, hsim⟩ := inj_sim C R hok hF
  refine ⟨G, hG, fun ρ => funext fun out => ?_⟩
  refine (bornLawI_eq_wtr (injCc C R) (liftMc ρ) F out).trans ?_
  rw [bornLawI_eq_wtr, liftMc_sum]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  refine (wtr_finsum (injCc C R) F _ univ _).trans ?_
  rw [wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (wtr_sum (injCc C R) F _ univ _ _).trans ?_
  rw [wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [liftMc_ppoB]
  refine (wtr_smul (injCc C R) F _ _ _).trans ?_
  refine (congrArg (_ * ·)
    (wtr_finsum (injCc C R) F _ (univ : Finset (C.Q × Fin 26 → Bool)) _)).trans ?_
  have hpt : ∀ w : C.Q × Fin 26 → Bool,
      wtr (injCc C R) F (fun r => if (injCc C R).readout r = out then 1 else 0)
        (ppoB (liftBc x) (extZc z w)) =
      wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z) := by
    intro w
    refine (wtr_ppoB (injCc C R) F _ (liftBc x) (extZc z w)).trans ?_
    rw [wtr_ppoB]
    have e1 := lawOf_eq_avg
      (fun ω => (injCc C R).readout (grecord (injCc C R) (liftBc x) (extZc z w) F ω)) out
    have e2 := lawOf_eq_avg (fun τ => C.readout (grecord C x z G τ)) out
    rw [← e1, ← e2]
    refine congrArg Complex.ofReal ?_
    have e3 : (fun ω => (injCc C R).readout (grecord (injCc C R) (liftBc x) (extZc z w) F ω)) =
        fun ω => C.readout (grecord C x z G
          (((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) ω + h)) := by
      funext ω
      rw [grecord_injCc]
      exact hsim _ _ x z (fun r _ => by simp [liftBc, σB, inS])
        (fun r _ => by simp [extZc, σB, inS]) ω
    rw [e3]
    have hs : Function.Surjective ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) := by
      rw [AddMonoidHom.coe_comp]
      exact (BS5Tower.piHom_surjective C.basis false).comp (resH_surjective C R)
    exact congrFun (lawOf_comp_add ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) hs h
      fun τ => C.readout (grecord C x z G τ)) out
  refine (congrArg (_ * ·) (Finset.sum_congr rfl fun w _ => hpt w)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

end Compact

end BS5Line
