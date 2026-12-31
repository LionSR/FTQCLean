/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Exact

/-!
# Lemma 15.7: every spacetime stabilizer is an exact frame

A spacetime stabilizer of a Clifford circuit (`QCoh.Stab`) is given by an existential chain of
frame steps. Up to the choice of a phase at every step, which cancels between the phases of the
cells and the phase of the Pauli operator, every step through an ideal location is the exact
step of `QHam.xStep` for one value of the source bit, and a step that avoids a location is the
exact step without source. Hence the phase of a stabilizer is the phase of an exact frame, at
every configuration whose cells are `0` off the preparations and the measurements (the phase of
the value `1` of the cell of a gate is not determined, the gate has no outcome `1`).

## Main statements

* `QHam.exists_xfr_of_stab`: the normal form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755) and Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The phase of a frame step against the exact step -/

section Phase

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Two Pauli operators with the same bits differ by the phase `i^(k - k')` of their phases. -/
theorem toMatrix_eq_phaseChar_smul {π ρ : Pauli Q} (hx : π.x = ρ.x) (hz : π.z = ρ.z) :
    Pauli.toMatrix π = Pauli.phaseChar (π.phase - ρ.phase) • Pauli.toMatrix ρ := by
  have e : π = GenPauli.scalar (π.phase - ρ.phase) * ρ := by
    rw [GenPauli.scalar_mul_eq]
    ext1
    · exact hx
    · exact hz
    · exact (sub_add_cancel _ _).symm
  conv_lhs => rw [e]
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Pauli.phaseChar_apply]

/-- A Pauli matrix times a nonzero matrix is nonzero. -/
private theorem toMatrix_mul_ne_zero (π : Pauli Q) {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ≠ 0) :
    Pauli.toMatrix π * M ≠ 0 := fun h => hM <| by
  have e := congrArg (Pauli.toMatrix π⁻¹ * ·) h
  simpa only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
    Matrix.mul_zero] using e

/-- **The phase of a frame step against the exact step**: if a location pushes `π` to `π'` with
the phase `ν` and `ρ` to `ρ'` with the phase `s`, the bits of `π` and `ρ`, and of `π'` and `ρ'`,
being equal, then `ν = i^(k_π - k_ρ - (k_π' - k_ρ')) s` at every outcome whose operator after is
nonzero. -/
theorem eq_phaseChar_mul_of_push {K : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {π ρ π' ρ' : Pauli Q} (hx : π.x = ρ.x) (hz : π.z = ρ.z) (hx' : π'.x = ρ'.x)
    (hz' : π'.z = ρ'.z) {a b : Bool} {ν s : ℂ}
    (hU : K b * Pauli.toMatrix π = ν • (Pauli.toMatrix π' * K (b + a)))
    (hW : K b * Pauli.toMatrix ρ = s • (Pauli.toMatrix ρ' * K (b + a))) (hK : K (b + a) ≠ 0) :
    ν = Pauli.phaseChar (π.phase - ρ.phase - (π'.phase - ρ'.phase)) * s := by
  rw [toMatrix_eq_phaseChar_smul hx hz, Matrix.mul_smul, hW, toMatrix_eq_phaseChar_smul hx' hz',
    Matrix.smul_mul, smul_smul, smul_smul] at hU
  have e := smul_left_injective ℂ (toMatrix_mul_ne_zero ρ' hK) hU
  have hm : Pauli.phaseChar (π'.phase - ρ'.phase) ≠ 0 := fun h0 => by
    have := AddChar.map_add_eq_mul Pauli.phaseChar (π'.phase - ρ'.phase) (-(π'.phase - ρ'.phase))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  rw [AddChar.map_sub_eq_div Pauli.phaseChar (π.phase - ρ.phase)]
  field_simp
  linear_combination -e

/-- A matrix with a right inverse `Uᴴ` is not zero. -/
private theorem ne_zero_of_mul_conjTranspose {U : Matrix (Q → F2) (Q → F2) ℂ}
    (hU : U * U.conjTranspose = 1) : U ≠ 0 := fun h0 => by
  rw [h0, Matrix.zero_mul] at hU
  exact zero_ne_one hU

/-- **The ideal operators of a location are nonzero** at the outcome `0`, and at both outcomes
of a preparation or a measurement. -/
theorem skraus_ne_zero_of_false_or_isPM (β h p d : Bool) (op : Op Q) {c : Bool}
    (hc : c = false ∨ isPM op = true) : skraus β h p d op 0 c ≠ 0 := by
  cases op with
  | prep q =>
    rw [show skraus β h p d (.prep q) 0 c = pkrS (!β) q c from
      congrFun (skraus_prep β h p d q) c, pkrS_eq]
    exact toMatrix_mul_ne_zero _ (prj_ne_zero (sq_symp _ q) _)
  | meas q =>
    rw [show skraus β h p d (.meas q) 0 c = _ from congrFun (skraus_meas β h p d q) c]
    exact prj_ne_zero (sq_symp _ q) _
  | cnot a t hat =>
    obtain rfl : c = false := by simpa [isPM] using hc
    obtain ⟨_, -, hU, -⟩ := cnot_gate β hat (1 : Pauli Q)
    rw [show skraus β h p d (.cnot a t hat) 0 false = _ from
      congrFun (skraus_cnot β h p d hat) false]
    exact ne_zero_of_mul_conjTranspose hU
  | wait q =>
    obtain rfl : c = false := by simpa [isPM] using hc
    obtain ⟨_, -, hU, -⟩ := wait_gate h p d q (1 : Pauli Q)
    rw [show skraus β h p d (.wait q) 0 false = _ from
      congrFun (skraus_wait β h p d q) false]
    exact ne_zero_of_mul_conjTranspose hU

omit [Fintype Q] in
/-- A gate does not flip its cell: if the outcome `b` is `0` or the location is a preparation or
a measurement, the same holds for `b + a`, `a` the flip of a symplectic step. -/
theorem add_eq_false_or_isPM {β h p : Bool} {op : Op Q} {w w' : (Q → F2) × (Q → F2)}
    {a b : Bool} (hs : SStep β h p op w w' a) (hb : b = false ∨ isPM op = true) :
    b + a = false ∨ isPM op = true := by
  cases op with
  | prep q => exact Or.inr rfl
  | meas q => exact Or.inr rfl
  | cnot c t hct =>
    obtain rfl : b = false := by simpa [isPM] using hb
    rw [hs.1]
    exact Or.inl rfl
  | wait q =>
    obtain rfl : b = false := by simpa [isPM] using hb
    rw [hs.1]
    exact Or.inl rfl

/-- **Every symplectic step is the binary shadow of an exact step**, for one value of the source
bit. -/
theorem exists_xStep_of_sstep {β h p : Bool} (d : Bool) {op : Op Q} {ρ : Pauli Q}
    {w' : (Q → F2) × (Q → F2)} {a : Bool} (hs : SStep β h p op (ρ.x, ρ.z) w' a) :
    ∃ γ, a = (xStep β h p d γ op ρ).2.1 ∧ (xStep β h p d γ op ρ).1.x = w'.1 ∧
      (xStep β h p d γ op ρ).1.z = w'.2 := by
  cases op with
  | prep q =>
    obtain ⟨ha, hoff, hq⟩ := hs
    exact ⟨boolOf (if β then w'.1 q else w'.2 q), ha, prep_xz β ρ q w' _ (bf_boolOf _) hoff hq⟩
  | meas q =>
    obtain ⟨ha, hoff, hq⟩ := hs
    refine ⟨boolOf (if β then w'.1 q + ρ.x q else w'.2 q + ρ.z q), ?_,
      meas_xz β ρ q w' _ (bf_boolOf _) hoff hq⟩
    rw [ha]
    cases β <;> rfl
  | cnot c t hct =>
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨false, rfl, by cases β <;> rfl, by cases β <;> rfl⟩
  | wait q =>
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨false, rfl, ?_, ?_⟩ <;> cases p <;> cases d <;> cases h <;> rfl

/-- **A frame step is an exact step up to a phase**: the flip and the bits are those of the
exact step for one value of the source bit, and the phases of the outcomes whose operator is
nonzero are those of the exact step times the ratio of the phases of the operators. -/
theorem exists_xStep_of_fstep {β h p d : Bool} {op : Op Q} {π ρ π' : Pauli Q} {a : Bool}
    {ν : Bool → ℂ} (hs : SStep β h p op (π.x, π.z) (π'.x, π'.z) a)
    (hK : ∀ b, skraus β h p d op 0 b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * skraus β h p d op 0 (b + a)))
    (hx : π.x = ρ.x) (hz : π.z = ρ.z) :
    ∃ γ, a = (xStep β h p d γ op ρ).2.1 ∧ π'.x = (xStep β h p d γ op ρ).1.x ∧
      π'.z = (xStep β h p d γ op ρ).1.z ∧ ∀ b, (b = false ∨ isPM op = true) →
        ν b = Pauli.phaseChar (π.phase - ρ.phase - (π'.phase - (xStep β h p d γ op ρ).1.phase)) *
          F2.sign ℂ (F2.ofBool ((xStep β h p d γ op ρ).2.2.1 && (b + (xStep β h p d γ op ρ).2.2.2)))
            := by
  have hs' := hs
  rw [hx, hz] at hs'
  obtain ⟨γ, ha, hx', hz'⟩ := exists_xStep_of_sstep d hs'
  refine ⟨γ, ha, hx'.symm, hz'.symm, fun b hb => ?_⟩
  have hW := skraus_xpush β h p d γ op ρ b
  rw [← ha] at hW
  exact eq_phaseChar_mul_of_push hx hz hx'.symm hz'.symm (hK b) hW
    (skraus_ne_zero_of_false_or_isPM β h p d op (add_eq_false_or_isPM hs hb))

/-- **An avoided location is the exact step without source**: the operator, trivial on the
qubits of the location, passes unchanged, with no flip, no sign and no constant. -/
theorem xStep_of_pTriv (β h p d : Bool) (op : Op Q) {ρ : Pauli Q} (hρ : PTriv ρ (opSupp op)) :
    xStep β h p d false op ρ = (ρ, false, false, false) := by
  cases op with
  | prep q =>
    obtain ⟨hx, hz⟩ := hρ q (mem_singleton_self q)
    have e : offQ ρ q = ρ := by
      rw [offQ, hx, hz, Pi.single_zero]
      change ρ * (1 : Pauli Q)⁻¹ = ρ
      rw [inv_one, mul_one]
    cases β <;> simp [xStep, e, hx, hz, boolOf_zero]
  | meas q =>
    obtain ⟨hx, hz⟩ := hρ q (mem_singleton_self q)
    cases β <;> simp [xStep, abit, hx, hz, boolOf_zero]
  | cnot c t hct =>
    obtain ⟨hcx, hcz⟩ := hρ c (by simp [opSupp])
    obtain ⟨htx, htz⟩ := hρ t (by simp [opSupp])
    cases β <;>
      simp [xStep, Pauli.cnotFun, GenPauli.ext_iff, Function.update_eq_self_iff, hcx, hcz, htx, htz]
  | wait q =>
    obtain ⟨hx, hz⟩ := hρ q (mem_singleton_self q)
    cases p <;> cases d <;> cases h <;>
      simp [xStep, Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun, GenPauli.ext_iff,
        Function.update_eq_self_iff, hx, hz]

end Phase

/-! ### The exact frame along a program, one location at a time -/

section Run

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- The exact frame after the location `y` with the source bit `γ`. -/
def xNext (β h p d : L → Bool) (γ : Bool) (y : L × Op Q) (W : XFr L Q) : XFr L Q :=
  ⟨Function.update W.c y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) γ y.2 W.π).2.1,
    Function.update W.a y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) γ y.2 W.π).2.2.1,
    Function.update W.k y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) γ y.2 W.π).2.2.2,
    (xStep (β y.1) (h y.1) (p y.1) (d y.1) γ y.2 W.π).1⟩

/-- The exact frame along `y :: P` is the run along `P` from the frame after `y`. -/
private theorem xRun_cons (β h p d g : L → Bool) (y : L × Op Q) (P : List (L × Op Q))
    (W : XFr L Q) :
    xRun β h p d g (y :: P) W = xRun β h p d g P (xNext β h p d (g y.1) y W) :=
  rfl

/-- The exact frame along a program depends on the source bits of its locations only. -/
private theorem xRun_congr (β h p d : L → Bool) {g g' : L → Bool} :
    ∀ {P : List (L × Op Q)}, (∀ y ∈ P, g y.1 = g' y.1) → ∀ W : XFr L Q,
      xRun β h p d g P W = xRun β h p d g' P W
  | [], _, _ => rfl
  | y :: P, hg, W => by
    rw [xRun_cons, xRun_cons, hg y List.mem_cons_self]
    exact xRun_congr β h p d (fun z hz => hg z (List.mem_cons_of_mem _ hz)) _

end Run

/-! ### The invariant along a chain -/

section Invariant

/-- Updating at `i` a family whose value at `i` is `1` multiplies its product by the new value. -/
private theorem prod_update_of_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → ℂ} {i : ι}
    (h : c i = 1) (κ : ℂ) : ∏ j, Function.update c i κ j = κ * ∏ j, c j := by
  rw [prod_update_of_mem (mem_univ i), ← mul_prod_erase univ c (mem_univ i), h, one_mul,
    sdiff_singleton_eq_erase]

/-- The cells of the preparations and the measurements of a circuit. -/
def PMCell (D : STower.Circuit Out) (l : D.L) : Prop :=
  ∃ x ∈ D.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)

/-- The cell of a location of the program is the cell of a preparation or a measurement only if
the location is one. -/
theorem isPM_of_pmCell {D : STower.Circuit Out} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (h : PMCell D x.1) : isPM x.2 = true := by
  obtain ⟨y, hy, hyx, hpm⟩ := h
  obtain rfl := List.inj_on_of_nodup_map D.nodup hy hx hyx
  rcases hpm with ⟨q, hq⟩ | ⟨q, hq⟩ <;> rw [hq] <;> rfl

/-- **The invariant of the normal form** along the remaining program `P`, between a frame `U` of a
chain and an exact frame `W`, with the constants `c` of the cells: the same flips and bits; the
cells of `P` not read by `W`; the phase of every cell at the value `0`, and at both values on the
preparations and the measurements already passed, is its constant times the sign of `W`; the
product of the constants carries the phase of the operator of `U` to that of `W`. -/
def NInv (D : STower.Circuit Out) (P : List (D.L × Op D.Q)) (U : PFrame D.L D.Q)
    (W : XFr D.L D.Q) (c : D.L → ℂ) : Prop :=
  U.flip = W.c ∧ U.pauli.x = W.π.x ∧ U.pauli.z = W.π.z ∧ (∀ l ∈ P.map Prod.fst, W.a l = false) ∧
    (∀ l b, (b = false ∨ (l ∉ P.map Prod.fst ∧ PMCell D l)) →
      U.cph l b = c l * F2.sign ℂ (F2.ofBool (W.a l && (b + W.k l)))) ∧
    (∏ l, c l) * Pauli.phaseChar U.pauli.phase = Pauli.phaseChar W.π.phase

/-- **The invariant through one location**: a step of a chain avoiding `A` is an exact step for
one value of the source bit, up to constants of the cell. -/
theorem nInv_step (D : STower.Circuit Out) (A : Finset D.L) {x : D.L × Op D.Q}
    {P : List (D.L × Op D.Q)} {U U₁ : PFrame D.L D.Q} {W : XFr D.L D.Q} {c : D.L → ℂ}
    (hx : x ∈ D.prog) (hxP : x.1 ∉ P.map Prod.fst) (hst : AStep D A x U U₁)
    (hI : NInv D (x :: P) U W c) :
    ∃ γ c₁, NInv D P U₁ (xNext D.basis D.had D.ph D.dg γ x W) c₁ := by
  obtain ⟨hfl, hX, hZ, ha, hcph, hprod⟩ := hI
  have hmem : ∀ l ∈ P.map Prod.fst, l ≠ x.1 ∧ l ∈ (x :: P).map Prod.fst := fun l hl =>
    ⟨fun e => hxP (e ▸ hl), List.mem_cons_of_mem _ hl⟩
  have hal : W.a x.1 = false := ha x.1 List.mem_cons_self
  have hcl : U.Clean x.1 := by
    by_cases hA : x.1 ∈ A
    · exact (hst.1 hA).1
    · obtain ⟨_, _, _, hc, -⟩ := hst.2 hA
      exact hc
  have hc1 : c x.1 = 1 := by
    have e := hcph x.1 false (Or.inl rfl)
    rw [hcl.2, hal] at e
    simpa using e.symm
  have hold : ∀ l b, l ≠ x.1 → (b = false ∨ (l ∉ P.map Prod.fst ∧ PMCell D l)) →
      U.cph l b = c l * F2.sign ℂ (F2.ofBool (W.a l && (b + W.k l))) := fun l b hl hb => by
    refine hcph l b (hb.imp id fun h => ⟨?_, h.2⟩)
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨hl, h.1⟩
  by_cases hA : x.1 ∈ A
  · obtain ⟨-, htr, rfl⟩ := hst.1 hA
    have htr' : PTriv W.π (opSupp x.2) := fun q hq => by
      rw [← hX, ← hZ]
      exact htr q hq
    refine ⟨false, c, ?_⟩
    have e := xStep_of_pTriv (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2 htr'
    simp only [NInv, xNext, e, PFrame.next]
    refine ⟨by rw [hfl], hX, hZ, fun l hl => ?_, fun l b hb => ?_, hprod⟩
    · rw [Function.update_of_ne (hmem l hl).1]
      exact ha l (hmem l hl).2
    · by_cases hl : l = x.1
      · subst hl
        simp [hc1]
      · simp only [Function.update_of_ne hl]
        exact hold l b hl hb
  · have hs := sstep_of_fstep (hst.2 hA)
    obtain ⟨a, ν, π', -, -, hK, rfl⟩ := hst.2 hA
    simp only [PFrame.next, Function.update_self] at hs
    obtain ⟨γ, ha1, hx1, hz1, hν⟩ := exists_xStep_of_fstep hs hK hX hZ
    refine ⟨γ, Function.update c x.1 (Pauli.phaseChar (U.pauli.phase - W.π.phase -
      (π'.phase - (xStep (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) γ x.2 W.π).1.phase))),
      ?_⟩
    simp only [NInv, xNext, PFrame.next]
    refine ⟨by rw [hfl, ha1], hx1, hz1, fun l hl => ?_, fun l b hb => ?_, ?_⟩
    · rw [Function.update_of_ne (hmem l hl).1]
      exact ha l (hmem l hl).2
    · by_cases hl : l = x.1
      · subst hl
        simp only [Function.update_self]
        exact hν b (hb.imp id fun h => isPM_of_pmCell hx h.2)
      · simp only [Function.update_of_ne hl]
        exact hold l b hl hb
    · rw [prod_update_of_eq_one hc1]
      set ρ' := (xStep (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) γ x.2 W.π).1
      calc Pauli.phaseChar (U.pauli.phase - W.π.phase - (π'.phase - ρ'.phase)) * (∏ l, c l) *
            Pauli.phaseChar π'.phase =
          (∏ l, c l) * Pauli.phaseChar (U.pauli.phase - W.π.phase - (π'.phase - ρ'.phase) +
            π'.phase) := by
            rw [AddChar.map_add_eq_mul]
            ring
        _ = (∏ l, c l) * Pauli.phaseChar U.pauli.phase *
            Pauli.phaseChar (ρ'.phase - W.π.phase) := by
            rw [mul_assoc, ← AddChar.map_add_eq_mul]
            congr 2
            abel
        _ = Pauli.phaseChar ρ'.phase := by
            rw [hprod, ← AddChar.map_add_eq_mul, add_sub_cancel]

/-- **The invariant along a chain**: a chain of frames avoiding `A` along a part of the program
ends at a frame related to an exact frame, for some source bits, at every cell. -/
theorem nInv_achain (D : STower.Circuit Out) (A : Finset D.L) :
    ∀ (P : List (D.L × Op D.Q)) (U V : PFrame D.L D.Q) (W : XFr D.L D.Q) (c : D.L → ℂ),
      (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) → AChain D A P U V → NInv D P U W c →
        ∃ (g : D.L → Bool) (c' : D.L → ℂ),
          NInv D [] V (xRun D.basis D.had D.ph D.dg g P W) c'
  | [], U, V, W, c, _, _, h, hI => by
    change U = V at h
    subst h
    exact ⟨fun _ => false, c, hI⟩
  | x :: P, U, V, W, c, hnd, hsub, ⟨U₁, hst, hP⟩, hI => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨γ, c₁, hI₁⟩ := nInv_step D A (hsub x List.mem_cons_self) hnd.1 hst hI
    obtain ⟨g, c', hI'⟩ := nInv_achain D A P U₁ V _ c₁ hnd.2
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hP hI₁
    have hg : ∀ y ∈ P, Function.update g x.1 γ y.1 = g y.1 := fun y hy =>
      Function.update_of_ne (fun e : y.1 = x.1 => hnd.1 (e ▸ List.mem_map_of_mem hy)) _ _
    refine ⟨Function.update g x.1 γ, c', ?_⟩
    rw [xRun_cons, Function.update_self, xRun_congr _ _ _ _ hg]
    exact hI'

end Invariant

/-! ### The normal form -/

section Normal

/-- A frame with phases of modulus one fixing the initial state does not flip the register, and
its phase at the initial configuration is `1`. -/
theorem flip_eq_zero_and_mono_of_act {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]
    {U : PFrame L Q} (hu : ∀ l b, star (U.cph l b) * U.cph l b = 1)
    (h0 : U.act cfg0 = cfg0) : U.flip = 0 ∧ U.mono ((0 : L → Bool), (0 : Q → F2)) = 1 := by
  have hx := pauli_x_eq_zero_of_act hu h0
  have key : ∀ p, U.mono p * cfg0 (U.shiftE p) = cfg0 p := fun p => by
    have e := congrFun h0 p
    rwa [PFrame.act_eq_mono] at e
  have hf : U.flip = 0 := by
    have e := key (U.flip, 0)
    have hs : U.shiftE (U.flip, (0 : Q → F2)) = ((0 : L → Bool), (0 : Q → F2)) := by
      simp [PFrame.shiftE, hx, bvec_add_self]
    have hm : U.mono (U.flip, 0) ≠ 0 := fun h' => by
      have := PFrame.star_mul_self_mono hu (U.flip, 0)
      rw [h', mul_zero] at this
      exact zero_ne_one this
    by_contra hne
    simp only [hs, cfg0, ↓reduceIte, mul_one] at e
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (congrArg Prod.fst h))] at e
    exact hm e
  refine ⟨hf, ?_⟩
  have e := key (0, 0)
  have hs : U.shiftE ((0 : L → Bool), (0 : Q → F2)) = ((0 : L → Bool), (0 : Q → F2)) := by
    simp [PFrame.shiftE, hx, hf]
  simpa only [hs, cfg0, ↓reduceIte, mul_one] using e

/-- **The invariant at the start**: the initial frame of a spacetime stabilizer is related to the
exact frame of the operator of type `Z` with the same bits, with the phases of the value `0` of
the cells as constants. -/
theorem nInv_init (D : STower.Circuit Out) {U : PFrame D.L D.Q}
    (hu : ∀ l b, star (U.cph l b) * U.cph l b = 1) (h0 : U.act cfg0 = cfg0) :
    NInv D D.prog U ⟨0, 0, 0, ⟨0, U.pauli.z, 0⟩⟩ (fun l => U.cph l false) := by
  obtain ⟨hf, hm⟩ := flip_eq_zero_and_mono_of_act hu h0
  have hx := pauli_x_eq_zero_of_act hu h0
  refine ⟨hf, hx, rfl, fun _ _ => rfl, fun l b hb => ?_, ?_⟩
  · rcases hb with rfl | ⟨hl, y, hy, hyl, -⟩
    · simp
    · exact absurd (hyl ▸ List.mem_map_of_mem hy) hl
  · simpa [PFrame.mono, PFrame.ph, hx, Pauli.phaseChar_apply, show (0 : Bool) = false from rfl]
      using hm

/-- **The normal form of a spacetime stabilizer**: its flips and its bits are those of an exact
frame of the circuit, and so is its phase at every configuration whose cells are `0` off the
preparations and the measurements. -/
theorem exists_xfr_of_stab {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (hV : Stab D A V) :
    ∃ (g : D.L → Bool) (z₀ : D.Q → F2), V.flip = (xfr D g z₀).c ∧
      V.pauli.x = (xfr D g z₀).π.x ∧ V.pauli.z = (xfr D g z₀).π.z ∧
      ∀ p : Cfg D.L D.Q,
        (∀ l, (¬ ∃ x ∈ D.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)) →
          p.1 l = false) →
        V.mono p = (xfr D g z₀).toP.mono p := by
  obtain ⟨U, h0, hu, hch⟩ := hV
  obtain ⟨g, c', hI⟩ := nInv_achain D A D.prog U V _ _ D.nodup (fun _ h => h) hch
    (nInv_init D hu h0)
  have hW : xRun D.basis D.had D.ph D.dg g D.prog ⟨0, 0, 0, ⟨0, U.pauli.z, 0⟩⟩ =
      xfr D g U.pauli.z := rfl
  rw [hW] at hI
  obtain ⟨hfl, hX, hZ, -, hcph, hprod⟩ := hI
  refine ⟨g, U.pauli.z, hfl, hX, hZ, fun p hp => ?_⟩
  set W := xfr D g U.pauli.z
  have hph : V.ph p.1 = (∏ l, c' l) * W.toP.ph p.1 := by
    rw [PFrame.ph, PFrame.ph, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => hcph l (p.1 l) ?_
    by_cases hl : PMCell D l
    · exact Or.inr ⟨List.not_mem_nil, hl⟩
    · exact Or.inl (hp l hl)
  rw [Pauli.phaseChar_apply, Pauli.phaseChar_apply] at hprod
  simp only [PFrame.mono, hph]
  change _ = W.toP.ph p.1 * (Complex.I ^ W.π.phase.val * (-1) ^ (W.π.z ⬝ᵥ (p.2 + W.π.x)).val)
  rw [← hX, ← hZ]
  linear_combination (W.toP.ph p.1 * (-1) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val) * hprod

end Normal

end QHam
