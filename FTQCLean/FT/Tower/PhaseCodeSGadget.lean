/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeInput
import FTQCLean.FT.Tower.LocalCausalConv

/-!
# The phase gate on the phase code: `R_{π/4}` by `|Y⟩`, with a Pauli correction

Gottesman's Section 15.7.2 completes the CSS gadgets of the phase-code protocol with magic states:
"the magic states for the `R_{π/4}` and `R_{π/8}` gates are `|0⟩ + i|1⟩` and `|0⟩ + e^{iπ/4}|1⟩`
... The `R_{π/4}` and `R_{π/8}` gates can be performed using the appropriate compressed gate
teleportation circuits". This file compiles the phase gates `S`, `S†` of a Clifford circuit `D`
without Hadamard gates into CSS gadgets consuming `|Y⟩ = (|0⟩ + i|1⟩)/√2`, with their Pauli
correction in the classical decoder, proves the compilation exact in the Born rule with Pauli
faults, and composes it with the Born-rule Lemma 14.5 of the phase code on encoded inputs
(`PhaseInput.bornLawI_pft`).

## The gadget

* **`R_{π/4}` by phase kickback** (the data stays in place): a `CNOT` from the data qubit into a
  `|Y⟩` ancilla and the `Z` measurement of the ancilla, with outcome `m`, apply `Z^m S` to the
  data; measuring the ancilla in the `X` basis instead applies `Z^m` (the identity). The
  correction `Z^m` is a Pauli operator, absorbed in the Pauli frame of the decoder.
* `PhaseS.cmp D`: every wait of `D` is followed by the gadget on its own ancilla, measured in the
  `Z` basis if the wait is a phase gate of `D` and in the `X` basis otherwise. The compiled
  circuit is CSS, and its program (hence its locations, its wiring and the extended rectangles of
  its phase-code simulation) does not depend on the phase flags of `D`: only the bases of the
  ancilla measurements do. This is what lets the choice of the gadget depend on earlier outcomes
  (`FTQCLean.FT.Tower.PhaseCodeAdaptive`).
* `PhaseS.dcd`: the decoder: the records of the locations of `D`, corrected by the frame of
  `Z^m` at every gadget pushed through the rest of `D` (`STower.Circuit.frec`), and by the
  constant frame `PhaseS.zc` of `S† = Z S`.
* `PhaseS.yIn ρ`: the input `ρ ⊗ |Y⟩⟨Y|^{⊗ L}`, a density matrix (`PhaseS.isDensity_yIn`).

## Main statements

* `PhaseS.trace_yIn_pmat`: the expectation of a Pauli operator on `ρ ⊗ |Y⟩⟨Y|^{⊗ L}` factorizes;
  `⟨Y| X Z |Y⟩ = -i` (`PhaseS.ey_one`).
* `PhaseS.blk_step`, `PhaseS.sim` (**the gadgets in the Heisenberg picture**): the block of a
  location acts on lifted operators as the location of `D`, the faults of the block acting as the
  Pauli fault `PhaseS.gm` (`fDa`, `fDi`) of the location, provided the character of the gadget
  measurement is the `X` bit of the data qubit; `PhaseS.bit_eq_frec` shows that the characters of
  the decoder are these bits (the frame lemma, `STower.sback_frame`).
* `PhaseS.recDistI_dS`: `S† = Z S`, the dagger flags as constant `Z` faults.
* `PhaseS.bornLawI_cmp` (**the compilation is exact, faults included**): for `D` without Hadamard
  gates, `bornLawI (cmp D) (yIn ρ) G' = bornLawI D ρ (gOf D G')` for all Pauli faults `G'`; the
  fault of a location of `D` depends only on the faults of its block (`PhaseS.gOf_eq_zero`).
* `PhaseS.bornLawI_pftS` (**Lemma 14.5 for the phase code with the `S̄`, `S̄†` gadgets, Born
  rule, any input**): if every good extended rectangle of `PFT(cmp D)` carries at most one phase
  fault and no other fault, the Born-rule outcome distribution of `PFT(cmp D)` on the encoded
  `ρ ⊗ |Y⟩⟨Y|^{⊗ L}` is that of `D` on `ρ` with Pauli faults at the locations owning a bad
  location only; `PhaseS.bornLawI_pftS_zero` without faults.

## Restrictions

* `D` has no Hadamard gate. The book completes the Clifford group with `Q` (Figure 15.10,
  `PhaseCodeGates.fig1510`), whose compressed teleportation moves the data into its `|Y⟩`
  ancilla; it is not compiled here.
* The `|Y⟩` ancillas are a noiseless input (distillation by the 7-qubit code,
  `PhaseCodeGates.transversalS_phase`, is not run inside the circuit).
* The faults are Pauli faults; the noise model of the phase code is that of
  `PhaseTower.phaseReduction`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Section 13.3 (compressed gate teleportation, Figures 13.6, 13.7),
Section 12.5.2 (the Pauli frame), Lemma 14.5.
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseS

open CSSTower HTower STower ATower MTower

/-! ### The compiled program -/

section Prog

variable {Q L : Type}

/-- The second location of the block of a location: the `CNOT` from the qubit of a wait into
its `|Y⟩` ancilla, a wait on the ancilla otherwise. -/
def gOp1 (l : L) : Op Q → Op (Q ⊕ L)
  | .wait q => .cnot (.inl q) (.inr l) Sum.inl_ne_inr
  | _ => .wait (.inr l)

/-- The third location of the block of a location: the measurement of the `|Y⟩` ancilla of a
wait, a wait on the ancilla otherwise. -/
def gOp2 (l : L) : Op Q → Op (Q ⊕ L)
  | .wait _ => .meas (.inr l)
  | _ => .wait (.inr l)

/-- **The block of a location**: the location itself on the data qubits (`inl`), followed by
the two locations `gOp1`, `gOp2` on its ancilla. -/
def blk (x : L × Op Q) : List ((L ⊕ L × Bool) × Op (Q ⊕ L)) :=
  [(.inl x.1, x.2.map Sum.inl Sum.inl_injective), (.inr (x.1, false), gOp1 x.1 x.2),
    (.inr (x.1, true), gOp2 x.1 x.2)]

theorem map_fst_blk (x : L × Op Q) : (blk x).map Prod.fst =
    [.inl x.1, .inr (x.1, false), .inr (x.1, true)] := rfl

theorem map_fst_flatMap_blk (P : List (L × Op Q)) : (P.flatMap blk).map Prod.fst =
    (P.map Prod.fst).flatMap fun l => [.inl l, .inr (l, false), .inr (l, true)] := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [List.flatMap_cons, List.map_append, map_fst_blk, ih, List.map_cons]

theorem nodup_flatMap_blk {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) :
    ((P.flatMap blk).map Prod.fst).Nodup := by
  rw [map_fst_flatMap_blk]
  refine List.nodup_flatMap.2 ⟨fun l _ => by simp, ?_⟩
  refine List.Pairwise.imp (fun {l l'} (h : l ≠ l') => ?_) (List.nodup_iff_pairwise_ne.mp hP)
  simp [Function.onFun, List.disjoint_cons_right, Ne.symm h]

theorem mem_flatMap_blk {P : List (L × Op Q)} (j : L ⊕ L × Bool)
    (hj : (match j with | .inl l => l | .inr x => x.1) ∈ P.map Prod.fst) :
    j ∈ (P.flatMap blk).map Prod.fst := by
  rw [map_fst_flatMap_blk, List.mem_flatMap]
  rcases j with l | ⟨l, b⟩
  · exact ⟨l, hj, by simp⟩
  · exact ⟨l, hj, by cases b <;> simp⟩

end Prog

/-! ### The compiled circuit -/

section Circ

variable {Out : Type}

/-- The `Z` fault on the qubit of a wait. -/
def zF : Fault := (((false, false), false), ((true, false), false))

/-- The `Z` fault at the location `l` only. -/
def zAt {L : Type} [DecidableEq L] (l : L) : L → Fault := Pi.single l zF

/-- Whether the location `l` of `D` is a wait. -/
def isW (D : STower.Circuit Out) (l : D.L) : Bool :=
  D.prog.any fun x => decide (x.1 = l) && opWait x.2

/-- **The constant frame of the `S†` gates**: `S† = Z S`, a `Z` at every phase wait flagged `S†`. -/
def zc (D : STower.Circuit Out) : D.L → Fault :=
  fun l => if D.ph l && D.dg l && isW D l then zF else 0

/-- **The decoder of the compiled circuit**: the records of the locations of `D`, with the frame
of the corrections. The outcome `m` of the ancilla of the phase gadget at `l` is the frame `Z^m`
on its qubit after `l` (pushed through the rest of `D` by `STower.Circuit.frec`), and the
`S†` gates have the constant frame `zc`. -/
noncomputable def dcd (D : STower.Circuit Out) (r : D.L ⊕ D.L × Bool → Bool) : D.L → Bool :=
  (fun l => r (.inl l)) + (∑ l, if r (.inr (l, true)) then D.frec (zAt l) else 0) + D.frec (zc D)

/-- **The phase gate compiled with `|Y⟩` ancillas.** The qubits are those of `D` (`inl`) and one
ancilla per location (`inr`), which holds `|Y⟩ = (|0⟩ + i|1⟩)/√2` at the input. Every wait `l`
on `q` is followed by a `CNOT` from `q` into its ancilla and a measurement of the ancilla: in
the `Z` basis if `l` is a phase gate of `D` (the gadget `R_{π/4}`: it applies `S`, up to the
frame `Z^m`), in the `X` basis otherwise (the gadget applies the identity, up to `Z^m`). The other
locations of `D` are unchanged and followed by two waits on their unused ancilla. There is no
Hadamard or phase gate: the compiled circuit is CSS, and only the bases of the ancilla
measurements depend on the phase flags of `D`. -/
noncomputable abbrev cmp (D : STower.Circuit Out) : STower.Circuit Out where
  Q := D.Q ⊕ D.L
  L := D.L ⊕ D.L × Bool
  prog := D.prog.flatMap blk
  nodup := nodup_flatMap_blk D.nodup
  complete j := mem_flatMap_blk j (by rcases j with l | x <;> exact D.complete _)
  basis := Sum.elim D.basis fun x => x.2 && !D.ph x.1
  readout r := D.readout (dcd D r)
  had _ := false
  ph _ := false
  dg _ := false

theorem isCSS_cmp (D : STower.Circuit Out) : PhaseInput.IsCSS (cmp D) := fun _ => ⟨rfl, rfl⟩

/-- **The owner of a location of the compiled circuit**: the location of `D` of its block. -/
def own {L : Type} : L ⊕ L × Bool → L
  | .inl l => l
  | .inr x => x.1

end Circ

/-! ### The input with `|Y⟩` ancillas -/

section Input

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- The amplitudes of `|Y⟩ = (|0⟩ + i|1⟩)/√2`. -/
noncomputable def yc (b : F2) : ℂ := if b = 0 then ((Real.sqrt 2)⁻¹ : ℝ) else
  Complex.I * ((Real.sqrt 2)⁻¹ : ℝ)

/-- The amplitudes of `|Y⟩^{⊗ L}`. -/
noncomputable def yv (t : L → F2) : ℂ := ∏ l, yc (t l)

variable (Q L) in
/-- The isometry `|ψ⟩ ↦ |ψ⟩ ⊗ |Y⟩^{⊗ L}`. -/
noncomputable def yE : Matrix (Q ⊕ L → F2) (Q → F2) ℂ :=
  fun s u => if (fun q => s (.inl q)) = u then yv fun l => s (.inr l) else 0

/-- **The input with `|Y⟩` ancillas**: `ρ ⊗ |Y⟩⟨Y|^{⊗ L}`. -/
noncomputable def yIn (ρ : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ :=
  yE Q L * ρ * (yE Q L)ᴴ

omit [DecidableEq L] in
theorem yIn_apply (ρ : Matrix (Q → F2) (Q → F2) ℂ) (s t : Q ⊕ L → F2) :
    yIn ρ s t = yv (fun l => s (.inr l)) * ρ (fun q => s (.inl q)) (fun q => t (.inl q)) *
      star (yv fun l => t (.inr l)) := by
  rw [yIn, Matrix.mul_apply, Finset.sum_eq_single (fun q => t (.inl q))]
  · rw [conjTranspose_apply, yE, ite_eq_left_iff.mpr fun h => absurd rfl h, Matrix.mul_apply,
      Finset.sum_eq_single (fun q => s (.inl q))]
    · rw [yE, ite_eq_left_iff.mpr fun h => absurd rfl h]
    · intro u _ hu
      rw [yE, ite_eq_right_iff.mpr fun h => absurd h.symm hu, zero_mul]
    · simp
  · intro u _ hu
    rw [conjTranspose_apply, yE, ite_eq_right_iff.mpr fun h => absurd h.symm hu, star_zero,
      mul_zero]
  · simp

/-- The expectation of `X^x Z^z` on `|Y⟩`. -/
noncomputable def ey (x z : F2) : ℂ := ∑ t : F2, yc t * star (yc (t + x)) * F2.sign ℂ (z * t)

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem sg_sum' (f : L → F2) : F2.sign ℂ (∑ l, f l) = ∏ l, F2.sign ℂ (f l) := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => simp
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.prod_insert hl, F2.sign_add, ih]

theorem sqrt2_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

theorem ey_zero : ey 0 0 = 1 := by
  simp only [ey, add_zero, zero_mul, F2.sign_zero, mul_one]
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [yc, ↓reduceIte, one_ne_zero, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination (1 + 1) * sqrt2_inv_sq +
    (-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2)) * Complex.I_sq

theorem ey_one : ey 1 1 = -Complex.I := by
  simp only [ey, one_mul]
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [yc, zero_add, ↓reduceIte, one_ne_zero, show (1 : F2) + 1 = 0 from rfl, F2.sign_zero,
    F2.sign_one, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_one]
  linear_combination (-Complex.I - Complex.I) * sqrt2_inv_sq

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem star_yv (t : L → F2) : star (yv t) = ∏ l, star (yc (t l)) := by
  rw [yv, star_prod]

/-- **The expectation of a Pauli operator on `ρ ⊗ |Y⟩⟨Y|^{⊗ L}`** factorizes. -/
theorem trace_yIn_pmat (ρ : Matrix (Q → F2) (Q → F2) ℂ) (a b : Q ⊕ L → F2) :
    trace (yIn ρ * pmat a b) = trace (ρ * pmat (fun q => a (.inl q)) (fun q => b (.inl q))) *
      ∏ l, ey (a (.inr l)) (b (.inr l)) := by
  rw [trace_mul_pmat, trace_mul_pmat]
  rw [← (Equiv.sumArrowEquivProdArrow Q L F2).symm.sum_comp, Fintype.sum_prod_type]
  have hb : b = Sum.elim (fun q => b (.inl q)) (fun l => b (.inr l)) := by
    funext x; rcases x with x | x <;> rfl
  have e : ∀ (s₁ : Q → F2) (s₂ : L → F2),
      yIn ρ ((Equiv.sumArrowEquivProdArrow Q L F2).symm (s₁, s₂))
        ((Equiv.sumArrowEquivProdArrow Q L F2).symm (s₁, s₂) + a) *
        F2.sign ℂ (b ⬝ᵥ (Equiv.sumArrowEquivProdArrow Q L F2).symm (s₁, s₂)) =
      (ρ s₁ (s₁ + fun q => a (.inl q)) * F2.sign ℂ ((fun q => b (.inl q)) ⬝ᵥ s₁)) *
        ∏ l, (yc (s₂ l) * star (yc (s₂ l + a (.inr l))) * F2.sign ℂ (b (.inr l) * s₂ l)) := by
    intro s₁ s₂
    rw [yIn_apply]
    have h1 : (Equiv.sumArrowEquivProdArrow Q L F2).symm (s₁, s₂) = Sum.elim s₁ s₂ := rfl
    rw [h1]
    conv_lhs => rw [hb]
    rw [sumElim_dotProduct_sumElim, F2.sign_add, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← star_yv, ← sg_sum']
    simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, yv, dotProduct]
    have e3 : ρ (fun q => s₁ q) (fun q => s₁ q + a (.inl q)) = ρ s₁ (s₁ + fun q => a (.inl q)) :=
      rfl
    rw [e3]
    ring
  simp only [e, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  symm
  simp only [ey]
  rw [Fintype.prod_sum]

/-- `ρ ⊗ |Y⟩⟨Y|^{⊗ L}` is a density matrix. -/
theorem isDensity_yIn {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : IsDensity ρ) :
    IsDensity (yIn (L := L) ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same (yE Q L)
  trace_eq := by
    have h := trace_yIn_pmat (L := L) ρ 0 0
    have p1 : pmat (0 : Q ⊕ L → F2) 0 = 1 := map_one _
    have p2 : pmat (fun _ : Q => (0 : F2)) (fun _ => 0) = 1 := map_one _
    simp only [p1, p2, Pi.zero_apply, ey_zero, Finset.prod_const_one,
      mul_one] at h
    rw [h, hρ.trace_eq]

end Input

/-! ### The Heisenberg picture of the gadgets -/

section Steps

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem bfa (b : Bool) : false + b = b := by cases b <;> rfl

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem bmf (b : Bool) : b * false = false := by cases b <;> rfl

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem bfm (b : Bool) : false * b = false := by cases b <;> rfl

/-- A location of a CSS circuit in the Heisenberg picture. -/
theorem sstepC (β c : Bool) (op : Op Q) (f : Fault) (w : PV Q) :
    sstep β false false false c op f w = liftW w.1 (hstep β false c op f (false, w.2.1, w.2.2)) :=
  sstep_of_not β false false false c op f w (Or.inl rfl)

/-- **The measurement of a fresh ancilla** in the Heisenberg picture. -/
theorem step_measY (βm c : Bool) (l : L) (f : Fault) (k : ZMod 4) (u v : Q → Bool)
    (αu αv : L → Bool) (hu : αu l = false) (hv : αv l = false) :
    sstep βm false false false c (.meas (.inr l) : Op (Q ⊕ L)) f
      (k, Sum.elim u αu, Sum.elim v αv) =
      if βm then some (k + sgn4 (c && f.2.2), Sum.elim u (Function.update αu l c), Sum.elim v αv)
      else some (k + sgn4 (c && f.1.2), Sum.elim u αu, Sum.elim v (Function.update αv l c)) := by
  rw [sstepC]
  cases βm <;>
    simp only [hstep, fsgn, faultX, faultZ, measFlip, flipOf, single_dotProduct,
      dotProduct_single, Sum.elim_inr, hu, hv, hbase, Bool.false_eq_true, ↓reduceIte,
      bfa, bmf, bfm, bool_add_false, Sum.update_elim_inr, liftW_some]

/-- **The `CNOT` from a data qubit into an ancilla** in the Heisenberg picture. -/
theorem step_cnotY (c : Bool) (q : Q) (l : L) (f : Fault) (k : ZMod 4) (u v : Q → Bool)
    (αu αv : L → Bool) :
    sstep false false false false c (.cnot (.inl q) (.inr l) Sum.inl_ne_inr : Op (Q ⊕ L)) f
      (k, Sum.elim u αu, Sum.elim v αv) =
      some (k + sgn4 (f.2.1.1 * u q + f.2.1.2 * αu l + (v q * f.1.1.1 + αv l * f.1.1.2)),
        Sum.elim u (Function.update αu l (αu l + u q)),
        Sum.elim (Function.update v q (v q + αv l)) αv) := by
  rw [sstepC]
  simp only [hstep, fsgn, faultX, faultZ, measFlip, single_dotProduct, dotProduct_single,
    add_dotProduct, dotProduct_add, Sum.elim_inr, Sum.elim_inl, hbase, Bool.false_eq_true,
    ↓reduceIte, bfa, bool_add_false, Sum.update_elim_inr, Sum.update_elim_inl, liftW_some,
    Bool.and_false]

/-- **A wait on a data qubit** in the Heisenberg picture. -/
theorem step_waitD (β c : Bool) (q : Q) (f : Fault) (k : ZMod 4) (u v : Q → Bool)
    (αu αv : L → Bool) :
    sstep β false false false c (.wait (.inl q) : Op (Q ⊕ L)) f
      (k, Sum.elim u αu, Sum.elim v αv) =
      some (k + sgn4 (f.2.1.1 * u q + v q * f.1.1.1), Sum.elim u αu, Sum.elim v αv) := by
  rw [sstepC]
  simp only [hstep, fsgn, faultX, faultZ, measFlip, single_dotProduct, dotProduct_single,
    Sum.elim_inl, hbase, Bool.false_eq_true, ↓reduceIte, bfa, bool_add_false, liftW_some,
    Bool.and_false]

/-- **A wait on a fresh ancilla** does nothing. -/
theorem step_waitY (β c : Bool) (l : L) (f : Fault) (k : ZMod 4) (u v : Q → Bool)
    (αu αv : L → Bool) (hu : αu l = false) (hv : αv l = false) :
    sstep β false false false c (.wait (.inr l) : Op (Q ⊕ L)) f
      (k, Sum.elim u αu, Sum.elim v αv) = some (k, Sum.elim u αu, Sum.elim v αv) := by
  rw [sstepC]
  simp only [hstep, fsgn, faultX, faultZ, measFlip, single_dotProduct, dotProduct_single,
    Sum.elim_inr, hu, hv, hbase, Bool.false_eq_true, ↓reduceIte, bmf, bfm, bool_add_false,
    liftW_some, Bool.and_false, sgn4, add_zero]

omit [Fintype Q] [Fintype L] in
theorem single_inl (q : Q) (x : Bool) :
    (Pi.single (Sum.inl q) x : Q ⊕ L → Bool) = Sum.elim (Pi.single q x) 0 := by
  funext y
  rcases y with y | y
  · by_cases h : y = q
    · subst h; simp
    · simp [h]
  · simp

/-- **A location moved to the data qubits** acts on the data part of a lifted operator. -/
theorem step_map (β c : Bool) (op : Op Q) (f : Fault) (k : ZMod 4) (u v : Q → Bool)
    (αu αv : L → Bool) :
    sstep β false false false c (op.map Sum.inl Sum.inl_injective) f
      (k, Sum.elim u αu, Sum.elim v αv) =
      (liftW k (hstep β false c op f (false, u, v))).map
        fun w => (w.1, Sum.elim w.2.1 αu, Sum.elim w.2.2 αv) := by
  rw [sstepC]
  cases op <;> cases β <;>
    simp only [Op.map, hstep, fsgn, faultX, faultZ, measFlip, flipOf, single_inl,
      add_dotProduct, dotProduct_add, sumElim_dotProduct_sumElim, zero_dotProduct,
      dotProduct_zero, add_zero, Sum.elim_inl, hbase, Bool.false_eq_true,
      ↓reduceIte, Sum.update_elim_inl, liftW_some, Option.map_some] <;>
    split_ifs <;> rfl

end Steps

/-! ### The simulation in the Heisenberg picture -/

section Sim

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- The expectation `⟨Y| X^c Z^c |Y⟩`: `1`, or `⟨Y| X Z |Y⟩ = -i`. -/
def eY (c : Bool) : ℂ := if c then -Complex.I else 1

/-- **An operator of the compiled circuit lifting an operator of `D`**: the same `X` and `Z` bits
on the data qubits, `X^{α l} Z^{α l}` on the ancilla `l`, nothing on the ancillas of `S`, and
the phase corrected by the expectations of the ancillas on `|Y⟩`. -/
def RelS (S : L → Prop) (w : PV Q) (W : PV (Q ⊕ L)) : Prop :=
  ∃ α : L → Bool, W.2.1 = Sum.elim w.2.1 α ∧ W.2.2 = Sum.elim w.2.2 α ∧
    (∀ l, S l → α l = false) ∧ Pauli.phaseChar W.1 * ∏ l, eY (α l) = Pauli.phaseChar w.1

/-- A lift of an operator or of zero. -/
def RelO (S : L → Prop) : PW Q → PW (Q ⊕ L) → Prop
  | none, none => True
  | some w, some W => RelS S w W
  | _, _ => False

/-- **The fault of `D` of a faulty phase gadget** (the ancilla measured in the `Z` basis): a
Pauli operator on the qubit of the gate, after the gate. -/
def fDa (fw fc fm : Fault) : Fault :=
  (((fc.1.1.1 + fw.1.1.1, false), false),
    ((fm.1.2 + fc.2.1.1 + fc.1.1.2 + fw.2.1.1 + fw.1.1.1, false), false))

/-- **The fault of `D` of a faulty identity gadget** (the ancilla measured in the `X` basis). -/
def fDi (fw fc fm : Fault) : Fault :=
  (((fc.1.1.1 + fw.1.1.1, false), false), ((fm.2.2 + fc.2.1.1 + fc.2.1.2 + fw.2.1.1, false), false))

/-- **The fault of a location of `D`** from the faults `fw`, `fc`, `fm` of the three locations of
its block (`p`: the location is a phase gate). -/
def gm (p : Bool) (op : Op Q) (fw fc fm : Fault) : Fault :=
  match op with
  | .wait _ => if p then fDa fw fc fm else fDi fw fc fm
  | _ => fw

omit [Fintype Q] [DecidableEq Q] in
theorem gm_zero (p : Bool) (op : Op Q) : gm p op 0 0 0 = 0 := by
  cases op <;> cases p <;> rfl

/-- The bases of the compiled circuit. -/
abbrev cβ (β ph : L → Bool) : L ⊕ L × Bool → Bool := Sum.elim β fun x => x.2 && !ph x.1

/-- The character of the compiled circuit: `a` on the locations of `D`, `b l` on the ancilla of
`l`. -/
abbrev cA (a b : L → Bool) : L ⊕ L × Bool → Bool := Sum.elim a fun x => x.2 && b x.1

omit [Fintype Q] [DecidableEq Q] in
theorem prod_eY_update (α : L → Bool) (l : L) (hl : α l = false) (c : Bool) :
    ∏ l', eY (Function.update α l c l') = eY c * ∏ l', eY (α l') := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ l),
    ← Finset.mul_prod_erase univ (fun l' => eY (α l')) (mem_univ l)]
  simp only [Function.update_self, hl, eY, Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

theorem phaseChar_neg_bph (c : Bool) : Pauli.phaseChar (-bph c) = eY c := by
  cases c
  · simp [bph, eY]
  · simp only [bph, eY, ↓reduceIte, Pauli.phaseChar_apply]
    rw [show (-1 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]
    ring

/-- A wait of `D` in the Heisenberg picture. -/
theorem stepD_wait (β c d : Bool) (q : Q) (f : Fault) (k : ZMod 4) (u v : Q → Bool) :
    sstep β false false d c (.wait q) f (k, u, v) =
      some (k + sgn4 (f.2.1.1 * u q + v q * f.1.1.1), u, v) := by
  rw [sstep_of_not _ _ _ _ _ _ _ _ (Or.inl rfl)]
  simp only [hstep, fsgn, faultX, faultZ, measFlip, single_dotProduct, dotProduct_single,
    hbase, Bool.false_eq_true, ↓reduceIte, bfa, bool_add_false, liftW_some, Bool.and_false]

/-- **A phase gate `S` of `D`** in the Heisenberg picture. -/
theorem stepD_S (β c : Bool) (q : Q) (f : Fault) (k : ZMod 4) (u v : Q → Bool) :
    sstep β false true false c (.wait q) f (k, u, v) =
      some (k + sgn4 (f.2.1.1 * u q + v q * f.1.1.1) - bph (u q), u,
        Function.update v q (v q + u q)) := by
  simp only [sstep, ↓reduceIte, fsgn, faultX, faultZ, measFlip, single_dotProduct,
    dotProduct_single, sact, Bool.false_eq_true, Bool.and_false, bool_add_false]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
/-- A location of `D` other than a wait acts on lifts as its copy on the data qubits. -/
theorem relO_lift (S : L → Prop) (α : L → Bool) (hfr : ∀ l, S l → α l = false) {k k' : ZMod 4}
    (hph : Pauli.phaseChar k' * ∏ l, eY (α l) = Pauli.phaseChar k) (R : HW Q) :
    RelO S (liftW k R) ((liftW k' R).map fun w => (w.1, Sum.elim w.2.1 α, Sum.elim w.2.2 α)) := by
  rcases R with _ | ⟨s, u', v'⟩
  · trivial
  · refine ⟨α, rfl, rfl, hfr, ?_⟩
    simp only [AddChar.map_add_eq_mul]
    rw [mul_right_comm, hph]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem phase_combine {k k' : ZMod 4} {P : ℂ} (hph : Pauli.phaseChar k' * P = Pauli.phaseChar k)
    (s1 s2 s3 sD : Bool) (h : s1 + s2 + s3 = sD) :
    Pauli.phaseChar (k' + sgn4 s1 + sgn4 s2 + sgn4 s3) * P = Pauli.phaseChar (k + sgn4 sD) := by
  subst h
  simp only [sgn4_add, AddChar.map_add_eq_mul]
  rw [← hph]
  ring

theorem phase_combineS {k k' : ZMod 4} {P : ℂ}
    (hph : Pauli.phaseChar k' * P = Pauli.phaseChar k) (s1 s2 s3 sD c : Bool)
    (h : s1 + s2 + s3 = sD) :
    Pauli.phaseChar (k' + sgn4 s1 + sgn4 s2 + sgn4 s3) * (eY c * P) =
      Pauli.phaseChar (k + sgn4 sD - bph c) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul (x := k + sgn4 sD), phaseChar_neg_bph,
    ← phase_combine hph s1 s2 s3 sD h]
  ring

/-- **One block of the compiled circuit in the Heisenberg picture**: if the ancilla of the
location `x` is fresh and the character `b` of its gadget measurement is the `X` bit of the qubit
of `x` in the operator after `x`, the block acts on lifts as the location `x` of `D`, with the
fault `gm` of the faults of the block. -/
theorem blk_step (β ph a b : L → Bool) (G : L → Fault) (G' : L ⊕ L × Bool → Fault)
    (x : L × Op Q) (S : L → Prop) (w : PV Q) (W : PV (Q ⊕ L)) (hR : RelS S w W) (hS : S x.1)
    (hG : G x.1 = gm (ph x.1) x.2 (G' (.inl x.1)) (G' (.inr (x.1, false)))
      (G' (.inr (x.1, true))))
    (hb : ∀ q, x.2 = .wait q → b x.1 = w.2.1 q) :
    RelO (fun l => S l ∧ l ≠ x.1)
      ((some w).bind (sstep (β x.1) false (ph x.1) false (a x.1) x.2 (G x.1)))
      (sback (cβ β ph) (fun _ => false) (fun _ => false) (fun _ => false) (cA a b) G' (blk x)
        (some W)) := by
  obtain ⟨l, op⟩ := x
  obtain ⟨k, u, v⟩ := w
  obtain ⟨k', U, V⟩ := W
  obtain ⟨α, hU, hV, hfr, hph⟩ := hR
  simp only at hU hV hph hS hG hb
  subst hU hV
  have hαl : α l = false := hfr l hS
  have hfr' : ∀ l', S l' ∧ l' ≠ l → α l' = false := fun l' h => hfr l' h.1
  simp only [blk, sback_cons, sback_nil, Option.bind_some]
  cases op with
  | wait q =>
    have hbq : b l = u q := hb q rfl
    simp only [gOp1, gOp2, cβ, cA, Sum.elim_inl, Sum.elim_inr, Bool.true_and, Bool.false_and,
      Op.map]
    rw [step_measY _ _ _ _ _ _ _ _ _ hαl hαl]
    have hqq : u q + u q = false := by cases u q <;> rfl
    cases hp : ph l
    · simp only [Bool.not_false, ↓reduceIte, Option.bind_some]
      rw [step_cnotY, Option.bind_some, step_waitD, stepD_wait]
      simp only [gm, hp, Bool.false_eq_true, ↓reduceIte, fDi] at hG
      refine ⟨α, ?_, ?_, hfr', ?_⟩
      · simp only [Function.update_self, Function.update_idem, hbq, hqq]
        rw [Function.update_eq_self_iff.mpr hαl.symm]
      · simp only [hαl, bool_add_false, Function.update_eq_self]
      · simp only [Function.update_self, hG, hbq, hαl, bool_add_false, bfm]
        refine phase_combine hph _ _ _ _ ?_
        simp only [bool_and_eq_mul]
        ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [step_cnotY, Option.bind_some, step_waitD, stepD_S]
      simp only [gm, hp, ↓reduceIte, fDa] at hG
      refine ⟨Function.update α l (u q), ?_, ?_, fun l' h => ?_, ?_⟩
      · simp only [hαl, bfa]
      · simp only [Function.update_self, hbq]
      · rw [Function.update_of_ne h.2]
        exact hfr' l' h
      · rw [prod_eY_update α l hαl]
        simp only [Function.update_self, hG, hbq, hαl]
        refine phase_combineS hph _ _ _ _ _ ?_
        simp only [bool_and_eq_mul, bmf, bool_add_false]
        ring
  | prep q =>
    simp only [gOp1, gOp2, cβ, cA, Sum.elim_inl, Sum.elim_inr]
    rw [step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some,
      step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some, step_map,
      sstep_of_not _ _ _ _ _ _ _ _ (Or.inr rfl), hG]
    exact relO_lift _ α hfr' hph _
  | cnot c t hct =>
    simp only [gOp1, gOp2, cβ, cA, Sum.elim_inl, Sum.elim_inr]
    rw [step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some,
      step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some, step_map,
      sstep_of_not _ _ _ _ _ _ _ _ (Or.inr rfl), hG]
    exact relO_lift _ α hfr' hph _
  | meas q =>
    simp only [gOp1, gOp2, cβ, cA, Sum.elim_inl, Sum.elim_inr]
    rw [step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some,
      step_waitY _ _ _ _ _ _ _ _ _ hαl hαl, Option.bind_some, step_map,
      sstep_of_not _ _ _ _ _ _ _ _ (Or.inr rfl), hG]
    exact relO_lift _ α hfr' hph _

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem relO_mono {S S' : L → Prop} (h : ∀ l, S' l → S l) :
    ∀ {R : PW Q} {R' : PW (Q ⊕ L)}, RelO S R R' → RelO S' R R'
  | none, none, _ => trivial
  | some _, some _, ⟨α, h1, h2, h3, h4⟩ => ⟨α, h1, h2, fun l hl => h3 l (h l hl), h4⟩
  | none, some _, h' => h'.elim
  | some _, none, h' => h'.elim

/-- **The characters of the gadget measurements along a program** (the last location first): the
character of the gadget of every wait is the `X` bit of its qubit in the operator after it. -/
def Match (β ph a b : L → Bool) (G : L → Fault) : List (L × Op Q) → PV Q → Prop
  | [], _ => True
  | x :: P, w => Match β ph a b G P w ∧
      ∀ w', sback β (fun _ => false) ph (fun _ => false) a G P (some w) = some w' →
        ∀ q, x.2 = .wait q → b x.1 = w'.2.1 q

/-- **The compiled program simulates the program in the Heisenberg picture**: with matching
characters on the gadget measurements and the faults `gm` of the blocks, the Heisenberg
evolution of a lift through the compiled program is a lift of the evolution through `P`. -/
theorem sim (β ph a b : L → Bool) (G : L → Fault) (G' : L ⊕ L × Bool → Fault) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup →
      (∀ x ∈ P, G x.1 = gm (ph x.1) x.2 (G' (.inl x.1)) (G' (.inr (x.1, false)))
        (G' (.inr (x.1, true)))) →
      ∀ (S : L → Prop) (w : PV Q) (W : PV (Q ⊕ L)), RelS S w W → (∀ x ∈ P, S x.1) →
        Match β ph a b G P w →
        RelO (fun l => S l ∧ l ∉ P.map Prod.fst)
          (sback β (fun _ => false) ph (fun _ => false) a G P (some w))
          (sback (cβ β ph) (fun _ => false) (fun _ => false) (fun _ => false) (cA a b) G'
            (P.flatMap blk) (some W))
  | [], _, _, S, w, W, hR, _, _ =>
    relO_mono (S := S) (R := some w) (R' := some W) (fun _ h => h.1) hR
  | x :: P, hP, hG, S, w, W, hR, hS, hM => by
    rw [List.map_cons, List.nodup_cons] at hP
    have ih := sim β ph a b G G' P hP.2 (fun y hy => hG y (List.mem_cons_of_mem _ hy)) S w W hR
      (fun y hy => hS y (List.mem_cons_of_mem _ hy)) hM.1
    rw [sback_cons, List.flatMap_cons, sback_append]
    cases hD : sback β (fun _ => false) ph (fun _ => false) a G P (some w) with
    | none =>
      rw [hD] at ih
      cases hC : sback (cβ β ph) (fun _ => false) (fun _ => false) (fun _ => false) (cA a b) G'
        (P.flatMap blk) (some W) with
      | none => rw [sback_none]; trivial
      | some _ => rw [hC] at ih; exact ih.elim
    | some w' =>
      rw [hD] at ih
      cases hC : sback (cβ β ph) (fun _ => false) (fun _ => false) (fun _ => false) (cA a b) G'
        (P.flatMap blk) (some W) with
      | none => rw [hC] at ih; exact ih.elim
      | some W' =>
        rw [hC] at ih
        have h := blk_step β ph a b G G' x _ w' W' ih ⟨hS x List.mem_cons_self, hP.1⟩
          (hG x List.mem_cons_self) (fun q hq => hM.2 w' hD q hq)
        refine relO_mono (fun l hl => ⟨⟨hl.1, fun h' => hl.2 (List.mem_cons_of_mem _ h')⟩,
          fun h' => hl.2 (h' ▸ List.mem_cons_self)⟩) h

end Sim

/-! ### The characters of the gadget measurements -/

section MatchD

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

omit [Fintype Q] [Fintype L] in
theorem frunF_congr (β had ph : L → Bool) {F F' : L → Fault} :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, F x.1 = F' x.1) → ∀ s,
      STower.frun β had ph F P s = STower.frun β had ph F' P s
  | [], _, _ => rfl
  | x :: P, h, s => by
    simp only [STower.frun, List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact frunF_congr β had ph P (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

omit [Fintype L] [DecidableEq L] in
theorem sbackF_congr (β had ph dg a : L → Bool) {F F' : L → Fault} :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, F x.1 = F' x.1) → ∀ W,
      sback β had ph dg a F P W = sback β had ph dg a F' P W
  | [], _, _ => rfl
  | x :: P, h, W => by
    rw [sback_cons, sback_cons, sbackF_congr β had ph dg a P
      (fun y hy => h y (List.mem_cons_of_mem _ hy)) W, h x List.mem_cons_self]

omit [Fintype L] [DecidableEq L] in
theorem match_of_split (β ph a b : L → Bool) (G : L → Fault) (w : PV Q) :
    ∀ (P : List (L × Op Q)), (∀ P₁ x P₂, P = P₁ ++ x :: P₂ → ∀ w',
      sback β (fun _ => false) ph (fun _ => false) a G P₂ (some w) = some w' →
        ∀ q, x.2 = .wait q → b x.1 = w'.2.1 q) → Match β ph a b G P w
  | [], _ => trivial
  | x :: P, h => ⟨match_of_split β ph a b G w P fun P₁ y P₂ hP => h (x :: P₁) y P₂
      (by rw [hP]; rfl), h [] x P rfl⟩

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem sgn4_injective : Function.Injective sgn4 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The character of the gadget measurement of a wait is the `X` bit of its qubit**: the
parity of `a` on the frame of `Z` at `l` is the `X` bit at `q` of the Heisenberg evolution of
the identity through the locations after `l`. -/
theorem bit_eq_frec (β ph a : L → Bool) (G : L → Fault) {P₁ P₂ : List (L × Op Q)} {l : L}
    {q : Q} (hP : ((P₁ ++ (l, .wait q) :: P₂).map Prod.fst).Nodup) {w' : PV Q}
    (hw : sback β (fun _ => false) ph (fun _ => false) a G P₂ (some (0, 0, 0)) = some w') :
    a ⬝ᵥ crec β (STower.frun β (fun _ => false) ph (zAt l) (P₁ ++ (l, .wait q) :: P₂) 0) =
      w'.2.1 q := by
  rw [List.map_append, List.nodup_append] at hP
  obtain ⟨h1, h2, h3⟩ := hP
  rw [List.map_cons, List.nodup_cons] at h2
  have hl1 : l ∉ P₁.map Prod.fst := fun h => h3 l h l List.mem_cons_self rfl
  have hz1 : ∀ x ∈ P₁, zAt l x.1 = (0 : L → Fault) x.1 := fun x hx => by
    have : x.1 ≠ l := fun e => hl1 (by rw [← e]; exact List.mem_map_of_mem hx)
    simp [zAt, this]
  have hz2 : ∀ x ∈ P₂, zAt l x.1 = (0 : L → Fault) x.1 := fun x hx => by
    have hl2 : l ∉ P₂.map Prod.fst := h2.1
    have : x.1 ≠ l := fun e => hl2 (by rw [← e]; exact List.mem_map_of_mem hx)
    simp [zAt, this]
  rw [STower.frun_append, frunF_congr β _ ph P₁ hz1, QLocal.frun_zero_zero]
  have hfr := sback_frame β (fun _ => false) ph (fun _ => false) a G P₂ h2.2 (0, 0, 0)
  rw [hw] at hfr
  cases h0 : sback β (fun _ => false) ph (fun _ => false) a 0 P₂ (some (0, 0, 0)) with
  | none => rw [h0] at hfr; cases hfr
  | some w0 =>
    rw [h0] at hfr
    have e2 : w'.2.1 = w0.2.1 := by
      simp only [addPh, Option.map_some, Option.some.injEq] at hfr
      rw [hfr]
    have hx := sback_frame β (fun _ => false) ph (fun _ => false) a (zAt l) ((l, .wait q) :: P₂)
      (by rw [List.map_cons, List.nodup_cons]; exact h2) (0, 0, 0)
    rw [sback_cons, sback_cons, sbackF_congr β _ ph _ a P₂ hz2, h0, Option.bind_some,
      Option.bind_some, sstep_fault] at hx
    obtain ⟨k0, u0, v0⟩ := w0
    have hs : ∃ z, sstep (β l) false (ph l) false (a l) (.wait q) 0 (k0, u0, v0) = some z := by
      cases ph l
      · exact ⟨_, stepD_wait _ _ _ _ _ _ _ _⟩
      · exact ⟨_, stepD_S _ _ _ _ _ _ _⟩
    obtain ⟨z, hz⟩ := hs
    rw [Pi.zero_apply, hz] at hx
    simp only [addPh, Option.map_some, Option.some.injEq, Prod.mk.injEq, add_right_inj] at hx
    have hsp : spair (STower.frun β (fun _ => false) ph (zAt l) ((l, .wait q) :: P₂) 0)
        ((0, 0, 0) : PV Q) = false := by
      simp [spair]
      rfl
    rw [hsp, bool_add_false] at hx
    have := sgn4_injective hx.1
    rw [e2, ← this]
    simp [fsgn_wait, zAt, zF, faultX, faultZ]

end MatchD

/-! ### The compiled circuit simulates `D` -/

section Main

variable {Out : Type}

/-- The operation of the location `l` of `D`. -/
noncomputable def opOf (D : STower.Circuit Out) (l : D.L) : Op D.Q :=
  (List.mem_map.mp (D.complete l)).choose.2

theorem opOf_spec (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    opOf D x.1 = x.2 := by
  have h := (List.mem_map.mp (D.complete x.1)).choose_spec
  exact congrArg Prod.snd (List.inj_on_of_nodup_map D.nodup h.1 hx h.2)

theorem isW_of_mem (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    isW D x.1 = opWait x.2 := by
  unfold isW
  cases h : opWait x.2
  · refine List.any_eq_false.mpr fun y hy => ?_
    by_cases e : y.1 = x.1
    · have := List.inj_on_of_nodup_map D.nodup hy hx e
      subst this
      simp [h]
    · simp [e]
  · exact List.any_eq_true.mpr ⟨x, hx, by simp [h]⟩

/-- **The faults of `D` simulating the faults of the compiled circuit**: at every location, the
fault `gm` of the faults of its block. -/
noncomputable def gOf (D : STower.Circuit Out) (G' : D.L ⊕ D.L × Bool → Fault) : D.L → Fault :=
  fun l => gm (D.ph l) (opOf D l) (G' (.inl l)) (G' (.inr (l, false))) (G' (.inr (l, true)))

/-- `D` with its `S†` gates replaced by `S`. -/
abbrev dS (D : STower.Circuit Out) : STower.Circuit Out where
  toHCircuit := D.toHCircuit
  ph := D.ph
  dg _ := false

theorem fsgn_zF {Q : Type} [Fintype Q] [DecidableEq Q] (β c : Bool) (q : Q) (f : Fault)
    (u v : Q → Bool) :
    fsgn β c (.wait q) (f + zF) (false, u, v) = fsgn β c (.wait q) f (false, u, v) + u q := by
  simp only [fsgn_wait, faultX, faultZ, Prod.snd_add, Prod.fst_add, zF, single_dotProduct,
    dotProduct_single, bool_add_false]
  cases u q <;> cases f.2.1.1 <;> cases v q <;> cases f.1.1.1 <;> rfl

/-- `S† = Z S` in the Heisenberg picture. -/
theorem sstep_dg {Q : Type} [Fintype Q] [DecidableEq Q] (β h c : Bool) (q : Q) (f : Fault)
    (w : PV Q) :
    sstep β h true true c (.wait q) f w = sstep β h true false c (.wait q) (f + zF) w := by
  obtain ⟨k, u, v⟩ := w
  simp only [sstep, ↓reduceIte, fsgn_zF, sact, Bool.false_eq_true, sgn4_add, Option.some.injEq,
    Prod.mk.injEq, and_true]
  cases u q <;> simp only [bph, sgn4, Bool.false_eq_true, ↓reduceIte] <;> ring_nf

theorem sstep_dS (D : STower.Circuit Out) (a : D.L → Bool) (G : D.L → Fault)
    {x : D.L × Op D.Q} (hx : x ∈ D.prog) (w : PV D.Q) :
    sstep (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) (a x.1) x.2 (G x.1) w =
      sstep (D.basis x.1) (D.had x.1) (D.ph x.1) false (a x.1) x.2 ((G + zc D) x.1) w := by
  have hw := isW_of_mem D hx
  obtain ⟨l, op⟩ := x
  simp only at hw ⊢
  rw [Pi.add_apply, zc, hw]
  cases op with
  | wait q =>
    cases hp : D.ph l <;> cases hd : D.dg l
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, sstep]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, sstep]
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [opWait, Bool.and_self, ↓reduceIte]
      exact sstep_dg _ _ _ _ _ _
  | prep q => simp only [opWait, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]; rfl
  | cnot c t h => simp only [opWait, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]; rfl
  | meas q => simp only [opWait, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]; rfl

/-- **`S† = Z S`**: `D` with the faults `G` has the record distribution of `dS D` with the faults
`G + zc D`. -/
theorem recDistI_dS (D : STower.Circuit Out) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (G : D.L → Fault) : recDistI D ρ G = recDistI (dS D) ρ (G + zc D) := by
  refine eq_of_fhat_eq fun a => ?_
  rw [fourier_recDistI, fourier_recDistI]
  unfold STower.Circuit.heis
  have key : ∀ P : List (D.L × Op D.Q), (∀ x ∈ P, x ∈ D.prog) → ∀ W,
      sback D.basis D.had D.ph D.dg a G P W =
        sback D.basis D.had D.ph (fun _ => false) a (G + zc D) P W := by
    intro P
    induction P with
    | nil => intro _ W; rfl
    | cons x P ih =>
      intro hP W
      rw [sback_cons, sback_cons, ih fun y hy => hP y (List.mem_cons_of_mem _ hy)]
      cases sback D.basis D.had D.ph (fun _ => false) a (G + zc D) P W with
      | none => rfl
      | some w => exact sstep_dS D a G (hP x List.mem_cons_self) w
  rw [key D.prog (fun _ h => h)]

theorem crec_add' {Q L : Type} (β : L → Bool) (s t : PSt Q L × PSt Q L) :
    crec β (s + t) = crec β s + crec β t := by
  funext l
  simp only [crec, Pi.add_apply]
  split_ifs <;> rfl

/-- **The constant frame of the `S†` gates is a sign** in the Heisenberg picture. -/
theorem heis_dS_zc (D : STower.Circuit Out) (G : D.L → Fault) (a : D.L → Bool) :
    (dS D).heis (G + zc D) a = addPh (sgn4 (a ⬝ᵥ D.frec (zc D))) ((dS D).heis G a) := by
  unfold STower.Circuit.heis
  rw [sback_frame _ _ _ _ _ (G + zc D) _ (dS D).nodup, sback_frame _ _ _ _ _ G _ (dS D).nodup,
    addPh_addPh]
  congr 1
  have h0 := QLocal.frun_add (dS D).basis (dS D).had (dS D).ph G (zc D) (dS D).prog 0 0
  rw [QLocal.pst_add_zero] at h0
  have hsp : ∀ s : PSt (dS D).Q (dS D).L × PSt (dS D).Q (dS D).L,
      spair s ((0, 0, 0) : PV (dS D).Q) = false := fun s => by simp [spair]; rfl
  rw [hsp, hsp, h0, crec_add', dotProduct_add, bool_add_false, bool_add_false, sgn4_add]
  rfl

theorem ey_bf (c : Bool) : ey (F2.ofBool c) (F2.ofBool c) = eY c := by
  cases c
  · simpa [eY] using ey_zero
  · simpa [eY] using ey_one

/-- **The expectation of a lift on the input with `|Y⟩` ancillas** is that of the lifted
operator on the input. -/
theorem trace_relO {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) {S : L → Prop} {R : PW Q} {R' : PW (Q ⊕ L)}
    (h : RelO S R R') : trace (yIn ρ * pmatO R') = trace (ρ * pmatO R) := by
  rcases R with _ | ⟨k, u, v⟩ <;> rcases R' with _ | ⟨k', U, V⟩
  · simp [pmatO]
  · exact h.elim
  · exact h.elim
  · obtain ⟨α, hU, hV, -, hph⟩ := h
    simp only at hU hV hph
    subst hU hV
    simp only [pmatO, pmat4, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [trace_yIn_pmat]
    have e : ∀ l, ey (toF (Sum.elim u α) (.inr l)) (toF (Sum.elim v α) (.inr l)) = eY (α l) :=
      fun l => ey_bf (α l)
    simp only [e]
    rw [← hph]
    have e1 : (fun q => toF (Sum.elim u α) (Sum.inl q)) = toF u := rfl
    have e2 : (fun q => toF (Sum.elim v α) (Sum.inl q)) = toF v := rfl
    rw [e1, e2]
    ring

/-- The character of the decoded record. -/
theorem chiR_dcd (D : STower.Circuit Out) (a : D.L → Bool) (r : D.L ⊕ D.L × Bool → Bool) :
    chiR a (dcd D r) = chiR (cA a fun l => a ⬝ᵥ D.frec (zAt l)) r * chiR a (D.frec (zc D)) := by
  rw [dcd, chiR_add]
  congr 1
  rw [chiR_eq_ite, chiR_eq_ite]
  congr 1
  have hr : (cA a fun l => a ⬝ᵥ D.frec (zAt l)) ⬝ᵥ r = a ⬝ᵥ (fun l => r (.inl l)) +
      (∑ l, (a ⬝ᵥ D.frec (zAt l)) * r (.inr (l, true)) : Bool) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, cA,
      Sum.elim_inl, Sum.elim_inr, Bool.true_and, Bool.false_and, bfm, bool_add_false]
  rw [hr, dotProduct_add, dotProduct_sum]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [h]
    exact (mul_one _).symm
  · rw [Bool.not_eq_true] at h
    rw [h, bmf]
    exact dotProduct_zero _

theorem sum_regroup {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B)
    (g : B → Prop) [DecidablePred g] (μ : A → ℝ) :
    ∑ x, (if g (f x) then μ x else 0) = ∑ y, if g y then ∑ x, (if f x = y then μ x else 0)
      else 0 := by
  have e : ∀ y, (if g y then ∑ x, (if f x = y then μ x else 0) else 0) =
      ∑ x, if f x = y then (if g (f x) then μ x else 0) else 0 := by
    intro y
    split_ifs with hg
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · symm
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2 <;> simp_all
  simp only [e]
  rw [Finset.sum_comm]
  simp

variable [DecidableEq Out]

/-- **The phase gate compiled with `|Y⟩` ancillas simulates `D`, faults included**: for a
circuit `D` without Hadamard gates, run on `ρ`, the compiled circuit run on `ρ ⊗ |Y⟩⟨Y|^{⊗ L}`
with the Pauli faults `G'` has the Born-rule outcome distribution of `D` on `ρ` with the Pauli
faults `gOf D G'`; the fault of a location of `D` depends only on the faults of its block. -/
theorem bornLawI_cmp (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G' : (cmp D).L → Fault) :
    bornLawI (cmp D) (yIn ρ) G' = bornLawI D ρ (gOf D G') := by
  have hh : D.had = fun _ => false := funext hH
  set μ := recDistI (cmp D) (yIn ρ) G'
  have hpush : (fun m => ∑ r, if dcd D r = m then μ r else 0) =
      recDistI D ρ (gOf D G') := by
    refine eq_of_fhat_eq fun a => ?_
    set b : D.L → Bool := fun l => a ⬝ᵥ D.frec (zAt l)
    have e1 : fhat (fun m => ∑ r, if dcd D r = m then μ r else 0) a =
        chiR a (D.frec (zc D)) * fhat μ (cA a b) := by
      simp only [fhat, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (dcd D r) (fun m _ hm => by simp [Ne.symm hm]) (by simp),
        ite_eq_left_iff.mpr fun h => absurd rfl h, chiR_dcd]
      change μ r * (chiR (cA a b) r * chiR a (D.frec (zc D))) =
        chiR a (D.frec (zc D)) * (μ r * chiR (cA a b) r)
      ring
    -- the Heisenberg simulation
    have hS := sim D.basis D.ph a b (gOf D G') G' D.prog D.nodup
      (fun x hx => by simp only [gOf, opOf_spec D hx]) (fun _ => True) (0, 0, 0) (0, 0, 0)
      ⟨fun _ => false, by funext j; rcases j with j | j <;> rfl,
        by funext j; rcases j with j | j <;> rfl, fun _ _ => rfl, by simp [eY]⟩
      (fun _ _ => trivial)
      (match_of_split _ _ _ _ _ _ D.prog fun P₁ x P₂ hP w' hw q hq => by
        obtain ⟨l, op⟩ := x
        simp only at hq
        subst hq
        have hP' := D.nodup
        rw [hP] at hP'
        rw [← bit_eq_frec D.basis D.ph a (gOf D G') hP' hw]
        simp only [b, STower.Circuit.frec, hh, hP])
    have e2 : fhat μ (cA a b) = (trace (ρ * pmatO ((dS D).heis (gOf D G') a))).re := by
      rw [fourier_recDistI]
      change (trace (yIn ρ * pmatO (sback (cβ D.basis D.ph) (fun _ => false) (fun _ => false)
        (fun _ => false) (cA a b) G' (D.prog.flatMap blk) (some (0, 0, 0))))).re = _
      rw [trace_relO ρ hS]
      change _ = (trace (ρ * pmatO (sback D.basis D.had D.ph (fun _ => false) a (gOf D G')
        D.prog (some (0, 0, 0))))).re
      rw [hh]
    rw [e1, e2, recDistI_dS, fourier_recDistI, heis_dS_zc, pmatO_addPh, phaseChar_sgn4,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, chiR_eq_ite]
    cases a ⬝ᵥ D.frec (zc D) <;> simp
  funext x
  rw [bornLawI_eq, bornLawI_eq]
  change ∑ r, (if D.readout (dcd D r) = x then μ r else 0) = _
  rw [sum_regroup (dcd D) (fun m => D.readout m = x) μ, ← hpush]

omit [DecidableEq Out] in
/-- **Faults confined to the blocks of `B` are simulated by faults at `B`.** -/
theorem gOf_eq_zero (D : STower.Circuit Out) {G' : (cmp D).L → Fault} {B : Finset (cmp D).L}
    (hG' : ∀ j, j ∉ B → G' j = 0) {l : D.L} (hl : l ∉ B.image own) : gOf D G' l = 0 := by
  have h : ∀ j, own j = l → G' j = 0 := fun j hj =>
    hG' j fun hj' => hl (Finset.mem_image.mpr ⟨j, hj', hj⟩)
  simp only [gOf, h (.inl l) rfl, h (.inr (l, false)) rfl, h (.inr (l, true)) rfl, gm_zero]

/-- **Lemma 14.5 for the phase code with the phase-gate gadget, in the Born rule, on any input**:
for a circuit `D` without Hadamard gates (preparations, measurements, `CNOT`s, waits, `S`, `S†`),
run on `ρ`, the phase-code simulation `PFT` of the compiled circuit `cmp D`, run on
`ρ ⊗ |Y⟩⟨Y|^{⊗ L}` encoded in the phase code, with every good extended rectangle carrying at most
one phase fault and no other fault, has the Born-rule outcome distribution of `D` on `ρ` with
Pauli faults confined to the locations owning a bad location. -/
theorem bornLawI_pftS (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : IsDensity ρ) {B : Finset (cmp D).L}
    {F : (PhaseInput.spft (cmp D)).L → Fault}
    (hZ : PhaseTower.GoodZ (cmp D).nodup B fun s => (F s).2)
    (hX : PhaseTower.GoodX (cmp D).nodup B fun s => (F s).1) :
    ∃ G : D.L → Fault, (∀ l, l ∉ B.image own → G l = 0) ∧
      bornLawI D ρ G = bornLawI (PhaseInput.spft (cmp D)) (PhaseInput.encIn (cmp D) (yIn ρ)) F := by
  obtain ⟨G', hG', h⟩ := PhaseInput.bornLawI_pft (cmp D) (isCSS_cmp D) (isDensity_yIn hρ) hZ hX
  exact ⟨gOf D G', fun l hl => gOf_eq_zero D hG' hl, (bornLawI_cmp D hH ρ G').symm.trans h⟩

/-- **Without faults the phase-code simulation of the compiled circuit has the ideal outcome
distribution of `D`.** -/
theorem bornLawI_pftS_zero (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : IsDensity ρ) :
    bornLawI (PhaseInput.spft (cmp D)) (PhaseInput.encIn (cmp D) (yIn ρ)) 0 = bornLawI D ρ 0 := by
  obtain ⟨G, hG, h⟩ := bornLawI_pftS D hH hρ (B := ∅) (F := 0)
    (fun _ _ _ _ _ _ h₁ _ => absurd rfl h₁) (fun _ _ _ _ => rfl)
  have : G = 0 := funext fun l => hG l (by simp)
  rw [← h, this]

end Main

end PhaseS
