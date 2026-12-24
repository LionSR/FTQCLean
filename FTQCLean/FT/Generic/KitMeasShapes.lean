/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitMeasProgram
import FTQCLean.FT.Generic.KitSteaneInj
import FTQCLean.FT.MFGeneral.MeasSeq
import FTQCLean.FT.MFGeneral.StabGates

/-!
# The gadgets of the qubit alphabet from gadgets with measurements (Sections 10.2, 13.3)

A kit `MeasKit` has gadgets for the logical locations `MLoc`: the Clifford generators, the Pauli
operators, the measurement of `Z`, and the preparations. The locations of the qubit alphabet of
the Steane kit are sequences of one or two of them:

* the preparation of `|0⟩` and that of the magic state start with a measurement, whose outcome
  is the outcome of the location;
* the measurement of `X` is a Hadamard gate and a measurement of `Z`;
* the phase gate `diag(1, i^c)` is `S` and `Z`, controlled by the binary digits of `c`.

## Main definitions

* `KitMeas.par`: the parameters of a location as two bits.
* `KitMeas.shP K σ`: the program of the gadget of the shape `σ`; `KitMeas.lab`: its outcome.

## Main statements

* `KitMeas.shP_sim`: the GPP and the GCP of the gadgets of the shapes.
* `KitMeas.shP_fits`, `length_shP_le`, `two_le_length_shP`: the programs are well formed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.10, 10.11; Sections 10.2, 12.2, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace KitMeas

open HilbertStrip MemEC SteaneKit SteaneCh Kit Wire KitCode

/-! ### Products of the operators of two locations -/

section Ops

/-- A measurement followed by a preparation. -/
theorem ketbra_mul_single (ψ : F2 → ℂ) (x b : F2) :
    MLoc.ketbra ψ x * Matrix.single b b 1 = (if x = b then (1 : ℂ) else 0) • MLoc.ketbra ψ b := by
  ext y z
  rw [Matrix.mul_apply, sum_eq_single b
    (fun w _ hw => by rw [Matrix.single_apply_of_row_ne hw.symm, mul_zero])
    fun h => absurd (mem_univ _) h]
  by_cases hz : b = z
  · subst hz
    by_cases hx : x = b
    · subst hx
      simp [MLoc.ketbra]
    · simp [MLoc.ketbra, hx, Ne.symm hx]
  · simp [MLoc.ketbra, hz, Ne.symm hz]

/-- A Hadamard gate followed by a measurement of `Z` is a measurement of `X`. -/
theorem single_mul_hadM (b : F2) : Matrix.single b b 1 * hadM = hX b := by
  ext y z
  rw [Matrix.mul_apply, sum_eq_single b
    (fun w _ hw => by rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h => hw h.2.symm, zero_mul])
    fun h => absurd (mem_univ _) h]
  by_cases hy : y = b
  · subst hy
    simp [hX, hadM]
  · simp [hX, Matrix.single_apply_of_row_ne (Ne.symm hy), hy]

/-- The binary digits of the exponent of a phase gate. -/
theorem phaseM_digits (c : ZMod 4) :
    Wire.phaseM (if ((c.val / 2 : ℕ) : F2) = 1 then 2 else 0) *
      Wire.phaseM (if ((c.val % 2 : ℕ) : F2) = 1 then 1 else 0) = MemEC.phaseM c := by
  rw [phaseM_eq]
  unfold Wire.phaseM
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : x = 1
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← pow_add]
    refine congrArg _ ?_
    revert c
    decide
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, one_mul]

end Ops

variable {u : Prop}

/-- A location of the qubit alphabet has at least one qubit. -/
theorem ar_pos (σ : SSh u) : 0 < σ.ar := by cases σ <;> exact Nat.succ_pos _

/-- A location of the qubit alphabet has at most two qubits. -/
theorem ar_le_two (σ : SSh u) : σ.ar ≤ 2 := by cases σ <;> simp [SSh.ar]

/-- **The parameters of a shape** as two bits: the exponents of a Pauli operator, the binary
digits of the exponent of a phase gate. -/
def par : ∀ σ : SSh u, σ.P → Fin 2 → F2
  | .pauli, p => ![(show F2 × F2 from p).1, (show F2 × F2 from p).2]
  | .phase, j => ![((show ZMod 4 from j).val % 2 : ℕ), ((show ZMod 4 from j).val / 2 : ℕ)]
  | _, _ => 0

variable {t : ℕ} (K : MeasKit t)

/-- **The gadget of a shape** (Gottesman, Sections 10.2, 12.2, 13.3), as one or two gadgets with
measurements. -/
def shP : ∀ σ : SSh u, List (MLoc (Fin σ.ar × K.A) (Fin 2))
  | .prep => MLoc.seq (K.prog (.meas (0 : Fin 1))) (K.prog (.prep0 (0 : Fin 1)))
  | .had => K.prog (.had (0 : Fin 1))
  | .cx => K.prog (.cnot (0 : Fin 2) (1 : Fin 2))
  | .measZ => K.prog (.meas (0 : Fin 1))
  | .measX => MLoc.seq (K.prog (.had (0 : Fin 1))) (K.prog (.meas (0 : Fin 1)))
  | .pauli => K.prog (.pauli (0 : Fin 1) (fun _ θ => θ 0) fun _ θ => θ 1)
  | .phase => MLoc.seq (K.prog (.cphase 0 (0 : Fin 1) 1)) (K.prog (.cphase 1 (0 : Fin 1) 2))
  | .inj _ => MLoc.seq (K.prog (.meas (0 : Fin 1))) (K.prog (.prepT (0 : Fin 1)))

/-- **The outcome of the gadget of a shape**: a preparation has the outcome of the measurement
before it. -/
def lab : ∀ σ : SSh u, (ℕ → F2) → σ.O
  | .prep, r => K.out (MLoc.cut (K.prog (B := Fin 1) (Bc := Fin 2) (.meas 0)).length r)
  | .had, _ => ()
  | .cx, _ => ()
  | .measZ, r => K.out r
  | .measX, r => K.out fun i => r ((K.prog (B := Fin 1) (Bc := Fin 2) (.had 0)).length + i)
  | .pauli, _ => ()
  | .phase, _ => ()
  | .inj _, r => K.out (MLoc.cut (K.prog (B := Fin 1) (Bc := Fin 2) (.meas 0)).length r)

/-! ### The programs are well formed -/

/-- The gadget of a location other than the preparation of a magic state. -/
theorem fits_prog {B Bc : Type} {k : MLoc B Bc} (hk : k.Ok) (h : ∀ b, k ≠ .prepT b) :
    Fits u (K.prog k) := fun m hm =>
  ⟨K.prog_ok k hk m hm, fun a ha => absurd (ha ▸ hm) (K.prog_prepT k h a)⟩

/-- One program after another. -/
theorem Fits.seq {A Bc : Type} {P Q : List (MLoc A Bc)} (hP : Fits u P) (hQ : Fits u Q) :
    Fits u (MLoc.seq P Q) := hP.append fun k hk => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
  exact ⟨MLoc.ok_shift (hQ m hm).1, fun a ha => (hQ m hm).2 a (MLoc.shift_eq_prepT ha)⟩

/-- **The gadgets are programs over the alphabet.** -/
theorem shP_fits : ∀ σ : SSh u, Fits u (shP K σ)
  | .prep => (fits_prog K (by trivial) (by rintro _ ⟨⟩)).seq
      (fits_prog K (by trivial) (by rintro _ ⟨⟩))
  | .had => fits_prog K (by trivial) (by rintro _ ⟨⟩)
  | .cx => fits_prog K (by change (0 : Fin 2) ≠ 1; decide) (by rintro _ ⟨⟩)
  | .measZ => fits_prog K (by trivial) (by rintro _ ⟨⟩)
  | .measX => (fits_prog K (by trivial) (by rintro _ ⟨⟩)).seq
      (fits_prog K (by trivial) (by rintro _ ⟨⟩))
  | .pauli => fits_prog K (by trivial) (by rintro _ ⟨⟩)
  | .phase => (fits_prog K (by trivial) (by rintro _ ⟨⟩)).seq
      (fits_prog K (by trivial) (by rintro _ ⟨⟩))
  | .inj h => (fits_prog K (by trivial) (by rintro _ ⟨⟩)).seq
      fun m hm =>
      ⟨K.prog_ok _ (by trivial) m hm, fun _ _ => h⟩

/-- The gadget of a shape has at most twice as many locations as a gadget of the kit may
have. -/
theorem length_shP_le (σ : SSh u) : (shP K σ).length ≤ 2 * K.L := by
  have h := fun {B Bc : Type} (k : MLoc B Bc) => K.prog_length k
  cases σ <;> simp only [shP, MLoc.length_seq]
  case prep => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case measX => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case phase => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case inj => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  all_goals exact (h _).trans (by omega)

/-- The gadget of a shape has at least two locations if those of the kit do. -/
theorem two_le_length_shP
    (h : ∀ {B Bc : Type} (k : MLoc B Bc), k.Ok → (∀ b, k ≠ .idle b) → 2 ≤ (K.prog k).length)
    (σ : SSh u) : 2 ≤ (shP K σ).length := by
  cases σ <;> simp only [shP, MLoc.length_seq]
  case prep => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case measX => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case phase => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case inj => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case cx => exact h _ (by change (0 : Fin 2) ≠ 1; decide) (by rintro _ ⟨⟩)
  all_goals exact h _ (by trivial) (by rintro _ ⟨⟩)

/-! ### The magic states -/

/-- One program after another prepares the magic states of the two. -/
theorem prepT_mem_seq {A Bc : Type} {P Q : List (MLoc A Bc)} {a : A}
    (h : MLoc.prepT a ∈ MLoc.seq P Q) : .prepT a ∈ P ∨ .prepT a ∈ Q := by
  refine (List.mem_append.1 h).imp_right fun h => ?_
  obtain ⟨m, hm, he⟩ := List.mem_map.1 h
  exact MLoc.shift_eq_prepT he ▸ hm

/-- The gadgets of the shapes other than the injection prepare no magic state. -/
theorem prepT_notMem_shP (σ : SSh u) (hσ : isInj σ = false) (a : Fin σ.ar × K.A) :
    .prepT a ∉ shP K σ := by
  have h := fun {B Bc : Type} (k : MLoc B Bc) (hk : ∀ b, k ≠ .prepT b) a => K.prog_prepT k hk a
  intro ha
  cases σ with
  | prep => exact (prepT_mem_seq ha).elim (h _ (by rintro _ ⟨⟩) _) (h _ (by rintro _ ⟨⟩) _)
  | measX => exact (prepT_mem_seq ha).elim (h _ (by rintro _ ⟨⟩) _) (h _ (by rintro _ ⟨⟩) _)
  | phase => exact (prepT_mem_seq ha).elim (h _ (by rintro _ ⟨⟩) _) (h _ (by rintro _ ⟨⟩) _)
  | inj _ => cases hσ
  | had => exact h _ (by rintro _ ⟨⟩) _ ha
  | cx => exact h _ (by rintro _ ⟨⟩) _ ha
  | measZ => exact h _ (by rintro _ ⟨⟩) _ ha
  | pauli => exact h _ (by rintro _ ⟨⟩) _ ha

/-- **A gadget prepares at most one magic state** (Gottesman, Section 13.3). -/
theorem shP_unique (σ : SSh u) {i j : ℕ} {a b : Fin σ.ar × K.A}
    (hi : (shP K σ)[i]? = some (.prepT a)) (hj : (shP K σ)[j]? = some (.prepT b)) : i = j := by
  cases hσ : isInj σ
  · exact absurd (List.mem_of_getElem? hi) (prepT_notMem_shP K σ hσ a)
  cases σ with
  | inj h =>
    have key : ∀ {i : ℕ} {a : Fin 1 × K.A}, (MLoc.seq (K.prog (.meas (0 : Fin 1)))
        (K.prog (Bc := Fin 2) (.prepT (0 : Fin 1))))[i]? = some (.prepT a) →
        ∃ l, i = (K.prog (Bc := Fin 2) (.meas (0 : Fin 1))).length + l ∧
          (K.prog (Bc := Fin 2) (.prepT (0 : Fin 1)))[l]? = some (.prepT a) := by
      intro i a hi
      rw [MLoc.seq] at hi
      rcases lt_or_ge i (K.prog (Bc := Fin 2) (.meas (0 : Fin 1))).length with hl | hl
      · rw [List.getElem?_append_left hl] at hi
        exact absurd (List.mem_of_getElem? hi) (K.prog_prepT _ (by rintro _ ⟨⟩) a)
      · rw [List.getElem?_append_right hl, List.getElem?_map] at hi
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 hi
        exact ⟨_, (Nat.add_sub_cancel' hl).symm, MLoc.shift_eq_prepT he ▸ hm⟩
    obtain ⟨l, rfl, hl⟩ := key hi
    obtain ⟨l', rfl, hl'⟩ := key hj
    rw [K.prog_unique 0 l l' _ _ hl hl']
  | _ => cases hσ

/-! ### The GPP and the GCP -/

/-- **The GPP and the GCP of the gadgets of the shapes** (Gottesman, Definitions 10.10, 10.11):
with `s` faults and input filters `r`, `∑ r + s ≤ t`, a run of the gadget applies the Kraus
operator of its outcome to the encoded states and its outputs pass the filter `∑ r + s`. The
gadget of the magic state is correct without faults. -/
theorem shP_sim (σ : SSh u) (p : σ.P) (r : Fin σ.ar → ℕ) (s : ℕ) (hT : isInj σ = true → s = 0)
    (hs : ∑ b, r b + s ≤ t) (ρ : Fin σ.ar → K.Rq) (hρ : ∀ b, K.pass (r b) (ρ b)) (r' : ℕ → F2)
    (M : Matrix (Fin σ.ar × K.A → F2) (Fin σ.ar × K.A → F2) ℂ)
    (h : MRun (par σ p) 0 (shP K σ) s 0 r' M) :
    M * encCol K.code ρ ∈
      outs K.code K.pass (fun _ => ∑ b, r b + s) {SSh.gate σ p (lab K σ r')} := by
  have hw : ∀ k : MLoc (Fin 1) (Fin 2), k.wires = univ := fun k => by
    refine eq_univ_of_forall fun x => ?_
    rw [Subsingleton.elim x 0]
    cases k <;> simp [MLoc.wires, Subsingleton.elim _ (0 : Fin 1)]
  have h1 : ∀ e : Matrix F2 F2 ℂ, BlockCode.place1 (0 : Fin 1) e = on1 0 e := fun e =>
    (MFGad.on1_eq_place1 0 e).symm
  have hw' : (MLoc.cnot (0 : Fin 2) 1 : MLoc (Fin 2) (Fin 2)).wires = univ := by
    ext x
    fin_cases x <;> simp [MLoc.wires]
  cases σ with
  | prep =>
    refine outs_le_of_smul K.code ?_ (K.sim_seq (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h)
    rintro _ ⟨_, ⟨r₂, ⟨-, x, rfl⟩, -⟩, _, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, rfl⟩
    have hb₁ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨if x = b then 1 else 0, _, rfl, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ket0bra_eq, ← h1, hb₁]
    rfl
  | had =>
    refine outs_le_of_smul K.code ?_ (K.sim _ (by trivial) (by rintro _ ⟨⟩) (hw _) _ r s
      (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h)
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    exact ⟨1, _, rfl, ((one_smul ℂ _).trans (h1 _)).symm⟩
  | cx =>
    refine outs_le_of_smul K.code ?_ (K.sim _ (by change (0 : Fin 2) ≠ 1; decide)
      (by rintro _ ⟨⟩) hw' _ r s (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h)
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    exact ⟨1, _, rfl, (one_smul ℂ _).symm⟩
  | measZ =>
    refine outs_le_of_smul K.code ?_ (K.sim _ (by trivial) (by rintro _ ⟨⟩) (hw _) _ r s
      (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h)
    rintro _ ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩
    obtain rfl : b = _ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨1, _, rfl, ?_⟩
    rw [one_smul, ← hZ_eq, ← h1]
    rfl
  | measX =>
    refine outs_le_of_smul K.code ?_ (K.sim_seq (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h)
    rintro _ ⟨_, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, _, ⟨r₂, ⟨-, rfl⟩, -⟩, rfl⟩
    obtain rfl : b = _ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨1, _, rfl, ?_⟩
    rw [one_smul, WRun.on1_mul, single_mul_hadM, ← h1]
    rfl
  | pauli =>
    refine outs_le_of_smul K.code ?_ (K.sim _ (by trivial) (by rintro _ ⟨⟩) (hw _) _ r s
      (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h)
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    refine ⟨1, _, rfl, ?_⟩
    rw [one_smul, ← pauliM_eq, ← h1]
    rfl
  | phase =>
    refine outs_le_of_smul K.code ?_ (K.sim_seq (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h)
    rintro _ ⟨_, ⟨_, ⟨-, rfl⟩, -⟩, _, ⟨_, ⟨-, rfl⟩, -⟩, rfl⟩
    refine ⟨1, _, rfl, ?_⟩
    rw [one_smul, WRun.on1_mul]
    exact (congrArg (on1 0) (phaseM_digits p)).trans (h1 _).symm
  | inj _ =>
    refine outs_le_of_smul K.code ?_ (K.sim_seq (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
      (fun _ => hT rfl) hs hρ h)
    rintro _ ⟨_, ⟨r₂, ⟨-, x, rfl⟩, -⟩, _, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, rfl⟩
    have hb₁ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨if x = b then 1 else 0, _, rfl, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ketAbra_eq, ← h1, hb₁]
    rfl

end KitMeas

end HilbertMB
