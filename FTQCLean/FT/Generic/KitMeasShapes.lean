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

Gadgets are given for the logical locations `MLoc` on the logical qubits `Q` of some blocks: the
Clifford generators, the Pauli operators, the measurement of `Z`, and the preparations. The
locations of the qubit alphabet of the Steane kit, placed on logical qubits `e`, are sequences of
one or two of them:

* the preparation of `|0⟩` and that of the magic state start with a measurement, whose outcome
  is the outcome of the location;
* the measurement of `X` is a Hadamard gate and a measurement of `Z`;
* the phase gate `diag(1, i^c)` is `S` and `Z`, controlled by the binary digits of `c`.

## Main definitions

* `KitMeas.par`: the parameters of a location as two bits.
* `KitMeas.shQ prog σ e`: the program of the gadget of the shape `σ` on the logical qubits `e`;
  `KitMeas.labQ`: its outcome.
* `KitMeas.shP K σ`, `KitMeas.lab`: the program and the outcome for a kit `MeasKit`, which has one
  logical qubit in a block.

## Main statements

* `KitMeas.shQ_sim`, `shP_sim`: the GPP and the GCP of the gadgets of the shapes.
* `KitMeas.shQ_fits`, `length_shQ_le`, `two_le_length_shQ`, `shP_fits`, `length_shP_le`,
  `two_le_length_shP`: the programs are well formed.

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

/-- Without the magic state no shape is an injection. -/
theorem isInj_eq_false (hu : ¬u) (σ : SSh u) : isInj σ = false := by
  cases σ with
  | inj h => exact absurd h hu
  | _ => rfl

/-- **The parameters of a shape** as two bits: the exponents of a Pauli operator, the binary
digits of the exponent of a phase gate. -/
def par : ∀ σ : SSh u, σ.P → Fin 2 → F2
  | .pauli, p => ![(show F2 × F2 from p).1, (show F2 × F2 from p).2]
  | .phase, j => ![((show ZMod 4 from j).val % 2 : ℕ), ((show ZMod 4 from j).val / 2 : ℕ)]
  | _, _ => 0

/-! ### The gadgets on given logical qubits -/

section Placed

variable {Q V : Type} (prog : MLoc Q (Fin 2) → List (MLoc V (Fin 2))) (out : Q → (ℕ → F2) → F2)

/-- **The gadget of a shape on the logical qubits `e`** (Gottesman, Sections 10.2, 12.2, 13.3), as
one or two of the gadgets `prog`. -/
def shQ : ∀ σ : SSh u, (Fin σ.ar → Q) → List (MLoc V (Fin 2))
  | .prep, e => MLoc.seq (prog (.meas (e (0 : Fin 1)))) (prog (.prep0 (e (0 : Fin 1))))
  | .had, e => prog (.had (e (0 : Fin 1)))
  | .cx, e => prog (.cnot (e (0 : Fin 2)) (e (1 : Fin 2)))
  | .measZ, e => prog (.meas (e (0 : Fin 1)))
  | .measX, e => MLoc.seq (prog (.had (e (0 : Fin 1)))) (prog (.meas (e (0 : Fin 1))))
  | .pauli, e => prog (.pauli (e (0 : Fin 1)) (fun _ θ => θ 0) fun _ θ => θ 1)
  | .phase, e =>
    MLoc.seq (prog (.cphase 0 (e (0 : Fin 1)) 1)) (prog (.cphase 1 (e (0 : Fin 1)) 2))
  | .inj _, e => MLoc.seq (prog (.meas (e (0 : Fin 1)))) (prog (.prepT (e (0 : Fin 1))))

/-- **The outcome of the gadget of a shape**: a preparation has the outcome of the measurement
before it. -/
def labQ : ∀ σ : SSh u, (Fin σ.ar → Q) → (ℕ → F2) → σ.O
  | .prep, e, r => out (e (0 : Fin 1)) (MLoc.cut (prog (.meas (e (0 : Fin 1)))).length r)
  | .had, _, _ => ()
  | .cx, _, _ => ()
  | .measZ, e, r => out (e (0 : Fin 1)) r
  | .measX, e, r => out (e (0 : Fin 1)) fun i => r ((prog (.had (e (0 : Fin 1)))).length + i)
  | .pauli, _, _ => ()
  | .phase, _, _ => ()
  | .inj _, e, r => out (e (0 : Fin 1)) (MLoc.cut (prog (.meas (e (0 : Fin 1)))).length r)

/-! ### The programs are well formed -/

/-- One program after another. -/
theorem Fits.seq {A Bc : Type} {P Q : List (MLoc A Bc)} (hP : Fits u P) (hQ : Fits u Q) :
    Fits u (MLoc.seq P Q) := hP.append fun k hk => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
  exact ⟨MLoc.ok_shift (hQ m hm).1, fun a ha => (hQ m hm).2 a (MLoc.shift_eq_prepT ha)⟩

variable {prog}

/-- **The gadgets are programs over the alphabet**, if those of the locations are well formed and
only that of a magic state prepares a magic state. -/
theorem shQ_fits (hok : ∀ k, k.Ok → ∀ m ∈ prog k, m.Ok)
    (hT : ∀ k, (∀ b, k ≠ .prepT b) → ∀ a, .prepT a ∉ prog k) :
    ∀ (σ : SSh u) (e : Fin σ.ar ↪ Q), Fits u (shQ prog σ e) := by
  have h : ∀ k : MLoc Q (Fin 2), k.Ok → (∀ b, k ≠ .prepT b) → Fits u (prog k) :=
    fun k hk h m hm => ⟨hok k hk m hm, fun a ha => absurd (ha ▸ hm) (hT k h a)⟩
  rintro (_ | _ | _ | _ | _ | _ | _ | hu) e
  · exact (h _ (by trivial) (by rintro _ ⟨⟩)).seq (h _ (by trivial) (by rintro _ ⟨⟩))
  · exact h _ (by trivial) (by rintro _ ⟨⟩)
  · exact h _ (fun h => absurd (e.injective h) (show (0 : Fin 2) ≠ 1 by decide))
      (by rintro _ ⟨⟩)
  · exact h _ (by trivial) (by rintro _ ⟨⟩)
  · exact (h _ (by trivial) (by rintro _ ⟨⟩)).seq (h _ (by trivial) (by rintro _ ⟨⟩))
  · exact h _ (by trivial) (by rintro _ ⟨⟩)
  · exact (h _ (by trivial) (by rintro _ ⟨⟩)).seq (h _ (by trivial) (by rintro _ ⟨⟩))
  · exact (h _ (by trivial) (by rintro _ ⟨⟩)).seq
      fun m hm => ⟨hok _ (by trivial) m hm, fun _ _ => hu⟩

/-- The gadget of a shape has at most twice as many locations as the gadget of a location may
have. -/
theorem length_shQ_le {L : ℕ} (h : ∀ k, (prog k).length ≤ L) (σ : SSh u) (e : Fin σ.ar → Q) :
    (shQ prog σ e).length ≤ 2 * L := by
  cases σ <;> simp only [shQ, MLoc.length_seq]
  case prep => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case measX => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case phase => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  case inj => exact (Nat.add_le_add (h _) (h _)).trans (by omega)
  all_goals exact (h _).trans (by omega)

/-- The gadget of a shape has at least two locations if those of the locations do. -/
theorem two_le_length_shQ (h : ∀ k : MLoc Q (Fin 2), k.Ok → (∀ b, k ≠ .idle b) →
    2 ≤ (prog k).length) (σ : SSh u) (e : Fin σ.ar ↪ Q) : 2 ≤ (shQ prog σ e).length := by
  cases σ <;> simp only [shQ, MLoc.length_seq]
  case prep => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case measX => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case phase => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case inj => exact (h _ (by trivial) (by rintro _ ⟨⟩)).trans (Nat.le_add_right _ _)
  case cx =>
    exact h _ (fun h => absurd (e.injective h) (show (0 : Fin 2) ≠ 1 by decide))
      (by rintro _ ⟨⟩)
  all_goals exact h _ (by trivial) (by rintro _ ⟨⟩)

/-! ### The magic states -/

/-- One program after another prepares the magic states of the two. -/
theorem prepT_mem_seq {A Bc : Type} {P Q : List (MLoc A Bc)} {a : A}
    (h : MLoc.prepT a ∈ MLoc.seq P Q) : .prepT a ∈ P ∨ .prepT a ∈ Q := by
  refine (List.mem_append.1 h).imp_right fun h => ?_
  obtain ⟨m, hm, he⟩ := List.mem_map.1 h
  exact MLoc.shift_eq_prepT he ▸ hm

/-- The gadgets of the shapes other than the injection prepare no magic state. -/
theorem prepT_notMem_shQ (h : ∀ k, (∀ b, k ≠ .prepT b) → ∀ a, .prepT a ∉ prog k) (σ : SSh u)
    (hσ : isInj σ = false) (e : Fin σ.ar → Q) (a : V) : .prepT a ∉ shQ prog σ e := by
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
theorem shQ_unique (h : ∀ k, (∀ b, k ≠ .prepT b) → ∀ a, .prepT a ∉ prog k)
    (h1 : ∀ (b : Q) (i j : ℕ) (a a' : V), (prog (.prepT b))[i]? = some (.prepT a) →
      (prog (.prepT b))[j]? = some (.prepT a') → i = j) (σ : SSh u) (e : Fin σ.ar → Q) {i j : ℕ}
    {a b : V} (hi : (shQ prog σ e)[i]? = some (.prepT a))
    (hj : (shQ prog σ e)[j]? = some (.prepT b)) : i = j := by
  cases hσ : isInj σ
  · exact absurd (List.mem_of_getElem? hi) (prepT_notMem_shQ h σ hσ e a)
  cases σ with
  | inj hu =>
    have key : ∀ {i : ℕ} {a : V}, (MLoc.seq (prog (.meas (e (0 : Fin 1))))
        (prog (.prepT (e (0 : Fin 1)))))[i]? = some (.prepT a) →
        ∃ l, i = (prog (.meas (e (0 : Fin 1)))).length + l ∧
          (prog (.prepT (e (0 : Fin 1))))[l]? = some (.prepT a) := by
      intro i a hi
      rw [MLoc.seq] at hi
      rcases lt_or_ge i (prog (.meas (e (0 : Fin 1)))).length with hl | hl
      · rw [List.getElem?_append_left hl] at hi
        exact absurd (List.mem_of_getElem? hi) (h _ (by rintro _ ⟨⟩) a)
      · rw [List.getElem?_append_right hl, List.getElem?_map] at hi
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 hi
        exact ⟨_, (Nat.add_sub_cancel' hl).symm, MLoc.shift_eq_prepT he ▸ hm⟩
    obtain ⟨l, rfl, hl⟩ := key hi
    obtain ⟨l', rfl, hl'⟩ := key hj
    rw [h1 _ l l' _ _ hl hl']
  | _ => cases hσ

end Placed

/-! ### The GPP and the GCP -/

section Sim

variable {A Lb Rq B Q : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb]
  [Fintype Rq] [DecidableEq Rq] [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]
  {C : Type} [DecidableEq C] {p' : A → C}
  {Cq : BlockCode (A → F2) Lb Rq} {pass : ℕ → Rq → Prop} {c : (B → Lb) ≃ (Q → F2)} {π : Q → B}
  {t : ℕ} {prog : MLoc Q (Fin 2) → List (MLoc (B × A) (Fin 2))} {out : Q → (ℕ → F2) → F2}

/-- An operator on the only qubit of a shape, placed on the logical qubit `e 0`. -/
theorem lift_place1_zero (e : Fin 1 ↪ Q) (U : Matrix F2 F2 ℂ) :
    lift e (BlockCode.place1 (0 : Fin 1) U) = on1 (e 0) U :=
  (liftI_place1 e.injective 0 U).trans (MFGad.on1_eq_place1 _ U).symm

/-- **The GPP and the GCP of the gadgets of the shapes** (Gottesman, Definitions 10.10, 10.11):
with `s` faults and input filters `r`, `∑ r + s ≤ t`, a run of the gadget of a shape on the
logical qubits `e`, which are in all the blocks, applies the Kraus operator of its outcome to the
encoded states and its outputs pass the filter `∑ r + s`. The gadget of the magic state is correct
without faults. A fault acts on the registers `p'` of the qubits of its location. -/
theorem shQ_sim (H : ProgSim Cq p' pass c π t prog out) (σ : SSh u) (e : Fin σ.ar ↪ Q)
    (he : ∀ b, ∃ i, π (e i) = b) (p : σ.P) (r : B → ℕ) (s : ℕ) (hT : isInj σ = true → s = 0)
    (hs : ∑ b, r b + s ≤ t) (ρ : B → Rq) (hρ : ∀ b, pass (r b) (ρ b)) (r' : ℕ → F2)
    (M : Matrix (B × A → F2) (B × A → F2) ℂ)
    (h : MRun (Prod.map id p') (par σ p) 0 (shQ prog σ e) s 0 r' M) :
    M * encCol Cq ρ ∈ outs Cq pass (fun _ => ∑ b, r b + s)
      {(lift e (SSh.gate σ p (labQ prog out σ e r'))).submatrix c c} := by
  have h1 : ∀ (e : Fin 1 ↪ Q), (∀ b, ∃ i, π (e i) = b) → ∀ b, b = π (e 0) := fun e he b => by
    obtain ⟨i, rfl⟩ := he b
    rw [Subsingleton.elim i 0]
  have hw : ∀ (e : Fin 1 ↪ Q), (∀ b, ∃ i, π (e i) = b) → ∀ k : MLoc Q (Fin 2), e 0 ∈ k.wires →
      ∀ b, ∃ q ∈ k.wires, π q = b := fun e he k hk b => ⟨_, hk, (h1 e he b).symm⟩
  cases σ with
  | prep =>
    refine outs_image_le ?_ (H.seq _ (h1 e he) (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) ⟨_, mem_singleton_self _⟩ ⟨_, mem_singleton_self _⟩
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h (v₂ := 0) (by rintro _ ⟨⟩; rfl) (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨r₂, ⟨-, x, rfl⟩, -⟩, _, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, rfl⟩
    have hb₁ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨if x = b then 1 else 0, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ket0bra_eq, hb₁]
    exact congrArg _ (lift_place1_zero e _).symm
  | had =>
    refine outs_image_le ?_ (H _ (by trivial) (by rintro _ ⟨⟩) (hw e he _ (mem_singleton_self _))
      _ r s (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h 0 (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    exact ⟨1, ((one_smul ℂ _).trans (lift_place1_zero e _)).symm⟩
  | cx =>
    have h2 : ∀ b, ∃ q ∈ (MLoc.cnot (e (0 : Fin 2)) (e (1 : Fin 2)) : MLoc Q (Fin 2)).wires,
        π q = b := fun b => by
      obtain ⟨i, rfl⟩ := he b
      refine ⟨_, ?_, rfl⟩
      change e i ∈ ({e (0 : Fin 2), e (1 : Fin 2)} : Finset Q)
      have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hi i with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    have h3 : e (0 : Fin 2) ≠ e (1 : Fin 2) := fun h =>
      absurd (e.injective h) (show (0 : Fin 2) ≠ 1 by decide)
    refine outs_image_le ?_ (H (.cnot (e (0 : Fin 2)) (e (1 : Fin 2))) h3 (by rintro _ ⟨⟩) h2 _ r s
      (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h 0 (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    exact ⟨1, ((one_smul ℂ _).trans
      (liftI_cxQ (ι := (e : Fin 2 → Q)) e.injective (0 : Fin 2) (1 : Fin 2))).symm⟩
  | measZ =>
    refine outs_image_le ?_ (H _ (by trivial) (by rintro _ ⟨⟩) (hw e he _ (mem_singleton_self _))
      _ r s (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h (out (e (0 : Fin 1)) r') (by rintro _ ⟨⟩; rfl))
    rintro _ ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩
    obtain rfl : b = _ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨1, ?_⟩
    rw [one_smul, ← hZ_eq]
    exact (lift_place1_zero e _).symm
  | measX =>
    refine outs_image_le ?_ (H.seq _ (h1 e he) (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) ⟨_, mem_singleton_self _⟩ ⟨_, mem_singleton_self _⟩
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h (v₁ := 0) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩; rfl))
    rintro _ ⟨_, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, _, ⟨r₂, ⟨-, rfl⟩, -⟩, rfl⟩
    obtain rfl : b = _ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨1, ?_⟩
    rw [one_smul, WRun.on1_mul, single_mul_hadM]
    exact (lift_place1_zero e _).symm
  | pauli =>
    refine outs_image_le ?_ (H _ (by trivial) (by rintro _ ⟨⟩) (hw e he _ (mem_singleton_self _))
      _ r s (by rintro ⟨_, ⟨⟩⟩) hs ρ hρ r' M h 0 (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨-, rfl⟩, -⟩
    refine ⟨1, ?_⟩
    rw [one_smul, ← pauliM_eq]
    exact (lift_place1_zero e _).symm
  | phase =>
    refine outs_image_le ?_ (H.seq _ (h1 e he) (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) ⟨_, mem_singleton_self _⟩ ⟨_, mem_singleton_self _⟩
      (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)) hs hρ h (v₁ := 0) (v₂ := 0) (by rintro _ ⟨⟩)
      (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨_, ⟨-, rfl⟩, -⟩, _, ⟨_, ⟨-, rfl⟩, -⟩, rfl⟩
    refine ⟨1, ?_⟩
    rw [one_smul, WRun.on1_mul]
    exact (congrArg (on1 (e (0 : Fin 1))) (phaseM_digits p)).trans (lift_place1_zero e _).symm
  | inj _ =>
    refine outs_image_le ?_ (H.seq _ (h1 e he) (by trivial) (by trivial)
      (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) ⟨_, mem_singleton_self _⟩ ⟨_, mem_singleton_self _⟩
      (fun _ => hT rfl) hs hρ h (v₂ := 0) (by rintro _ ⟨⟩; rfl) (by rintro _ ⟨⟩))
    rintro _ ⟨_, ⟨r₂, ⟨-, x, rfl⟩, -⟩, _, ⟨r₁, ⟨b, hb, rfl⟩, hb'⟩, rfl⟩
    have hb₁ := (by rw [hb, Function.update_self] : r₁ 0 = b).symm.trans (hb' rfl)
    refine ⟨if x = b then 1 else 0, ?_⟩
    rw [WRun.on1_mul, ketbra_mul_single, ← StabKit.smul_on1, ← ketAbra_eq, hb₁]
    exact congrArg _ (lift_place1_zero e _).symm

end Sim

/-! ### The gadgets of a kit with one logical qubit in a block -/

variable {t : ℕ} (K : MeasKit t)

/-- **The gadget of a shape** of a kit with measurements, on one or two blocks. -/
def shP (σ : SSh u) : List (MLoc (Fin σ.ar × K.A) (Fin 2)) := shQ K.prog σ id

/-- **The outcome of the gadget of a shape.** -/
def lab (σ : SSh u) : (ℕ → F2) → σ.O := labQ (K.prog (Bc := Fin 2)) (fun _ => K.out) σ id

/-- **The gadgets are programs over the alphabet.** -/
theorem shP_fits (σ : SSh u) : Fits u (shP K σ) :=
  shQ_fits K.prog_ok K.prog_prepT σ (Function.Embedding.refl _)

/-- The gadget of a shape has at most twice as many locations as a gadget of the kit may
have. -/
theorem length_shP_le (σ : SSh u) : (shP K σ).length ≤ 2 * K.L :=
  length_shQ_le K.prog_length σ _

/-- The gadget of a shape has at least two locations if those of the kit do. -/
theorem two_le_length_shP
    (h : ∀ {B Bc : Type} (k : MLoc B Bc), k.Ok → (∀ b, k ≠ .idle b) → 2 ≤ (K.prog k).length)
    (σ : SSh u) : 2 ≤ (shP K σ).length :=
  two_le_length_shQ h σ (Function.Embedding.refl _)

/-- The gadgets of the shapes other than the injection prepare no magic state. -/
theorem prepT_notMem_shP (σ : SSh u) (hσ : isInj σ = false) (a : Fin σ.ar × K.A) :
    .prepT a ∉ shP K σ := prepT_notMem_shQ K.prog_prepT σ hσ _ a

/-- **A gadget prepares at most one magic state** (Gottesman, Section 13.3). -/
theorem shP_unique (σ : SSh u) {i j : ℕ} {a b : Fin σ.ar × K.A}
    (hi : (shP K σ)[i]? = some (.prepT a)) (hj : (shP K σ)[j]? = some (.prepT b)) : i = j :=
  shQ_unique K.prog_prepT K.prog_unique σ _ hi hj

/-- **The GPP and the GCP of the gadgets of the shapes** (Gottesman, Definitions 10.10, 10.11):
with `s` faults and input filters `r`, `∑ r + s ≤ t`, a run of the gadget applies the Kraus
operator of its outcome to the encoded states and its outputs pass the filter `∑ r + s`. The
gadget of the magic state is correct without faults. -/
theorem shP_sim (σ : SSh u) (p : σ.P) (r : Fin σ.ar → ℕ) (s : ℕ) (hT : isInj σ = true → s = 0)
    (hs : ∑ b, r b + s ≤ t) (ρ : Fin σ.ar → K.Rq) (hρ : ∀ b, K.pass (r b) (ρ b)) (r' : ℕ → F2)
    (M : Matrix (Fin σ.ar × K.A → F2) (Fin σ.ar × K.A → F2) ℂ)
    (h : MRun (Prod.map id id) (par σ p) 0 (shP K σ) s 0 r' M) :
    M * encCol K.code ρ ∈
      outs K.code K.pass (fun _ => ∑ b, r b + s) {SSh.gate σ p (lab K σ r')} := by
  have h1 := shQ_sim (K.progSim (Fin σ.ar) (Fin 2)) σ (Function.Embedding.refl _)
    (fun b => ⟨b, rfl⟩) p r s hT hs ρ hρ r' M h
  have h2 : ∀ N : Matrix (Fin σ.ar → F2) (Fin σ.ar → F2) ℂ,
      (lift (Function.Embedding.refl (Fin σ.ar)) N).submatrix (Equiv.refl _) (Equiv.refl _) = N :=
    fun N => by
      ext x y
      exact ite_eq_left fun b hb => absurd rfl (hb b)
  rwa [h2] at h1

end KitMeas

end HilbertMB
