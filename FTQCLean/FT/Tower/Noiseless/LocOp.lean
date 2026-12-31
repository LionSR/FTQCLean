/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Compile
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# The ideal record law through branch operators per location

The ideal record law `Frag.recLaw` of a fragment is defined through the flat circuit of the
fragment, whose records are indexed by its measurements. This file rewrites it per location:
every location `l` with recorded outcome `s l` contributes the operator `instrMat (op l) (s l)`,
the gate of the location when `s l = 0` and `0` when `s l = 1` (a gate records no outcome), the
projection onto the outcome `s l` for a measurement. The record law of `s` is the squared norm of
the product of these operators, in time order, applied to `|0…0⟩` (`Frag.recLaw_eq_nsq`).

Every operation is the placement of an operation on its own qubits: relabelling the qubits of an
operation along an injection `e` places its operator along `e` (`Op.locMat_map`). This is how the
operators of a gadget fragment act inside the encoded circuit.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Section 6.4 (measurement of Pauli operators, eq. (6.61)); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.Noiseless.nsq`: the squared norm of a vector.
* `FTQCLean.Tower.Noiseless.instrMat`: the branch operator of one instruction and one outcome.
* `FTQCLean.Tower.Frag.locOp`: the branch operator of a fragment for a record per location.

## Main statements

* `FTQCLean.Tower.Frag.recLaw_eq_nsq`: the ideal record law as a squared norm.
* `FTQCLean.Tower.Op.locMat_map`: relabelling qubits places the operator.
-/

open Finset Matrix

namespace FTQCLean.Tower

namespace Noiseless

/-- The squared norm `∑ |v i|²` of a vector. -/
noncomputable def nsq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem nsq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ nsq v :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

@[simp] theorem nsq_zero {ι : Type*} [Fintype ι] : nsq (0 : ι → ℂ) = 0 := by simp [nsq]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The branch operator of one instruction with recorded outcome `b`: the gate for `b = 0` and
`0` for `b = 1`, since a gate records the outcome `0`; the projection onto the outcome `b` of a
measurement (Gottesman, eq. (6.61)). -/
noncomputable def instrMat : CircuitInstr Q → F2 → Matrix (Q → F2) (Q → F2) ℂ
  | .gate g, b => if b = 0 then g.toMatrix else 0
  | .mpp P, b => Pauli.measProj P b

/-- The branch operator of a flat circuit for outcomes indexed by the positions of its
instructions, the first instruction rightmost. -/
noncomputable def posOp : _root_.FlatCircuit Q → (ℕ → F2) → Matrix (Q → F2) (Q → F2) ℂ
  | [], _ => 1
  | i :: c, u => posOp c (fun n => u (n + 1)) * instrMat i (u 0)

/-- The record of a flat circuit per position: the outcome of the measurement at a position, and
`0` at a position that is not a measurement. -/
def posRecord (c : _root_.FlatCircuit Q) (r : Fin (_root_.FlatCircuit.numMeas c) → F2)
    (n : ℕ) : F2 :=
  ∑ m with (_root_.FlatCircuit.measStep c m).val = n, r m

omit [Fintype Q] [DecidableEq Q] in
theorem posRecord_gate_zero (g : CliffordGate Q) (c : _root_.FlatCircuit Q)
    (r : Fin (_root_.FlatCircuit.numMeas c) → F2) :
    posRecord (.gate g :: c) r 0 = 0 :=
  sum_eq_zero fun _ hm => absurd (mem_filter.1 hm).2 fun h => Nat.succ_ne_zero _ h

omit [Fintype Q] [DecidableEq Q] in
theorem posRecord_gate_succ (g : CliffordGate Q) (c : _root_.FlatCircuit Q)
    (r : Fin (_root_.FlatCircuit.numMeas c) → F2) (n : ℕ) :
    posRecord (.gate g :: c) r (n + 1) = posRecord c r n := by
  unfold posRecord
  refine sum_congr (filter_congr fun m _ => ?_) fun _ _ => rfl
  change (_root_.FlatCircuit.measStep c m).val + 1 = n + 1 ↔ _
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem posRecord_mpp_zero (P : Pauli Q) (c : _root_.FlatCircuit Q)
    (r : Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2) :
    posRecord (.mpp P :: c) r 0 = r (0 : Fin (_root_.FlatCircuit.numMeas c + 1)) := by
  unfold posRecord
  rw [sum_filter]
  exact (Fin.sum_univ_succ (n := _root_.FlatCircuit.numMeas c) _).trans (by simp)

omit [Fintype Q] [DecidableEq Q] in
theorem posRecord_mpp_succ (P : Pauli Q) (c : _root_.FlatCircuit Q)
    (r : Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2) (n : ℕ) :
    posRecord (.mpp P :: c) r (n + 1) =
      posRecord c (fun m : Fin (_root_.FlatCircuit.numMeas c) => r m.succ) n := by
  unfold posRecord
  rw [sum_filter, sum_filter]
  exact (Fin.sum_univ_succ (n := _root_.FlatCircuit.numMeas c) _).trans (by simp)

/-- **The record law per position**: the probabilities of the records of a flat circuit whose
outcomes per position are `u` add up to the squared norm of the branch operator per position. -/
theorem sum_nsq_branchOp (c : _root_.FlatCircuit Q) (u : ℕ → F2) (ψ : (Q → F2) → ℂ) :
    ∑ r with ∀ n < c.length, posRecord c r n = u n,
        nsq (_root_.FlatCircuit.branchOp c r *ᵥ ψ) = nsq (posOp c u *ᵥ ψ) := by
  induction c generalizing u ψ with
  | nil =>
    have : IsEmpty (Fin (_root_.FlatCircuit.numMeas ([] : _root_.FlatCircuit Q))) :=
      Fin.isEmpty'
    rw [Finset.filter_true_of_mem fun _ _ n hn => absurd hn (Nat.not_lt_zero n),
      Fintype.sum_unique]
    rfl
  | cons i c ih =>
    cases i with
    | gate g =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas c) → F2,
          (∀ n < (CircuitInstr.gate g :: c).length, posRecord (.gate g :: c) r n = u n) ↔
            u 0 = 0 ∧ ∀ n < c.length, posRecord c r n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨(h 0 (by simp)).symm.trans (posRecord_gate_zero g c r), fun n hn => ?_⟩
          rw [← posRecord_gate_succ g c r n]
          exact h (n + 1) (by simpa using hn)
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_gate_zero, h0]
          · rw [posRecord_gate_succ]
            exact h n (by simpa using hn)
      rw [sum_filter]
      trans ∑ r : Fin (_root_.FlatCircuit.numMeas c) → F2, if (u 0 = 0 ∧
          ∀ n < c.length, posRecord c r n = u (n + 1)) then
            nsq (_root_.FlatCircuit.branchOp c r *ᵥ (g.toMatrix *ᵥ ψ)) else 0
      · exact sum_congr rfl fun r _ => if_congr (hcond r)
          (by rw [Matrix.mulVec_mulVec]; rfl) rfl
      by_cases h0 : u 0 = 0
      · simp only [h0, true_and]
        rw [← sum_filter, ih]
        simp [posOp, instrMat, h0, Matrix.mulVec_mulVec]
      · simp [h0, posOp, instrMat]
    | mpp P =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2,
          (∀ n < (CircuitInstr.mpp P :: c).length, posRecord (.mpp P :: c) r n = u n) ↔
            r (0 : Fin (_root_.FlatCircuit.numMeas c + 1)) = u 0 ∧
              ∀ n < c.length, posRecord c (fun m : Fin (_root_.FlatCircuit.numMeas c) =>
                r m.succ) n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨?_, fun n hn => ?_⟩
          · have := h 0 (by simp)
            rwa [posRecord_mpp_zero] at this
          · have := h (n + 1) (by simpa using hn)
            rwa [posRecord_mpp_succ] at this
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_mpp_zero]
            exact h0
          · rw [posRecord_mpp_succ]
            exact h n (by simpa using hn)
      let e : (Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2) ≃
          F2 × (Fin (_root_.FlatCircuit.numMeas c) → F2) :=
        (Fin.consEquiv fun _ : Fin (_root_.FlatCircuit.numMeas c + 1) => F2).symm
      rw [sum_filter, Fintype.sum_equiv e _ (fun p => if p.1 = u 0 ∧
          ∀ n < c.length, posRecord c p.2 n = u (n + 1) then
            nsq (_root_.FlatCircuit.branchOp c p.2 *ᵥ (Pauli.measProj P p.1 *ᵥ ψ)) else 0)
          fun r => ?_, Fintype.sum_prod_type, Fintype.sum_eq_single (u 0)]
      · simp only [true_and, ← sum_filter]
        rw [ih]
        simp only [posOp, instrMat, ← Matrix.mulVec_mulVec]
      · intro b hb
        exact sum_eq_zero fun r _ => ite_eq_right_iff.2 fun h => absurd h.1 hb
      · exact if_congr (hcond r) (by rw [Matrix.mulVec_mulVec]; rfl) rfl

end Noiseless

open Noiseless

/-! ### Fragments -/

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The branch operator of a fragment for a record `s` per location: the product of the branch
operators of its locations, in time order, the first rightmost. -/
noncomputable def locOp (s : P.Loc → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  (P.order.map fun l => instrMat (P.op l).instr (s l)).reverse.prod

theorem posOp_map {α : Type*} (ls : List α) (g : α → CircuitInstr Q) (s : α → F2) :
    posOp (ls.map g) (fun n => if h : n < ls.length then s ls[n] else 0) =
      (ls.map fun a => instrMat (g a) (s a)).reverse.prod := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [List.map_cons, posOp]
    have hu : (fun n => if h : n + 1 < (a :: ls).length then s (a :: ls)[n + 1] else 0) =
        fun n => if h : n < ls.length then s ls[n] else 0 := by
      funext n
      by_cases h : n < ls.length
      · rw [dite_eq_left (by simpa using h), dite_eq_left h]
        rfl
      · rw [dite_eq_right (by simpa using h), dite_eq_right h]
    simp only [hu, ih, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    simp

omit [Fintype Q] in
theorem val_step (l : P.Loc) :
    (P.step l).val = ((P.nodup.getEquivOfForallMemList P.order P.mem_order).symm l).val := rfl

omit [Fintype Q] in
theorem getElem_order_step (l : P.Loc) :
    P.order[(P.step l).val]'(by rw [val_step]; exact Fin.is_lt _) = l := by
  have := (P.nodup.getEquivOfForallMemList P.order P.mem_order).apply_symm_apply l
  simp only [List.Nodup.getEquivOfForallMemList_apply] at this
  exact this

omit [Fintype Q] in
theorem val_step_getElem (n : ℕ) (hn : n < P.order.length) : (P.step P.order[n]).val = n := by
  have := (P.nodup.getEquivOfForallMemList P.order P.mem_order).symm_apply_apply ⟨n, hn⟩
  rw [val_step]
  simp only [List.Nodup.getEquivOfForallMemList_apply] at this
  rw [show P.order.get ⟨n, hn⟩ = P.order[n] from rfl] at this
  rw [this]

/-- The outcomes per position of a record per location. -/
def posOfLoc (s : P.Loc → F2) (n : ℕ) : F2 := if h : n < P.order.length then s P.order[n] else 0

omit [Fintype Q] in
theorem locRecord_eq_iff (r : Fin (_root_.FlatCircuit.numMeas P.flat) → F2) (s : P.Loc → F2) :
    P.locRecord r = s ↔ ∀ n < P.flat.length, posRecord P.flat r n = P.posOfLoc s n := by
  have key : ∀ l, P.locRecord r l = posRecord P.flat r (P.step l).val := by
    intro l
    unfold locRecord posRecord
    exact sum_congr (filter_congr fun m _ => Fin.ext_iff) fun _ _ => rfl
  constructor
  · rintro rfl n hn
    have hn' : n < P.order.length := by rwa [P.length_flat] at hn
    rw [posOfLoc, dite_eq_left hn', key, P.val_step_getElem n hn']
  · intro h
    funext l
    rw [key, h _ (P.step l).isLt, posOfLoc, dite_eq_left (by rw [val_step]; exact Fin.is_lt _),
      P.getElem_order_step]

theorem locOp_eq_posOp (s : P.Loc → F2) : P.locOp s = posOp P.flat (P.posOfLoc s) :=
  (posOp_map P.order (fun l => (P.op l).instr) s).symm

/-- The probability of the record `r` of the flat circuit as a squared norm. -/
theorem law_eq_nsq (r : Fin (_root_.FlatCircuit.numMeas P.flat) → F2) :
    P.law r = nsq (_root_.FlatCircuit.branchOp P.flat r *ᵥ (Pi.single 0 1)) := by
  set B := _root_.FlatCircuit.branchOp P.flat r
  have h : B * ρ₀ * Bᴴ = vecMulVec (B *ᵥ Pi.single 0 1) (star (B *ᵥ Pi.single 0 1)) := by
    rw [ρ₀, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [law, h, trace_vecMulVec, nsq, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **The ideal record law per location**: the probability of the record `s` per location is
the squared norm of the branch operator of `s` applied to `|0…0⟩`. -/
theorem recLaw_eq_nsq (s : P.Loc → F2) :
    P.recLaw s = nsq (P.locOp s *ᵥ (Pi.single 0 1)) := by
  rw [recLaw, filter_congr fun r _ => P.locRecord_eq_iff r s, locOp_eq_posOp,
    ← sum_nsq_branchOp]
  exact sum_congr rfl fun r _ => P.law_eq_nsq r

/-- The ideal record law is nonnegative. -/
theorem recLaw_nonneg (s : P.Loc → F2) : 0 ≤ P.recLaw s := by
  rw [P.recLaw_eq_nsq]
  exact Noiseless.nsq_nonneg _

end Frag

/-! ### Operations placed along injections -/

namespace Op

variable {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']

/-- The branch operator of an operation with recorded outcome `b`. -/
noncomputable def locMat (o : Op Q) (b : F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  instrMat o.instr b

theorem placeAlong_placeAt (e : Q ↪ Q') (j : Q) (K : Matrix F2 F2 ℂ) :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (ManyBody.placeAt (X := fun _ : Q => F2) j K) =
      ManyBody.placeAt (X := fun _ : Q' => F2) (e j) K := by
  ext σ τ
  rw [ManyBody.placeAlong_apply, ManyBody.placeAt_apply, ManyBody.placeAt_apply]
  by_cases h : ∀ u, u ≠ e j → σ u = τ u
  · rw [ite_eq_left h, ite_eq_left fun v hv => h v fun hv' => hv j hv'.symm,
      ite_eq_left fun u hu => h (e u) fun h' => hu (e.injective h')]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    split_ifs with h1 h2
    · by_cases hr : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := hr
        exact absurd (h2 u fun h' => hv (h' ▸ rfl)) hne
      · push Not at hr
        exact absurd (h1 v hr) hne
    · rfl
    · rfl

omit [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] in
/-- Two configurations that agree outside the image of `e` and along `e` agree. -/
private theorem eq_of_agree (e : Q ↪ Q') {σ τ : Q' → F2} (h1 : ∀ v, (∀ u, e u ≠ v) → σ v = τ v)
    (h2 : ∀ u, σ (e u) = τ (e u)) : σ = τ := by
  funext v
  by_cases hr : ∃ u, e u = v
  · obtain ⟨u, rfl⟩ := hr
    exact h2 u
  · push Not at hr
    exact h1 v hr

theorem placeAlong_cnot (e : Q ↪ Q') (c t : Q) :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (Clifford.cnot c t) =
      Clifford.cnot (e c) (e t) := by
  ext σ τ
  rw [ManyBody.placeAlong_apply]
  simp only [Clifford.cnot, Matrix.of_apply]
  by_cases h : σ = Function.update τ (e t) (τ (e t) + τ (e c))
  · subst h
    rw [ite_eq_left rfl, ite_eq_left, ite_eq_left]
    · funext u
      by_cases hu : u = t
      · subst hu; simp
      · rw [Function.update_of_ne (fun h' => hu (e.injective h')), Function.update_of_ne hu]
    · intro v hv
      rw [Function.update_of_ne (fun h' => hv t h'.symm)]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (eq_of_agree e (fun v hv => ?_) fun u => ?_) h
      · rw [Function.update_of_ne (fun h' => hv t h'.symm)]
        exact h1 v hv
      · have := congrFun h2 u
        by_cases hu : u = t
        · subst hu; simpa using this
        · rw [Function.update_of_ne hu] at this
          rw [Function.update_of_ne (fun h' => hu (e.injective h')), this]
    · rfl
    · rfl

theorem placeAlong_toMatrix_Z (e : Q ↪ Q') (j : Q) :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (Pauli.toMatrix (Pauli.Z j)) =
      Pauli.toMatrix (Pauli.Z (e j)) := by
  ext σ τ
  rw [ManyBody.placeAlong_apply, Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree e h1 fun u => congrFun h2 u) h
    · rfl
    · rfl

theorem placeAlong_toMatrix_X (e : Q ↪ Q') (j : Q) :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (Pauli.toMatrix (Pauli.X j)) =
      Pauli.toMatrix (Pauli.X (e j)) := by
  ext σ τ
  rw [ManyBody.placeAlong_apply, Pauli.toMatrix_X_apply, Pauli.toMatrix_X_apply]
  by_cases h : σ = τ + Pi.single (e j) 1
  · subst h
    rw [ite_eq_left rfl, ite_eq_left, ite_eq_left]
    · funext u
      simp only [Pi.add_apply]
      by_cases hu : u = j
      · subst hu; simp
      · rw [Pi.single_eq_of_ne (fun h' => hu (e.injective h')), Pi.single_eq_of_ne hu]
    · intro v hv
      simp only [Pi.add_apply]
      rw [Pi.single_eq_of_ne (fun h' => hv j h'.symm), add_zero]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (eq_of_agree e (fun v hv => ?_) fun u => ?_) h
      · simp only [Pi.add_apply]
        rw [Pi.single_eq_of_ne (fun h' => hv j h'.symm), add_zero]
        exact h1 v hv
      · have := congrFun h2 u
        simp only [Pi.add_apply] at this ⊢
        by_cases hu : u = j
        · subst hu; simpa using this
        · rw [Pi.single_eq_of_ne hu] at this
          rw [Pi.single_eq_of_ne (fun h' => hu (e.injective h')), this]
    · rfl
    · rfl

theorem placeAlong_measProj (e : Q ↪ Q') (P : Pauli Q) (P' : Pauli Q')
    (hP : ManyBody.placeAlong (X := fun _ : Q' => F2) e (Pauli.toMatrix P) = Pauli.toMatrix P')
    (b : F2) :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (Pauli.measProj P b) = Pauli.measProj P' b := by
  rw [Pauli.measProj, Pauli.measProj, Pauli.toMatrix_signed,
    Pauli.toMatrix_signed, ManyBody.placeAlong_smul,
    ManyBody.placeAlong_add, ManyBody.placeAlong_smul, hP, ManyBody.placeAlong_one]

omit [DecidableEq Q] in
theorem placeAlong_ite_zero (e : Q ↪ Q') (b : F2) (M : Matrix (Q → F2) (Q → F2) ℂ)
    (M' : Matrix (Q' → F2) (Q' → F2) ℂ)
    (hM : ManyBody.placeAlong (X := fun _ : Q' => F2) e M = M') :
    ManyBody.placeAlong (X := fun _ : Q' => F2) e (if b = 0 then M else 0) =
      if b = 0 then M' else 0 := by
  split_ifs
  · exact hM
  · exact ManyBody.placeAlong_zero e

/-- An operator on one qubit of the register is the operator placed at that site. -/
theorem onSite_eq_placeAt (j : Q) (K : Matrix F2 F2 ℂ) :
    Qubit.onSite j K = ManyBody.placeAt (X := fun _ : Q => F2) j K := by
  ext σ τ
  rw [Qubit.onSite_apply, ManyBody.placeAt_apply]

/-- **Relabelling the qubits of an operation places its branch operators** along the
relabelling. -/
theorem locMat_map (e : Q ↪ Q') (o : Op Q) (b : F2) :
    (o.map e).locMat b = ManyBody.placeAlong (X := fun _ : Q' => F2) e (o.locMat b) := by
  rcases o with ⟨k, q⟩
  cases k <;> simp only [locMat, map, instrMat, Op.instr, Function.Embedding.trans_apply]
  · refine (placeAlong_ite_zero e b _ _ ?_).symm
    simp [CliffordGate.toMatrix, ManyBody.placeAlong_one]
  · refine (placeAlong_ite_zero e b _ _ ?_).symm
    simp only [CliffordGate.toMatrix, Clifford.hadamard, onSite_eq_placeAt, placeAlong_placeAt]
  · refine (placeAlong_ite_zero e b _ _ ?_).symm
    simp [CliffordGate.toMatrix, ManyBody.placeAlong_one]
  · refine (placeAlong_ite_zero e b _ _ ?_).symm
    simp only [CliffordGate.toMatrix, Clifford.hadamard, onSite_eq_placeAt, placeAlong_placeAt]
  · refine (placeAlong_ite_zero e b _ _ ?_).symm
    simp only [CliffordGate.toMatrix, Clifford.phaseGate, Clifford.rot, onSite_eq_placeAt,
      placeAlong_placeAt]
  · exact (placeAlong_ite_zero e b _ _ (placeAlong_cnot e _ _)).symm
  · exact (placeAlong_measProj e _ _ (placeAlong_toMatrix_Z e _) b).symm
  · exact (placeAlong_measProj e _ _ (placeAlong_toMatrix_X e _) b).symm

end Op

end FTQCLean.Tower
