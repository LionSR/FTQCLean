/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PersistentEnvironment
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Gates

/-!
# The measurement-free circuit as a list of matrices

The circuit of `Circuit.lean`, for fixed basis states `ks` of the discarded ancillas, is written as
a `PersistentEnv.SeqGadget` on the register of ancillas and data (`gadget`). A location of the
gadget is a whole step, and its qubits are those of all faulty locations of the step
(`faultyAt`). To discard the ancillas in the state `k` and to take new ones in the state `|+⟩` is
one gate, the first of a half round.

* `toMatrix_mulVec_join`: the Pauli matrices of the library are the operators `pauli2` of
  `Hilbert.lean`, up to a phase.
* `compat_frames`: Pauli operators on the qubits `faultyAt` are Pauli errors compatible with the
  fault set.
* `gadget_mulVec`: with Pauli operators after the steps, the gadget is the circuit `circ`, up to a
  phase.
-/

open Finset Matrix PersistentEnv

namespace SweepRule.Unitary

variable {L : ℕ}

/-! ### Pauli matrices -/

/-- The state of data and ancillas of a vector on the register. -/
def split (φ : (Anc L ⊕ Dat L → F2) → ℂ) : State (Dat L) (Anc L) := fun y a => φ (Sum.elim a y)

/-- The frame of a Pauli operator on the register. -/
def frame (P : Pauli (Anc L ⊕ Dat L)) : Frame L := fun k q =>
  if h : #q.2 = 1 then (if k then P.x else P.z) (.inl ⟨q, h⟩)
  else if h : #q.2 = 2 then (if k then P.x else P.z) (.inr ⟨q, h⟩) else 0

theorem fr_frame (P : Pauli (Anc L ⊕ Dat L)) :
    fr (frame P) = ⟨P.z ∘ .inr, P.x ∘ .inr, P.z ∘ .inl, P.x ∘ .inl⟩ := by
  have h2 : ∀ k, (fun f : Dat L => frame P k f.val) = (if k then P.x else P.z) ∘ .inr :=
    fun k => funext fun f => by
      rw [frame, dite_eq_right (by rw [f.property]; decide), dite_eq_left f.property]
      rfl
  have h1 : ∀ k, (fun l : Anc L => frame P k l.val) = (if k then P.x else P.z) ∘ .inl :=
    fun k => funext fun l => by
      rw [frame, dite_eq_left l.property]
      rfl
  simp only [fr, h1, h2]
  rfl

variable [NeZero L]

/-- **The Pauli matrices of the library** are the Pauli operators of the frames, up to a phase. -/
theorem toMatrix_mulVec_join (P : Pauli (Anc L ⊕ Dat L)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Φ, Pauli.toMatrix P *ᵥ join Φ = c • join (pauli2 (fr (frame P)) Φ) := by
  refine ⟨Complex.I ^ P.phase.val * F2.sign ℂ (P.z ⬝ᵥ P.x), ?_, fun Φ => funext fun t => ?_⟩
  · rcases isSign_sgn (P.z ⬝ᵥ P.x) with h | h <;> simp [h]
  have h : ∀ s, t = s + P.x ↔ s = t + P.x := fun s =>
    ⟨fun h => by rw [h, F2.vec_add_add_cancel], fun h => by rw [h, F2.vec_add_add_cancel]⟩
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, h, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]
  change _ * F2.sign ℂ (P.z ⬝ᵥ (t + P.x)) * _ = _
  rw [fr_frame, Pi.smul_apply, dotProduct_add, F2.sign_add, smul_eq_mul]
  have h1 : P.z ⬝ᵥ t = (P.z ∘ Sum.inr) ⬝ᵥ (t ∘ Sum.inr) + (P.z ∘ Sum.inl) ⬝ᵥ (t ∘ Sum.inl) := by
    rw [dotProduct, Fintype.sum_sum_type, add_comm]
    rfl
  change _ = _ * F2.sign ℂ (P.z ⬝ᵥ P.x) * (F2.sign ℂ ((P.z ∘ Sum.inr) ⬝ᵥ (t ∘ Sum.inr) +
    (P.z ∘ Sum.inl) ⬝ᵥ (t ∘ Sum.inl)) * join Φ (t + P.x))
  rw [← h1]
  ring

/-! ### Faulty qubits -/

/-- The cell of a qubit of the register. -/
def cellOf : Anc L ⊕ Dat L → Cell 4 L := Sum.elim Subtype.val Subtype.val

/-- **The faulty qubits after the step `i`** (the step `i % 11` of the half round `i / 11`): the
qubits of all faulty locations of this step. -/
def faultyAt {T : ℕ} (Φ : Finset (CLoc T L)) (i : ℕ) : Finset (Anc L ⊕ Dat L) :=
  {q | ∃ l ∈ Φ, (l.1.1 : ℕ) = i / 11 ∧ (l.1.2 : ℕ) = i % 11 ∧
    cellOf q ∈ supp (stepAt (i % 11)) l.2}

/-- The frames of a sequence of Pauli operators. -/
def frames (P : ℕ → Pauli (Anc L ⊕ Dat L)) (h m : ℕ) : Frame L := frame (P (11 * h + m))

theorem compat_frames {T : ℕ} {Φ : Finset (CLoc T L)} {P : ℕ → Pauli (Anc L ⊕ Dat L)}
    (hP : ∀ i, (P i).support ⊆ faultyAt Φ i) : Compat (frames P) Φ := by
  intro h m hm k q hq
  have h1 : ∃ q', cellOf q' = q ∧ q' ∈ (P (11 * h + m)).support := by
    rw [frames, frame] at hq
    split_ifs at hq with h1 hk h2 hk
    · exact ⟨.inl ⟨q, h1⟩, rfl, GenPauli.mem_support.2 (.inl hq)⟩
    · exact ⟨.inl ⟨q, h1⟩, rfl, GenPauli.mem_support.2 (.inr hq)⟩
    · exact ⟨.inr ⟨q, h2⟩, rfl, GenPauli.mem_support.2 (.inl hq)⟩
    · exact ⟨.inr ⟨q, h2⟩, rfl, GenPauli.mem_support.2 (.inr hq)⟩
    · exact absurd rfl hq
  obtain ⟨q', rfl, h1⟩ := h1
  obtain ⟨-, l, hl, h2, h3, h4⟩ := mem_filter.1 (hP _ h1)
  rw [show (11 * h + m) % 11 = m by omega] at h3 h4
  exact ⟨l, hl, by omega, h3, h4⟩

/-! ### The gadget -/

/-- The first step of a half round: the ancillas are discarded in the state `k`, the data are
transformed by `dualize`, and new ancillas are taken in the state `|+⟩`. -/
noncomputable def reset (k : Anc L → F2) (Φ : State (Dat L) (Anc L)) : State (Dat L) (Anc L) :=
  plus (dualize dualDat fun y => Φ y k)

/-- The step `i` of the circuit, for the states `ks` of the discarded ancillas. -/
noncomputable def step (ks : ℕ → Anc L → F2) (i : ℕ) (Φ : State (Dat L) (Anc L)) :
    State (Dat L) (Anc L) :=
  gate (stepAt (i % 11)) (if i % 11 = 0 ∧ i ≠ 0 then reset (ks (i / 11 - 1)) Φ else Φ)

/-- The step `i` as a linear map on the register. -/
noncomputable def stepLin (ks : ℕ → Anc L → F2) (i : ℕ) :
    ((Anc L ⊕ Dat L → F2) → ℂ) →ₗ[ℂ] ((Anc L ⊕ Dat L → F2) → ℂ) where
  toFun φ := join (step ks i (split φ))
  map_add' φ χ := by
    have h : split (φ + χ) = split φ + split χ := rfl
    have h1 : ∀ k (Φ Ψ : State (Dat L) (Anc L)), reset k (Φ + Ψ) = reset k Φ + reset k Ψ :=
      fun k Φ Ψ => funext fun y => funext fun a => by
        simp only [reset, plus, dualize, Pi.add_apply, mul_add, sum_add_distrib]
    simp only [step, h, h1]
    split_ifs <;> rw [gate_add] <;> rfl
  map_smul' c φ := by
    have h : split (c • φ) = c • split φ := rfl
    have h1 : ∀ k (Φ : State (Dat L) (Anc L)), reset k (c • Φ) = c • reset k Φ :=
      fun k Φ => funext fun y => funext fun a => by
        simp only [reset, plus, dualize, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    simp only [step, h, h1]
    split_ifs <;> rw [gate_smul] <;> rfl

/-- New ancillas for the encoded state. -/
noncomputable def injLin : Vec (Dat L) →ₗ[ℂ] ((Anc L ⊕ Dat L → F2) → ℂ) where
  toFun ψ := join (plus ψ)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The last ancillas are discarded in the state `k`. -/
noncomputable def outLin (k : Anc L → F2) : ((Anc L ⊕ Dat L → F2) → ℂ) →ₗ[ℂ] Vec (Dat L) where
  toFun φ := dualize dualDat fun y => split φ y k
  map_add' φ χ := funext fun y => by
    simp only [split, dualize, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c φ := funext fun y => by
    simp only [split, dualize, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => by ring

/-- **The circuit of `H + 1` half rounds as a list of matrices**, for the states `ks` of the
discarded ancillas and the fault set `Φ`. -/
noncomputable def gadget {T : ℕ} (Φ : Finset (CLoc T L)) (ks : ℕ → Anc L → F2) (H : ℕ) :
    SeqGadget (Anc L ⊕ Dat L) (11 * H + 11) (Dat L → F2) (Dat L → F2) where
  supp i := faultyAt Φ i
  gate i := (stepLin ks i).toMatrix'
  inj := injLin.toMatrix'
  out := (outLin (ks H)).toMatrix'

/-- The state after `n` steps `g`, each followed by an operator `N`. -/
def seqState {K : Type*} [Fintype K] (g N : ℕ → Matrix K K ℂ) (v : K → ℂ) : ℕ → K → ℂ
  | 0 => v
  | n + 1 => N n *ᵥ (g n *ᵥ seqState g N v n)

theorem prod_mulVec {K : Type*} [Fintype K] [DecidableEq K] (g N : ℕ → Matrix K K ℂ) (v : K → ℂ)
    (n : ℕ) : (List.ofFn fun i : Fin n => N (Fin.rev i) * g (Fin.rev i)).prod *ᵥ v =
      seqState g N v n := by
  induction n with
  | zero => simp [seqState]
  | succ n ih =>
    have h : (fun i : Fin n => N (Fin.rev i.succ) * g (Fin.rev i.succ)) =
        fun i : Fin n => N (Fin.rev i) * g (Fin.rev i) := funext fun i => by
      have h1 : (Fin.rev i.succ : ℕ) = Fin.rev i := by
        simp only [Fin.val_rev, Fin.val_succ]
        omega
      rw [h1]
    rw [List.ofFn_succ, List.prod_cons, h, ← mulVec_mulVec, ih, ← mulVec_mulVec]
    simp [seqState]

omit [NeZero L] in
theorem split_join (Φ : State (Dat L) (Anc L)) : split (join Φ) = Φ := rfl

/-- One step with a Pauli operator. -/
theorem seqState_step (ks : ℕ → Anc L → F2) (P : ℕ → Pauli (Anc L ⊕ Dat L))
    {v : (Anc L ⊕ Dat L → F2) → ℂ} {i : ℕ} {Φ : State (Dat L) (Anc L)}
    (h : ∃ c : ℂ, ‖c‖ = 1 ∧ seqState (fun i => (stepLin ks i).toMatrix')
      (fun i => Pauli.toMatrix (P i)) v i = c • join Φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ seqState (fun i => (stepLin ks i).toMatrix')
      (fun i => Pauli.toMatrix (P i)) v (i + 1) =
        c • join (pauli2 (fr (frame (P i))) (step ks i Φ)) := by
  obtain ⟨c, h1, hc⟩ := h
  obtain ⟨c', h1', hc'⟩ := toMatrix_mulVec_join (P i)
  refine ⟨c * c', by rw [norm_mul, h1, h1', one_mul], ?_⟩
  rw [seqState, hc, mulVec_smul, mulVec_smul, LinearMap.toMatrix'_mulVec]
  change c • (Pauli.toMatrix (P i) *ᵥ join (step ks i (split (join Φ)))) = _
  rw [split_join, hc', smul_smul]

/-- The register after a half round is in the state of `Circuit.lean`. -/
theorem seqState_eq (ks : ℕ → Anc L → F2) (P : ℕ → Pauli (Anc L ⊕ Dat L)) (ψ : Vec (Dat L))
    (h m : ℕ) (hm : m < 11) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ seqState (fun i => (stepLin ks i).toMatrix')
        (fun i => Pauli.toMatrix (P i)) (join (plus ψ)) (11 * h + m + 1) =
      c • join (hrun (frames P h) (circ (frames P) ks ψ h) (m + 1)) := by
  induction h generalizing m with
  | zero =>
    induction m with
    | zero => exact seqState_step ks P ⟨1, norm_one, (one_smul _ _).symm⟩
    | succ m ih =>
      have h1 := seqState_step ks P (ih (by omega))
      rwa [step, show (11 * 0 + m + 1) % 11 = m + 1 by omega, ite_eq_right (by omega)] at h1
  | succ h ihh =>
    induction m with
    | zero =>
      have h1 := seqState_step ks P (ihh 10 (by omega))
      rwa [step, show (11 * h + 10 + 1) % 11 = 0 by omega, ite_eq_left (by omega),
        show (11 * h + 10 + 1) / 11 - 1 = h by omega] at h1
    | succ m ih =>
      have h1 := seqState_step ks P (ih (by omega))
      rwa [step, show (11 * (h + 1) + m + 1) % 11 = m + 1 by omega, ite_eq_right (by omega)] at h1

/-- **The gadget is the circuit**: with Pauli operators after the steps, it maps an encoded state to
the state `circ` of the frames, up to a phase. -/
theorem gadget_mulVec {T : ℕ} (Φ : Finset (CLoc T L)) (ks : ℕ → Anc L → F2) (H : ℕ)
    (P : ℕ → Pauli (Anc L ⊕ Dat L)) (ψ : Vec (Dat L)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (gadget Φ ks H).eval (fun i => Pauli.toMatrix (P i)) *ᵥ ψ =
      c • circ (frames P) ks ψ (H + 1) := by
  obtain ⟨c, h1, hc⟩ := seqState_eq ks P ψ H 10 (by omega)
  refine ⟨c, h1, ?_⟩
  simp only [SeqGadget.eval, LinearMap.compMultilinearMap_apply, stepProd_apply, sandwich,
    LinearMap.coe_mk, AddHom.coe_mk, gadget]
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    prod_mulVec (fun i => (stepLin ks i).toMatrix') fun i => Pauli.toMatrix (P i),
    LinearMap.toMatrix'_mulVec]
  refine (congrArg (outLin (ks H)) hc).trans ?_
  rw [map_smul]
  rfl

end SweepRule.Unitary
