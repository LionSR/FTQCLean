/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Unitary.Hilbert
import FTQCLean.ForMathlib.LinearAlgebra.ScalarOfForallSmul

/-!
# The measurement-free circuit for Toom's rule on Hilbert space

`circ P ks ψ h` is the state vector of the data after `h` half rounds, when the state `ψ` is
encoded, the Pauli errors `P` act after the steps, and the discarded ancillas of the half round `j`
are found in the basis state `ks j`. So the state of the data is the mixture of the
`circ P ks ψ h` over all `ks`.

*The second half of a round.* After every half round there is a Hadamard gate on every data qubit
and the relabelling of the faces by the dual lattice (`dualize`). Two of them cancel
(`dualize_dualize`). So the second half round is the first one conjugated by `dualize`: its CNOT
gates become `CZ` gates between an ancilla and the six faces of a 3-cell, and its `CCZ` gates become
`CCX` gates with the data qubit as the target. (These names of the conjugated gates are a remark.)

That the steps are products of the matrices `Clifford.cnot`, `Clifford.ccz` and `Qubit.hadamard` is
proved in `Gates.lean`.

* `circ_eq`: exactly one value of the discarded ancillas occurs, and then the state is the Pauli
  frame `st P h` of `Frame.lean`, up to a sign, applied to the encoded state.
* `circuit_threshold`: **the encoded state is restored, up to a sign**, with the probability of
  `frame_threshold`.
-/

open Finset Matrix

namespace SweepRule.Unitary

variable {L : ℕ}

/-- The data qubits. -/
abbrev Dat (L : ℕ) := {c : Cell 4 L // #c.2 = 2}

/-- The ancillas of a half round. -/
abbrev Anc (L : ℕ) := {c : Cell 4 L // #c.2 = 1}

/-- The data part of a chain. -/
def res (C : Cell 4 L → F2) : Dat L → F2 := fun f => C f.val

/-- The faces of the dual lattice. -/
def dualDat (f : Dat L) : Dat L := ⟨dualCell f.val, card_dual f.property⟩

theorem dualDat_involutive : Function.Involutive (dualDat (L := L)) := fun f =>
  Subtype.ext (Dim.dualCell_dualCell f.val)

/-- **The code space** of the 4D toric code: `ψ` is invariant under the products of `X` over the
coboundary of an edge, and under the products of `Z` over the boundary of a 3-cell. -/
def IsCode (ψ : Vec (Dat L)) [NeZero L] : Prop :=
  (∀ C, IsChain 1 C → ∀ y, ψ (y + res (Dim.coboundary C)) = ψ y) ∧
    ∀ C, IsChain 3 C → ∀ y, ψ y ≠ 0 → res (boundary C) ⬝ᵥ y = 0

/-- The CNOT gates of a layer: the qubit `f` is in the gate of the ancilla `l`. -/
def mat (b : Fin 3) (s : Bool) : Matrix (Anc L) (Dat L) F2 := fun l f =>
  if f.val ∈ supp (.cx b s) l.val then 1 else 0

/-- The `CCZ` gates of a layer: `Z` on the face, controlled by its two forward edges. -/
def ctl (m : Fin 3) (a : Anc L → F2) (f : Dat L) : F2 :=
  if Mat m f.val.2 then ∏ i ∈ f.val.2, a ⟨(f.val.1, {i}), card_singleton i⟩ else 0

/-- The data and the ancillas in a frame. -/
def fr (S : Frame L) : Fr (Dat L) (Anc L) :=
  ⟨fun f => S false f.val, fun f => S true f.val, fun l => S false l.val, fun l => S true l.val⟩

/-! ### The frame rules are those of the gates -/

theorem mem_supp_cx {b : Fin 3} {s : Bool} {c : Cell 4 L} (hc : #c.2 = 2) {v : Vertex 4 L}
    {i : Fin 4} :
    c ∈ supp (.cx b s) (v, {i}) ↔ c = (v - sh s (par i b), insert (par i b) {i}) := by
  simp only [supp, card_singleton, ite_true, image_singleton, mem_insert, mem_singleton]
  refine or_iff_right fun h => ?_
  rw [h, card_singleton] at hc
  omega

variable [NeZero L]

theorem mat_mulVec (b : Fin 3) (s : Bool) (Z : Cell 4 L → F2) (l : Anc L) :
    (mat b s *ᵥ fun f => Z f.val) l =
      ∑ i ∈ l.val.2, Z (l.val.1 - sh s (par i b), insert (par i b) {i}) := by
  obtain ⟨⟨v, S⟩, hS⟩ := l
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  rw [sum_singleton, mulVec, dotProduct,
    sum_eq_single ⟨(v - sh s (par i b), insert (par i b) {i}), card_pair (par_ne i b)⟩]
  · rw [mat, ite_eq_left ((mem_supp_cx (card_pair (par_ne i b))).2 rfl), one_mul]
  · intro f _ hf
    simp only [mat, mem_supp_cx f.property]
    rw [ite_eq_right fun h => hf (Subtype.ext h), zero_mul]
  · exact fun h => absurd (mem_univ _) h

omit [NeZero L] in
theorem mat_entry (b : Fin 3) (s : Bool) (l : Anc L) (f : Dat L) : mat b s l f =
    ∑ i ∈ f.val.2, if par i b ∈ f.val.2 then
      if l = ⟨(f.val.1 + sh s (par i b), {i}), card_singleton i⟩ then 1 else 0 else 0 := by
  obtain ⟨⟨v, S⟩, hS⟩ := l
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  obtain ⟨⟨w, S⟩, hf⟩ := f
  have h1 : ∀ S : Finset (Fin 4), #S = 2 → ∀ i ∈ S, ∀ b, par i b ∈ S →
      S = insert (par i b) {i} := by decide
  simp only [mat, mem_supp_cx hf, Subtype.mk.injEq, Prod.mk.injEq, singleton_inj]
  by_cases h : w = v - sh s (par i b) ∧ S = insert (par i b) {i}
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, sum_eq_single_of_mem i (by simp) fun j _ hj => ?_]
    · simp
    · simp [Ne.symm hj]
  · rw [ite_eq_right h, eq_comm]
    refine sum_eq_zero fun j hj => ?_
    split_ifs with h2 h3
    · obtain ⟨h3, rfl⟩ := h3
      exact absurd ⟨by rw [h3, add_sub_cancel_right], h1 S hf i hj b h2⟩ h
    · rfl
    · rfl

theorem vecMul_mat (b : Fin 3) (s : Bool) (X : Cell 4 L → F2) (f : Dat L) :
    ((fun l : Anc L => X l.val) ᵥ* mat b s) f = ∑ i ∈ f.val.2, ∑ j ∈ f.val.2.erase i,
      if par i b = j then X (f.val.1 + sh s j, {i}) else 0 := by
  simp only [vecMul, dotProduct, mat_entry, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp only [mem_erase, par_ne i b, ne_eq, not_false_eq_true, true_and]
  split_ifs
  · simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  · simp

/-- All six layers together give the coboundary, so the code space is invariant. -/
theorem sum_vecMul_mat (X : Cell 4 L → F2) (f : Dat L) :
    ∑ b, ∑ s, ((fun l : Anc L => X l.val) ᵥ* mat b s) f = Dim.coboundary X f.val := by
  obtain ⟨⟨w, S⟩, hS⟩ := f
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hS
  have h1 : ∀ p q : Fin 4, p ≠ q → ∀ g : Fin 4 → F2,
      ∑ b, (if par p b = q then g q else 0) = g q := by decide +revert
  have e1 : ({p, q} : Finset (Fin 4)).erase p = {q} := erase_insert (by simpa using hpq)
  have e2 : ({p, q} : Finset (Fin 4)).erase q = {p} := by
    rw [pair_comm, erase_insert (by simpa using hpq.symm)]
  simp only [vecMul_mat, Dim.coboundary, sum_pair hpq, e1, e2, sum_singleton, Fintype.sum_bool,
    sum_add_distrib]
  simp only [h1 p q hpq fun j => X (w + sh true j, {p}),
    h1 p q hpq fun j => X (w + sh false j, {p}), h1 q p hpq.symm fun j => X (w + sh true j, {q}),
    h1 q p hpq.symm fun j => X (w + sh false j, {q})]
  simp only [sh, ite_true, Bool.false_eq_true, ite_false, add_zero]
  ring

/-- **The rules of `Frame.lean` are the rules of the gates.** -/
theorem fr_act (S : Frame L) : (∀ b s, fr (act (.cx b s) S) = (fr S).cx (mat b s)) ∧
    fr (act .had S) = (fr S).had ∧ (∀ m, fr (act (.ccz m) S) = (fr S).ccz (ctl m)) ∧
      fr (act .prep S) = ⟨(fr S).z, (fr S).x, 0, 0⟩ := by
  have hf : ∀ f : Dat L, ¬ #f.val.2 = 1 := fun f => by rw [f.property]; decide
  have hl : ∀ l : Anc L, #l.val.2 = 1 := fun l => l.property
  refine ⟨fun b s => ?_, ?_, fun m => ?_, ?_⟩
  · refine Fr.ext (funext fun f => ?_) (funext fun f => ?_) (funext fun l => ?_)
      (funext fun l => ?_)
    · simp [fr, act, Fr.cx, f.property]
    · refine Eq.trans ?_ (congrArg (S true f.val + ·) (vecMul_mat b s (S true) f).symm)
      simp only [fr, act, f.property]
      simp
    · refine Eq.trans ?_ (congrArg (S false l.val + ·) (mat_mulVec b s (S false) l).symm)
      simp [fr, act, l.property]
    · simp [fr, act, Fr.cx, l.property]
  · refine Fr.ext (funext fun f => ?_) (funext fun f => ?_) (funext fun l => ?_)
      (funext fun l => ?_) <;> simp [fr, act, Fr.had, hf, hl]
  · refine Fr.ext (funext fun f => ?_) (funext fun f => ?_) (funext fun l => ?_)
      (funext fun l => ?_)
    · simp only [fr, act, Fr.ccz, f.property, true_and, Pi.add_apply, ctl]
      split_ifs <;> simp
    · simp [fr, act, Fr.ccz]
    · simp [fr, act, Fr.ccz, l.property]
    · simp [fr, act, Fr.ccz]
  · refine Fr.ext (funext fun f => ?_) (funext fun f => ?_) (funext fun l => ?_)
      (funext fun l => ?_) <;> simp [fr, act, hf, hl]

/-! ### The state vector -/

/-- The gates of a step. New ancillas are prepared in `hrun` at the beginning. -/
noncomputable def gate : Step → State (Dat L) (Anc L) → State (Dat L) (Anc L)
  | .prep => id
  | .cx b s => cxL (mat b s)
  | .had => hadL
  | .ccz m => cczL (ctl m)

/-- The state of data and ancillas in a half round after `n` steps, for the data `φ`: new ancillas,
and after every step the Pauli error `P`. -/
noncomputable def hrun (P : ℕ → Frame L) (φ : Vec (Dat L)) : ℕ → State (Dat L) (Anc L)
  | 0 => plus φ
  | n + 1 => pauli2 (fr (P n)) (gate (stepAt n) (hrun P φ n))

/-- The state of the data after a half round, if the ancillas are discarded in the state `k`. -/
noncomputable def hout (P : ℕ → Frame L) (k : Anc L → F2) (φ : Vec (Dat L)) : Vec (Dat L) :=
  fun y => hrun P φ 11 y k

/-- **The state of the data after `h` half rounds.** -/
noncomputable def circ (P : ℕ → ℕ → Frame L) (ks : ℕ → Anc L → F2) (ψ : Vec (Dat L)) :
    ℕ → Vec (Dat L)
  | 0 => ψ
  | h + 1 => dualize dualDat (hout (P h) (ks h) (circ P ks ψ h))

/-- Invariance under the products of `X` operators that a half round reads. -/
def InvX (φ : Vec (Dat L)) : Prop :=
  ∀ C, IsChain 1 C → ∀ y, φ (y + res (Dim.coboundary C)) = φ y

/-- One step: a Pauli error is added to the frame. -/
theorem step_frame {P : ℕ → Frame L} {S : Frame L} {φ : Vec (Dat L)} {n : ℕ}
    {Ψ Ψ' : State (Dat L) (Anc L)}
    (h : ∃ s, IsSign s ∧ hrun P φ n = s • pauli2 (fr (run P S n)) Ψ)
    (h' : ∃ s, IsSign s ∧ gate (stepAt n) (pauli2 (fr (run P S n)) Ψ) =
      s • pauli2 (fr (act (stepAt n) (run P S n))) Ψ')
    (hs : ∀ (s : ℂ) Φ, gate (stepAt n) (s • Φ) = s • gate (L := L) (stepAt n) Φ) :
    ∃ s, IsSign s ∧ hrun P φ (n + 1) = s • pauli2 (fr (run P S (n + 1))) Ψ' := by
  obtain ⟨s, hs1, h⟩ := h
  obtain ⟨s', hs2, h'⟩ := h'
  obtain ⟨s'', hs3, h''⟩ := pauli2_pauli2 (fr (P n)) (fr (act (stepAt n) (run P S n))) Ψ'
  refine ⟨s * s' * s'', (hs1.mul hs2).mul hs3, ?_⟩
  rw [hrun, h, hs, h', pauli2_smul, pauli2_smul, h'', smul_smul, smul_smul]
  rfl

theorem gate_smul (σ : Step) (s : ℂ) (Φ : State (Dat L) (Anc L)) :
    gate σ (s • Φ) = s • gate σ Φ := by
  cases σ with
  | prep => rfl
  | cx b s' => rfl
  | had =>
    funext y a
    simp only [gate, hadL, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  | ccz m => exact funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- The six layers of CNOT gates do nothing on the code space. -/
theorem layers_plus {φ : Vec (Dat L)} (hφ : InvX φ) :
    gate (stepAt 6) (gate (stepAt 5) (gate (stepAt 4) (gate (stepAt 3) (gate (stepAt 2)
      (gate (stepAt 1) (plus φ)))))) = plus φ := by
  funext y a
  let X : Cell 4 L → F2 := fun c => if h : #c.2 = 1 then a ⟨c, h⟩ else 0
  have hX : (fun l : Anc L => X l.val) = a := funext fun l => dite_eq_left l.property
  have h1 := hφ X (fun c hc => by_contra fun h => hc (dite_eq_right h)) y
  have h2 : res (Dim.coboundary X) = a ᵥ* mat 0 false + a ᵥ* mat 0 true + (a ᵥ* mat 1 false +
      a ᵥ* mat 1 true) + (a ᵥ* mat 2 false + a ᵥ* mat 2 true) := by
    funext f
    rw [res, ← sum_vecMul_mat, hX, Fin.sum_univ_three]
    simp only [Fintype.sum_bool, Pi.add_apply]
    ring
  change _ * φ _ = _ * φ _
  rw [← h1, h2]
  congr 2
  abel

/-- **A half round on Hilbert space follows the frame rules of `Frame.lean`.** -/
theorem hout_eq (P : ℕ → Frame L) (S : Frame L) {φ : Vec (Dat L)} (hφ : InvX φ)
    (k : Anc L → F2) : ∃ s, IsSign s ∧ hout P k (pauli1 (fr S).z (fr S).x φ) =
      if k = (fr (half P S)).xa then s • pauli1 (fr (half P S)).z (fr (half P S)).x φ else 0 := by
  set φ' := pauli1 (fr S).z (fr S).x φ
  have h1 : ∃ s, IsSign s ∧ hrun P φ' 1 = s • pauli2 (fr (run P S 1)) (plus φ) := by
    obtain ⟨s, hs, h⟩ := pauli2_pauli2 (fr (P 0)) (fr (act .prep S)) (plus φ)
    refine ⟨s, hs, Eq.trans ?_ h⟩
    rw [(fr_act S).2.2.2, hrun]
    refine congrArg _ (funext fun y => funext fun a => ?_)
    simp only [gate, stepAt, id, hrun, plus, pauli2, zero_dotProduct, add_zero, φ', pauli1]
    ring
  have hcx : ∀ n b s, stepAt n = .cx b s → ∀ Ψ,
      (∃ s, IsSign s ∧ hrun P φ' n = s • pauli2 (fr (run P S n)) Ψ) →
      ∃ s, IsSign s ∧ hrun P φ' (n + 1) = s • pauli2 (fr (run P S (n + 1))) (gate (stepAt n) Ψ) :=
    fun n b s hn Ψ h => step_frame h ⟨1, .inl rfl, by
      rw [one_smul, hn, (fr_act _).1 b s]
      exact cxL_pauli2 _ _ _⟩ (gate_smul _)
  have h7 := hcx 6 _ _ rfl _ (hcx 5 _ _ rfl _ (hcx 4 _ _ rfl _ (hcx 3 _ _ rfl _
    (hcx 2 _ _ rfl _ (hcx 1 _ _ rfl _ h1)))))
  rw [layers_plus hφ] at h7
  have h8 : ∃ s, IsSign s ∧ hrun P φ' 8 = s • pauli2 (fr (run P S 8)) (zero φ) :=
    step_frame h7 (by
      rw [show stepAt 7 = .had from rfl, (fr_act _).2.1]
      exact hadL_pauli2 _ _) (gate_smul _)
  have hcz : ∀ n m, stepAt n = .ccz m →
      (∃ s, IsSign s ∧ hrun P φ' n = s • pauli2 (fr (run P S n)) (zero φ)) →
      ∃ s, IsSign s ∧ hrun P φ' (n + 1) = s • pauli2 (fr (run P S (n + 1))) (zero φ) :=
    fun n m hn h => step_frame h ⟨1, .inl rfl, by
      rw [one_smul, hn, (fr_act _).2.2.1 m]
      exact cczL_pauli2 _ _ _⟩ (gate_smul _)
  obtain ⟨s, hs, h⟩ := hcz 10 _ rfl (hcz 9 _ rfl (hcz 8 _ rfl h8))
  obtain ⟨s', hs', h'⟩ := pauli2_zero_apply (fr (half P S)) φ k
  refine ⟨s * s', hs.mul hs', ?_⟩
  have h9 : hout P k φ' = s • fun y => pauli2 (fr (half P S)) (zero φ) y k :=
    funext fun y => congrFun (congrFun h y) k
  rw [h9, h']
  split_ifs
  · rw [smul_smul]
  · exact smul_zero s

/-- The encoded state in the coordinates of the half round `h`. -/
noncomputable def ref (ψ : Vec (Dat L)) : ℕ → Vec (Dat L)
  | 0 => ψ
  | h + 1 => dualize dualDat (ref ψ h)

theorem ref_two_mul (ψ : Vec (Dat L)) (n : ℕ) :
    ref ψ (2 * n) = ψ ∧ ref ψ (2 * n + 1) = dualize dualDat ψ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h : ref ψ (2 * (n + 1)) = ψ := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, ref, ih.2,
        dualize_dualize dualDat_involutive]
    exact ⟨h, by rw [ref, h]⟩

theorem invX_ref {ψ : Vec (Dat L)} (hψ : IsCode ψ) (h : ℕ) : InvX (ref ψ h) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' h
  · rw [(ref_two_mul ψ n).1]
    exact hψ.1
  · rw [(ref_two_mul ψ n).2]
    intro C hC y
    have h1 : res (Dim.coboundary C) ∘ dualDat = res (boundary (Dim.dual C)) := by
      rw [Dim.boundary_dual]
      rfl
    have h2 : IsChain 3 (Dim.dual C) := fun c hc => (Dim.card_dualCell c (k := 1) rfl).1 (hC _ hc)
    have h3 : (y + res (Dim.coboundary C)) ∘ dualDat = y ∘ dualDat +
        res (boundary (Dim.dual C)) := by
      rw [← h1]
      rfl
    have h4 : ∀ x : Dat L → F2, LinearCode.sgn (x ⬝ᵥ (y ∘ dualDat + res (boundary (Dim.dual C)))) *
        ψ x = LinearCode.sgn (x ⬝ᵥ (y ∘ dualDat)) * ψ x := fun x => by
      by_cases hx : ψ x = 0
      · rw [hx, mul_zero, mul_zero]
      · rw [dotProduct_add, dotProduct_comm x (res _), hψ.2 _ h2 x hx, add_zero]
    simp only [dualize, h3, h4]

theorem circ_step_smul (P : ℕ → Frame L) (k : Anc L → F2) (s : ℂ) (φ : Vec (Dat L)) :
    dualize dualDat (hout P k (s • φ)) = s • dualize dualDat (hout P k φ) := by
  have h : ∀ n, hrun P (s • φ) n = s • hrun P φ n := by
    intro n
    induction n with
    | zero => exact funext fun _ => funext fun _ => mul_left_comm _ _ _
    | succ n ih => rw [hrun, ih, gate_smul, pauli2_smul, hrun]
  funext y
  simp only [dualize, hout, h, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- **The state of the circuit is given by the frame.** The discarded ancillas are in one basis
state `κ`, and then the data are in the encoded state with the Pauli errors `st P h`. -/
theorem circ_eq (P : ℕ → ℕ → Frame L) :
    ∃ κ : ℕ → Anc L → F2, ∀ ψ : Vec (Dat L), IsCode ψ → ∀ ks h, ∃ s, IsSign s ∧ circ P ks ψ h =
      if ∀ j < h, ks j = κ j then s • pauli1 (fr (st P h)).z (fr (st P h)).x (ref ψ h) else 0 := by
  refine ⟨fun h => (fr (half (P h) (st P h))).xa, fun ψ hψ ks h => ?_⟩
  induction h with
  | zero =>
    refine ⟨1, .inl rfl, ?_⟩
    rw [ite_eq_left (by simp), one_smul]
    funext y
    change ψ y = LinearCode.sgn ((0 : Dat L → F2) ⬝ᵥ y) * ψ (y + 0)
    rw [zero_dotProduct, LinearCode.sgn_zero, one_mul, add_zero]
  | succ h ih =>
    obtain ⟨s, hs, ih⟩ := ih
    obtain ⟨s', hs', h1⟩ := hout_eq (P h) (st P h) (invX_ref hψ h) (ks h)
    obtain ⟨s'', hs'', h2⟩ := dualize_pauli1 dualDat_involutive (fr (half (P h) (st P h))).z
      (fr (half (P h) (st P h))).x (ref ψ h)
    refine ⟨s * s' * s'', (hs.mul hs').mul hs'', ?_⟩
    have h0 : ∀ k, dualize dualDat (hout (P h) k 0) = 0 := fun k => by
      simpa using circ_step_smul (P h) k 0 0
    rw [circ, ih]
    by_cases hA : ∀ j < h, ks j = (fr (half (P j) (st P j))).xa
    · rw [ite_eq_left hA, circ_step_smul, h1]
      by_cases hB : ks h = (fr (half (P h) (st P h))).xa
      · rw [ite_eq_left hB, ite_eq_left fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hA j)
          fun h => h ▸ hB]
        have h3 : ∀ (c : ℂ) (φ : Vec (Dat L)), dualize dualDat (c • φ) = c • dualize dualDat φ :=
          fun c φ => funext fun y => by
            simp only [dualize, Pi.smul_apply, smul_eq_mul, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        rw [h3, h2, smul_smul, smul_smul]
        rfl
      · rw [ite_eq_right hB, ite_eq_right fun h' => hB (h' h (Nat.lt_succ_self h))]
        have h3 : dualize dualDat (0 : Vec (Dat L)) = 0 := funext fun y => by simp [dualize]
        rw [h3, smul_zero]
    · rw [ite_eq_right hA, h0, ite_eq_right fun h' => hA fun j hj => h' j (by omega)]

theorem gate_add (σ : Step) (Φ Ψ : State (Dat L) (Anc L)) :
    gate σ (Φ + Ψ) = gate σ Φ + gate σ Ψ := by
  cases σ with
  | prep => rfl
  | cx b s' => rfl
  | had =>
    funext y a
    simp only [gate, hadL, Pi.add_apply, mul_add, sum_add_distrib]
  | ccz m => exact funext fun _ => funext fun _ => mul_add _ _ _

theorem circ_step_add (P : ℕ → Frame L) (k : Anc L → F2) (φ χ : Vec (Dat L)) :
    dualize dualDat (hout P k (φ + χ)) =
      dualize dualDat (hout P k φ) + dualize dualDat (hout P k χ) := by
  have h : ∀ n, hrun P (φ + χ) n = hrun P φ n + hrun P χ n := by
    intro n
    induction n with
    | zero => exact funext fun _ => funext fun _ => mul_add _ _ _
    | succ n ih =>
      rw [hrun, ih, gate_add]
      exact funext fun _ => funext fun _ => mul_add _ _ _
  funext y
  simp only [dualize, hout, h, Pi.add_apply, mul_add, sum_add_distrib]

/-- The circuit as a linear map of the encoded state. -/
noncomputable def circLin (P : ℕ → ℕ → Frame L) (ks : ℕ → Anc L → F2) (h : ℕ) :
    Vec (Dat L) →ₗ[ℂ] Vec (Dat L) where
  toFun ψ := circ P ks ψ h
  map_add' φ χ := by
    induction h with
    | zero => rfl
    | succ h ih => rw [circ, ih, circ_step_add]; rfl
  map_smul' c φ := by
    induction h with
    | zero => rfl
    | succ h ih => rw [circ, ih, circ_step_smul]; rfl

/-- The code space as a subspace. -/
def codeSp (L : ℕ) [NeZero L] : Submodule ℂ (Vec (Dat L)) where
  carrier := {ψ | IsCode ψ}
  add_mem' {φ χ} hφ hχ := by
    refine ⟨fun C hC y => ?_, fun C hC y hy => by_contra fun h => hy ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hφ.1 C hC, hχ.1 C hC]
    · rw [Pi.add_apply, not_imp_comm.1 (hφ.2 C hC y) h, not_imp_comm.1 (hχ.2 C hC y) h, add_zero]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  smul_mem' c φ hφ := by
    refine ⟨fun C hC y => ?_, fun C hC y hy => hφ.2 C hC y fun h => hy ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hφ.1 C hC]
    · rw [Pi.smul_apply, h, smul_zero]

/-- A linear map for which all vectors of a subspace are eigenvectors is a scalar there. -/
theorem exists_scalar {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    {f : V →ₗ[ℂ] V} (h : ∀ ψ ∈ W, ∃ c : ℂ, f ψ = c • ψ) : ∃ c : ℂ, ∀ ψ ∈ W, f ψ = c • ψ := by
  have hW : ∀ ψ ∈ W, f ψ ∈ W := fun ψ hψ => by
    obtain ⟨c, hc⟩ := h ψ hψ
    exact hc ▸ W.smul_mem c hψ
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_exists_smul (f.restrict hW) fun ψ => by
    obtain ⟨c, hc⟩ := h ψ ψ.property
    exact ⟨c, Subtype.ext hc⟩
  exact ⟨c, fun ψ hψ => congrArg Subtype.val (LinearMap.congr_fun hc ⟨ψ, hψ⟩)⟩

/-- **The fault set `Φ` is harmless**: for all Pauli errors `P` on its locations the discarded
ancillas are in one sequence `κ` of basis states, and then every encoded state is multiplied by one
sign. The sequence and the sign do not depend on the encoded state. -/
def Harmless {T : ℕ} (Φ : Finset (CLoc T L)) : Prop :=
  ∀ P, Compat P Φ → ∃ κ : ℕ → Anc L → F2, ∀ ks, ∃ s, IsSign s ∧ ∀ ψ : Vec (Dat L), IsCode ψ →
    circ P ks ψ (2 * (T + 1 + L)) = if ∀ j < 2 * (T + 1 + L), ks j = κ j then s • ψ else 0

/-- If all Pauli errors on `Φ` are corrected in the frame, `Φ` is harmless. -/
theorem harmless_of_restored {T : ℕ} {Φ : Finset (CLoc T L)}
    (h : ∀ P, Compat P Φ → Restored P (T + 1 + L)) : Harmless Φ := by
  intro P hP
  obtain ⟨⟨C, hC, hz⟩, C', hC', hx⟩ := h P hP
  obtain ⟨κ, hκ⟩ := circ_eq P
  have hz' : (fr (st P (2 * (T + 1 + L)))).z = res (boundary C) := funext fun f => by
    rw [res, hz]
    exact (ite_eq_left f.property).symm
  have hx' : (fr (st P (2 * (T + 1 + L)))).x = res (Dim.coboundary C') := funext fun f => by
    rw [res, hx]
    exact (ite_eq_left f.property).symm
  have h2 : ∀ ψ : Vec (Dat L), IsCode ψ →
      pauli1 (fr (st P (2 * (T + 1 + L)))).z (fr (st P (2 * (T + 1 + L)))).x ψ = ψ := by
    intro ψ hψ
    funext y
    rw [pauli1, hz', hx', hψ.1 C' hC' y]
    by_cases hy : ψ y = 0
    · rw [hy, mul_zero]
    · rw [hψ.2 C hC y hy, LinearCode.sgn_zero, one_mul]
  refine ⟨κ, fun ks => ?_⟩
  have h3 : ∀ ψ : Vec (Dat L), IsCode ψ → ∃ s, IsSign s ∧ circ P ks ψ (2 * (T + 1 + L)) =
      if ∀ j < 2 * (T + 1 + L), ks j = κ j then s • ψ else 0 := fun ψ hψ => by
    obtain ⟨s, hs, h1⟩ := hκ ψ hψ ks (2 * (T + 1 + L))
    exact ⟨s, hs, by rw [h1, (ref_two_mul ψ _).1, h2 ψ hψ]⟩
  by_cases hk : ∀ j < 2 * (T + 1 + L), ks j = κ j
  · simp only [ite_eq_left hk] at h3 ⊢
    obtain ⟨c, hc⟩ := exists_scalar (W := codeSp L) (f := circLin P ks (2 * (T + 1 + L)))
      fun ψ hψ => (h3 ψ hψ).imp fun _ h => h.2
    by_cases h0 : ∃ ψ : Vec (Dat L), IsCode ψ ∧ ψ ≠ 0
    · obtain ⟨ψ, hψ, h0⟩ := h0
      obtain ⟨s, hs, h4⟩ := h3 ψ hψ
      have h5 : c = s := smul_left_injective ℂ h0 ((hc ψ hψ).symm.trans h4)
      exact ⟨s, hs, fun φ hφ => h5 ▸ hc φ hφ⟩
    · refine ⟨1, .inl rfl, fun φ hφ => ?_⟩
      have h5 : φ = 0 := by_contra fun h => h0 ⟨φ, hφ, h⟩
      rw [one_smul]
      exact (hc φ hφ).trans (by rw [h5, smul_zero])
  · simp only [ite_eq_right hk] at h3 ⊢
    exact ⟨1, .inl rfl, fun ψ hψ => (h3 ψ hψ).elim fun _ h => h.2⟩

open Classical in
/-- **A local circuit without measurement for Toom's rule on the 4D toric code has a threshold.**

The noise and the bound are those of `frame_threshold`: local stochastic with the rate `p ≤ r ^ 7`
on all locations of `T` rounds, then `L + 1` rounds without faults. Except with the probability on
the right, the fault set is `Harmless`: for **all** Pauli errors `P` on the faulty locations the
discarded ancillas have been in one sequence `κ` of basis states, and for this sequence there is one
sign `s` such that the state vector of the data is `s • ψ` for **all** encoded states `ψ`.

*Limits.* Pauli errors only (arbitrary operators: `Environment.lean`), `ψ` is encoded without
errors, and the last `L + 1` rounds have no faults. The idea is from arXiv:quant-ph/0110143,
Section X, the kind of circuit from arXiv:2408.09524. -/
theorem circuit_threshold (hL : 8 ≤ L) {T : ℕ} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpr : p ≤ r ^ 7) (hθ : causes * r ≤ Dim.thresholdRate 4) {w : Finset (CLoc T L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ Harmless Φ, w Φ ≤
      2 * ((T + 1 : ℕ) * L ^ 4 * (causes * r / Dim.thresholdRate 4) ^
        (((L / 4 : ℕ) : ℝ) / (2 * Dim.rate 4 * Dim.placeCount 4))) := by
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
    (frame_threshold hL hp hr hr1 hpr hθ hw)
  exact mem_filter.2 ⟨mem_univ _, fun h => (mem_filter.1 hΦ).2 (harmless_of_restored h)⟩

end SweepRule.Unitary
