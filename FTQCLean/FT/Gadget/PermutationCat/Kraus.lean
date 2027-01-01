/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.Gadget.PermutationCat.Readout
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Coherent Shor extraction with permutation cats

We analyze a branch as a matrix on the *whole* data code space. Its input
may be entangled with an arbitrary reference. A bank of cats couples to
the data by controlled X or controlled Z. Each configuration of the arms
contributes one Pauli with the corresponding complex amplitude after X
readout. There is no Pauli twirl.

Two properties suffice for a bank. Each possible control configuration
must have comparison histories, and complementing any clean row must act
on its amplitude by the sign of the reported bit. The second property
makes an incorrect clean report vanish by interference. Replacing the
coherent sum by a mixture before proving this cancellation would lose
all syndrome information.

We permit arbitrary linear combinations of the branch operators. A Pauli
at the end can act on all faulty data wires, and the reports of all rows
incident to those wires may be disturbed.
-/

open Finset Matrix Equiv PermutationCat.Syndrome

namespace PermutationCat.Quantum

noncomputable section

variable {J K V Q : Type} {r : ℕ} {A : Matrix J Q F2} {p : Fin r → Perm V}

/-- Computational-basis controls, one word for each check. -/
abbrev Arms (J V : Type) := J → V → F2

/-- Net data displacement when the controls are `u`. -/
def push [Fintype J] (a : Ports A V) (u : Arms J V) : Q → F2 :=
  ∑ j, spread a j (u j)

/-- Complement all arms of just one row. -/
def flip [DecidableEq J] (j : J) : Perm (Arms J V) :=
  Equiv.addRight (Pi.single j fun _ => 1)

theorem push_flip [Fintype J] [DecidableEq J] (a : Ports A V) (j : J) (u : Arms J V) :
    push a (flip j u) = push a u + A j := by
  simp only [push, flip, Equiv.coe_addRight, Pi.add_apply, spread_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single j]
  · simp [spread_const]
  · intro i _ h
    rw [Pi.single_eq_of_ne h]
    funext q
    simp [spread]
  · simp

/-- Errors that a charged data wire can hide include disturbances of
*every* report involving that wire. -/
def Clean (A : Matrix J Q F2) (F : J → Finset (Loc V r)) (ok : Q → Prop) (j : J) :=
  F j = ∅ ∧ ∀ q, A j q ≠ 0 → ok q

/-- Private flags constrain the control words. Clean rows also constrain
the relative phase of complementary words, even with unused arms. -/
structure Bank [DecidableEq V] [DecidableEq J] (p : Fin r → Perm V) (A : Matrix J Q F2)
    (F : J → Finset (Loc V r)) (ok : Q → Prop) (z : J → Fin r → V → F2)
    (m : J → F2) (w : Arms J V → ℂ) : Prop where
  path : ∀ u, w u ≠ 0 → ∀ j, ∃ X, Consistent p (z j) (F j) X ∧ out X = u j
  phase : ∀ j, Clean A F ok j → ∀ u, w (flip j u) = (-1 : ℂ) ^ (m j).val * w u

variable [Fintype Q] [DecidableEq Q] [Fintype J] [Fintype V] [DecidableEq J]
  [DecidableEq V] {a : Ports A V} {F : J → Finset (Loc V r)} {ok : Q → Prop}
  {z : J → Fin r → V → F2} {m : J → F2} {w : Arms J V → ℂ}

/-- One layer of controlled operations with the cat amplitudes and
measurement bras incorporated in `w`. Use `ofX` or `ofZ` for `g`. -/
def couple (g : (Q → F2) → Pauli Q) (a : Ports A V) (w : Arms J V → ℂ) : QubitOp Q :=
  ∑ u, w u • Pauli.toMatrix (g (push a u))

/-- Right multiplication by a clean stabilizer acts by the sign of its
reported value. This identity is on all input states. -/
theorem Bank.eigen (h : Bank p A F ok z m w) (a : Ports A V)
    {g : (Q → F2) → Pauli Q} (hg : ∀ u v, g (u + v) = g u * g v)
    {j : J} (hj : Clean A F ok j) :
    couple g a w * Pauli.toMatrix (g (A j)) = (-1 : ℂ) ^ (m j).val • couple g a w := by
  rw [couple, Matrix.sum_mul, ← Equiv.sum_comp (flip j), Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [h.phase j hj, Matrix.smul_mul, ← map_mul, ← hg, push_flip,
    add_assoc, F2.vec_add_self, add_zero, smul_smul]

/-- Every clean report on a nonzero branch agrees with the syndrome
at the input of that bank. -/
theorem Bank.report (h : Bank p A F ok z m w)
    {g : (Q → F2) → Pauli Q} (hg : ∀ u v, g (u + v) = g u * g v)
    {U : QubitOp Q} {b : J → F2}
    (he : ∀ j, Pauli.toMatrix (g (A j)) * U = (-1 : ℂ) ^ (b j).val • U)
    (hne : couple g a w * U ≠ 0) {j : J} (hj : Clean A F ok j) : m j = b j := by
  have hs := congrArg (· * U) (h.eigen a hg hj)
  rw [Matrix.mul_assoc, he, Matrix.mul_smul, Matrix.smul_mul] at hs
  have hs' := smul_left_injective ℂ hne hs
  rcases F2.eq_zero_or_eq_one (m j) with hm | hm <;>
    rcases F2.eq_zero_or_eq_one (b j) with hb | hb <;>
    simp [hm, hb, show (1 : F2).val = 1 from rfl] at hs' ⊢
  all_goals norm_num at hs'

/-- If the matrix of the experiment leaves a proposed subspace, then
some nonzero summand must already leave it. The suffix `R` can include
all later rounds, projections on the terminal syndrome and corrections. -/
theorem couple_witness {g : (Q → F2) → Pauli Q} {R U : QubitOp Q} {S : Submodule ℂ (QubitOp Q)}
    (h : R * (couple g a w * U) ∉ S) :
    ∃ u, w u ≠ 0 ∧ R * (Pauli.toMatrix (g (push a u)) * U) ∉ S := by
  by_contra! hf
  apply h
  rw [couple, Matrix.sum_mul, Matrix.mul_sum]
  refine S.sum_mem fun u _ => ?_
  by_cases hu : w u = 0
  · simp [hu]
  · rw [Matrix.smul_mul, Matrix.mul_smul]
    exact S.smul_mem _ (hf u hu)

variable {C : CSSCode Q} {B : Matrix K Q F2}

/-- The image of the data code under an accumulated Pauli. -/
def image (C : CSSCode Q) (E : Pauli Q) : QubitOp Q :=
  Pauli.toMatrix E * C.toStabCode.projector

omit [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem image_mem (hA : LinearCode.ofGenerator A = C.C_X)
    (hB : LinearCode.ofGenerator B = C.C_Z) (E : Pauli Q) (ψ : (Q → F2) → ℂ) :
    image C E *ᵥ ψ ∈ Pauli.syndromeSpace (CSSCode.checkGenerators A B)
      (Sum.elim (A *ᵥ E.z) (B *ᵥ E.x)) := by
  have h0 : C.toStabCode.projector *ᵥ ψ ∈
      Pauli.syndromeSpace (CSSCode.checkGenerators A B) 0 := by
    rw [Pauli.syndromeSpace_zero, Pauli.mem_fixedSpace, Set.forall_mem_range]
    have hm : C.toStabCode.projector *ᵥ ψ ∈ C.toStabCode.codeSpace := by
      rw [StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_mem _ _
    intro j
    apply StabCode.mem_codeSpace.mp hm
    cases j with
    | inl j => exact CSSCode.ofX_mem_toStabCode (hA ▸ LinearCode.row_mem_ofGenerator A j)
    | inr k => exact CSSCode.ofZ_mem_toStabCode (hB ▸ LinearCode.row_mem_ofGenerator B k)
  rw [image, ← Matrix.mulVec_mulVec]
  simpa only [zero_add, CSSCode.syndrome_checkGenerators] using
    Pauli.toMatrix_mulVec_mem_syndromeSpace E h0

omit [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem image_eigen (hA : LinearCode.ofGenerator A = C.C_X)
    (hB : LinearCode.ofGenerator B = C.C_Z) (E : Pauli Q) (j : J ⊕ K) :
    Pauli.toMatrix (CSSCode.checkGenerators A B j) * image C E =
      (-1 : ℂ) ^ (Sum.elim (A *ᵥ E.z) (B *ᵥ E.x) j).val • image C E := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  exact Pauli.mem_syndromeSpace.mp (image_mem hA hB E ψ) j

/-- The data-independent information of a check bank in a round. Flags
and reports are observed. The fault locations are hidden. -/
structure Sample (J V : Type) (r : ℕ) where
  faults : J → Finset (Loc V r)
  flags : J → Fin r → V → F2
  reports : J → F2

/-- The two kinds of observations and the hidden fault support, shared
between both bases. -/
structure Round (J K Q V : Type) (r : ℕ) where
  x : Sample J V r
  z : Sample K V r
  ok : Q → Prop

/-- Spreading errors on this bank in its own sector, report information
in the other one. The sensed word is taken at the instant of coupling. -/
structure Sample.Step (w : Sample J V r) (p : Fin r → Perm V) (a : Ports A V)
    (ok : Q → Prop) (before after sensed : Q → F2) : Prop where
  write : ∃ X : J → Path V r,
    (∀ j, Consistent p (w.flags j) (w.faults j) (X j)) ∧
    ∀ q, ok q → after q = before q + ∑ j, spread a j (out (X j)) q
  read : ∀ j, Clean A w.faults ok j → w.reports j = (A *ᵥ sensed) j

variable [Fintype K] [DecidableEq K] {b : Ports B V} {U R : QubitOp Q}
  {S : Submodule ℂ (QubitOp Q)} {c : Round J K Q V r}

structure Round.Step (c : Round J K Q V r) (p : Fin r → Perm V)
    (a : Ports A V) (b : Ports B V) (E E' : Pauli Q) : Prop where
  x : c.x.Step p a c.ok E.x E'.x E.z
  z : c.z.Step p b c.ok E.z E'.z E'.x

/-- A joint cat wave function on both banks, contracted against
the tip readout bras. Arbitrary correlations are allowed. -/
def joint (a : Ports A V) (b : Ports B V) (w : Arms J V → Arms K V → ℂ) : QubitOp Q :=
  ∑ u, couple Pauli.ofZ b (w u) * Pauli.toMatrix (Pauli.ofX (push a u))

/-- Grouping by the opposite bank exposes interference during the
first half, without imposing independence of the two cat preparations. -/
theorem joint_eq (a : Ports A V) (b : Ports B V) (w : Arms J V → Arms K V → ℂ) :
    joint a b w = ∑ v, Pauli.toMatrix (Pauli.ofZ (push b v)) *
      couple Pauli.ofX a (fun u => w u v) := by
  simp only [joint, couple, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [sum_comm]

/-- Pauli term of the contact faults, propagated to the end. The cat
amplitudes may depend on this term and may carry arbitrary phases. -/
def Round.Term (c : Round J K Q V r) (p : Fin r → Perm V) (a : Ports A V)
    (b : Ports B V) (U : QubitOp Q) : Prop :=
  ∃ (w : Arms J V → Arms K V → ℂ) (D : Pauli Q),
    (∀ v, Bank p A c.x.faults c.ok c.x.flags c.x.reports (fun u => w u v)) ∧
    (∀ u, Bank p B c.z.faults c.ok c.z.flags c.z.reports (w u)) ∧
    (∀ q, c.ok q → D.x q = 0 ∧ D.z q = 0) ∧
    U = Pauli.toMatrix D * joint a b w

/-- Coherent sums, including sums of terms with distinct contact
errors and correlated ancilla amplitudes. -/
def Round.allows (c : Round J K Q V r) (p : Fin r → Perm V) (a : Ports A V)
    (b : Ports B V) (U : QubitOp Q) : Prop :=
  U ∈ Submodule.span ℂ {M | c.Term p a b M}

omit [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K]
  [DecidableEq V] in
theorem image_mul (C : CSSCode Q) (E D : Pauli Q) :
    image C (D * E) = Pauli.toMatrix D * image C E := by
  rw [image, image, map_mul, Matrix.mul_assoc]

/-- Witness for a single Pauli term of a faulty round. First retain
all X interference to get the X reports, then select the X word. Now
the Z reports constrain the data after the X contacts. -/
theorem Round.Term.witness (h : c.Term p a b U)
    (hA : LinearCode.ofGenerator A = C.C_X) (hB : LinearCode.ofGenerator B = C.C_Z)
    {E : Pauli Q} (hn : R * (U * image C E) ∉ S) :
    ∃ E', c.Step p a b E E' ∧ R * image C E' ∉ S := by
  obtain ⟨w, D, hx, hz, hD, rfl⟩ := h
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc R] at hn
  have hrx : ∀ j, Clean A c.x.faults c.ok j → c.x.reports j = (A *ᵥ E.z) j := by
    intro j hj
    by_contra hbad
    apply hn
    rw [joint_eq, Matrix.sum_mul, Matrix.mul_sum]
    refine S.sum_mem fun v _ => ?_
    have he : couple Pauli.ofX a (fun u => w u v) * image C E = 0 := by
      by_contra hne
      exact hbad ((hx v).report GenPauli.ofX_add
        (fun j => image_eigen hA hB E (.inl j)) hne hj)
    rw [Matrix.mul_assoc (Pauli.toMatrix _), he, Matrix.mul_zero, Matrix.mul_zero]
    exact S.zero_mem
  have hw : ∃ u, R * Pauli.toMatrix D * (couple Pauli.ofZ b (w u) *
      image C ((Pauli.ofX (push a u) : Pauli Q) * E)) ∉ S := by
    by_contra! hw
    apply hn
    rw [joint, Matrix.sum_mul, Matrix.mul_sum]
    refine S.sum_mem fun u _ => ?_
    rw [Matrix.mul_assoc (couple Pauli.ofZ b (w u)), ← image_mul]
    exact hw u
  obtain ⟨u, hn'⟩ := hw
  let E₁ := (Pauli.ofX (push a u) : Pauli Q) * E
  have hrz : ∀ k, Clean B c.z.faults c.ok k → c.z.reports k = (B *ᵥ E₁.x) k := by
    intro k hk
    refine (hz u).report (a := b) (g := Pauli.ofZ) GenPauli.ofZ_add
      (fun k => image_eigen hA hB E₁ (.inr k)) ?_ hk
    intro he
    rw [he, Matrix.mul_zero] at hn'
    exact hn' S.zero_mem
  obtain ⟨v, hv, hn''⟩ := couple_witness hn'
  let E' := D * ((Pauli.ofZ (push b v) : Pauli Q) * E₁)
  have hx' (q : Q) (hq : c.ok q) : E'.x q = E₁.x q := by
    simp [E', (hD q hq).1]
  refine ⟨E', ⟨⟨?_, hrx⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · choose X hX hout using (hx v).path u hv
    refine ⟨X, hX, fun q hq => ?_⟩
    simp [hx' q hq, E₁, push, Finset.sum_apply, hout, add_comm]
  · choose X hX hout using (hz u).path v hv
    refine ⟨X, hX, fun q hq => ?_⟩
    simp [E', E₁, push, (hD q hq).2, Finset.sum_apply, hout, add_comm]
  · intro k hk
    rw [hrz k hk, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : B k q = 0
    · simp [hq]
    · rw [hx' q (hk.2 q hq)]
  · rw [Matrix.mul_assoc, ← image_mul, ← image_mul] at hn''
    exact hn''

/-- The same witness for any coherent linear combination. -/
theorem Round.witness (h : c.allows p a b U)
    (hA : LinearCode.ofGenerator A = C.C_X) (hB : LinearCode.ofGenerator B = C.C_Z)
    {E : Pauli Q} (hn : R * (U * image C E) ∉ S) :
    ∃ E', c.Step p a b E E' ∧ R * image C E' ∉ S := by
  by_contra! hf
  apply hn
  clear hn
  induction h using Submodule.span_induction with
  | mem M hm =>
    by_contra hc
    obtain ⟨E', he, hn⟩ := Round.Term.witness hm hA hB hc
    exact hn (hf E' he)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.add_mul, Matrix.mul_add]
    exact S.add_mem hx hy
  | smul k x _ hx =>
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact S.smul_mem _ hx

/-- Time-ordered matrix product, with the earliest round on the right. -/
def evolve {M : Type} [Monoid M] {T : ℕ} (U : Fin T → M) : M := (List.ofFn U).reverse.prod

omit [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K]
  [DecidableEq V] [Fintype Q] [DecidableEq Q] in
theorem evolve_succ {M : Type} [Monoid M] {T : ℕ} (U : Fin (T + 1) → M) :
    evolve U = evolve (fun t => U t.succ) * U 0 := by
  simp [evolve, List.ofFn_succ]

/-- If a coherent many-round branch could violate a matrix subspace
constraint, then a Pauli path obeying both sets of wire equations would
violate that same constraint. There is no count of paths or Kraus labels. -/
theorem evolve_witness {T : ℕ} {rounds : Fin T → Round J K Q V r} {M : Fin T → QubitOp Q}
    (h : ∀ t, (rounds t).allows p a b (M t))
    (hA : LinearCode.ofGenerator A = C.C_X) (hB : LinearCode.ofGenerator B = C.C_Z)
    {D : Pauli Q} (hn : R * (evolve M * image C D) ∉ S) :
    ∃ E : Fin (T + 1) → Pauli Q, E 0 = D ∧
      (∀ t : Fin T, (rounds t).Step p a b (E t.castSucc) (E t.succ)) ∧
      R * image C (E (Fin.last T)) ∉ S := by
  induction T generalizing D with
  | zero =>
    refine ⟨fun _ => D, rfl, fun t => Fin.elim0 t, ?_⟩
    simpa [evolve] using hn
  | succ T ih =>
    rw [evolve_succ, Matrix.mul_assoc, ← Matrix.mul_assoc R] at hn
    obtain ⟨D', hD, hn'⟩ := Round.witness (h 0) hA hB hn
    rw [Matrix.mul_assoc] at hn'
    obtain ⟨E, hE, hs, hf⟩ := ih (fun t => h t.succ) hn'
    refine ⟨Fin.cons D E, by simp, ?_, ?_⟩
    · intro t
      cases t using Fin.cases with
      | zero => simpa [Fin.castSucc_zero, hE] using hD
      | succ i => simpa [Fin.castSucc_succ] using hs i
    · simpa [← Fin.succ_last] using hf

end

end PermutationCat.Quantum
