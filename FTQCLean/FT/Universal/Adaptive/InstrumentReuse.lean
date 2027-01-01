/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.InstrumentFinal

/-!
# Circuits of instruments whose ancillas are used again

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (L8054–8083).
The dilation `CRec.dilC` gives every location ancillas of its own, so that a circuit of `T`
locations on `n` qubits becomes one on `n + M T` qubits. Here every qubit `q` has `M` ancillas of
its own, and a location uses those of one of its qubits, its anchor: its unitary acts in its step,
all its ancillas are measured in the next one, those of its outcome into its record slots and the
others into new record slots, and in the step after that every ancilla is reset to `|0⟩` by an `X`
controlled by its outcome. The dilated circuit has `n (1 + M)` qubits and at most a constant times
as many locations as the circuit, and its outcome law with the ancillas and the new records
dropped is that of the circuit.

## Main definitions

* `CRec.RK`, `CRec.RA`, `CRec.RV`: the kinds of the dilated circuit, with the reset `X^b`.
* `CRec.MReduces`: the reduced states of the branches, some records being dropped.
* `CRec.dilRC`, `CRec.dilR`: the dilated circuit whose ancillas are used again.
* `CRec.dRdR`: its readout, with the ancillas and the new records dropped.

## Main statements

* `CRec.iLaw_eq_sum_dilRC`, `CRec.iLaw_eq_sum_dilR`: **the outcome law of a circuit of instruments
  is that of its dilation with ancillas used again, the ancillas and the new records being
  dropped.**
* `CRec.size_dilR_le`: the size of this dilation is at most a constant times that of the circuit.
-/

open Finset Matrix

namespace CRec

open HilbertStrip CompilingEmbedded HilbertMB.MemTower.FProg
open Function.Embedding (punit)

variable {K : Type} {κ O A : K → Type} {ι R I : Type} {m : K → ℕ}

/-! ### The kinds -/

/-- **The qubits of the kinds of the dilated circuit**: those of the dilation of the kind `k`, its
qubits and its ancillas; and the qubit of a reset. -/
def RK (κ O : K → Type) (m : K → ℕ) : K ⊕ Unit → Type
  | .inl k => κ k ⊕ (O k ⊕ Fin (m k))
  | .inr _ => Unit

/-- The parameters of the kinds of the dilated circuit: those of the kind `k`, and the outcome
controlling a reset. -/
def RA (A : K → Type) : K ⊕ Unit → Type
  | .inl k => A k
  | .inr _ => F2

/-- The kinds of the dilated circuit act on finitely many qubits. -/
instance instFintypeRK [∀ k, Fintype (κ k)] [∀ k, Fintype (O k)] : ∀ k, Fintype (RK κ O m k)
  | .inl k => inferInstanceAs (Fintype (κ k ⊕ (O k ⊕ Fin (m k))))
  | .inr _ => inferInstanceAs (Fintype Unit)

/-- Equality of the qubits of a kind of the dilated circuit is decidable. -/
instance instDecidableEqRK [∀ k, DecidableEq (κ k)] [∀ k, DecidableEq (O k)] :
    ∀ k, DecidableEq (RK κ O m k)
  | .inl k => inferInstanceAs (DecidableEq (κ k ⊕ (O k ⊕ Fin (m k))))
  | .inr _ => inferInstanceAs (DecidableEq Unit)

/-- The kinds of the dilated circuit act on at least one qubit. -/
instance instNonemptyRK [∀ k, Nonempty (κ k)] : ∀ k, Nonempty (RK κ O m k)
  | .inl k => inferInstanceAs (Nonempty (κ k ⊕ (O k ⊕ Fin (m k))))
  | .inr _ => inferInstanceAs (Nonempty Unit)

/-- The kinds of the dilated circuit have finitely many parameters. -/
instance instFintypeRA [∀ k, Fintype (A k)] : ∀ k, Fintype (RA A k)
  | .inl k => inferInstanceAs (Fintype (A k))
  | .inr _ => inferInstanceAs (Fintype F2)

/-- Equality of the parameters of a kind of the dilated circuit is decidable. -/
instance instDecidableEqRA [∀ k, DecidableEq (A k)] : ∀ k, DecidableEq (RA A k)
  | .inl k => inferInstanceAs (DecidableEq (A k))
  | .inr _ => inferInstanceAs (DecidableEq F2)

/-- **The reset of a measured qubit**: `X^b`, `b` its outcome. -/
noncomputable def resetU (b : F2) : Matrix.unitaryGroup (Unit → F2) ℂ :=
  if b = 0 then 1 else ⟨Pauli.toMatrix (GenPauli.X ()), Pauli.toMatrix_mem_unitaryGroup _⟩

/-- The entries of `X^b`. -/
theorem resetU_apply (b : F2) (t s : Unit → F2) :
    (resetU b).val t s = if t = s + Pi.single () b then 1 else 0 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp [resetU, Matrix.one_apply]
  · simp [resetU, Pauli.toMatrix_X_apply]

/-- **The gates of the dilated circuit**: the unitary dilations `V k a` of the kinds, and the
resets `X^b`. -/
noncomputable def RV [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)]
    [∀ k, DecidableEq (O k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ) :
    ∀ k, RA A k → Matrix.unitaryGroup (RK κ O m k → F2) ℂ
  | .inl k => V k
  | .inr _ => resetU

/-! ### Reduced states with records dropped -/

section Reduce

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {Z E : Type} [Fintype Z]
  [DecidableEq Z] [Fintype E] [DecidableEq E]

/-- **The reduced states of the branches, the records `E` being dropped**: for a run on the register
`ι ⊕ Z` with the records `R ⊕ E`, the partial trace over `Z` of the unnormalised pure state of every
branch, summed over the records `E`. -/
def MReduces (Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ)
    (σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ ρ x y, σ ρ x y = ∑ ε : E → F2, ∑ z : Z → F2,
    Ψ (Sum.elim ρ ε) (Sum.elim x z) * star (Ψ (Sum.elim ρ ε) (Sum.elim y z))

/-- A step on the records `R` as a step on the records `R ⊕ E`. -/
def BStep.liftE {Q : Type} : BStep Q R → BStep Q (R ⊕ E)
  | .unit U => .unit fun ρ => U (ρ ∘ Sum.inl)
  | .meas q s => .meas q (.inl s)

omit [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype Z] [DecidableEq Z] [Fintype E] in
/-- **Steps that do not touch the records `E`** act on the branches with given records `E` as on
records `R`. -/
theorem foldl_liftE {Q : Type} [Fintype Q] [DecidableEq Q] (l : List (BStep Q R))
    (Ψ : (R ⊕ E → F2) → (Q → F2) → ℂ) (ρ : R → F2) (ε : E → F2) :
    (l.map BStep.liftE).foldl (fun Ψ a => bStep a Ψ) Ψ (Sum.elim ρ ε) =
      l.foldl (fun Ψ a => bStep a Ψ) (fun ρ => Ψ (Sum.elim ρ ε)) ρ := by
  induction l generalizing Ψ with
  | nil => rfl
  | cons a l ih =>
    have e : (fun ρ => bStep a.liftE Ψ (Sum.elim ρ ε)) = bStep a fun ρ => Ψ (Sum.elim ρ ε) := by
      funext ρ x
      cases a with
      | unit U =>
        change (U (Sum.elim ρ ε ∘ Sum.inl) *ᵥ _) x = _
        rw [Sum.elim_comp_inl]
        rfl
      | meas q s =>
        change (if _ then _ else _) = (if _ then _ else _)
        rw [Sum.update_elim_inl, Sum.elim_inl]
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, e]

/-- **Instruments act linearly** on the families of states. -/
theorem _root_.HilbertStrip.CKFam.step_sum {X M T : Type} [Fintype X] [Fintype M] [DecidableEq M]
    (F : CKFam X M) (s : Finset T) (σ : T → M → Matrix X X ℂ) :
    F.step (∑ e ∈ s, σ e) = ∑ e ∈ s, F.step (σ e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext m'
    simp only [Finset.sum_empty, CKFam.step, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
      ite_self, Finset.sum_const_zero]
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, ← ih]
    funext m'
    simp only [CKFam.step, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp

variable [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)]
  [∀ k, DecidableEq (O k)] {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)}
  {out : ∀ k a, (J k a).Index → O k → F2}
  {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}

/-- **The dilation of a location acts on the reduced states as its instrument**, the records `E`
being dropped, when its ancillas are in `|0…0⟩` and its record slots are not yet written. -/
theorem mreduces_dsteps (hV : IsDilation J out V) (a : ILoc κ O A ι R)
    (j : O a.1 ⊕ Fin (m a.1) ↪ Z) {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ}
    {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ} (h : MReduces Ψ σ)
    (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (j w)) = 0)
    (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ o, ρ (.inl (a.2.2.1 o)) = 0) :
    MReduces (((dsteps V a j).map BStep.liftE).foldl (fun Ψ a => bStep a Ψ) Ψ)
      ((a.toCK J out).step σ) := by
  intro ρ x y
  simp only [foldl_liftE]
  set σε : (E → F2) → (R → F2) → Matrix (ι → F2) (ι → F2) ℂ := fun ε ρ => of fun x y =>
    ∑ z, Ψ (Sum.elim ρ ε) (Sum.elim x z) * star (Ψ (Sum.elim ρ ε) (Sum.elim y z)) with hσε
  have hσ : σ = ∑ ε, σε ε := by
    funext ρ
    ext x y
    rw [h ρ x y, Finset.sum_apply, Matrix.sum_apply]
    rfl
  have h2 := fun ε => reduces_dilation hV a j (Ψ := fun ρ => Ψ (Sum.elim ρ ε)) (σ := σε ε)
    (fun _ _ _ => rfl) (fun _ t ht => h0 _ t ht) (fun _ t ht => h1 _ t ht)
  rw [hσ, CKFam.step_sum, Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun ε _ => h2 ε ρ x y

omit [Fintype R] in
/-- **The measurement of an ancilla into an unwritten record slot of `E`** does not change the
reduced states with the records `E` dropped. -/
theorem mreduces_meas {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ}
    {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ} (h : MReduces Ψ σ) (z₀ : Z) (e : E)
    (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ρ (.inr e) = 0) :
    MReduces (bStep (.meas (.inr z₀) (.inr e)) Ψ) σ := by
  intro ρ x y
  rw [h ρ x y, Finset.sum_comm]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_)).symm
  set G : (E → F2) → ℂ := fun ε =>
    Ψ (Sum.elim ρ ε) (Sum.elim x z) * star (Ψ (Sum.elim ρ ε) (Sum.elim y z)) with hG
  have hG0 : ∀ ε, ε e ≠ 0 → G ε = 0 := fun ε hε => by
    by_cases hx : Ψ (Sum.elim ρ ε) (Sum.elim x z) = 0
    · simp [hG, hx]
    · exact absurd (h1 _ _ hx) hε
  have e1 : ∀ ε, bStep (.meas (.inr z₀) (.inr e)) Ψ (Sum.elim ρ ε) (Sum.elim x z) *
      star (bStep (.meas (.inr z₀) (.inr e)) Ψ (Sum.elim ρ ε) (Sum.elim y z)) =
        if ε e = z z₀ then G (Function.update ε e 0) else 0 := fun ε => by
    change (if _ then _ else _) * star (if _ then _ else _) = _
    rw [Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Sum.update_elim_inr]
    by_cases hε : z z₀ = ε e
    · rw [ite_eq_left hε, ite_eq_left hε, ite_eq_left hε.symm]
    · rw [ite_eq_right hε, ite_eq_right hε, ite_eq_right (Ne.symm hε), zero_mul]
  simp only [e1]
  set d : E → F2 := Pi.single e (z z₀)
  have e2 : ∀ ε : E → F2, (if (ε + d) e = z z₀ then G (Function.update (ε + d) e 0) else 0) =
      if ε e = 0 then G ε else 0 := fun ε => by
    have hd : (ε + d) e = ε e + z z₀ := by simp [d]
    have hu : Function.update (ε + d) e 0 = Function.update ε e 0 := by
      funext i
      by_cases hi : i = e
      · subst hi
        simp
      · simp [d, hi]
    rw [hd, hu]
    by_cases h0 : ε e = 0
    · have h2 : Function.update ε e 0 = ε := h0 ▸ Function.update_eq_self e ε
      simp [h0, h2]
    · have : ε e + z z₀ ≠ z z₀ := fun h' => h0 (by simpa using h')
      simp [h0, this]
  rw [(Fintype.sum_equiv (Equiv.addRight d) _ _ fun ε => (e2 ε).symm).symm, ← Finset.sum_filter]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun ε _ hε =>
    hG0 ε fun h' => hε (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

end Reduce

/-! ### Resets -/

section Reset

variable {Q R' : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R']

/-- The embedding of one qubit takes the value of that qubit. -/
@[simp] private theorem punit_apply {β : Type} (b : β) (u : PUnit) : punit b u = b := rfl

/-- **The reset `X^b` of the qubit `q`** adds `b` to the bit of `q`. -/
theorem embMat_resetU_mulVec (q : Q) (b : F2) (Φ : (Q → F2) → ℂ) (t : Q → F2) :
    (embMat (punit q) (resetU b).val *ᵥ Φ) t = Φ (t + Pi.single q b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (t + Pi.single q b)]
  · rw [embMat_apply, ite_eq_left, resetU_apply, ite_eq_left, one_mul]
    · funext u
      simp [add_assoc, CharTwo.add_self_eq_zero]
    · intro i hi
      have hiq : i ≠ q := fun h => hi () (by simp [h])
      simp [hiq]
  · intro s _ hs
    rw [embMat_apply]
    split_ifs with h
    · rw [resetU_apply, ite_eq_right, zero_mul]
      intro h'
      refine hs (funext fun i => ?_)
      by_cases hi : i = q
      · subst hi
        have e := congrFun h' ()
        simp only [Function.comp_apply, punit_apply, Pi.add_apply, Pi.single_eq_same] at e
        rw [Pi.add_apply, Pi.single_eq_same, e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact (h i fun _ => by simpa using Ne.symm hi).symm
    · rw [zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The reset `X^b` of `q`, `b` a function of the records, on the branches. -/
theorem bStep_reset (q : Q) (b : (R' → F2) → F2) (Ψ : (R' → F2) → (Q → F2) → ℂ) (ρ : R' → F2)
    (t : Q → F2) :
    bStep (.unit fun ρ => embMat (punit q) (resetU (b ρ)).val) Ψ ρ t =
      Ψ ρ (t + Pi.single q (b ρ)) :=
  embMat_resetU_mulVec q (b ρ) (Ψ ρ) t

/-- **A reset commutes with a unitary** that does not see the reset qubit. -/
theorem bStep_reset_unit_comm {U : (R' → F2) → Matrix (Q → F2) (Q → F2) ℂ} (q : Q)
    (b : (R' → F2) → F2)
    (hU : ∀ ρ t s, U ρ (t + Pi.single q (b ρ)) (s + Pi.single q (b ρ)) = U ρ t s)
    (Ψ : (R' → F2) → (Q → F2) → ℂ) :
    bStep (.unit fun ρ => embMat (punit q) (resetU (b ρ)).val) (bStep (.unit U) Ψ) =
      bStep (.unit U) (bStep (.unit fun ρ => embMat (punit q) (resetU (b ρ)).val) Ψ) := by
  funext ρ t
  rw [bStep_reset]
  set d : Q → F2 := Pi.single q (b ρ)
  change (U ρ *ᵥ Ψ ρ) (t + d) = (U ρ *ᵥ fun s => bStep _ Ψ ρ s) t
  simp only [bStep_reset, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun s => ?_
  have h2 := hU ρ (t + d) s
  rw [add_assoc t d d, F2.vec_add_self, add_zero] at h2
  rw [Equiv.coe_addRight, ← h2, add_assoc s d d, F2.vec_add_self, add_zero]

/-- The unitary of a dilation does not see a qubit it does not act on. -/
theorem embMat_add_add {κ : Type} [Fintype κ] (e : κ → Q) (M : Matrix (κ → F2) (κ → F2) ℂ)
    {d : Q → F2} (hd : ∀ k, d (e k) = 0) (t s : Q → F2) :
    embMat e M (t + d) (s + d) = embMat e M t s := by
  have h1 : ∀ u : Q → F2, (u + d) ∘ e = u ∘ e := fun u => funext fun k => by simp [hd k]
  simp only [embMat_apply, h1, Pi.add_apply, add_left_inj]

omit [DecidableEq R'] in
/-- **A unitary does not change a qubit it does not act on.** -/
theorem embMat_eq_of_ne_zero {κ : Type} [Fintype κ] (e : κ → Q) (M : Matrix (κ → F2) (κ → F2) ℂ)
    {q : Q} (hq : ∀ k, e k ≠ q) {t s : Q → F2} (h : embMat e M t s ≠ 0) : t q = s q := by
  rw [embMat_apply] at h
  by_contra hne
  exact h (ite_eq_right fun h' => hne (h' q hq))

/-- **The support of the branches after some steps** comes from that before them, the records
that the steps do not write being the same. -/
theorem exists_ne_zero_of_foldl {l : List (BStep Q R')} {Ψ : (R' → F2) → (Q → F2) → ℂ}
    {ρ : R' → F2} {t : Q → F2} (h : l.foldl (fun Ψ a => bStep a Ψ) Ψ ρ t ≠ 0) :
    ∃ ρ₀ t₀, Ψ ρ₀ t₀ ≠ 0 ∧ ∀ r, r ∉ l.filterMap BStep.slot → ρ₀ r = ρ r := by
  induction l generalizing Ψ with
  | nil => exact ⟨ρ, t, h, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ρ₁, t₁, h1, h2⟩ := ih h
    cases a with
    | unit U =>
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact ⟨ρ₁, s, right_ne_zero_of_mul hs, fun r hr => h2 r (by simpa [BStep.slot] using hr)⟩
    | meas q s =>
      have h3 : Ψ (Function.update ρ₁ s 0) t₁ ≠ 0 := by
        by_contra h4
        exact h1 (by simp [bStep, h4])
      refine ⟨_, t₁, h3, fun r hr => ?_⟩
      simp only [List.filterMap_cons, BStep.slot, List.mem_cons, not_or] at hr
      rw [Function.update_of_ne hr.1, h2 r hr.2]

end Reset

/-! ### Measurements and resets of ancillas -/

section Ancilla

variable [Fintype ι] [DecidableEq ι] [DecidableEq R] {Z E : Type} [Fintype Z] [DecidableEq Z]
  [Fintype E] [DecidableEq E]

/-- **The measurements of ancillas into unwritten record slots of `E`** do not change the reduced
states with the records `E` dropped. -/
theorem mreduces_foldl_meas {P : Type} (q : P → Z) (s : P ↪ E) {l : List P} (hl : l.Nodup)
    {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ} {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : MReduces Ψ σ) (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ o ∈ l, ρ (.inr (s o)) = 0) :
    MReduces ((l.map fun o => BStep.meas (.inr (q o)) (.inr (s o))).foldl
      (fun Ψ a => bStep a Ψ) Ψ) σ := by
  induction l generalizing Ψ with
  | nil => exact h
  | cons o l ih =>
    rw [List.map_cons, List.foldl_cons]
    refine ih hl.of_cons (mreduces_meas h _ _ fun ρ t ht => h1 ρ t ht o List.mem_cons_self)
      fun ρ t ht o' ho' => ?_
    have h2 : Ψ (Function.update ρ (.inr (s o)) 0) t ≠ 0 := by
      by_contra h3
      exact ht (by simp [bStep, h3])
    have h4 := h1 _ _ h2 o' (List.mem_cons_of_mem _ ho')
    have h5 : (Sum.inr (s o') : R ⊕ E) ≠ .inr (s o) := fun h' =>
      (List.nodup_cons.mp hl).1 (s.injective (Sum.inr_injective h') ▸ ho')
    rwa [Function.update_of_ne h5] at h4

/-- **A reset of an ancilla** does not change the reduced states. -/
theorem mreduces_reset {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ}
    {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ} (h : MReduces Ψ σ) (z₀ : Z)
    (b : (R ⊕ E → F2) → F2) :
    MReduces (bStep (.unit fun ρ => embMat (punit (Sum.inr z₀ : ι ⊕ Z)) (resetU (b ρ)).val) Ψ)
      σ := by
  have e1 : ∀ (v : ι → F2) (z : Z → F2) (β : F2), (Sum.elim v z : ι ⊕ Z → F2) +
      Pi.single (Sum.inr z₀) β = Sum.elim v (z + Pi.single z₀ β) := fun v z β => by
    funext i
    rcases i with i | i <;> simp [Pi.single_apply]
  intro ρ x y
  rw [h ρ x y]
  simp only [bStep_reset, e1]
  refine Finset.sum_congr rfl fun ε _ => ?_
  exact (Equiv.sum_comp (Equiv.addRight (Pi.single z₀ (b (Sum.elim ρ ε)))) fun z =>
    Ψ (Sum.elim ρ ε) (Sum.elim x z) * star (Ψ (Sum.elim ρ ε) (Sum.elim y z))).symm

/-- **Resets of ancillas** do not change the reduced states. -/
theorem mreduces_foldl_reset {W : Type} (j : W → Z) (b : W → (R ⊕ E → F2) → F2) (l : List W)
    {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ} {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : MReduces Ψ σ) :
    MReduces ((l.map fun w => BStep.unit fun ρ =>
      embMat (punit (Sum.inr (j w) : ι ⊕ Z)) (resetU (b w ρ)).val).foldl
        (fun Ψ a => bStep a Ψ) Ψ) σ := by
  induction l generalizing Ψ with
  | nil => exact h
  | cons w l ih => exact ih (mreduces_reset h _ _)

/-- **The ancillas are in `|0…0⟩` after their resets**: every ancilla reset by its record holds
this record before, and every other ancilla is in `|0⟩`. -/
theorem foldl_reset_support {R' W : Type} [DecidableEq R'] [DecidableEq W] (j : W ↪ Z)
    (b : W → (R' → F2) → F2) {l : List W} (hl : l.Nodup) {Ψ : (R' → F2) → (ι ⊕ Z → F2) → ℂ}
    (hΨ : ∀ ρ t, Ψ ρ t ≠ 0 → (∀ w, t (.inr (j w)) = if w ∈ l then b w ρ else 0) ∧
      ∀ z, (∀ w, j w ≠ z) → t (.inr z) = 0) {ρ : R' → F2} {t : ι ⊕ Z → F2}
    (h : (l.map fun w => BStep.unit fun ρ =>
      embMat (punit (Sum.inr (j w) : ι ⊕ Z)) (resetU (b w ρ)).val).foldl
        (fun Ψ a => bStep a Ψ) Ψ ρ t ≠ 0) : ∀ z, t (.inr z) = 0 := by
  induction l generalizing Ψ with
  | nil =>
    obtain ⟨h1, h2⟩ := hΨ ρ t h
    intro z
    by_cases hz : ∃ w, j w = z
    · obtain ⟨w, rfl⟩ := hz
      simpa using h1 w
    · exact h2 z fun w hw => hz ⟨w, hw⟩
  | cons w l ih =>
    rw [List.map_cons, List.foldl_cons] at h
    refine ih hl.of_cons (fun ρ t ht => ?_) h
    rw [bStep_reset] at ht
    obtain ⟨h1, h2⟩ := hΨ ρ _ ht
    have hw := (List.nodup_cons.mp hl).1
    refine ⟨fun v => ?_, fun z hz => ?_⟩
    · have h3 := h1 v
      by_cases hv : v = w
      · subst hv
        simp only [Pi.add_apply, Pi.single_eq_same, List.mem_cons_self, ite_true] at h3
        rw [ite_eq_right hw]
        simpa using h3
      · have h4 : (Sum.inr (j v) : ι ⊕ Z) ≠ .inr (j w) := fun h' =>
          hv (j.injective (Sum.inr_injective h'))
        rw [Pi.add_apply, Pi.single_eq_of_ne h4, add_zero] at h3
        rw [h3]
        simp [hv]
    · have h4 : (Sum.inr z : ι ⊕ Z) ≠ .inr (j w) := fun h' => hz w (Sum.inr_injective h').symm
      have h3 := h2 z hz
      rwa [Pi.add_apply, Pi.single_eq_of_ne h4, add_zero] at h3

omit [Fintype E] in
/-- **The support after measurements into record slots of `E`**: every measured ancilla holds its
record, and the branch comes from one with the same other records. -/
theorem foldl_meas_support {P : Type} (q : P → Z) (s : P ↪ E) {l : List P} (hl : l.Nodup)
    {Ψ : (R ⊕ E → F2) → (ι ⊕ Z → F2) → ℂ} {ρ : R ⊕ E → F2} {t : ι ⊕ Z → F2}
    (h : (l.map fun o => BStep.meas (.inr (q o)) (.inr (s o))).foldl (fun Ψ a => bStep a Ψ) Ψ ρ t
      ≠ 0) :
    (∀ o ∈ l, t (.inr (q o)) = ρ (.inr (s o))) ∧
      ∃ ρ₀, Ψ ρ₀ t ≠ 0 ∧ ∀ r, (∀ o ∈ l, r ≠ .inr (s o)) → ρ₀ r = ρ r := by
  induction l generalizing Ψ with
  | nil => exact ⟨by simp, ρ, h, fun _ _ => rfl⟩
  | cons o l ih =>
    rw [List.map_cons, List.foldl_cons] at h
    obtain ⟨h1, ρ₁, h2, h3⟩ := ih hl.of_cons h
    have ho : ∀ o' ∈ l, (Sum.inr (s o) : R ⊕ E) ≠ .inr (s o') := fun o' ho' h' =>
      (List.nodup_cons.mp hl).1 (s.injective (Sum.inr_injective h') ▸ ho')
    have h4 : t (.inr (q o)) = ρ₁ (.inr (s o)) ∧ Ψ (Function.update ρ₁ (.inr (s o)) 0) t ≠ 0 := by
      by_cases h5 : t (.inr (q o)) = ρ₁ (.inr (s o))
      · refine ⟨h5, fun h6 => h2 ?_⟩
        simp [bStep, h5, h6]
      · exact absurd (by simp [bStep, h5]) h2
    refine ⟨fun o' ho' => ?_, _, h4.2, fun r hr => ?_⟩
    · rcases List.mem_cons.mp ho' with rfl | ho'
      · exact h4.1.trans (h3 _ (ho))
      · exact h1 o' ho'
    · rw [Function.update_of_ne (hr o List.mem_cons_self)]
      exact h3 r fun o' ho' => hr o' (List.mem_cons_of_mem _ ho')

end Ancilla

/-! ### The dilated circuit -/

/-- **The records of the dilated circuit**: those of the circuit, and for every location the
records of its ancillas that are not in its outcome. -/
abbrev RR (m : K → ℕ) (R I : Type) : Type :=
  R ⊕ I × (Σ k, Fin (m k))

/-- **The record slots of the ancillas of a location**: its own record slots for the ancillas of
its outcome, new ones numbered by the location for the others. -/
def rslot (p : I × ILoc κ O A ι R) : O p.2.1 ⊕ Fin (m p.2.1) → RR m R I :=
  Sum.elim (fun o => .inl (p.2.2.2.1 o)) fun j => .inr (p.1, ⟨p.2.1, j⟩)

/-- The new record slots of a location. -/
def renv (p : I × ILoc κ O A ι R) : Fin (m p.2.1) ↪ I × (Σ k, Fin (m k)) :=
  ⟨fun j => (p.1, ⟨p.2.1, j⟩), fun _ _ h => by simpa using h⟩

/-- The readout of the dilated circuit with reused ancillas: the outcomes of the ancillas and their
new records are dropped. -/
def dRdR : (AQ O m ι ι ⊕ RR m R I → F2) → ι ⊕ R → F2 :=
  fun t => Sum.elim (fun q => t (.inl (.inl q))) fun s => t (.inr (.inl s))

theorem dRdR_elim (x : ι → F2) (z : ι × (Σ k, O k ⊕ Fin (m k)) → F2) (ρ : R → F2)
    (ε : I × (Σ k, Fin (m k)) → F2) :
    dRdR (Sum.elim (Sum.elim x z) (Sum.elim ρ ε)) = Sum.elim x ρ :=
  rfl

/-- **The law of the final measurements and records** of a run, read out as they are. -/
theorem brLaw_elim {Q R' : Type} [Fintype Q] [DecidableEq Q] [Fintype R'] [DecidableEq R']
    (l : List (BStep Q R')) (t : Q ⊕ R' → F2) :
    brLaw (fun x ρ => Sum.elim x ρ) l t = ‖brRun l (t ∘ Sum.inr) (t ∘ Sum.inl)‖ ^ 2 := by
  unfold brLaw
  rw [Finset.sum_eq_single (t ∘ Sum.inr), Finset.sum_eq_single (t ∘ Sum.inl),
    ite_eq_left (Sum.elim_comp_inl_inr t)]
  · exact fun x _ hx => ite_eq_right fun h => hx (by rw [← h, Sum.elim_comp_inl])
  · exact fun h => absurd (mem_univ _) h
  · exact fun ρ _ hρ => Finset.sum_eq_zero fun x _ =>
      ite_eq_right fun h => hρ (by rw [← h, Sum.elim_comp_inr])
  · exact fun h => absurd (mem_univ _) h

section Circuit

variable [∀ k, Nonempty (κ k)]

/-- **The ancillas of a location**: those of the kind of the location at its anchor. -/
noncomputable abbrev ranc (p : I × ILoc κ O A ι R) :
    O p.2.1 ⊕ Fin (m p.2.1) ↪ ι × (Σ k, O k ⊕ Fin (m k)) :=
  aemb O m (anchor p.2.1 p.2.2.1) p.2.1

/-- **The gate of a location**: the dilation of its kind on its qubits and the ancillas of its
anchor, chosen by the records of the circuit. -/
noncomputable def rgate (p : I × ILoc κ O A ι R) :
    AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I) :=
  .gate (.inl p.2.1) (p.2.2.1.sumMap (ranc p)) fun ρ => p.2.2.2.2 (ρ ∘ Sum.inl)

variable [∀ k, Fintype (O k)]

/-- The measurements of the ancillas of the outcome of a location into its record slots. -/
noncomputable def romeas (p : I × ILoc κ O A ι R) :
    List (AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)) :=
  (univ : Finset (O p.2.1)).toList.map fun o =>
    .meas (.inr (ranc p (.inl o))) (.inl (p.2.2.2.1 o))

/-- The measurements of the other ancillas of a location into its new record slots. -/
noncomputable def remeas (p : I × ILoc κ O A ι R) :
    List (AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)) :=
  (univ : Finset (Fin (m p.2.1))).toList.map fun j =>
    .meas (.inr (ranc p (.inr j))) (.inr (renv p j))

/-- **The measurements of the ancillas of a location.** -/
noncomputable def rmeas (p : I × ILoc κ O A ι R) :
    List (AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)) :=
  romeas p ++ remeas p

/-- **The resets of the ancillas of a location**, each by an `X` controlled by its record. -/
noncomputable def rreset (p : I × ILoc κ O A ι R) :
    List (AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)) :=
  (univ : Finset (O p.2.1 ⊕ Fin (m p.2.1))).toList.map fun w =>
    .gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w)

/-- **The steps of the dilated circuit**: for every step of the circuit its gates, then the
measurements of their ancillas, then the resets of these ancillas. -/
noncomputable def rlayers (c : List (List (I × ILoc κ O A ι R))) :
    List (List (AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I))) :=
  c.flatMap fun L => [L.map rgate, L.flatMap rmeas, L.flatMap rreset]

theorem flatten_rlayers (c : List (List (I × ILoc κ O A ι R))) :
    (rlayers (m := m) c).flatten =
      c.flatMap fun L => L.map rgate ++ L.flatMap rmeas ++ L.flatMap rreset := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [rlayers, List.flatMap_cons, List.flatten_append, List.flatMap_cons, ← ih]
    simp [rlayers]

/-- The measurements of a location measure its ancillas into their record slots. -/
theorem mem_rmeas {p : I × ILoc κ O A ι R} {a : AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)}
    (ha : a ∈ rmeas p) : ∃ w, a = .meas (.inr (ranc p w)) (rslot p w) := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨.inl o, rfl⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨.inr j, rfl⟩

/-- The resets of a location reset its ancillas. -/
theorem mem_rreset {p : I × ILoc κ O A ι R}
    {a : AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)} (ha : a ∈ rreset p) :
    ∃ w, a = .gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w) := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨w, rfl⟩

/-- The ancillas of a kind: those of its outcome, then the others. -/
noncomputable def wlist (k : K) : List (O k ⊕ Fin (m k)) :=
  (univ : Finset (O k)).toList.map Sum.inl ++ (univ : Finset (Fin (m k))).toList.map Sum.inr

theorem nodup_wlist (k : K) : (wlist (O := O) (m := m) k).Nodup := by
  refine List.nodup_append.mpr ⟨(nodup_toList _).map Sum.inl_injective,
    (nodup_toList _).map Sum.inr_injective, fun a ha b hb => ?_⟩
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

theorem rmeas_eq (p : I × ILoc κ O A ι R) :
    rmeas (m := m) p = (wlist p.2.1).map fun w => .meas (.inr (ranc p w)) (rslot p w) := by
  simp only [rmeas, romeas, remeas, wlist, List.map_append, List.map_map]
  rfl

omit [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] in
/-- The record slots of a location are different. -/
theorem rslot_injective (p : I × ILoc κ O A ι R) : Function.Injective (rslot (m := m) p) := by
  rintro (o | j) (o' | j') h <;>
    simp only [rslot, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, EmbeddingLike.apply_eq_iff_eq] at h ⊢ <;>
    exact h

/-- **The record slots written by the dilated circuit**: those of the ancillas of the locations. -/
theorem filterMap_slot_rlayers (c : List (List (I × ILoc κ O A ι R))) :
    (rlayers (m := m) c).flatten.filterMap AInstr.slot =
      c.flatten.flatMap fun p => (wlist p.2.1).map (rslot p) := by
  have h1 : ∀ p : I × ILoc κ O A ι R, (rmeas (m := m) p).filterMap AInstr.slot =
      (wlist p.2.1).map (rslot p) := fun p => by
    rw [rmeas_eq, List.filterMap_map, ← List.filterMap_eq_map]
    rfl
  rw [flatten_rlayers, List.filterMap_flatMap, List.flatten_eq_flatMap, List.flatMap_assoc]
  congr 1
  funext L
  have h2 : (L.map (rgate (m := m))).filterMap AInstr.slot = [] := by
    rw [List.filterMap_map, List.filterMap_eq_nil_iff]
    exact fun _ _ => rfl
  have h3 : ∀ p : I × ILoc κ O A ι R, (rreset (m := m) p).filterMap AInstr.slot = [] := fun p => by
    rw [rreset, List.filterMap_map, List.filterMap_eq_nil_iff]
    exact fun _ _ => rfl
  rw [List.filterMap_append, List.filterMap_append, h2, List.nil_append, List.filterMap_flatMap,
    List.filterMap_flatMap]
  simp [h1, h3]

omit [∀ k, Nonempty (κ k)] in
/-- The reset of a qubit acts on that qubit only. -/
theorem eq_of_mem_foot_reset [∀ k, Fintype (κ k)] {Q R' : Type} [DecidableEq Q] {a x : Q}
    {f : (R' → F2) → F2}
    (h : x ∈ AInstr.foot (κ := RK κ O m) (A := RA A) (.gate (.inr ()) (punit a) f)) : x = a := by
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp h
  rfl

omit [∀ k, Nonempty (κ k)] in
/-- **Different locations have different record slots** when they have different numbers and
the outcomes of the circuit have different slots. -/
theorem pairwise_rslot_ne {l : List (I × ILoc κ O A ι R)} (hI : (l.map Prod.fst).Nodup)
    (hs : (l.flatMap fun p => p.2.slots).Nodup) :
    l.Pairwise fun p q => ∀ w w', rslot (m := m) p w ≠ rslot q w' := by
  rw [List.Nodup, List.pairwise_map] at hI
  refine (hI.and (List.nodup_flatMap.mp hs).2).imp fun {p q} h w w' => ?_
  rcases w with o | j <;> rcases w' with o' | j'
  · exact fun e => h.2 (ILoc.mem_slots.mpr ⟨o, rfl⟩)
      (ILoc.mem_slots.mpr ⟨o', (Sum.inl_injective e).symm⟩)
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · intro e
    have e' : (Sum.inr (p.1, ⟨p.2.1, j⟩) : RR m R I) = .inr (q.1, ⟨q.2.1, j'⟩) := e
    exact h.1 (Prod.mk.inj (Sum.inr_injective e')).1

variable [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, DecidableEq (O k)] [Fintype K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Fintype I]
  [DecidableEq I] {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)}
  {out : ∀ k a, (J k a).Index → O k → F2}
  {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}

omit [∀ k, Fintype (O k)] [Fintype ι] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [∀ k, DecidableEq (κ k)] [∀ k, DecidableEq (O k)] [Fintype K] [DecidableEq K] in
/-- The anchor of a location is one of its qubits. -/
theorem anchor_mem_foot (p : I × ILoc κ O A ι R) :
    anchor p.2.1 p.2.2.1 ∈ p.2.foot :=
  Finset.mem_map_of_mem _ (mem_univ _)

omit [∀ k, Fintype (O k)] [Fintype ι] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [∀ k, DecidableEq (κ k)] [∀ k, DecidableEq (O k)] [Fintype K] [DecidableEq K] in
/-- **Locations on disjoint qubits have different ancillas.** -/
theorem ranc_ne {p q : I × ILoc κ O A ι R}
    (h : Disjoint p.2.foot q.2.foot) (w : O p.2.1 ⊕ Fin (m p.2.1)) (w' : O q.2.1 ⊕ Fin (m q.2.1)) :
    ranc (m := m) p w ≠ ranc q w' := fun h' => by
  have e : anchor p.2.1 p.2.2.1 = anchor q.2.1 q.2.2.1 := congrArg Prod.fst h'
  exact Finset.disjoint_left.mp h (anchor_mem_foot p) (e ▸ anchor_mem_foot q)

/-- **The steps of a location** on the branches: its gate, the measurements and the resets of its
ancillas. -/
noncomputable def rsteps (V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ)
    (p : I × ILoc κ O A ι R) : List (BStep (AQ O m ι ι) (RR m R I)) :=
  (rgate p :: (rmeas p ++ rreset p)).map (AInstr.toB (RV V))

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- The steps of a location: the dilation of its instrument with the records of the circuit, the
measurements of its other ancillas into its new record slots, and the resets. -/
theorem rsteps_eq (p : I × ILoc κ O A ι R) :
    rsteps V p = (dsteps V p.2 (ranc p)).map BStep.liftE ++
      ((univ : Finset (Fin (m p.2.1))).toList.map fun j =>
        BStep.meas (.inr (ranc p (.inr j))) (.inr (renv p j))) ++
      (univ : Finset (O p.2.1 ⊕ Fin (m p.2.1))).toList.map fun w => BStep.unit fun ρ =>
        embMat (punit (Sum.inr (ranc p w) : AQ O m ι ι)) (resetU (ρ (rslot p w))).val := by
  simp only [rsteps, rmeas, romeas, remeas, rreset, dsteps, List.map_cons, List.map_append,
    List.map_map, List.cons_append, List.append_assoc]
  rfl

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- The record slots written by the steps of a location are those of its ancillas. -/
theorem exists_rslot_of_mem_slot {p : I × ILoc κ O A ι R} {r : RR m R I}
    (h : r ∈ (rsteps V p).filterMap BStep.slot) : ∃ w, rslot p w = r := by
  obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_cons.mp hb with rfl | hb
  · exact absurd hr (by simp [rgate, AInstr.toB, BStep.slot])
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨w, rfl⟩ := mem_rmeas hb
    exact ⟨w, by simpa [AInstr.toB, BStep.slot] using hr⟩
  · obtain ⟨w, rfl⟩ := mem_rreset hb
    exact absurd hr (by simp [AInstr.toB, BStep.slot])

omit [Fintype R] [Fintype I] in
/-- **The support after the dilation of a location**, its ancillas in `|0⟩` and its record slots
unwritten before: the ancillas of its outcome hold their records, the other ancillas of the other
anchors are in `|0⟩`, and its new record slots are still unwritten. -/
theorem supp_dsteps_liftE (p : I × ILoc κ O A ι R) {Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ}
    (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ z, t (.inr z) = 0)
    (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, ρ (rslot p w) = 0) {ρ : RR m R I → F2}
    {t : AQ O m ι ι → F2}
    (h : ((dsteps V p.2 (ranc p)).map BStep.liftE).foldl (fun Ψ a => bStep a Ψ) Ψ ρ t ≠ 0) :
    (∀ o, t (.inr (ranc p (.inl o))) = ρ (.inl (p.2.2.2.1 o))) ∧
      (∀ z, (∀ w, ranc p w ≠ z) → t (.inr z) = 0) ∧ ∀ j, ρ (.inr (renv p j)) = 0 := by
  rw [← Sum.elim_comp_inl_inr ρ, foldl_liftE] at h
  have h0' : ∀ ρ' t, Ψ (Sum.elim ρ' (ρ ∘ Sum.inr)) t ≠ 0 → ∀ w, t (.inr (ranc p w)) = 0 :=
    fun ρ' t ht w => h0 _ t ht _
  obtain ⟨t', h2, h3⟩ := exists_of_foldl_dsteps_ne_zero p.2 (ranc p) h0' h
  refine ⟨fun o => ?_, fun z hz => (h3 z hz).symm.trans (h0 _ _ h2 z), fun j => h1 _ _ h2 (.inr j)⟩
  rw [← Sum.elim_comp_inl_inr t, foldl_dsteps p.2 (ranc p) h0'] at h
  split_ifs at h with hc
  · exact congrFun hc o
  · exact absurd rfl h

/-- **The steps of a location act on the reduced states as its instrument**, the new records being
dropped, when all the ancillas are in `|0⟩` and the record slots of the location are not yet
written; all the ancillas are in `|0⟩` again after them. -/
theorem mreduces_rsteps (hV : IsDilation J out V) (p : I × ILoc κ O A ι R)
    {Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ} {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : MReduces Ψ σ) (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ z, t (.inr z) = 0)
    (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, ρ (rslot p w) = 0) :
    MReduces ((rsteps V p).foldl (fun Ψ a => bStep a Ψ) Ψ) ((p.2.toCK J out).step σ) ∧
      ∀ ρ t, (rsteps V p).foldl (fun Ψ a => bStep a Ψ) Ψ ρ t ≠ 0 → ∀ z, t (.inr z) = 0 := by
  have hA := mreduces_dsteps hV p.2 (ranc p) h (fun ρ t ht w => h0 ρ t ht _)
    fun ρ t ht o => h1 ρ t ht (.inl o)
  have hB := mreduces_foldl_meas (fun j => ranc p (.inr j)) (renv p) (Finset.nodup_toList univ) hA
    fun ρ t ht j _ => (supp_dsteps_liftE p h0 h1 ht).2.2 j
  rw [rsteps_eq, List.foldl_append, List.foldl_append]
  refine ⟨mreduces_foldl_reset (ranc p) (fun w ρ => ρ (rslot p w)) _ hB, fun ρ t ht => ?_⟩
  refine foldl_reset_support (ranc p) (fun w ρ => ρ (rslot p w)) (Finset.nodup_toList univ)
    (fun ρ t ht => ?_) ht
  obtain ⟨hm, ρ₀, h2, h3⟩ := foldl_meas_support (fun j => ranc p (.inr j)) (renv p)
    (Finset.nodup_toList univ) ht
  obtain ⟨h4, h5, -⟩ := supp_dsteps_liftE p h0 h1 h2
  refine ⟨fun w => ?_, h5⟩
  rw [ite_eq_left (Finset.mem_toList.mpr (mem_univ w))]
  rcases w with o | j
  · exact (h4 o).trans (h3 _ fun _ _ => Sum.inl_ne_inr)
  · exact hm j (Finset.mem_toList.mpr (mem_univ j))

/-- **The steps of the locations one after the other act on the reduced states as their
instruments**, the new records being dropped, from a state with all the ancillas in `|0⟩` and the
record slots of the locations unwritten, when different locations have different record slots. -/
theorem mreduces_foldl_rsteps (hV : IsDilation J out V) {l : List (I × ILoc κ O A ι R)}
    (hl : l.Pairwise fun p q => ∀ w w', rslot (m := m) p w ≠ rslot q w')
    {Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ} {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ}
    (h : MReduces Ψ σ) (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ z, t (.inr z) = 0)
    (h1 : ∀ p ∈ l, ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, ρ (rslot p w) = 0) :
    MReduces ((l.flatMap (rsteps V)).foldl (fun Ψ a => bStep a Ψ) Ψ)
      ((l.map Prod.snd).foldl (fun σ a => (a.toCK J out).step σ) σ) := by
  induction l generalizing Ψ σ with
  | nil => exact h
  | cons p l ih =>
    rw [List.flatMap_cons, List.foldl_append, List.map_cons, List.foldl_cons]
    rw [List.pairwise_cons] at hl
    obtain ⟨hA, hB⟩ := mreduces_rsteps hV p h h0 (h1 p List.mem_cons_self)
    refine ih hl.2 hA hB fun q hq ρ t ht w => ?_
    obtain ⟨ρ₀, t₀, h2, h3⟩ := exists_ne_zero_of_foldl ht
    rw [← h3 _ fun hm => ?_]
    · exact h1 q (List.mem_cons_of_mem _ hq) ρ₀ t₀ h2 w
    · obtain ⟨w', hw'⟩ := exists_rslot_of_mem_slot hm
      exact hl.1 q hq w' w hw'

omit [Fintype R] [Fintype I] in
/-- **The measurement of an ancilla commutes with the gate of another location** of the same step:
the gate does not act on the ancilla and is not controlled by its record. -/
theorem comm_meas_rgate {p q : I × ILoc κ O A ι R} (hpq : Disjoint p.2.foot q.2.foot)
    (hf : ∀ r ∈ p.2.slots, ∀ ρ v, q.2.2.2.2 (Function.update ρ r v) = q.2.2.2.2 ρ)
    (w : O p.2.1 ⊕ Fin (m p.2.1)) (Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ) :
    bStep (.meas (.inr (ranc p w)) (rslot p w)) (bStep (AInstr.toB (RV V) (rgate q)) Ψ) =
      bStep (AInstr.toB (RV V) (rgate q)) (bStep (.meas (.inr (ranc p w)) (rslot p w)) Ψ) := by
  have hf' : ∀ ρ : RR m R I → F2, q.2.2.2.2 (Function.update ρ (rslot p w) 0 ∘ Sum.inl) =
      q.2.2.2.2 (ρ ∘ Sum.inl) := fun ρ => by
    rcases w with o | j
    · rw [rslot, Sum.elim_inl, Sum.update_inl_comp_inl]
      exact hf _ (ILoc.mem_slots.mpr ⟨o, rfl⟩) _ _
    · rw [rslot, Sum.elim_inr, Sum.update_inr_comp_inl]
  refine bStep_meas_unit_comm (U := fun ρ => embMat (q.2.2.1.sumMap (ranc q))
    (V q.2.1 (q.2.2.2.2 (ρ ∘ Sum.inl))).val) (fun ρ => ?_) (fun ρ x y h => ?_) Ψ
  · exact congrArg (fun a => embMat (q.2.2.1.sumMap (ranc q)) (V q.2.1 a).val) (hf' ρ)
  · refine embMat_eq_of_ne_zero _ _ (fun k => ?_) h
    rcases k with k | k
    · exact Sum.inl_ne_inr
    · exact fun h' => ranc_ne hpq w k (Sum.inr_injective h').symm

omit [Fintype R] [Fintype I] in
/-- **The reset of an ancilla commutes with the gate of another location** of the same step: the
gate does not act on the ancilla. -/
theorem comm_reset_rgate {p q : I × ILoc κ O A ι R} (hpq : Disjoint p.2.foot q.2.foot)
    (w : O p.2.1 ⊕ Fin (m p.2.1)) (Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ) :
    bStep (AInstr.toB (RV V) (.gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w)))
        (bStep (AInstr.toB (RV V) (rgate q)) Ψ) =
      bStep (AInstr.toB (RV V) (rgate q)) (bStep (AInstr.toB (RV V)
        (.gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w))) Ψ) := by
  refine bStep_reset_unit_comm (U := fun ρ => embMat (q.2.2.1.sumMap (ranc q))
    (V q.2.1 (q.2.2.2.2 (ρ ∘ Sum.inl))).val) (.inr (ranc p w)) (fun ρ => ρ (rslot p w))
    (fun ρ t s => embMat_add_add _ _ (fun k => ?_) t s) Ψ
  refine Pi.single_eq_of_ne ?_ _
  rcases k with k | k
  · exact Sum.inl_ne_inr
  · exact fun h' => ranc_ne hpq w k (Sum.inr_injective h').symm

omit [Fintype R] [Fintype I] in
/-- **The reset of an ancilla commutes with the measurement of an ancilla of another location**
into another record slot. -/
theorem comm_reset_meas {p q : I × ILoc κ O A ι R} (hpq : Disjoint p.2.foot q.2.foot)
    (w : O p.2.1 ⊕ Fin (m p.2.1)) (w' : O q.2.1 ⊕ Fin (m q.2.1)) (hs : rslot p w ≠ rslot q w')
    (Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ) :
    bStep (AInstr.toB (RV V) (.gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w)))
        (bStep (.meas (.inr (ranc q w')) (rslot q w')) Ψ) =
      bStep (.meas (.inr (ranc q w')) (rslot q w')) (bStep (AInstr.toB (RV V)
        (.gate (.inr ()) (punit (.inr (ranc p w))) fun ρ => ρ (rslot p w))) Ψ) := by
  refine (bStep_meas_unit_comm (U := fun ρ => embMat (punit (Sum.inr (ranc p w) : AQ O m ι ι))
    (resetU (ρ (rslot p w))).val) (fun ρ => ?_) (fun ρ x y h => ?_) Ψ).symm
  · rw [Function.update_of_ne hs]
  · exact embMat_eq_of_ne_zero _ _ (fun _ h' => ranc_ne hpq w w' (Sum.inr_injective h')) h

/-- Moving two blocks of steps past two others. -/
theorem foldl_shuffle {Q R' : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R']
    {a b c d e f : List (BStep Q R')}
    (h1 : ∀ x ∈ b, ∀ y ∈ c, ∀ Ψ, bStep y (bStep x Ψ) = bStep x (bStep y Ψ))
    (h2 : ∀ x ∈ b ++ d, ∀ y ∈ e, ∀ Ψ, bStep y (bStep x Ψ) = bStep x (bStep y Ψ))
    (Ψ : (R' → F2) → (Q → F2) → ℂ) :
    (a ++ b ++ c ++ d ++ e ++ f).foldl (fun Ψ a => bStep a Ψ) Ψ =
      (a ++ c ++ e ++ (b ++ d ++ f)).foldl (fun Ψ a => bStep a Ψ) Ψ := by
  have hA := foldl_bStep_append_comm h1
  have hB := foldl_bStep_append_comm h2
  simp only [List.foldl_append] at hA hB ⊢
  rw [hA, hB]

omit [Fintype R] [Fintype I] in
/-- **The gates, measurements and resets of a step are the steps of its locations one after the
other**: the locations of a step have their own qubits, ancillas and record slots and do not read
the outcomes of the same step. -/
theorem foldl_rlayer {L : List (I × ILoc κ O A ι R)}
    (hd : L.Pairwise fun p q => Disjoint p.2.foot q.2.foot)
    (hs : L.Pairwise fun p q => ∀ w w', rslot (m := m) p w ≠ rslot q w')
    (hc : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ q.2.slots, ∀ ρ v,
      p.2.2.2.2 (Function.update ρ r v) = p.2.2.2.2 ρ)
    (Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ) :
    ((L.map rgate ++ L.flatMap rmeas ++ L.flatMap rreset).map (AInstr.toB (RV V))).foldl
        (fun Ψ a => bStep a Ψ) Ψ = (L.flatMap (rsteps V)).foldl (fun Ψ a => bStep a Ψ) Ψ := by
  induction L generalizing Ψ with
  | nil => rfl
  | cons p L ih =>
    rw [List.pairwise_cons] at hd hs
    have h1 : ∀ x ∈ (L.map rgate).map (AInstr.toB (RV V)), ∀ y ∈ (rmeas p).map (AInstr.toB (RV V)),
        ∀ Ψ, bStep y (bStep x Ψ) = bStep x (bStep y Ψ) := by
      intro x hx y hy Ψ
      obtain ⟨_, hq', rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
      obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hy
      obtain ⟨w, rfl⟩ := mem_rmeas hw
      exact comm_meas_rgate (hd.1 q hq) (fun r hr ρ v => hc q (List.mem_cons_of_mem _ hq) p
        List.mem_cons_self r hr ρ v) w Ψ
    have h2 : ∀ x ∈ (L.map rgate).map (AInstr.toB (RV V)) ++
        (L.flatMap rmeas).map (AInstr.toB (RV V)), ∀ y ∈ (rreset p).map (AInstr.toB (RV V)),
        ∀ Ψ, bStep y (bStep x Ψ) = bStep x (bStep y Ψ) := by
      intro x hx y hy Ψ
      obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hy
      obtain ⟨w, rfl⟩ := mem_rreset hw
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨_, hq', rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
        exact comm_reset_rgate (hd.1 q hq) w Ψ
      · obtain ⟨_, hx', rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, hx''⟩ := List.mem_flatMap.mp hx'
        obtain ⟨w', rfl⟩ := mem_rmeas hx''
        exact comm_reset_meas (hd.1 q hq) w w' (hs.1 q hq w w') Ψ
    have e : ((p :: L).map rgate ++ (p :: L).flatMap rmeas ++ (p :: L).flatMap rreset).map
        (AInstr.toB (RV V)) = [AInstr.toB (RV V) (rgate p)] ++ (L.map rgate).map (AInstr.toB (RV V))
          ++ (rmeas p).map (AInstr.toB (RV V)) ++ (L.flatMap rmeas).map (AInstr.toB (RV V)) ++
          (rreset p).map (AInstr.toB (RV V)) ++ (L.flatMap rreset).map (AInstr.toB (RV V)) := by
      simp
    have e2 : rsteps V p = [AInstr.toB (RV V) (rgate p)] ++ (rmeas p).map (AInstr.toB (RV V)) ++
        (rreset p).map (AInstr.toB (RV V)) := by
      simp [rsteps]
    rw [e, foldl_shuffle h1 h2, List.foldl_append, List.flatMap_cons,
      List.foldl_append (l := rsteps V p), ← ih hd.2 hs.2 fun p hp q hq =>
        hc p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq), e2, List.map_append,
      List.map_append]

omit [Fintype R] [Fintype I] in
/-- **The steps of the dilated circuit are the steps of the locations one after the other.** -/
theorem foldl_rlayers {c : List (List (I × ILoc κ O A ι R))}
    (hd : ∀ L ∈ c, L.Pairwise fun p q => Disjoint p.2.foot q.2.foot)
    (hs : ∀ L ∈ c, L.Pairwise fun p q => ∀ w w', rslot (m := m) p w ≠ rslot q w')
    (hc : ∀ L ∈ c, ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ q.2.slots, ∀ ρ v,
      p.2.2.2.2 (Function.update ρ r v) = p.2.2.2.2 ρ)
    (Ψ : (RR m R I → F2) → (AQ O m ι ι → F2) → ℂ) :
    ((rlayers c).flatten.map (AInstr.toB (RV V))).foldl (fun Ψ a => bStep a Ψ) Ψ =
      (c.flatten.flatMap (rsteps V)).foldl (fun Ψ a => bStep a Ψ) Ψ := by
  rw [flatten_rlayers]
  induction c generalizing Ψ with
  | nil => rfl
  | cons L c ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append,
      foldl_rlayer (hd L List.mem_cons_self) (hs L List.mem_cons_self) (hc L List.mem_cons_self),
      List.flatten_cons, List.flatMap_append, List.foldl_append]
    exact ih (fun L hL => hd L (List.mem_cons_of_mem _ hL))
      (fun L hL => hs L (List.mem_cons_of_mem _ hL))
      (fun L hL => hc L (List.mem_cons_of_mem _ hL)) _

omit [∀ k, DecidableEq (κ k)] [Fintype ι] [Fintype R] [DecidableEq R] [Fintype I] [Fintype K]
  [DecidableEq I] in
/-- **The steps of the dilated circuit act on disjoint qubits.** -/
theorem layersDisj_rlayers {c : List (List (I × ILoc κ O A ι R))}
    (hd : LayersDisj ILoc.foot (c.map (List.map Prod.snd))) :
    LayersDisj AInstr.foot (rlayers (m := m) c) := by
  intro L' hL'
  obtain ⟨L, hL, h⟩ := List.mem_flatMap.mp hL'
  have hdL := hd _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
  rw [List.pairwise_map] at hdL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [List.pairwise_map]
    refine hdL.imp fun {p q} h => Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hy
    rcases u with u | u <;> rcases v with v | v
    · exact Finset.disjoint_left.mp h (Finset.mem_map_of_mem _ (mem_univ u))
        (Finset.mem_map.mpr ⟨v, mem_univ _, Sum.inl_injective hv⟩)
    · exact Sum.inr_ne_inl hv
    · exact Sum.inl_ne_inr hv
    · exact ranc_ne h u v (Sum.inr_injective hv).symm
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, hdL.imp fun {p q} h x hx y hy => ?_⟩
    · rw [rmeas_eq, List.pairwise_map]
      exact (nodup_wlist _).imp fun hw => Finset.disjoint_singleton.mpr fun e =>
        hw ((ranc p).injective (Sum.inr_injective e))
    · obtain ⟨w, rfl⟩ := mem_rmeas hx
      obtain ⟨w', rfl⟩ := mem_rmeas hy
      exact Finset.disjoint_singleton.mpr fun e => ranc_ne h w w' (Sum.inr_injective e)
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, hdL.imp fun {p q} h x hx y hy => ?_⟩
    · rw [rreset, List.pairwise_map]
      exact (nodup_toList _).imp fun hw => Finset.disjoint_left.mpr fun x hx hy =>
        hw ((ranc p).injective (Sum.inr_injective
          ((eq_of_mem_foot_reset hx).symm.trans (eq_of_mem_foot_reset hy))))
    · obtain ⟨w, rfl⟩ := mem_rreset hx
      obtain ⟨w', rfl⟩ := mem_rreset hy
      exact Finset.disjoint_left.mpr fun x hx hy => ranc_ne h w w' (Sum.inr_injective
        ((eq_of_mem_foot_reset hx).symm.trans (eq_of_mem_foot_reset hy)))

omit [∀ k, DecidableEq (κ k)] [Fintype ι] [Fintype R] [DecidableEq R] [Fintype I] in
/-- **The dilated circuit with reused ancillas** of a circuit of instruments in time steps whose
locations have different numbers: an ideal adaptive circuit of unitary gates, resets and `Z`
measurements, with the ancillas of a location measured and reset after it. -/
noncomputable def dilRC (c : List (List (I × ILoc κ O A ι R)))
    (hc : IsICircuit (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup) :
    ACircuit (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I) where
  layers := rlayers c
  nodup := by
    rw [filterMap_slot_rlayers]
    have hs := hc.2.1
    rw [← List.map_flatten, List.flatMap_map] at hs
    refine List.nodup_flatMap.mpr ⟨fun p _ => (nodup_wlist _).map (rslot_injective p), ?_⟩
    exact (pairwise_rslot_ne hI hs).imp fun h a ha hb => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w', -, hw'⟩ := List.mem_map.mp hb
      exact h w w' hw'.symm
  disj := layersDisj_rlayers hc.1

/-- **The outcome law of a circuit of instruments is that of its dilation with reused ancillas**,
the outcomes of the ancillas and their new records being dropped (Definition 10.1). -/
theorem iLaw_eq_sum_dilRC (hV : IsDilation J out V) (c : List (List (I × ILoc κ O A ι R)))
    (hc : IsICircuit (c.map (List.map Prod.snd))) (hI : (c.flatten.map Prod.fst).Nodup)
    (y : ι ⊕ R → F2) :
    iLaw J out (c.map (List.map Prod.snd)).flatten y =
      ∑ t with dRdR t = y, aLaw (RV V) (dilRC (m := m) c hc hI) t := by
  have hfl : (c.map (List.map Prod.snd)).flatten = c.flatten.map Prod.snd := by
    rw [List.map_flatten]
  have hsl : (c.flatten.flatMap fun p => p.2.slots).Nodup := by
    have h := hc.2.1
    rwa [hfl, List.flatMap_map] at h
  have e0 : ∀ {α β : Type} (u : α → F2) (v : β → F2), Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 :=
    fun u v => ⟨fun h => ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩,
      fun h => by rw [h.1, h.2, Sum.elim_zero_zero]⟩
  have h0 : MReduces (Z := ι × (Σ k, O k ⊕ Fin (m k))) (E := I × (Σ k, Fin (m k)))
      (fun (ρ : RR m R I → F2) (x : AQ O m ι ι → F2) => if ρ = 0 ∧ x = 0 then (1 : ℂ) else 0)
      (fun ρ => if ρ = 0 then single 0 0 1 else 0) := by
    intro ρ x y
    rw [Finset.sum_eq_single 0 (fun ε _ hε => Finset.sum_eq_zero fun z _ => by simp [e0, hε])
      (fun h => absurd (mem_univ _) h)]
    by_cases hρ : ρ = 0
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hρ, e0, hx, hy, single, eq_comm]
    · simp [hρ, e0]
  have hz : ∀ (ρ : RR m R I → F2) (t : AQ O m ι ι → F2),
      (if ρ = 0 ∧ t = 0 then (1 : ℂ) else 0) ≠ 0 → ρ = 0 ∧ t = 0 := fun ρ t ht => by
    by_contra h
    exact ht (ite_eq_right h)
  have h1 : MReduces (brRun ((dilRC (m := m) c hc hI).layers.flatten.map (AInstr.toB (RV V))))
      (iRun J out (c.map (List.map Prod.snd)).flatten) := by
    rw [hfl, brRun, iRun, show (dilRC (m := m) c hc hI).layers = rlayers c from rfl,
      foldl_rlayers (fun L hL => (List.pairwise_map (f := Prod.snd)).mp
          (hc.1 _ (List.mem_map.mpr ⟨L, hL, rfl⟩)))
        (fun L hL => List.Pairwise.sublist (List.sublist_flatten_of_mem hL)
          (pairwise_rslot_ne hI hsl))
        fun L hL p hp q hq => hc.2.2 _ (List.mem_map.mpr ⟨L, hL, rfl⟩) p.2
          (List.mem_map.mpr ⟨p, hp, rfl⟩) q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)]
    exact mreduces_foldl_rsteps hV (pairwise_rslot_ne hI hsl) h0
      (fun ρ t ht z => by rw [(hz ρ t ht).2]; rfl) fun p _ ρ t ht w => by rw [(hz ρ t ht).1]; rfl
  have hy : ∀ (x : ι → F2) (ρ : R → F2), Sum.elim x ρ = y ↔ x = y ∘ Sum.inl ∧ ρ = y ∘ Sum.inr :=
    fun x ρ => ⟨fun h => ⟨by rw [← h, Sum.elim_comp_inl], by rw [← h, Sum.elim_comp_inr]⟩,
      fun h => by rw [h.1, h.2, Sum.elim_comp_inl_inr]⟩
  have hL : ∀ a : ℂ, (a * star a).re = ‖a‖ ^ 2 := fun a => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [iLaw, h1, Complex.re_sum, Finset.sum_filter]
  simp only [Complex.re_sum, hL, aLaw, brLaw_elim, sum_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, dRdR_elim]
  rw [Finset.sum_eq_single (y ∘ Sum.inl), Finset.sum_comm]
  · refine Finset.sum_congr rfl fun z _ => ?_
    symm
    rw [Finset.sum_eq_single (y ∘ Sum.inr)]
    · exact Finset.sum_congr rfl fun ε _ => ite_eq_left (Sum.elim_comp_inl_inr y)
    · exact fun ρ _ hρ => Finset.sum_eq_zero fun ε _ => ite_eq_right fun h => hρ ((hy _ ρ).mp h).2
    · exact fun h => absurd (mem_univ _) h
  · exact fun x _ hx => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun ρ _ =>
      Finset.sum_eq_zero fun ε _ => ite_eq_right fun h => hx ((hy x ρ).mp h).1
  · exact fun h => absurd (mem_univ _) h

end Circuit

/-! ### The size of the dilated circuit -/

/-- **Wait locations of a refined circuit**: when every step of `c'` using `q'` lies in a block
of `b` steps of `c'` whose step of `c` uses `q`, the qubit `q'` waits at most `b` times as often as
`q` waits or is used. -/
theorem waitsOn_le_of_div {α β Q Q' : Type} [DecidableEq Q] [DecidableEq Q']
    {foot : α → Finset Q} {foot' : β → Finset Q'} {c : List (List α)}
    {c' : List (List β)} {q : Q} {q' : Q'} {b : ℕ} (hb : 0 < b)
    (h : ∀ s ∈ stepsOn foot' c' q', s / b ∈ stepsOn foot c q) :
    waitsOn foot' c' q' ≤ b * (waitsOn foot c q + (stepsOn foot c q).card) := by
  have h1 : ∀ W : Finset ℕ, W.card ≤ b * (W.image (· / b)).card := by
    refine fun W => Finset.card_le_mul_card_image _ _ fun t _ => ?_
    refine (Finset.card_le_card (t := Finset.Ico (b * t) (b * t + b)) fun s hs => ?_).trans
      (by simp)
    have e := (Finset.mem_filter.mp hs).2
    have h2 := Nat.mul_div_le s b
    have h3 := Nat.lt_mul_div_succ s hb
    rw [e] at h2 h3
    rw [mul_add, mul_one] at h3
    exact Finset.mem_Ico.mpr ⟨h2, h3⟩
  refine (h1 _).trans (Nat.mul_le_mul_left _ ?_)
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨-, -, ⟨s₁, h₁, hs₁⟩, s₂, h₂, hs₂⟩ := Finset.mem_filter.mp hs
  have m₁ := h s₁ h₁
  have m₂ := h s₂ h₂
  by_cases h3 : s / b ∈ stepsOn foot c q
  · exact Finset.mem_union_right _ h3
  · have h4 : s₁ / b ≠ s / b := fun h => h3 (h ▸ m₁)
    have h5 : s₂ / b ≠ s / b := fun h => h3 (h ▸ m₂)
    have h6 : s₁ / b ≤ s / b := Nat.div_le_div_right hs₁.le
    have h7 : s / b ≤ s₂ / b := Nat.div_le_div_right hs₂.le
    have h8 := Finset.mem_range.mp (Finset.mem_filter.mp m₂).1
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3,
      ⟨s₁ / b, m₁, by omega⟩, s₂ / b, m₂, by omega⟩)

section Size

variable [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)]

/-- The number of steps of the dilated circuit. -/
theorem length_rlayers (c : List (List (I × ILoc κ O A ι R))) :
    (rlayers (m := m) c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [rlayers, List.flatMap_cons, List.length_append, ← rlayers, ih]
    simp only [List.length_cons, List.length_nil]
    ring

/-- **The steps of the dilated circuit**: the step `3 t + i` comes from the step `t`. -/
theorem exists_of_mem_getD_rlayers {c : List (List (I × ILoc κ O A ι R))} {s : ℕ}
    {a : AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)} (ha : a ∈ (rlayers c).getD s []) :
    ∃ p ∈ c.getD (s / 3) [], a ∈ rgate p :: (rmeas p ++ rreset p) := by
  induction c generalizing s with
  | nil => exact absurd ha (by simp [rlayers])
  | cons L c ih =>
    rw [rlayers, List.flatMap_cons, ← rlayers] at ha
    by_cases hs : s < 3
    · have hl : s < ([L.map rgate, L.flatMap rmeas, L.flatMap rreset] ++ rlayers (m := m) c).length
          := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [List.getD_eq_getElem _ _ hl] at ha
      rw [show s / 3 = 0 by omega, List.getD_cons_zero]
      interval_cases s
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact ⟨p, hp, List.mem_cons_self⟩
      · obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
        exact ⟨p, hp, List.mem_cons_of_mem _ (List.mem_append_left _ ha)⟩
      · obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
        exact ⟨p, hp, List.mem_cons_of_mem _ (List.mem_append_right _ ha)⟩
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by simp)] at ha
      obtain ⟨p, hp, h⟩ := ih (s := s) (by simpa using ha)
      refine ⟨p, ?_, h⟩
      rwa [show (s + 3) / 3 = s / 3 + 1 by omega, List.getD_cons_succ]

/-- The number of instructions of the dilated circuit. -/
theorem length_flatten_rlayers_le [Fintype K] (c : List (List (I × ILoc κ O A ι R))) :
    (rlayers (m := m) c).flatten.length ≤
      c.flatten.length * (1 + 2 * Fintype.card (Σ k, O k ⊕ Fin (m k))) := by
  have hM : ∀ k, Fintype.card (O k) + m k ≤ Fintype.card (Σ k, O k ⊕ Fin (m k)) := fun k => by
    rw [Fintype.card_sigma]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun k => Fintype.card (O k ⊕ Fin (m k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    rw [Fintype.card_sum, Fintype.card_fin]
  have h1 : ∀ p : I × ILoc κ O A ι R, (rmeas (m := m) p).length + (rreset (m := m) p).length ≤
      2 * Fintype.card (Σ k, O k ⊕ Fin (m k)) := fun p => by
    rw [rmeas_eq, rreset, List.length_map, List.length_map, wlist, List.length_append,
      List.length_map, List.length_map, Finset.length_toList, Finset.length_toList,
      Finset.length_toList, Finset.card_univ, Finset.card_univ, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin]
    have := hM p.2.1
    omega
  rw [flatten_rlayers]
  induction c with
  | nil => simp
  | cons L c ih =>
    have h2 : (L.flatMap (rmeas (m := m))).length + (L.flatMap (rreset (m := m))).length ≤
        L.length * (2 * Fintype.card (Σ k, O k ⊕ Fin (m k))) := by
      induction L with
      | nil => simp
      | cons p L ihL =>
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
          List.length_cons]
        have := h1 p
        nlinarith
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_append,
      List.length_map, List.flatten_cons, List.length_append]
    nlinarith

/-- The qubit of the circuit carrying a qubit of the dilated circuit: itself, or the anchor of
an ancilla. -/
def aqBase : AQ O m ι ι → ι :=
  Sum.elim id Prod.fst

variable [∀ k, Fintype (κ k)] [DecidableEq ι] [DecidableEq K] [∀ k, DecidableEq (O k)]

/-- **The qubits of the steps of a location** are carried by its qubits. -/
theorem aqBase_mem_foot {p : I × ILoc κ O A ι R}
    {a : AInstr (RK κ O m) (RA A) (AQ O m ι ι) (RR m R I)}
    (ha : a ∈ rgate p :: (rmeas p ++ rreset p)) {q : AQ O m ι ι} (hq : q ∈ AInstr.foot a) :
    aqBase q ∈ p.2.foot := by
  rcases List.mem_cons.mp ha with rfl | ha
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hq
    rcases u with u | u
    · exact Finset.mem_map_of_mem _ (mem_univ u)
    · exact anchor_mem_foot p
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨w, rfl⟩ := mem_rmeas ha
    rw [Finset.mem_singleton.mp hq]
    exact anchor_mem_foot p
  · obtain ⟨w, rfl⟩ := mem_rreset ha
    rw [eq_of_mem_foot_reset hq]
    exact anchor_mem_foot p

/-- **The wait locations of a qubit of the dilated circuit** are at most three times the steps
of its carrier in which it waits or is used. -/
theorem waitsOn_rlayers_le (c : List (List (I × ILoc κ O A ι R))) (q : AQ O m ι ι) :
    waitsOn AInstr.foot (rlayers (m := m) c) q ≤
      3 * (waitsOn (fun p => p.2.foot) c (aqBase q) +
        (stepsOn (fun p => p.2.foot) c (aqBase q)).card) := by
  refine waitsOn_le_of_div (by norm_num) fun s hs => ?_
  obtain ⟨h1, a, ha, hq⟩ := Finset.mem_filter.mp hs
  rw [Finset.mem_range, length_rlayers] at h1
  obtain ⟨p, hp, hap⟩ := exists_of_mem_getD_rlayers ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p, hp, aqBase_mem_foot hap hq⟩

variable [Fintype ι]

/-- **The size of the dilated circuit with reused ancillas** is at most `3 (1 + M) (1 + A₀)` times
that of the circuit, `M` the number of ancillas of all kinds and `A₀` a bound on the numbers of
qubits of the kinds. -/
theorem sizeT_rlayers_le [Fintype K] (c : List (List (I × ILoc κ O A ι R))) {A₀ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ A₀) :
    sizeT AInstr.foot (rlayers (m := m) c) ≤
      3 * (1 + Fintype.card (Σ k, O k ⊕ Fin (m k))) * (1 + A₀) *
        sizeT ILoc.foot (c.map (List.map Prod.snd)) := by
  rw [sizeT_map]
  set M := Fintype.card (Σ k, O k ⊕ Fin (m k))
  have h1 := length_flatten_rlayers_le (m := m) c
  have h2 : ∑ q : AQ O m ι ι, waitsOn AInstr.foot (rlayers (m := m) c) q ≤
      3 * (1 + M) * (∑ q, waitsOn (fun p => p.2.foot) c q + A₀ * c.flatten.length) := by
    have h3 := sum_card_stepsOn_le (fun p : I × ILoc κ O A ι R => p.2.foot) c (A := A₀)
      fun p => by rw [ILoc.foot, Finset.card_map, Finset.card_univ]; exact hA _
    refine (Finset.sum_le_sum fun q _ => waitsOn_rlayers_le c q).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [aqBase, Sum.elim_inl, Sum.elim_inr, id, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    nlinarith
  have h4 : Fintype.card (AQ O m ι ι) = Fintype.card ι * (1 + M) := by
    rw [Fintype.card_sum, Fintype.card_prod]
    ring
  unfold sizeT
  rw [h4]
  change _ ≤ _ * (c.flatten.length + 2 * Fintype.card ι +
    ∑ q, waitsOn (fun p => p.2.foot) c q)
  set W := ∑ q, waitsOn (fun p : I × ILoc κ O A ι R => p.2.foot) c q
  set N := c.flatten.length
  nlinarith [Nat.zero_le (M * W), Nat.zero_le (A₀ * W), Nat.zero_le (M * Fintype.card ι),
    Nat.zero_le (A₀ * Fintype.card ι), Nat.zero_le (M * A₀ * N), Nat.zero_le (M * A₀ * W),
    Nat.zero_le (M * A₀ * Fintype.card ι)]

end Size

/-! ### The locations numbered in order -/

section Tagged

variable [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, Fintype (κ k)] [∀ k, DecidableEq (O k)]
  [Fintype K] [DecidableEq K] [DecidableEq ι] [DecidableEq R]

/-- **The dilation of a circuit of instruments with reused ancillas**, its locations numbered in
order. Its register is the qubits of the circuit with the ancillas of the kinds at every qubit. -/
noncomputable def dilR (m : K → ℕ) (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) :
    ACircuit (RK κ O m) (RA A) (AQ O m ι ι) (RR m R (Fin (c.flatten.length + 1))) :=
  dilRC (tag c.flatten.length 0 c) (by rwa [map_snd_tag]) (nodup_tag c)

variable [Fintype ι]

/-- **The size of the dilation with reused ancillas** is at most `3 (1 + M) (1 + A₀)` times that
of the circuit, `M` the number of ancillas of all kinds and `A₀` a bound on the numbers of qubits of
the kinds. -/
theorem size_dilR_le (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) {A₀ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ A₀) :
    (dilR m c hc).size ≤
      3 * (1 + Fintype.card (Σ k, O k ⊕ Fin (m k))) * (1 + A₀) * sizeT ILoc.foot c := by
  have h := sizeT_rlayers_le (m := m) (tag c.flatten.length 0 c) hA
  rwa [map_snd_tag] at h

variable [∀ k, DecidableEq (κ k)] [Fintype R] {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)}
  {out : ∀ k a, (J k a).Index → O k → F2}
  {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}

/-- **The outcome law of a circuit of instruments is that of its dilation with reused ancillas**,
the outcomes of the ancillas and their records being dropped (Definition 10.1). -/
theorem iLaw_eq_sum_dilR (hV : IsDilation J out V) (c : List (List (ILoc κ O A ι R)))
    (hc : IsICircuit c) (y : ι ⊕ R → F2) :
    iLaw J out c.flatten y = ∑ t with dRdR t = y, aLaw (RV V) (dilR m c hc) t := by
  have e := iLaw_eq_sum_dilRC hV (tag c.flatten.length 0 c) (by rwa [map_snd_tag]) (nodup_tag c) y
  simp only [map_snd_tag] at e
  exact e

end Tagged

end CRec
