/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Confined
import FTQCLean.FT.Universal.Bridge

/-!
# The final states of a program under faults at its injections

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections 13.5
and 15.8.3. The program of a circuit with feed-forward (`FProg.progKs`) resets every qubit, raw
magic states being injected on the qubits of a set `J`, and then runs the circuit. If all faults
are at injections, the final state of every memory is a mixture of the branches of the circuit on
vectors with `|0⟩` on the other qubits and `|A⟩` at the injections that are not faulty. This file
states it as a confinement to subspaces (`QSpec.Confined`), and describes the subspaces of the
vectors that are, on the qubits of a register, a fixed vector `φ`, in a product with any vector of
the other qubits: reading the register, all of them have the outcome law `|φ|²`.

## Main definitions

* `prodSub`: the vectors `φ ⊗ w` with a fixed vector `φ` of the register.

## Main statements

* `hasLaw_prodSub`: they have the outcome law `|φ|²` when the register is read.
* `FProg.confined_of_branches`: the confinement of the final states from that of the branches.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

section Prod

variable {Q ι : Type}

/-- **The vectors that are `φ` on the register** `reg`, in a product with any vector of the other
qubits. -/
def prodSub (reg : ι → Q) (φ : (ι → F2) → ℂ) : Submodule ℂ ((Q → F2) → ℂ) where
  carrier := {v | ∃ w : ({q // ¬ ∃ i, reg i = q} → F2) → ℂ,
    v = fun τ => φ (τ ∘ reg) * w fun q => τ q.val}
  add_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', funext fun τ => (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, funext fun τ => (mul_zero _).symm⟩
  smul_mem' := by
    rintro c _ ⟨w, rfl⟩
    exact ⟨c • w, funext fun τ => mul_left_comm _ _ _⟩

/-- A product with a function that does not read the register is in `prodSub`. -/
theorem mem_prodSub {reg : ι → Q} {φ : (ι → F2) → ℂ} {w : (Q → F2) → ℂ}
    (hw : ∀ τ τ' : Q → F2, (∀ q, (∀ i, reg i ≠ q) → τ q = τ' q) → w τ = w τ') :
    (fun τ => φ (τ ∘ reg) * w τ) ∈ prodSub reg φ := by
  classical
  refine ⟨fun y => w fun q => if h : ¬ ∃ i, reg i = q then y ⟨q, h⟩ else 0, funext fun τ => ?_⟩
  refine congrArg _ (hw _ _ fun q hq => ?_)
  rw [dite_eq_left (not_exists.2 hq)]

variable [Fintype Q] [Fintype ι]

/-- A sum over the configurations of all qubits, split into the register and the other qubits. -/
theorem sum_reg_mul {reg : ι → Q} (hreg : Function.Injective reg) (f : (ι → F2) → ℂ)
    (g : ({q // ¬ ∃ i, reg i = q} → F2) → ℂ) [Fintype {q // ¬ ∃ i, reg i = q}] [DecidableEq Q]
    [DecidableEq ι] :
    ∑ τ : Q → F2, f (τ ∘ reg) * g (fun q => τ q.val) = (∑ a, f a) * ∑ b, g b := by
  classical
  let e : (Q → F2) ≃ (ι → F2) × ({q // ¬ ∃ i, reg i = q} → F2) :=
    (Equiv.piEquivPiSubtypeProd (fun q => ∃ i, reg i = q) fun _ => F2).trans
      (((Equiv.ofInjective reg hreg).arrowCongr (Equiv.refl F2)).symm.prodCongr (Equiv.refl _))
  rw [sum_mul_sum, ← Fintype.sum_prod_type', ← e.sum_comp]
  rfl

variable [DecidableEq Q] {Out : Type} [DecidableEq Out] {n : ℕ}

/-- **Reading a register in the state `φ`**: the vectors `φ ⊗ w` have the outcome law `|φ|²`. -/
theorem hasLaw_prodSub [DecidableEq ι] (S : QSpec Q n (ι → F2)) {reg : ι → Q}
    (hreg : Function.Injective reg) (hread : ∀ m x, S.read m x = x ∘ reg) {φ : (ι → F2) → ℂ}
    (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) : S.HasLaw (fun _ => prodSub reg φ) fun x => ‖φ x‖ ^ 2 := by
  classical
  rintro m _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ o
  have hsq : ∀ a, star (φ a) * φ a = ((‖φ a‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h1 : ∀ τ : Q → F2, star (φ (τ ∘ reg) * w fun q => τ q.val) *
      (φ (τ ∘ reg) * w' fun q => τ q.val) = ((‖φ (τ ∘ reg)‖ ^ 2 : ℝ) : ℂ) *
        (star (w fun q => τ q.val) * w' fun q => τ q.val) := fun τ => by
    rw [← hsq, star_mul']
    ring
  have h2 := sum_reg_mul hreg (fun a => ((‖φ a‖ ^ 2 : ℝ) : ℂ)) fun b => star (w b) * w' b
  have h3 := sum_reg_mul hreg (fun a => if a = o then ((‖φ a‖ ^ 2 : ℝ) : ℂ) else 0)
    fun b => star (w b) * w' b
  rw [sum_ite_eq' univ o, ite_eq_left (mem_univ _)] at h3
  rw [← Complex.ofReal_sum, hφ, Complex.ofReal_one, one_mul] at h2
  simp only [hread, h1]
  rw [h2, sum_filter, mul_comm, ← h3]
  exact sum_congr rfl fun τ _ => by split_ifs <;> simp

end Prod

namespace FProg

open CSSTower HTower STower MTower DistillTower

variable {O Out : Type}

/-- **The final states of a program under faults at its injections** lie in the subspaces that
contain the final states of all branches of the circuit, on the vectors with `|0⟩` on the qubits
outside `J` and with the magic state on the qubits of `J` whose injections are not faulty. -/
theorem confined_of_branches (B : FCircuit O) (hB : Plain B) (J : Finset B.C.Q)
    (read : (UQ B → F2) → (UQ B → F2) → Out) {F : Finset (Fin ((progKs B J).length + 2))}
    (hF : ∀ j ∈ F, ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B))
    {E : (UQ B → F2) → Submodule ℂ ((UQ B → F2) → ℂ)}
    (h : ∀ ψ : (B.C.Q → F2) → ℂ, (∀ q ∉ J, ZeroAt ψ q) →
      (∀ q ∈ J, (∀ j ∈ F, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) → FacT ψ q) →
      ∀ m c, liftR B c (consK B m *ᵥ ψ) ∈ E (Sum.elim 0 c)) :
    (QSpec.ofList (.inr none) (progKs B J) (valid_progKs B J) read).Confined F E := by
  intro r m
  refine col_mem_of_partialTraceRight
    (r.real.toViewRealization.toRealization.posSemidef_state _ m) fun y => ?_
  set J' : Finset (UQ B) := J.map ⟨Sum.inl, Sum.inl_injective⟩ with hJ'
  obtain ⟨n, ψ', hst, -, hψ'⟩ := exists_resetState (Sum.inr none) J' (bodyKs B)
    (valid_progKs B J) read r.real
  have hfree : ∀ x : UQ B, x ∉ J' → ∀ j ∈ F, (j : ℕ) ≠ resetLoc x := by
    intro x hx j hj e
    obtain ⟨q, hq, e'⟩ := hF j hj
    exact hx (resetLoc_injective (e.symm.trans e') ▸ Finset.mem_map_of_mem _ hq)
  have hzero : ∀ x : UQ B, x ∉ J' → ∀ k, ZeroAt (ψ' k) x := fun x hx =>
    (hψ' x (hfree x hx)).1 hx
  let ψ : Fin n → (B.C.Q → F2) → ℂ := fun k σ => ψ' k (Sum.elim σ 0)
  have hlift : ∀ k, ψ' k = liftQ B (ψ k) := by
    intro k
    funext τ
    simp only [liftQ, ψ]
    split_ifs with h
    · congr 1
      funext x
      cases x with
      | inl a => rfl
      | inr b => exact congrFun h b
    · obtain ⟨b, hb⟩ : ∃ b, τ (Sum.inr b) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact hzero (Sum.inr b) (by simp [hJ']) k τ hb
  have hz : ∀ k, ∀ q ∉ J, ZeroAt (ψ k) q := fun k q hq τ hτ =>
    hzero (Sum.inl q) (by simpa [hJ'] using hq) k _ hτ
  have hT : ∀ k, ∀ q ∈ J, (∀ j ∈ F, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) →
      FacT (ψ k) q := fun k q hq hnf τ => by
    have h := (hψ' (Sum.inl q) hnf).2 (Finset.mem_map_of_mem _ hq) k (Sum.elim τ 0)
    simpa only [ψ, Sum.update_elim_inl] using h
  have hd : (progKs B J).drop (Fintype.card (UQ B)) = bodyKs B :=
    List.drop_left' (length_resetKs J')
  obtain ⟨f, hf, ht⟩ : ∃ f, f = Pi.single (0 : UQ B → F2) (∑ k, MagicTwirl.ketBra (ψ' k)) ∧
      (fun m : UQ B → F2 => partialTraceRight
        (r.real.toViewRealization.toRealization.state ((progKs B J).length + 2) m)) =
          runK ((progKs B J).drop (Fintype.card (UQ B))) f :=
    ⟨_, hst, QSpec.state_ofList_of_tail (Sum.inr none) (progKs B J) (valid_progKs B J) read
      r.real.toViewRealization (Fintype.card (UQ B)) (by
        intro j hj
        obtain ⟨q, -, e⟩ := hF j hj
        rw [e]
        exact resetLoc_lt _)⟩
  have hm := congrFun ht m
  rw [hf, hd] at hm
  simp only [hlift] at hm
  rw [pi_single_sum, runK_sum, Finset.sum_apply] at hm
  have hcol : (fun x => partialTraceRight
      (r.real.toViewRealization.toRealization.state ((progKs B J).length + 2) m) x y) =
      ∑ k, fun x => runK (bodyKs B) (Pi.single 0 (MagicTwirl.ketBra (liftQ B (ψ k)))) m x y := by
    funext x
    refine (congrFun (congrFun hm x) y).trans ?_
    rw [Matrix.sum_apply, Finset.sum_apply]
  refine hcol ▸ Submodule.sum_mem _ fun k _ => ?_
  rw [bodyKs, runK_prefix B hB (ψ k) B.C.prog [] (List.append_nil _).symm, Finset.sum_apply]
  have hcol' : (fun x => (∑ m' ∈ branches B B.C.prog, brTerm B (ψ k) B.C.prog m' m) x y) =
      ∑ m' ∈ branches B B.C.prog, fun x => brTerm B (ψ k) B.C.prog m' m x y := by
    funext x
    rw [Matrix.sum_apply, Finset.sum_apply]
  refine hcol' ▸ Submodule.sum_mem _ fun m' _ => ?_
  unfold brTerm
  by_cases e : m = memOf B (qrec B.C.basis 0 B.C.prog m')
  · subst e
    rw [Pi.single_eq_same]
    have h1 := (E _).smul_mem (star (liftR B (cfgOf B (qrec B.C.basis 0 B.C.prog m'))
      (brKP B B.C.prog m' *ᵥ ψ k) y)) (h (ψ k) (hz k) (hT k) m'
        (cfgOf B (qrec B.C.basis 0 B.C.prog m')))
    refine Set.mem_of_eq_of_mem (funext fun x => ?_) h1
    exact mul_comm _ _
  · rw [Pi.single_eq_of_ne e]
    exact (E m).zero_mem

end FProg

end MemTower

end HilbertMB
