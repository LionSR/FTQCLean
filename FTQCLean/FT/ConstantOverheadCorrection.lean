/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadEncoder
import FTQCLean.FT.ConstantOverheadProgram

/-!
# Readout and correction of encoded gates

## Main statements

* `MagicRealize.IsEncoder.sum_law`: the logical `Z` outcomes of an encoded state have the law of the
  bare qubits.
* `MagicRealize.exists_correction`: a Pauli operator before a gate becomes one after it, if a phase
  gate (for `T` and `T†`) or nothing follows.
* `MagicRealize.liftMat_encoded_mul`: an encoded word on some blocks acts on the encoded register as
  the bare word.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6.
-/

open Finset Matrix STower ConstantOverheadTeleport ConstantOverheadProtocol

namespace MagicRealize

/-! ### Outcomes -/

section Law

variable {β Q κ : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  {C : CSSCode Q} {W : List (RGate Q)} {l : κ → Q} {g : κ → Q → F2}

theorem ofReal_sqNorm {α : Type*} [Fintype α] (ψ : α → ℂ) : (sqNorm ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  rw [sqNorm, Complex.ofReal_sum, dotProduct]
  refine sum_congr rfl fun y _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem sqNorm_unitary {α : Type*} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (ψ : α → ℂ) : sqNorm (U *ᵥ ψ) = sqNorm ψ := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_sqNorm, ofReal_sqNorm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU,
    Matrix.one_mulVec]

theorem sqNorm_wordMat {A : Type} [Fintype A] [DecidableEq A] (W : List (RGate A))
    (Ψ : (A → F2) → ℂ) : sqNorm (wordMat W *ᵥ Ψ) = sqNorm Ψ :=
  sqNorm_unitary (wordMat_mem W) Ψ

/-- **The readout of encoded qubits**: the logical `Z` values of the encoded state have the law of
the bare qubits. -/
theorem IsEncoder.sum_law (hE : IsEncoder C W l g) {n : ℕ} (s : Fin n → β × κ) (v : Fin n → F2)
    (Ξ : (β × Q → F2) → ℂ) :
    ∑ y with (fun a => g (s a).2 ⬝ᵥ fun q => y ((s a).1, q)) = v,
        ‖(wordMat (encAll W) *ᵥ Ξ) y‖ ^ 2 =
      ∑ x with (fun a => x ((s a).1, l (s a).2)) = v, ‖Ξ x‖ ^ 2 := by
  have h := sqNorm_wordMat (encAll W) fun x => if (fun a => x ((s a).1, l (s a).2)) = v
    then Ξ x else 0
  rw [sum_filter, sum_filter]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (h.trans (sum_congr rfl fun x _ => ?_))
  · have e : (wordMat (encAll W) *ᵥ fun x => if (fun a => x ((s a).1, l (s a).2)) = v
        then Ξ x else 0) y = if (fun a => g (s a).2 ⬝ᵥ fun q => y ((s a).1, q)) = v
          then (wordMat (encAll W) *ᵥ Ξ) y else 0 := by
      have h1 : ∀ x, wordMat (encAll W) y x ≠ 0 →
          (fun a => g (s a).2 ⬝ᵥ fun q => y ((s a).1, q)) = fun a => x ((s a).1, l (s a).2) :=
        fun x hx => funext fun a => hE.apply_ne_zero hx _ _
      split_ifs with hy
      · refine sum_congr rfl fun x _ => ?_
        change wordMat (encAll W) y x * (if (fun a => x ((s a).1, l (s a).2)) = v then Ξ x else 0) =
          wordMat (encAll W) y x * Ξ x
        by_cases hx : wordMat (encAll W) y x = 0
        · rw [hx, zero_mul, zero_mul]
        · rw [ite_eq_left ((h1 x hx).symm.trans hy)]
      · refine sum_eq_zero fun x _ => ?_
        change wordMat (encAll W) y x * (if (fun a => x ((s a).1, l (s a).2)) = v then Ξ x else 0) =
          0
        by_cases hx : wordMat (encAll W) y x = 0
        · rw [hx, zero_mul]
        · rw [ite_eq_right fun e => hy ((h1 x hx).trans e), mul_zero]
    rw [e]
    split_ifs <;> simp
  · beta_reduce
    split_ifs <;> simp

/-- The outcomes of a word on some qubits, when all qubits start in `|0⟩`. -/
theorem sum_liftMat_ket0 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (j : A ↪ B) (M : Matrix (A → F2) (A → F2) ℂ) (v : A → F2) :
    ∑ x with x ∘ j = v, ‖(liftMat j M *ᵥ Pi.single 0 1) x‖ ^ 2 =
      ‖(M *ᵥ Pi.single 0 1) v‖ ^ 2 := by
  classical
  have h : ∀ x : B → F2, (liftMat j M *ᵥ Pi.single 0 1) x =
      if x = Function.extend j (x ∘ j) 0 then (M *ᵥ Pi.single 0 1) (x ∘ j) else 0 := fun x => by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
      liftMat_apply]
    refine if_congr ⟨fun h => ?_, fun h q hq => ?_⟩ rfl rfl
    · funext q
      by_cases hq : q ∈ Set.range j
      · obtain ⟨a, rfl⟩ := hq
        exact (j.injective.extend_apply (x ∘ j) 0 a).symm
      · rw [h q hq, Function.extend_apply' _ _ _ hq]
    · rw [h, Function.extend_apply' _ _ _ hq]
  have hc : Function.extend j v 0 ∘ j = v := funext fun a => j.injective.extend_apply _ _ a
  rw [sum_eq_single (Function.extend j v 0) (fun x hx hne => ?_) fun h' => ?_, h, hc,
    ite_eq_left rfl]
  · rw [h, ite_eq_right, norm_zero, zero_pow two_ne_zero]
    rw [(mem_filter.1 hx).2]
    exact hne
  · exact (h' (mem_filter.2 ⟨mem_univ _, hc⟩)).elim

end Law

/-! ### Corrections of logical gates -/

section Correction

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The Clifford gate that corrects a `T` or `T†` gate after an `X` error: the phase gate. -/
def fixW : RGate A → List (RGate A)
  | RGate.t a => [.t a, .t a]
  | .tdg a => [.t a, .t a]
  | _ => []

theorem rot_mul_rot (θ θ' : ℝ) (a : A) :
    Clifford.rot θ a * Clifford.rot θ' a = Clifford.rot (θ + θ') a := by
  rw [Clifford.rot, Clifford.rot, Clifford.rot, Qubit.onSite_mul, Qubit.rot, Qubit.rot, Qubit.rot,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext b
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rot_apply (θ : ℝ) (a : A) (y x : A → F2) : Clifford.rot θ a y x =
    if y = x then Complex.exp ((-1 : ℂ) ^ ((y a).val + 1) * θ * Complex.I) else 0 := by
  rw [Clifford.rot, Qubit.onSite_apply, Qubit.rot]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h'
    · refine Matrix.diagonal_apply_ne _ fun e => h (funext fun i => ?_)
      by_cases hi : i = a
      · rw [hi, e]
      · exact h' i hi
    · rfl

theorem rot_eq_diagonal' (θ : ℝ) (a : A) : Clifford.rot θ a =
    Matrix.diagonal fun y => Complex.exp ((-1 : ℂ) ^ ((y a).val + 1) * θ * Complex.I) := by
  ext y x
  rw [rot_apply, Matrix.diagonal_apply]

/-- A rotation passes a Pauli operator, and changes its sign if the operator flips the qubit. -/
theorem rot_mul_toMatrix (θ : ℝ) (a : A) (P : Pauli A) :
    Clifford.rot θ a * Pauli.toMatrix P =
      Pauli.toMatrix P * Clifford.rot (if P.x a = 0 then θ else -θ) a := by
  ext y x
  rw [rot_eq_diagonal', rot_eq_diagonal', Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pauli.toMatrix_apply]
  split_ifs with h h0 h0
  · rw [h, Pi.add_apply, h0, add_zero, mul_comm]
  · have h1 : P.x a = 1 := F2.eq_one_of_ne_zero h0
    rw [h, Pi.add_apply, h1, mul_comm]
    congr 2
    rcases F2.eq_zero_or_eq_one (x a) with e | e <;> rw [e] <;>
      simp [show (1 : F2).val = 1 from rfl, show (1 + 1 : F2) = 0 from rfl]
  · rw [mul_zero, zero_mul]
  · rw [mul_zero, zero_mul]

theorem rot_neg_pi_div_two (a : A) :
    Clifford.rot (-(Real.pi / 2)) a = Pauli.toMatrix (Pauli.scalar 1 * Pauli.Z a) := by
  ext y x
  rw [rot_apply, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, Pauli.toMatrix_apply]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by simp)]
    have h1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    have h2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, h1, Complex.inv_I]
    rcases F2.eq_zero_or_eq_one (y a) with e | e
    · rw [e, show (-1 : ℂ) ^ ((0 : F2).val + 1) * ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by simp, h1]
      simp [e, show (1 : ZMod 4).val = 1 from rfl]
    · rw [e, show (-1 : ℂ) ^ ((1 : F2).val + 1) * ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by simp [show (1 : F2).val = 1 from rfl], h2]
      simp [e, show (1 : ZMod 4).val = 1 from rfl, show (1 : F2).val = 1 from rfl]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h), smul_zero]

/-- **The correction of a gate.** A Pauli operator before a gate becomes one after it, with the
correction `fixW` or without. -/
theorem exists_correction (g : RGate A) (P : Pauli A) : ∃ (i : Fin 2) (P' : Pauli A),
    wordMat (if i = 0 then [] else fixW g) * g.mat * Pauli.toMatrix P =
      Pauli.toMatrix P' * g.mat := by
  have hT : ∀ (θ : ℝ) (a : A) (g : RGate A), g.mat = Clifford.rot θ a →
      fixW g = [.t a, .t a] → (∃ P'', Clifford.rot (-(Real.pi / 4 + θ)) a =
        Pauli.toMatrix P'' * Clifford.rot θ a) → ∃ (i : Fin 2) (P' : Pauli A),
        wordMat (if i = 0 then [] else fixW g) * g.mat * Pauli.toMatrix P =
          Pauli.toMatrix P' * g.mat := by
    rintro θ a g hg hf ⟨P'', h⟩
    rw [hg, hf]
    by_cases hx : P.x a = 0
    · refine ⟨0, P, ?_⟩
      rw [ite_eq_left rfl, wordMat_nil, Matrix.one_mul, rot_mul_toMatrix, ite_eq_left hx]
    · refine ⟨1, P * P'', ?_⟩
      rw [ite_eq_right one_ne_zero, wordMat_cons, wordMat_cons, wordMat_nil, Matrix.one_mul,
        RGate.mat, rot_mul_rot, rot_mul_rot, rot_mul_toMatrix, ite_eq_right hx, map_mul,
        Matrix.mul_assoc, ← h]
      congr 3
      ring
  cases g with
  | had a =>
    obtain ⟨P', h⟩ := (isCliff_gate (Q := A) ⟨.H a, trivial⟩).1 P
    exact ⟨0, P', by rw [ite_eq_left rfl, wordMat_nil, Matrix.one_mul]; exact h⟩
  | cx c u h' =>
    obtain ⟨P', h⟩ := (isCliff_gate (Q := A) ⟨.CNOT c u h', trivial⟩).1 P
    exact ⟨0, P', by rw [ite_eq_left rfl, wordMat_nil, Matrix.one_mul]; exact h⟩
  | t a =>
    refine hT _ a _ rfl rfl ⟨Pauli.scalar 1 * Pauli.Z a, ?_⟩
    rw [← rot_neg_pi_div_two, rot_mul_rot]
    congr 1
    ring
  | tdg a =>
    refine hT _ a _ rfl rfl ⟨1, ?_⟩
    rw [map_one, Matrix.one_mul]
    congr 1
    ring

theorem isCliff_fixW (g : RGate A) : IsCliff (wordMat (fixW g)) := by
  cases g with
  | had a => exact wordMat_nil (A := A) ▸ .one
  | cx c u h => exact wordMat_nil (A := A) ▸ .one
  | t a =>
    have h := isCliff_gate (Q := A) ⟨.S a, trivial⟩
    rwa [← wordMat_ofGate] at h
  | tdg a =>
    have h := isCliff_gate (Q := A) ⟨.S a, trivial⟩
    rwa [← wordMat_ofGate] at h

end Correction

/-! ### Words on the active blocks -/

section Active

variable {β Q : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]

/-- The qubits of the blocks with `p`. -/
def actE (Q : Type) (p : β → Prop) : {b // p b} × Q ↪ β × Q :=
  ⟨fun x => (x.1.val, x.2), fun x y h => by
    obtain ⟨⟨b, hb⟩, q⟩ := x
    obtain ⟨⟨b', hb'⟩, q'⟩ := y
    simpa using h⟩

/-- A gate on the active blocks, as an operator on the register. -/
theorem blockOp_eq (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (t : ℕ)
    (M : Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ) (Ψ : (β × Q → F2) → ℂ) :
    blockOp act t M Ψ = liftMat (actE Q (act t)) M *ᵥ Ψ := by
  funext y
  rw [liftMat_mulVec (actE Q (act t)).injective]
  refine sum_congr rfl fun a _ => ?_
  refine congrArg₂ _ rfl (congrArg Ψ (funext fun ⟨b, q⟩ => ?_))
  by_cases h : act t b
  · refine Eq.trans ?_ ((actE Q (act t)).injective.extend_apply a y (⟨b, h⟩, q)).symm
    rw [show (b, q) = blockSplit Q (act t) (Sum.inl (⟨b, h⟩, q)) from rfl, Equiv.symm_apply_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h (by
      have e : x.1.val = b := congrArg Prod.fst hx
      exact e ▸ x.1.property)]
    rw [show (b, q) = blockSplit Q (act t) (Sum.inr (⟨b, h⟩, q)) from rfl, Equiv.symm_apply_apply]
    rfl

omit [Fintype Q] [DecidableEq Q] in
theorem RGate.map_map {A B D : Type} (j : A ↪ B) (j' : B ↪ D) (g : RGate A) :
    (g.map j).map j' = g.map (j.trans j') := by cases g <;> rfl

variable (p : β → Prop) [DecidablePred p]

omit [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem encAll_map (W : List (RGate Q)) : (encAll (β := {b // p b}) W).map (RGate.map (actE Q p)) =
    encW W ((univ : Finset {b // p b}).toList.map Subtype.val) := by
  rw [encAll, encW, encW, List.map_flatMap, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun b => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun g _ => RGate.map_map _ _ g

/-- **An encoded word on the active blocks**, on the register: it is the bare word before the
encoder of all blocks. -/
theorem liftMat_encoded_mul (W : List (RGate Q)) (G : List (RGate ({b // p b} × Q))) :
    liftMat (actE Q p) (wordMat (encoded W G)) * wordMat (encAll W) =
      wordMat (encAll W) * wordMat (G.map (RGate.map (actE Q p))) := by
  obtain ⟨R, hR, hc⟩ : ∃ R : Matrix (β × Q → F2) (β × Q → F2) ℂ,
      wordMat (encAll W) = R * liftMat (actE Q p) (wordMat (encAll W)) ∧
        ∀ M, Commute R (liftMat (actE Q p) M) := by
    refine ⟨wordMat (encW W ((univ : Finset {b // ¬ p b}).toList.map Subtype.val)), ?_,
      fun M => encW_commute W _ M _ fun a ha => ?_⟩
    · rw [← wordMat_map, encAll_map, ← wordMat_append, ← encW_append]
      refine wordMat_encW_perm W (List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) ?_ ?_)
      · refine List.Nodup.append ((nodup_toList _).map Subtype.val_injective)
          ((nodup_toList _).map Subtype.val_injective) ?_
        intro b h1 h2
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨y, -, e⟩ := List.mem_map.1 h2
        exact y.property (e ▸ x.property)
      · ext b
        by_cases h : p b <;> simp [h]
    · obtain ⟨y, -, e⟩ := List.mem_map.1 ha
      exact y.property (e ▸ a.1.property)
  rw [hR, wordMat_map, ← Matrix.mul_assoc, ← (hc _).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← liftMat_mul (actE Q p).injective, ← liftMat_mul (actE Q p).injective, wordMat_encoded_mul]

end Active

end MagicRealize
