/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Engine

/-!
# Soundness of the stabilizer simulation

Every rule of the simulation `LogicalCheck.stepE` is sound: if the operators of the list fix a
matrix, the updated operators fix its image under the branch operator of the location, for every
outcome (Gottesman, Section 6.2.3). Hence the operators produced by `LogicalCheck.eng` fix the
image of the input under the branch operator `Frag.locOp t` of the fragment, for every record `t`
(`LogicalCheck.eng_sound`).

## Main statements

* `FTQCLean.Tower.LogicalCheck.stepE_sound`: soundness of one location.
* `FTQCLean.Tower.LogicalCheck.eng_sound`: soundness of the simulation of a fragment.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.LogicalCheck

open Concrete Noiseless FTQCLean.Semantics

variable {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
  {N : Num Q} {NP : Num P}

/-! ### Configurations of masks -/

theorem update_eq_add_single (y : Q → F2) (j : Q) (a : F2) :
    Function.update y j a = y + Pi.single j (a - y j) := by
  funext q
  by_cases hq : q = j
  · subst hq; simp
  · simp [hq]

theorem dotProduct_update (u y : Q → F2) (j : Q) (a : F2) :
    Function.update u j a ⬝ᵥ y = u ⬝ᵥ y + (a - u j) * y j := by
  rw [update_eq_add_single, add_dotProduct, single_dotProduct]

theorem cfg_two_pow {k : ℕ} (hk : N.ι (N.dq k) = k) : cfg N (2 ^ k) = Pi.single (N.dq k) 1 := by
  funext q
  simp only [cfg, Nat.testBit_two_pow, Pi.single_apply]
  by_cases h : q = N.dq k
  · subst h; simp [hk]
  · rw [ite_eq_right h]
    have : ¬ k = N.ι q := fun e => h ((N.eq_dq_iff hk q).2 e.symm)
    simp [this]

theorem cfg_testBit_false {k m : ℕ} (hk : N.ι (N.dq k) = k) (h : m.testBit k = false) :
    cfg N m (N.dq k) = 0 := by
  simp [cfg, hk, h]

/-- The controlled-NOT on configurations. -/
def cnotF (c t : Q) (y : Q → F2) : Q → F2 := Function.update y t (y t + y c)

theorem cnotF_add (c t : Q) (hct : c ≠ t) (y z : Q → F2) :
    cnotF c t (y + z) = cnotF c t y + cnotF c t z := by
  funext q
  by_cases hq : q = t
  · subst hq; simp [cnotF]; ring
  · simp [cnotF, Function.update_of_ne hq]

theorem cnotF_cnotF (c t : Q) (hct : c ≠ t) (y : Q → F2) : cnotF c t (cnotF c t y) = y := by
  funext q
  by_cases hq : q = t
  · subst hq
    simp [cnotF, Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
  · simp [cnotF, Function.update_of_ne hq]

theorem cfg_cnotM {c t : ℕ} (hc : N.ι (N.dq c) = c) (ht : N.ι (N.dq t) = t) (m : ℕ) :
    cfg N (cnotM c t m) = cnotF (N.dq c) (N.dq t) (cfg N m) := by
  funext q
  rw [cnotM, cfg_setBit, cnotF]
  by_cases hq : q = N.dq t
  · subst hq
    simp [ht, cfg, hc]
  · rw [Function.update_of_ne hq, ite_eq_right]
    exact fun e => hq ((N.eq_dq_iff ht q).2 e)

theorem dotProduct_cnotF (c t : Q) (u y : Q → F2) :
    u ⬝ᵥ cnotF c t y = cnotF t c u ⬝ᵥ y := by
  rw [cnotF, cnotF, dotProduct_comm u, dotProduct_update, dotProduct_update, dotProduct_comm y u]
  ring

/-! ### The rules -/

theorem holds_cnot {n : ℕ} {c t : ℕ} (hc : N.ι (N.dq c) = c) (ht : N.ι (N.dq t) = t)
    (hct : N.dq c ≠ N.dq t) (B : Matrix (Q → F2) (P → F2) ℂ) (a : SP) (τ : Fin n → F2)
    (h : Holds N NP B a τ) :
    Holds N NP (Clifford.cnot (N.dq c) (N.dq t) * B) (stepCnot c t a) τ := by
  unfold Holds HoldsX HoldsZ stepCnot at *
  cases hx : a.isX
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
    intro y x hB
    rw [cnot_mul_apply _ _ hct] at hB
    have := h _ x hB
    rw [cfg_cnotM ht hc, ← dotProduct_cnotF]
    exact this
  · simp only [hx, ↓reduceIte] at h ⊢
    intro y x
    rw [cnot_mul_apply _ _ hct, cnot_mul_apply _ _ hct, cfg_cnotM hc ht]
    have e := cnotF_add (N.dq c) (N.dq t) hct y (cnotF (N.dq c) (N.dq t) (cfg N a.mq))
    rw [cnotF_cnotF _ _ hct] at e
    rw [show Function.update (y + cnotF (N.dq c) (N.dq t) (cfg N a.mq)) (N.dq t)
        ((y + cnotF (N.dq c) (N.dq t) (cfg N a.mq)) (N.dq t) +
          (y + cnotF (N.dq c) (N.dq t) (cfg N a.mq)) (N.dq c)) =
        cnotF (N.dq c) (N.dq t) y + cfg N a.mq from e]
    exact h _ x

theorem holds_measZ {n : ℕ} {q : ℕ} (hq : N.ι (N.dq q) = q) (b : F2)
    (B : Matrix (Q → F2) (P → F2) ℂ) (a : SP) (τ : Fin n → F2) (h : Holds N NP B a τ)
    (ha : anti true q a = false) :
    Holds N NP (Pauli.measProj (Pauli.Z (N.dq q)) b * B) a τ := by
  unfold Holds HoldsX HoldsZ at *
  cases hx : a.isX
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
    intro y x hB
    rw [measZ_mul_apply] at hB
    split_ifs at hB
    · exact h y x hB
    · exact absurd rfl hB
  · simp only [hx, ↓reduceIte] at h ⊢
    have hbit : a.mq.testBit q = false := by simpa [anti, hx] using ha
    intro y x
    rw [measZ_mul_apply, measZ_mul_apply, Pi.add_apply, cfg_testBit_false hq hbit, add_zero]
    split_ifs
    · exact h y x
    · rw [mul_zero]

theorem holds_measX {n : ℕ} {q : ℕ} (hq : N.ι (N.dq q) = q) (b : F2)
    (B : Matrix (Q → F2) (P → F2) ℂ) (a : SP) (τ : Fin n → F2) (h : Holds N NP B a τ)
    (ha : anti false q a = false) :
    Holds N NP (Pauli.measProj (Pauli.X (N.dq q)) b * B) a τ := by
  unfold Holds HoldsX HoldsZ at *
  cases hx : a.isX
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hbit : a.mq.testBit q = false := by simpa [anti, hx] using ha
    intro y x hB
    rw [measX_mul_apply] at hB
    by_cases h1 : B y x = 0
    · rw [h1, zero_add] at hB
      have h2 : B (y + Pi.single (N.dq q) 1) x ≠ 0 := fun e => hB (by rw [e]; simp)
      have := h _ x h2
      rwa [dotProduct_add, dotProduct_single, cfg_testBit_false hq hbit, zero_mul,
        add_zero] at this
    · exact h y x h1
  · simp only [hx, ↓reduceIte] at h ⊢
    intro y x
    rw [measX_mul_apply, measX_mul_apply, h, add_right_comm, h]
    ring

theorem holds_measZ_new {n : ℕ} {q i : ℕ} (hq : N.ι (N.dq q) = q) (hi : i < n)
    (B : Matrix (Q → F2) (P → F2) ℂ) (τ : Fin n → F2) :
    Holds N NP (Pauli.measProj (Pauli.Z (N.dq q)) (τ ⟨i, hi⟩) * B)
      ⟨false, 2 ^ q, 0, false, 2 ^ i⟩ τ := by
  unfold Holds HoldsZ
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro y x hB
  rw [measZ_mul_apply] at hB
  split_ifs at hB with hy
  swap
  · exact absurd rfl hB
  rw [cfg_two_pow hq, cfg_zero, zero_dotProduct, add_zero, single_dotProduct, one_mul, sgn,
    sum_testBit_two_pow i hi, b2f_false, zero_add, hy]

theorem holds_measX_new {n : ℕ} {q i : ℕ} (hq : N.ι (N.dq q) = q) (hi : i < n)
    (B : Matrix (Q → F2) (P → F2) ℂ) (τ : Fin n → F2) :
    Holds N NP (Pauli.measProj (Pauli.X (N.dq q)) (τ ⟨i, hi⟩) * B)
      ⟨true, 2 ^ q, 0, false, 2 ^ i⟩ τ := by
  unfold Holds HoldsX
  simp only [↓reduceIte]
  intro y x
  rw [cfg_two_pow hq, cfg_zero, add_zero, sgn, sum_testBit_two_pow i hi, b2f_false, zero_add,
    measX_mul_apply, measX_mul_apply, add_single_add_single]
  have := sgnC_mul_self (τ ⟨i, hi⟩)
  linear_combination (-(1 / 2 : ℂ)) * B (y + Pi.single (N.dq q) 1) x * this

theorem measStep_sound {n : ℕ} (zMeas : Bool) {q i : ℕ} (hq : N.ι (N.dq q) = q) (hi : i < n)
    (B : Matrix (Q → F2) (P → F2) ℂ) (τ : Fin n → F2) (S : List SP)
    (hS : ∀ a ∈ S, Holds N NP B a τ) :
    ∀ a ∈ measStep zMeas q i S,
      Holds N NP ((if zMeas then Pauli.measProj (Pauli.Z (N.dq q)) (τ ⟨i, hi⟩) else
        Pauli.measProj (Pauli.X (N.dq q)) (τ ⟨i, hi⟩)) * B) a τ := by
  have pres : ∀ a, Holds N NP B a τ → anti zMeas q a = false →
      Holds N NP ((if zMeas then Pauli.measProj (Pauli.Z (N.dq q)) (τ ⟨i, hi⟩) else
        Pauli.measProj (Pauli.X (N.dq q)) (τ ⟨i, hi⟩)) * B) a τ := by
    intro a ha hanti
    cases zMeas
    · exact holds_measX hq _ B a τ ha hanti
    · exact holds_measZ hq _ B a τ ha hanti
  have new : Holds N NP ((if zMeas then Pauli.measProj (Pauli.Z (N.dq q)) (τ ⟨i, hi⟩) else
        Pauli.measProj (Pauli.X (N.dq q)) (τ ⟨i, hi⟩)) * B) ⟨!zMeas, 2 ^ q, 0, false, 2 ^ i⟩ τ := by
    cases zMeas
    · exact holds_measX_new hq hi B τ
    · exact holds_measZ_new hq hi B τ
  intro a ha
  unfold measStep at ha
  split at ha
  · rcases List.mem_append.1 ha with h | h
    · rename_i hf
      refine pres a (hS a h) ?_
      have := List.find?_eq_none.1 hf a h
      simpa using this
    · rw [List.mem_singleton.1 h]; exact new
  · rename_i g hg
    have hgS : g ∈ S := List.mem_of_find?_eq_some hg
    have hga : anti zMeas q g = true := List.find?_some hg
    rcases List.mem_append.1 ha with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
        exact pres a (hS a h1) (by simpa using h2)
      · obtain ⟨a', h1, rfl⟩ := List.mem_map.1 h
        obtain ⟨h1, h2⟩ := List.mem_filter.1 h1
        have hx : a'.isX = g.isX := by
          simp only [anti, Bool.and_eq_true, beq_iff_eq] at h2 hga
          rw [h2.1, hga.1]
        refine pres _ (holds_mul (hS a' h1) (hS g hgS) hx) ?_
        simp only [anti, Bool.and_eq_true, beq_iff_eq] at h2 hga
        simp [anti, SP.mul, Nat.testBit_xor, h2.2, hga.2]
    · rw [List.mem_singleton.1 h]; exact new

theorem hStep_sound {n : ℕ} {q : ℕ} (hq : N.ι (N.dq q) = q) (B : Matrix (Q → F2) (P → F2) ℂ)
    (τ : Fin n → F2) (S S' : List SP) (hS : ∀ a ∈ S, Holds N NP B a τ)
    (h : hStep q S = some S') :
    ∀ a ∈ S', Holds N NP (Clifford.hadamard (N.dq q) * B) a τ := by
  unfold hStep at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h.symm
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  obtain ⟨hmem, hall⟩ := hc
  -- the qubit is in `|0⟩`
  have h0 : ∀ y x, B y x ≠ 0 → y (N.dq q) = 0 := by
    intro y x hB
    have := hS _ hmem
    unfold Holds HoldsZ freshZ at this
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    have h' := this y x hB
    rw [cfg_two_pow hq, cfg_zero, zero_dotProduct, add_zero, single_dotProduct, one_mul] at h'
    simpa [sgn] using h'
  have hH : ∀ y x, (Clifford.hadamard (N.dq q) * B) y x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * B (Function.update y (N.dq q) 0) x := by
    intro y x
    rw [hadamard_mul_apply]
    have : B (Function.update y (N.dq q) 1) x = 0 := by
      by_contra hne
      have := h0 _ _ hne
      simp at this
    rw [this, mul_zero, add_zero]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
  split_ifs with he
  · subst he
    unfold Holds HoldsX
    simp only [freshZ, ↓reduceIte]
    intro y x
    rw [hH, hH, cfg_two_pow hq, cfg_zero, add_zero]
    have e : Function.update (y + Pi.single (N.dq q) 1) (N.dq q) 0 =
        Function.update y (N.dq q) 0 := by
      funext r
      by_cases hr : r = N.dq q
      · subst hr; simp
      · simp [hr]
    rw [e]
    simp [sgn]
  · have hbit : a'.mq.testBit q = false := by
      rcases hall a' ha' with h1 | h1
      · exact absurd h1 he
      · exact h1
    have hc0 := cfg_testBit_false hq hbit
    have hupd : ∀ y, Function.update (y + cfg N a'.mq) (N.dq q) 0 =
        Function.update y (N.dq q) 0 + cfg N a'.mq := by
      intro y
      funext r
      by_cases hr : r = N.dq q
      · subst hr; simp [hc0]
      · simp [Function.update_of_ne hr]
    have hd : ∀ y, cfg N a'.mq ⬝ᵥ Function.update y (N.dq q) 0 = cfg N a'.mq ⬝ᵥ y := by
      intro y
      rw [dotProduct_comm, dotProduct_update, hc0, mul_zero, add_zero, dotProduct_comm]
    have h' := hS a' ha'
    unfold Holds HoldsX HoldsZ at h' ⊢
    cases hx : a'.isX
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h' ⊢
      intro y x hB
      rw [hH] at hB
      have := h' _ x (right_ne_zero_of_mul hB)
      rwa [hd] at this
    · simp only [hx, ↓reduceIte] at h' ⊢
      intro y x
      rw [hH, hH, hupd, h']
      ring

/-- **Soundness of one location of the simulation.** -/
theorem stepE_sound {n : ℕ} (o : RawOp) (h : N.Valid o) {k : ℕ} (hk : k < n) (τ : Fin n → F2)
    (S S' : List SP) (hstep : stepE o k S = some S') (B : Matrix (Q → F2) (P → F2) ℂ)
    (hB : ∀ a ∈ S, Holds N NP B a τ) :
    ∀ a ∈ S', Holds N NP (instrMat (N.toOp o h).instr (τ ⟨k, hk⟩) * B) a τ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases o with ⟨kd, q0, q1⟩
  simp only at h0 h1 h2 h3
  have gate0 : ∀ M : Matrix (Q → F2) (Q → F2) ℂ, (∀ a ∈ S', Holds N NP (M * B) a τ) →
      ∀ a ∈ S', Holds N NP ((if τ ⟨k, hk⟩ = 0 then M else 0) * B) a τ := by
    intro M hM a ha
    split_ifs
    · exact hM a ha
    · rw [Matrix.zero_mul]; exact holds_zero a τ
  cases kd <;> simp only [stepE] at hstep
  · -- prep0
    obtain rfl := Option.some.inj hstep
    refine gate0 _ fun a ha => ?_
    simp only [CliffordGate.toMatrix, map_one, Matrix.one_mul]
    exact hB a ha
  · -- prepPlus
    exact gate0 _ (hStep_sound h0 B τ S S' hB hstep)
  · -- wait
    obtain rfl := Option.some.inj hstep
    refine gate0 _ fun a ha => ?_
    simp only [CliffordGate.toMatrix, map_one, Matrix.one_mul]
    exact hB a ha
  · -- H
    exact gate0 _ (hStep_sound h0 B τ S S' hB hstep)
  · -- S
    exact absurd hstep (by simp)
  · -- cnot
    obtain rfl := Option.some.inj hstep
    have hne : q0 ≠ q1 := h2 rfl
    have hne' : N.dq q0 ≠ N.dq q1 := fun e => hne (by rw [← h0, ← h1, e])
    refine gate0 _ fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact holds_cnot h0 h1 hne' B a' τ (hB a' ha')
  · -- measZ
    obtain rfl := Option.some.inj hstep
    exact measStep_sound true h0 hk B τ S hB
  · -- measX
    obtain rfl := Option.some.inj hstep
    exact measStep_sound false h0 hk B τ S hB

end FTQCLean.Tower.LogicalCheck

namespace FTQCLean.Tower.LogicalCheck

open Concrete Noiseless

variable {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
  {N : Num Q} {NP : Num P}

/-- The product of the branch operators of the first `k` instructions of a list. -/
noncomputable def prefixOp (L : List RawOp) (hL : ∀ o ∈ L, N.Valid o) (k : ℕ)
    (τ : Fin L.length → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  (((List.finRange L.length).take k).map fun i : Fin L.length =>
    instrMat (N.toOp L[i] (hL _ (List.getElem_mem _))).instr (τ i)).reverse.prod

theorem prefixOp_succ (L : List RawOp) (hL : ∀ o ∈ L, N.Valid o) (k : ℕ) (hk : k < L.length)
    (τ : Fin L.length → F2) :
    prefixOp L hL (k + 1) τ =
      instrMat (N.toOp L[k] (hL _ (List.getElem_mem _))).instr (τ ⟨k, hk⟩) * prefixOp L hL k τ := by
  simp only [prefixOp]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
  simp

theorem locOp_frag_eq_prefixOp (L : List RawOp) (hL : ∀ o ∈ L, N.Valid o)
    (τ : Fin L.length → F2) : (N.frag L hL).locOp τ = prefixOp L hL L.length τ := by
  simp only [prefixOp, List.take_of_length_le (le_of_eq (List.length_finRange))]
  rfl

theorem eng_sound_aux (L : List RawOp) (hL : ∀ o ∈ L, N.Valid o) (I : List SP)
    (A : Matrix (Q → F2) (P → F2) ℂ) (τ : Fin L.length → F2) (hA : ∀ a ∈ I, Holds N NP A a τ) :
    ∀ k, k ≤ L.length → ∀ S, eng L k I = some S →
      ∀ a ∈ S, Holds N NP (prefixOp L hL k τ * A) a τ
  | 0, _, S, h => by
    obtain rfl := Option.some.inj h.symm
    simpa [prefixOp] using hA
  | k + 1, hk, S, h => by
    have hk' : k < L.length := by omega
    simp only [eng] at h
    obtain ⟨S₀, h₀, h₁⟩ := Option.bind_eq_some_iff.1 h
    have ih := eng_sound_aux L hL I A τ hA k (by omega) S₀ h₀
    rw [prefixOp_succ L hL k hk', Matrix.mul_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at h₁
    exact stepE_sound L[k] (hL _ (List.getElem_mem _)) hk' τ S₀ S h₁ _ ih

/-- **Soundness of the simulation**: the operators produced by the simulation of a fragment fix
the image of the input under its branch operator, for every record. -/
theorem eng_sound (L : List RawOp) (hL : ∀ o ∈ L, N.Valid o) (I F : List SP)
    (he : eng L L.length I = some F) (A : Matrix (Q → F2) (P → F2) ℂ)
    (hA : ∀ (τ : Fin L.length → F2), ∀ a ∈ I, Holds N NP A a τ) (τ : Fin L.length → F2) :
    ∀ a ∈ F, Holds N NP ((N.frag L hL).locOp τ * A) a τ := by
  rw [locOp_frag_eq_prefixOp]
  exact eng_sound_aux L hL I A τ (hA τ) L.length le_rfl F he

end FTQCLean.Tower.LogicalCheck
