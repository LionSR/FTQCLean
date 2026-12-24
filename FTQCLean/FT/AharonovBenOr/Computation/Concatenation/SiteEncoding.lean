/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.CircuitRows

/-!
# Encoding every site into a block of its own

Let `c` be a code, and consider the code obtained from it by `r + 1` levels of concatenation. The
circuit `raise` encodes every site of a register into a block of the concatenated code, and `lower`
decodes every block into its site. In both circuits the sites do not interact. Hence `n` faults in
`raise` leave at most `n` blocks with errors that the next recovery may not correct, and `n` faults
in `lower` damage at most `n` sites, which are determined by the locations of the faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X : Ports} {G : Alphabet Q} {J O : Type} {m n q ρ r : ℕ}

namespace ComputationCode

variable {c : Code Q S}

/-! ### Damaged inputs -/

theorem blockInput_mono {δ γ : A → Bool} (h : ∀ a, δ a = true → γ a = true) :
    blockInput c ρ r A δ ≤ blockInput c ρ r A γ := by
  have ha {M : Type} {P : M → Prop} {L : A → M} (hl : Allows P δ L) : Allows P γ L :=
    fun a hg => hl a (by
      by_contra hd
      exact Bool.noConfusion ((h a (Bool.eq_true_of_not_eq_false hd)).symm.trans hg))
  induction r generalizing A with
  | zero =>
    refine Submodule.span_mono ?_
    rintro _ ⟨N, hn, rfl⟩
    exact ⟨N, ha hn, rfl⟩
  | succ r ih =>
    refine Submodule.span_mono ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact ⟨M, ih (A := grid A S) (fun a => h a.1) (fun hl a hg => hl a (by
      by_contra hd
      exact Bool.noConfusion ((h a.1 (Bool.eq_true_of_not_eq_false hd)).symm.trans hg))) hm,
      N, ha hn, rfl⟩

/-- Damage of the letters before they are encoded damages the blocks of the same letters. -/
theorem blockInput_damage {δ : A → Bool} {T : Act Q (region S (r + 1) A) A}
    (ht : T ∈ blockInput c ρ (r + 1) A δ) {N : Act Q A A} (hn : N ∈ hurt Q δ) :
    T * N ∈ blockInput c ρ (r + 1) A δ := by
  have h : ∀ T ∈ blockInput c ρ (r + 1) A δ, ∀ N : A → Mat Q Q, Allows Scalar δ N →
      T * bank N ∈ blockInput c ρ (r + 1) A δ := by
    intro T ht N hn
    rw [← Matrix.one_mul (T * _), ← Matrix.mul_assoc]
    refine span_between ?_ ht
    rintro _ ⟨M, hm, R, hR, rfl⟩
    refine Submodule.subset_span ⟨M, hm, fun a => R a * N a, fun a ha => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hn a ha
      change (cut c ρ).write (R a * N a)
      rw [hs, Matrix.mul_smul, Matrix.mul_one]
      exact scalar_write (hR a ha)
    refine (congrArg (· * bank N) (Matrix.one_mul _)).trans ((Matrix.mul_assoc _ _ _).trans ?_)
    refine congrArg (M * ·) ?_
    rw [← bank_mul]
    rfl
  rw [← Matrix.mul_one (T * N), Matrix.mul_assoc T]
  have := span_after (V := blockInput c ρ (r + 1) A δ) (M := T) (fun N hN => by
    obtain ⟨L, hl, rfl⟩ := hN
    exact h T ht L hl) hn
  rwa [Matrix.mul_one]

/-! ### Encoding -/

/-- Encode every site of a register into a block with `r + 1` levels. -/
def raise [Nonempty S] (e : Script G one S) : (r : ℕ) → (A : Ports) → [Nonempty A] →
    Script G A (region S (r + 1) A)
  | 0, A, _ => (onRows e A).wires (withOne A) (Equiv.refl _)
  | r + 1, A, _ => ((onRows e A).wires (withOne A) (Equiv.refl _)).thenDo (raise e r (grid A S))

theorem raise_timed [Nonempty S] {e : Script G one S} (he : e.Timed) (r : ℕ) (A : Ports)
    [Nonempty A] : (raise e r A).Timed := by
  induction r generalizing A with
  | zero => exact onRows_timed he A
  | succ r ih => exact ⟨onRows_timed he A, ih (grid A S)⟩

/-- One layer of encoders, with a set of rows that contain all faults. -/
theorem layer_input [Nonempty A] {e : Script G one S} (he : Performs e 1 c.embed)
    {M : Act Q (grid A S) A}
    (hm : Branch ((onRows e A).wires (withOne A) (Equiv.refl _)) n M) :
    ∃ D : Finset A, D.card ≤ n ∧ ∀ (δ : A → Bool), (∀ a ∈ D, δ a = true) →
      ∀ (r) (T : Act Q (region S r (grid A S)) (grid A S)),
        T ∈ blockInput c ρ r (grid A S) (δ ∘ Prod.fst) →
          T * M ∈ blockInput c ρ (r + 1) A δ := by
  classical
  obtain ⟨N, hN, rfl⟩ := hm
  obtain ⟨w, H, hw, hH, rfl⟩ := onRows_split hN
  refine ⟨univ.filter fun a => w a ≠ 0, ?_, fun δ hδ r T hT => ?_⟩
  · rw [← hw, card_filter]
    exact sum_le_sum fun a _ => by split <;> omega
  refine Submodule.subset_span ⟨T, hT, fun a => outputBlock (H a), fun a ha => ?_, rfl⟩
  have h0 : w a = 0 := by
    by_contra h
    exact Bool.noConfusion ((hδ a (mem_filter.mpr ⟨mem_univ a, h⟩)).symm.trans ha)
  have h := hH a
  rw [h0] at h
  obtain ⟨i, hi⟩ := clean_branch h
  have h₁ := he.acts _ (hi ▸ e.ideal_mem i) 1 (one_hurt _)
  rw [Matrix.mul_one, Matrix.mul_one] at h₁
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h₁
  change (cut c ρ).write (outputBlock (H a))
  rw [← hs]
  exact scalar_write (code_writes c ρ)

/-- With `n` faults all but `n` blocks are encoded correctly. -/
theorem raise_input [Nonempty S] {e : Script G one S} (he : Performs e 1 c.embed) (r : ℕ)
    (A : Ports) [Nonempty A] {M : Act Q (region S (r + 1) A) A} (hm : Branch (raise e r A) n M) :
    ∃ D : Finset A, D.card ≤ n ∧ ∀ (δ : A → Bool), (∀ a ∈ D, δ a = true) →
      M ∈ blockInput c ρ (r + 1) A δ := by
  classical
  induction r generalizing A n with
  | zero =>
    obtain ⟨D, hD, h⟩ := layer_input (ρ := ρ) he hm
    refine ⟨D, hD, fun δ hδ => ?_⟩
    have := h δ hδ 0 (1 : Act Q (grid A S) (grid A S))
      (Submodule.subset_span ⟨fun _ => 1, fun _ _ => ⟨1, (one_smul _ _).symm⟩, bank_one.symm⟩)
    exact Eq.subst (motive := (· ∈ blockInput c ρ 1 A δ)) (Matrix.one_mul M) this
  | succ r ih =>
    obtain ⟨a, b, L, R, rfl, hL, hR, rfl⟩ := hm
    obtain ⟨D, hD, h⟩ := layer_input (ρ := ρ) he hL
    obtain ⟨E, hE, h'⟩ := ih (grid A S) hR
    refine ⟨D ∪ E.image Prod.fst, (card_union_le _ _).trans
      (add_le_add hD (card_image_le.trans hE)), fun δ hδ => ?_⟩
    exact h δ (fun a ha => hδ a (mem_union_left _ ha)) (r + 1) R
      (h' _ fun x hx => hδ x.1 (mem_union_right _ (mem_image_of_mem _ hx)))

/-! ### Decoding -/

/-- Decode every block with `r + 1` levels into its site. -/
def lower [Nonempty S] (d : Script G S one) : (r : ℕ) → (A : Ports) → [Nonempty A] →
    Script G (region S (r + 1) A) A
  | 0, A, _ => (onRows d A).wires (Equiv.refl _) (withOne A)
  | r + 1, A, _ => (lower d r (grid A S)).thenDo ((onRows d A).wires (Equiv.refl _) (withOne A))

theorem lower_timed [Nonempty S] {d : Script G S one} (hd : d.Timed) (r : ℕ) (A : Ports)
    [Nonempty A] : (lower d r A).Timed := by
  induction r generalizing A with
  | zero => exact onRows_timed hd A
  | succ r ih => exact ⟨ih (grid A S), onRows_timed hd A⟩

theorem lower_contained [Nonempty S] (d : Script G S one) (r : ℕ) (A : Ports) [Nonempty A] :
    Contained (id : A → A) (Script.tag (lower d r A)).net := by
  have h (A : Ports) [Nonempty A] : Contained (id : A → A)
      (Script.tag ((onRows d A).wires (Equiv.refl _) (withOne A))).net :=
    (onRows_contained d A).rewire _ _ (Function.Embedding.refl _) fun _ => rfl
  induction r generalizing A with
  | zero => exact h A
  | succ r ih =>
    exact ((ih (grid A S)).coarsen Prod.fst).follow (h A) fun o x hx => onRows_past d hx

/-- Without faults, decoding is the recovery of every block at every level. -/
theorem lower_reads [Nonempty S] {H : Alphabet Q} {v : Script H S S} {d : Script G S one}
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c v).op)) (r : ℕ)
    (A : Ports) [Nonempty A] {M : Act Q A (region S (r + 1) A)}
    (hm : Branch (lower d r A) 0 M) :
    M ∈ Submodule.span ℂ (Set.range (repeatedRead c v (r + 1) A).op) := by
  have h (A : Ports) [Nonempty A] {M : Act Q A (grid A S)}
      (hm : Branch ((onRows d A).wires (Equiv.refl _) (withOne A)) 0 M) :
      M ∈ Submodule.span ℂ (Set.range (compareBlocks c v A).op) := by
    obtain ⟨N, hN, rfl⟩ := hm
    obtain ⟨w, H, hw, hH, rfl⟩ := onRows_split hN
    have h0 (a) : w a = 0 := (sum_eq_zero_iff.mp hw) a (mem_univ a)
    have h₁ := tensorRows_span fun a => hd (H a) (h0 a ▸ hH a)
    refine Submodule.span_induction (p := fun T _ => rename (withOne A) (Equiv.refl _) T ∈
      Submodule.span ℂ (Set.range (compareBlocks c v A).op)) ?_ (zero_mem _)
      (fun _ _ _ _ hx hy => add_mem hx hy) (fun a _ _ hx => Submodule.smul_mem _ a hx) h₁
    rintro _ ⟨R, hR, rfl⟩
    choose i hi using hR
    refine Submodule.subset_span ⟨i, ?_⟩
    rw [show R = fun a => (logical c v).op (i a) from funext fun a => (hi a).symm]
    rfl
  induction r generalizing A with
  | zero =>
    refine Submodule.span_mono ?_ (h A hm)
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, ()), Matrix.mul_one _⟩
  | succ r ih =>
    obtain ⟨a, b, L, R, hab, hL, hR, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
    refine mul_spans (fun X hX Y hY => ?_) (h A hR) (ih (grid A S) hL)
    obtain ⟨i, rfl⟩ := hX
    obtain ⟨j, rfl⟩ := hY
    exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- The decoder of all sites is a final procedure in which every fault damages one site. -/
theorem lower_finish [Nonempty S] {H : Alphabet Q} {v : Script H S S} {d : Script G S one}
    (hd : ∀ M, Branch d 0 M → M ∈ Submodule.span ℂ (Set.range (logical c v).op)) (r : ℕ)
    (A : Ports) [Nonempty A] :
    Finish c v (r + 1) (lower d r A) (id : A → A) (1 : Act Q A A) where
  contained := lower_contained d r A
  reads M hM := by
    refine Submodule.span_le.mpr ?_ (Net.path_clean_le _ hM)
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_mono ?_ (lower_reads hd r A (ideal_branch _ i))
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (Matrix.one_mul _).symm⟩

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
