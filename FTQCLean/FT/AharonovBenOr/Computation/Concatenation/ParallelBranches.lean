/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerRecovery

/-!
# Faults in parallel recoveries

If a noisy recovery of one block leaves an encoded word with at most as
many bad parts as there were faults, then so do recoveries of all blocks
of a register, where the faults are counted together.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r t : ℕ}

/-- An operator on every row of a register. -/
def tensorRows (T : A → Act Q F C) : Act Q (grid A F) (grid A C) :=
  Matrix.of fun x y => ∏ a, T a (fun f => x (a, f)) fun d => y (a, d)

theorem tensorRows_mul (T : A → Act Q F C) (U : A → Act Q C D) :
    tensorRows T * tensorRows U = tensorRows fun a => T a * U a := by
  let T' : A → Mat (words F Q) (words C Q) := T
  let U' : A → Mat (words C Q) (words D Q) := U
  change (bank T').submatrix (collect A F Q) (collect A C Q) *
    (bank U').submatrix (collect A C Q) (collect A D Q) = _
  rw [Matrix.submatrix_mul_equiv, bank_mul]
  rfl

theorem tensorRows_bank (L : A → F → Mat Q Q) :
    tensorRows (fun a => bank (L a)) = bank fun x : grid A F => L x.1 x.2 := by
  ext x y
  exact (Fintype.prod_prod_type fun z : A × F => L z.1 z.2 (x z) (y z)).symm

theorem tensorRows_span {P : A → Set (Act Q F C)} {T : A → Act Q F C}
    (ht : ∀ a, T a ∈ Submodule.span ℂ (P a)) :
    tensorRows T ∈
      Submodule.span ℂ {M | ∃ R : A → Act Q F C, (∀ a, R a ∈ P a) ∧ M = tensorRows R} := by
  let e : Matrix (Wire A (words F Q)) (Wire A (words C Q)) ℂ →ₗ[ℂ] Act Q (grid A F) (grid A C) :=
    { toFun := fun M => M.submatrix (collect A F Q) (collect A C Q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := Submodule.mem_map_of_mem (f := e) (ComputationCode.bank_span
    (X := words F Q) (Y := words C Q) ht)
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨R, hR, rfl⟩, rfl⟩
  exact ⟨R, hR, rfl⟩

namespace ComputationCode

/-- The block of a site of a register of blocks. -/
def gridBlock (A : Ports) (p : S → B) : grid A S → grid A B := fun x => (x.1, p x.2)

theorem mul_rows (d : Code Q S) (M : Act Q (grid A S) (grid A S)) :
    M * d.columns A = rename (Equiv.refl _) (withOne A) (M * tensorRows fun _ => d.embed) := rfl

/-- Blocks damaged separately form a register damaged in as many parts as all blocks together. -/
theorem rows_near {d : Code Q S} {p : S → B} {w : A → ℕ} {T : A → Act Q S one}
    (ht : ∀ a, T a ∈ near p (w a) d.embed) :
    rename (Equiv.refl _) (withOne A) (tensorRows T) ∈
      near (B := grid A B) (gridBlock A p) (∑ a, w a) (d.columns A) := by
  have hr := tensorRows_span fun a => near_banks (ht a)
  refine Submodule.span_induction (p := fun M _ => rename (Equiv.refl _) (withOne A) M ∈
    near (B := grid A B) (gridBlock A p) (∑ a, w a) (d.columns A)) ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun a _ _ hx => Submodule.smul_mem _ a hx) hr
  rintro _ ⟨R, hR, rfl⟩
  choose D N hD hN hR using hR
  obtain rfl : R = fun a => bank (N a) * d.embed := funext hR
  refine Submodule.subset_span ⟨univ.biUnion fun a =>
    (D a).map ⟨fun b => (a, b), Prod.mk_right_injective a⟩, ?_, _,
      hurt_bank (N := fun x : grid A S => N x.1 x.2) ?_, ?_⟩
  · refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
    rw [card_map]
    exact hD a
  · rintro ⟨a, x⟩ hx
    refine hN a x fun hn => @of_decide_eq_false _ (_) hx ?_
    exact mem_biUnion.mpr ⟨a, mem_univ a, mem_map_of_mem _ hn⟩
  rw [mul_rows, ← tensorRows_bank, tensorRows_mul]

theorem parallel_near {d : Code Q S} {v : Script G S S} {p : S → B} {N : ℕ}
    (h : ∀ (l : ℕ) (s : Finset S), l ≤ n → s.card + l ≤ N → ∀ M, Branch v l M →
      ∀ K ∈ hurt Q (fun a => decide (a ∈ s)), M * (K * d.embed) ∈ near p l d.embed)
    [Nonempty A] {s : Finset (grid A S)} (hs : s.card + n ≤ N)
    {M : Act Q (grid A S) (grid A S)} (hm : Branch (parallelRecovery v A) n M)
    {K : Act Q (grid A S) (grid A S)} (hk : K ∈ hurt Q fun a => decide (a ∈ s)) :
    M * (K * d.columns A) ∈ near (B := grid A B) (gridBlock A p) n (d.columns A) := by
  obtain ⟨w, T, rfl, hT, he⟩ := (parallel_runs v A).split hm
  have hM : M = tensorRows T := congrArg
    (fun M : Matrix (Wire A (words S Q)) (Wire A (words S Q)) ℂ =>
      M.submatrix (collect A S Q) (collect A S Q)) he
  subst hM
  induction hk using Submodule.span_induction with
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a X _ hx => rw [Matrix.smul_mul, Matrix.mul_smul]; exact Submodule.smul_mem _ a hx
  | mem K hK =>
    obtain ⟨L, hL, rfl⟩ := hK
    have hrow (a : A) : T a * (bank (fun x => L (a, x)) * d.embed) ∈
        near p (w a) d.embed := by
      let s' := s.preimage (fun x => (a, x)) (Prod.mk_right_injective a).injOn
      have hc : s'.card ≤ s.card := by
        rw [← card_image_of_injective s' (Prod.mk_right_injective a)]
        exact card_le_card (image_subset_iff.mpr fun x hx => mem_preimage.mp hx)
      have hw : w a ≤ ∑ a, w a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      refine h (w a) s' hw (by omega) _ (hT a) _ (hurt_bank fun x hx => hL (a, x) ?_)
      exact @decide_eq_false _ (_) fun hn => of_decide_eq_false hx (mem_preimage.mpr hn)
    have e : tensorRows T * (bank L * d.columns A) = rename (Equiv.refl _) (withOne A)
        (tensorRows fun a => T a * (bank (fun x => L (a, x)) * d.embed)) := by
      rw [← tensorRows_mul T, ← tensorRows_mul (fun a => bank fun x => L (a, x)),
        tensorRows_bank fun a x => L (a, x)]
      rfl
    rw [e]
    exact rows_near hrow

end ComputationCode

end

end FTQCLean.AharonovBenOr.Network
