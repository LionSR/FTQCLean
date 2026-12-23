/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerBranches
import FTQCLean.FT.AharonovBenOr.Computation.Code.TensorSpan
import FTQCLean.FT.AharonovBenOr.Computation.Code.Supported
import FTQCLean.FT.AharonovBenOr.Computation.Code.LocalizedFactors

/-!
# Recovery of the tower code

The recovery of a block of the tower code corrects every set of fewer
than `2 ^ (r + 1)` sites and returns a code word on every input
(Definition 9 of Aharonov and Ben-Or, and the condition on the range).
Faults in parallel recoveries of a register damage at most as many
blocks of the lower code as there were faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r t : ℕ}

instance oneNonempty : Nonempty one := ⟨()⟩

theorem region_nonempty [Nonempty S] [Nonempty A] (r : ℕ) : Nonempty (region S r A) := by
  rw [← Fintype.card_pos_iff, ComputationCode.region_card]
  exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos r)

instance blockNonempty [Nonempty S] (r : ℕ) : Nonempty (ComputationCode.block S r) :=
  region_nonempty (A := one) (r + 1)

namespace ComputationCode

open scoped ComplexOrder

variable {c : Code Q S} {v : Script H S S}

theorem supported_hurt {s : Finset A} {M : Act Q A A}
    (hm : Matrix.IsSupportedOn (X := fun _ : A => Q) M s) :
    M ∈ hurt Q fun a => decide (a ∈ s) := by
  refine Matrix.IsSupportedOn.mem_of_placeOn_single_mem (fun d b => ?_) hm
  have he : (show Act Q A A from
      Matrix.placeOn (X := fun _ : A => Q) s (Matrix.single d b 1)) = bank (factors s d b) :=
    ((placed_unit s d b).symm.trans (overwrite_patch s d b).symm).trans (overwrite_bank s d b).symm
  refine Eq.subst (motive := (· ∈ hurt Q fun a => decide (a ∈ s))) he.symm (hurt_bank ?_)
  exact fun a ha => ⟨1, (dite_eq_right (of_decide_eq_false ha)).trans (one_smul ℂ _).symm⟩

/-- Words damaged in few blocks are combinations of words with operators on the sites. -/
theorem near_banks {p : F → B} {T : Act Q F X} {M : Act Q F X} (hm : M ∈ near p n T) :
    M ∈ Submodule.span ℂ {M | ∃ (D : Finset B) (L : F → Mat Q Q), D.card ≤ n ∧
      (∀ y, p y ∉ D → Scalar (L y)) ∧ M = bank L * T} := by
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨D, hd, N, hn, rfl⟩
  rw [← Matrix.one_mul (N * T), ← Matrix.mul_assoc]
  refine span_between ?_ hn
  rintro _ ⟨L, hl, rfl⟩
  rw [Matrix.one_mul]
  exact Submodule.subset_span ⟨D, L, hd, fun y hy => hl y (@decide_eq_false _ (_) hy), rfl⟩

theorem near_none {p : F → B} {T : Act Q F X} {M : Act Q F X} (hm : M ∈ near p 0 T) :
    M ∈ Submodule.span ℂ {T} := by
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨D, hd, N, hn, rfl⟩
  obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hd)
  obtain ⟨s, rfl⟩ := hurt_none (fun y => @decide_eq_false _ (_) (notMem_empty (p y))) hn
  rw [Matrix.smul_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

/-- The channel has its range in the code if all its operators do. -/
theorem range_of_ops {d : Code Q S} {w : Script G S S}
    (h : ∀ i, ∃ L : Act Q one S, w.ideal.op i = d.embed * L) : RecoveryRange d w := by
  intro ρ hρ ht
  let σ := d.embedᴴ * w.ideal.map ρ * d.embed
  have hfix (i) : d.embed * d.embedᴴ * w.ideal.op i = w.ideal.op i := by
    obtain ⟨L, hl⟩ := h i
    rw [hl, Matrix.mul_assoc, ← Matrix.mul_assoc _ d.embed, d.gram, Matrix.one_mul]
  have he : w.ideal.map ρ = d.embed * σ * d.embedᴴ := by
    have h₁ : d.embed * d.embedᴴ * w.ideal.map ρ * (d.embed * d.embedᴴ)ᴴ = w.ideal.map ρ := by
      rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      calc _ = d.embed * d.embedᴴ * w.ideal.op i * ρ *
            (d.embed * d.embedᴴ * w.ideal.op i)ᴴ := by
            rw [Matrix.conjTranspose_mul (d.embed * d.embedᴴ)]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hfix]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h₁
    rw [← h₁]
    simp only [σ, Matrix.mul_assoc]
  refine ⟨σ, (w.ideal.map_posSemidef hρ).conjTranspose_mul_mul_same _, ?_, he⟩
  have h₂ := KrausFamily.trace_map w.ideal_tp ρ
  rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, d.gram, Matrix.one_mul, ht] at h₂
  exact h₂

theorem span_factor {W : Act Q F B} {I : Type} {R : I → Act Q B A} {M : Act Q F A}
    (hm : M ∈ Submodule.span ℂ {T | ∃ i, T = W * R i}) : ∃ L, M = W * L := by
  induction hm using Submodule.span_induction with
  | mem M h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, rfl⟩
  | zero => exact ⟨0, (Matrix.mul_zero _).symm⟩
  | add M N _ _ hm hn =>
    obtain ⟨X, rfl⟩ := hm
    obtain ⟨Y, rfl⟩ := hn
    exact ⟨X + Y, (Matrix.mul_add _ _ _).symm⟩
  | smul a M _ hm =>
    obtain ⟨X, rfl⟩ := hm
    exact ⟨a • X, (Matrix.mul_smul _ _ _).symm⟩

namespace Level

variable (L : Level G c m) [Nonempty S]

/-- The recovery of the tower code. -/
def towerRecovery (t r : ℕ) :
    Script G (region S (t + 1) (block S r)) (region S (t + 1) (block S r)) :=
  L.wrapped t (A := block S r) (B := block S r) (L.repair r one)

theorem wrapped_timed (r : ℕ) {u : Script G A B} (hu : u.Timed) [Nonempty A] [Nonempty B] :
    (L.wrapped r u).Timed :=
  ⟨repair_timed L.schedule L.timed r A, compiled_timed L.schedule (r + 1) hu,
    repair_timed L.schedule L.timed r B⟩

theorem towerRecovery_timed (t r : ℕ) : (L.towerRecovery t r).Timed :=
  L.wrapped_timed t (repair_timed L.schedule L.timed r one)

/-- A noisy recovery of one block of the tower code. -/
theorem towerRecovery_branch [Nonempty Q] {N : ℕ} (hN : N < 2 ^ (r + 1)) (hn : n < 2 ^ (t + 1))
    {s : Finset (region S (t + 1) (block S r))} (hs : s.card + n ≤ N)
    {M : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hm : Branch (L.towerRecovery t r) n M)
    {K : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hk : K ∈ hurt Q fun x => decide (x ∈ s)) :
    M * (K * (c.tower (t + 1) r).embed) ∈
      near (root S (t + 1) (block S r)) n (c.tower (t + 1) r).embed := by
  classical
  let T := s.image (root S (t + 1) (block S r))
  have hT : (univ.filter fun a => decide (a ∈ T) = true).card ≤ s.card := by
    refine (card_le_card fun a ha => ?_).trans (card_image_le (f := root S (t + 1) (block S r)))
    exact of_decide_eq_true (mem_filter.mp ha).2
  exact L.wrapped_branch t (δ := fun a => decide (a ∈ T))
    (fun γ hγ => L.repair_acts r one (hγ.trans_lt hN)) (by omega) hn hm
    (hurt_mono (fun x hx => decide_eq_true (mem_image_of_mem _ (of_decide_eq_true hx))) hk)

theorem towerRecovery_corrects [Nonempty Q] {N : ℕ} (hN : N < 2 ^ (r + 1)) :
    Corrects (c.tower (t + 1) r) N (L.towerRecovery t r) := by
  intro s hs D hD hsup i j M
  rw [← KrausFamily.map_comp]
  refine exact_channel ((L.towerRecovery t r).ideal_tp.comp hD) (Code.gram _) (Code.gram _)
    (fun ⟨a, b⟩ => ?_) _
  have h := L.towerRecovery_branch hN (pow_pos two_pos _) (s := s) hs (ideal_branch _ a)
    (supported_hurt (hsup b))
  exact Eq.subst (motive := (· ∈ Submodule.span ℂ {(c.tower (t + 1) r).embed}))
    (Matrix.mul_assoc _ _ _).symm (near_none h)

/-- The range of a step between two recoveries, from the range of the procedure. -/
theorem wrapped_range [Nonempty Q] (t : ℕ) [Nonempty A] [Nonempty B] {u : Script G A B}
    {W : Act Q B F} (hu : ∀ M ∈ u.path fun _ => false, ∃ N, M = W * N)
    (i : (L.wrapped t u).ideal.Index) :
    ∃ N, (L.wrapped t u).ideal.op i = c.deep (t + 1) B * W * N := by
  obtain ⟨⟨i, j⟩, l⟩ := i
  obtain ⟨X, hX⟩ := span_factor ((L.repair_finish t A).reads _ ((L.repair t A).ideal_mem l))
  have h := (L.repair_finish t B).reads _ ((L.repair t B).ideal_mem i)
  let M : Act Q (region S (t + 1) B) (region S (t + 1) A) :=
    (compiled L.book (t + 1) u).ideal.op j
  suffices ∀ T ∈ Submodule.span ℂ {T | ∃ i, T = c.deep (t + 1) B *
      (repeatedRead c L.recovery (t + 1) B).op i},
      ∃ N, T * M * (c.deep (t + 1) A * X) = c.deep (t + 1) B * W * N by
    obtain ⟨N, hN⟩ := this _ h
    exact ⟨N, (congrArg (fun Y => (L.repair t B).ideal.op i * M * Y) hX).trans hN⟩
  intro T hT
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨N, hN⟩ := hu _ (L.corrects.compiled_clean le_rfl L.rule (Classical.arbitrary Q)
      (t + 1) u (ideal_branch _ j) a)
    refine ⟨N * X, ?_⟩
    calc _ = c.deep (t + 1) B * ((repeatedRead c L.recovery (t + 1) B).op a * M *
          c.deep (t + 1) A) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hN]; simp only [Matrix.mul_assoc]
  | zero => exact ⟨0, by simp only [Matrix.zero_mul, Matrix.mul_zero]⟩
  | add T U _ _ ht hu =>
    obtain ⟨X, hX⟩ := ht
    obtain ⟨Y, hY⟩ := hu
    exact ⟨X + Y, by rw [Matrix.add_mul, Matrix.add_mul, hX, hY, Matrix.mul_add]⟩
  | smul a T _ ht =>
    obtain ⟨X, hX⟩ := ht
    exact ⟨a • X, by rw [Matrix.smul_mul, Matrix.smul_mul, hX, Matrix.mul_smul]⟩

theorem towerRecovery_range [Nonempty Q] :
    RecoveryRange (c.tower (t + 1) r) (L.towerRecovery t r) :=
  range_of_ops (L.wrapped_range t (A := block S r) (B := block S r) (u := L.repair r one)
    fun M hM => span_factor ((L.repair_finish r one).reads M hM))

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
