/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointNoise
import FTQCLean.FT.AharonovBenOr.Network.Channel.DiamondNorm

/-!
# Faults outside the past of a set of outputs

An observable on some output wires pulls back to the wires in their
past. Joint noise at vertices outside this past has no effect on it,
even when the noise couples several vertices of one time step. The
past does not depend on the way the network is cut into time steps.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D : Ports} {G : Alphabet Q} {J : Type}

/-- Operators acting only on the wires in `o`. -/
def seenBy (Q : Ports) (o : B → Prop) : Space Q B B :=
  Submodule.span ℂ {M | ∃ X : B → Mat Q Q, (∀ b, ¬o b → X b = 1) ∧ M = bank X}

theorem seenBy_mono {o p : B → Prop} (h : ∀ b, o b → p b) : seenBy Q o ≤ seenBy Q p :=
  Submodule.span_mono fun _ ⟨X, hx, he⟩ => ⟨X, fun b hb => hx b fun hn => hb (h b hn), he⟩

theorem seenBy_all {o : B → Prop} (h : ∀ b, o b) (M : Act Q B B) : M ∈ seenBy Q o := by
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  have he : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, ← bank_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun b hb => (hb (h b)).elim, rfl⟩)

theorem one_seenBy (o : B → Prop) : (1 : Act Q B B) ∈ seenBy Q o :=
  Submodule.subset_span ⟨fun _ => 1, fun _ _ => rfl, bank_one.symm⟩

theorem mapsTo_seenBy {o : B → Prop} {p : A → Prop} {L : Pull Q A B}
    (h : ∀ X : B → Mat Q Q, (∀ b, ¬o b → X b = 1) → L (bank X) ∈ seenBy Q p)
    {M : Act Q B B} (hm : M ∈ seenBy Q o) : L M ∈ seenBy Q p := by
  have he : seenBy Q o ≤ (seenBy Q p).comap L :=
    Submodule.span_le.mpr fun _ ⟨X, hx, e⟩ => e ▸ h X hx
  exact he hm

theorem beside_seenBy {o : side A B → Prop} {M : Act Q A A} {N : Act Q B B}
    (hm : M ∈ seenBy Q fun a => o (.inl a)) (hn : N ∈ seenBy Q fun b => o (.inr b)) :
    beside M N ∈ seenBy Q o := by
  refine Submodule.span_induction₂ (p := fun M N _ _ => beside M N ∈ seenBy Q o)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨X, hx, rfl⟩ ⟨Y, hy, rfl⟩
    rw [beside_bank]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rintro (a | b) h
    · exact hx a h
    exact hy b h
  · intro N _
    simp [beside]
  · intro M _
    simp [beside]
  · intro x y z _ _ _ h k
    simpa only [beside, Matrix.add_kronecker, Matrix.submatrix_add, Pi.add_apply]
      using Submodule.add_mem _ h k
  · intro x y z _ _ _ h k
    simpa only [beside, Matrix.kronecker_add, Matrix.submatrix_add, Pi.add_apply]
      using Submodule.add_mem _ h k
  · intro r x y _ _ h
    simpa only [beside, Matrix.smul_kronecker, Matrix.submatrix_smul, Pi.smul_apply]
      using Submodule.smul_mem _ r h
  intro r x y _ _ h
  simpa only [beside, Matrix.kronecker_smul, Matrix.submatrix_smul, Pi.smul_apply]
    using Submodule.smul_mem _ r h

namespace Net

/-- The input wires from which some output in `o` can be reached. -/
def past : {A B : Ports} → Net G J A B → (B → Prop) → A → Prop
  | _, _, .gate _ _, o => fun _ => ∃ b, o b
  | _, _, .thenDo u v, o => past u (past v o)
  | _, _, .both u v, o => Sum.elim (past u fun b => o (.inl b)) (past v fun b => o (.inr b))
  | _, _, .wires u i e, o => fun c => past u (fun b => o (e.symm b)) (i c)

/-- No marked vertex lies in the past of the outputs in `o`. -/
def Avoids (h : J → Bool) : {A B : Ports} → Net G J A B → (B → Prop) → Prop
  | _, _, .gate j _, o => (∃ b, o b) → h j = false
  | _, _, .thenDo u v, o => Avoids h v o ∧ Avoids h u (past v o)
  | _, _, .both u v, o => Avoids h u (fun b => o (.inl b)) ∧ Avoids h v (fun b => o (.inr b))
  | _, _, .wires u _ e, o => Avoids h u (fun b => o (e.symm b))

theorem ideal_seenBy (u : Net G J A B) {o : B → Prop} {M : Act Q B B}
    (hm : M ∈ seenBy Q o) : u.ideal.adjoint.map M ∈ seenBy Q (u.past o) := by
  induction u with
  | gate j g =>
    by_cases hn : ∃ b, o b
    · exact seenBy_all (fun _ => hn) _
    refine mapsTo_seenBy (fun X hx => ?_) hm
    have he : X = fun _ => 1 := funext fun b => hx b fun hb => hn ⟨b, hb⟩
    rw [he, bank_one, pull_one _ (Net.gate (G := G) j g).ideal_tp]
    exact one_seenBy _
  | thenDo u v hu hv =>
    rw [ideal_seq]
    exact hu (hv hm)
  | both u v hu hv =>
    refine mapsTo_seenBy (fun X hx => ?_) hm
    rw [ideal_par, bank_side, pullPair_apply]
    exact beside_seenBy
      (hu (Submodule.subset_span ⟨_, fun b hb => hx (.inl b) hb, rfl⟩))
      (hv (Submodule.subset_span ⟨_, fun b hb => hx (.inr b) hb, rfl⟩))
  | wires u i e hu =>
    refine mapsTo_seenBy (fun X hx => ?_) hm
    have he : bank X = rename e e (bank fun b => X (e.symm b)) := by
      rw [rename_bank]
      simp only [Equiv.symm_apply_apply]
    rw [ideal_ports, he, realign_eq]
    have ht := hu (o := fun b => o (e.symm b)) (M := bank fun b => X (e.symm b))
      (Submodule.subset_span ⟨_, fun b hb => hx _ hb, rfl⟩)
    let L : Act Q _ _ →ₗ[ℂ] Act Q _ _ :=
      { toFun := rename i i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine mapsTo_seenBy (L := L) (fun Y hy => ?_) ht
    change rename i i (bank Y) ∈ _
    rw [rename_bank]
    exact Submodule.subset_span ⟨_, fun c hc => hy _ hc, rfl⟩

theorem struck_avoids {h : J → Bool} (u : Net G J A B) (ht : u.ticks = 1) {o : B → Prop}
    (ha : u.Avoids h o) (b : B) (hb : o b) : u.struck h b = false := by
  induction u with
  | gate j g => exact ha ⟨b, hb⟩
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [ticks] at ht
    omega
  | both u v hu hv =>
    have h₁ := u.ticks_pos
    have h₂ := v.ticks_pos
    rw [ticks] at ht
    rcases b with b | b
    · exact hu (by omega) ha.1 b hb
    exact hv (by omega) ha.2 b hb
  | wires u i e hu =>
    exact hu ht ha (e b) (by rwa [Equiv.symm_apply_apply])

end Net

theorem Reorders.past {u v : Net G J A B} (h : Reorders u v) (o : B → Prop) :
    u.past o = v.past o := by
  induction h with
  | refl => rfl
  | trans _ _ a b => exact (a o).trans (b o)
  | seq _ _ a b => rw [Net.past, Net.past, a, b]
  | par _ _ a b => rw [Net.past, Net.past, a, b]
  | ports _ i e a => funext c; rw [Net.past, Net.past, a]
  | assoc => rfl
  | swap => rfl
  | spread => rfl

theorem Reorders.avoids {u v : Net G J A B} (r : Reorders u v) (h : J → Bool) (o : B → Prop) :
    u.Avoids h o ↔ v.Avoids h o := by
  induction r with
  | refl => rfl
  | trans _ _ a b => exact (a o).trans (b o)
  | seq _ k a b => rw [Net.Avoids, Net.Avoids, a, b, k.past]
  | par _ _ a b => rw [Net.Avoids, Net.Avoids, a, b]
  | ports _ i e a => rw [Net.Avoids, Net.Avoids, a]
  | assoc => exact and_assoc.symm
  | swap => exact and_and_and_comm
  | spread => exact Iff.rfl

theorem jointLift_seenBy {s : B → Bool} {K : Device Q (active s) (active s)} (hk : K.IsTP)
    {o : B → Prop} (hs : ∀ b, o b → s b = false) {M : Act Q B B} (hm : M ∈ seenBy Q o) :
    (jointLift s K).adjoint.map M = M := by
  have hc (i : (jointLift s K).Index) :
      M * (jointLift s K).op i = (jointLift s K).op i * M := by
    refine Submodule.span_induction
      (p := fun M _ => M * (jointLift s K).op i = (jointLift s K).op i * M) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨X, hx, rfl⟩
      have he : bank X = ((1 : Act Q (active s) (active s)) ⊗ₖ
          bank fun b : inactive s => X b.val).submatrix (parts s Q) (parts s Q) := by
        ext x y
        change ∏ b, X b (x b) (y b) = (1 : Act Q (active s) (active s)) (parts s Q x).1
          (parts s Q y).1 * ∏ b : inactive s, X b.val (x b.val) (y b.val)
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun b => s b = true)
          (fun b => X b (x b) (y b))]
        congr 1
        rw [← bank_one, bank, Matrix.piKron_apply]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [hx b.val fun hb => by simpa [b.property] using hs _ hb]
        rfl
      rw [joint_op, he]
      change _ * ((K.op i.1) ⊗ₖ (1 : Act Q (inactive s) (inactive s))).submatrix _ _ =
        ((K.op i.1) ⊗ₖ (1 : Act Q (inactive s) (inactive s))).submatrix _ _ * _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    · rw [Matrix.zero_mul, Matrix.mul_zero]
    · intro x y _ _ hx hy
      rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    intro a x _ hx
    rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  have ht := KrausFamily.isTP_iff_effect_eq_one.mp (jointLift_tp s K hk)
  rw [pull_sum, LinearMap.sum_apply]
  simp only [sandwich_apply, Matrix.mul_assoc, hc]
  simp only [← Matrix.mul_assoc]
  rw [← Finset.sum_mul]
  exact (congrArg (· * M) ht).trans (Matrix.one_mul M)

/-- Joint faults outside the past of the observed outputs are invisible. -/
theorem Rows.operate_avoids {h : J → Bool} (t : Rows G J A B) (d : t.Noise h)
    {o : B → Prop} (ha : t.net.Avoids h o) {M : Act Q B B} (hm : M ∈ seenBy Q o) :
    (t.operate h d).adjoint.map M = t.net.ideal.adjoint.map M := by
  have he {A B C : Ports} (R : Device Q B C) (L : Device Q A B) (M : Act Q C C) :
      (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := pull_comp _ _ M
  induction t with
  | last s ht =>
    rw [operate, he, jointLift_seenBy d.property (s.struck_avoids ht ha) hm]
    rfl
  | cons s ht t ih =>
    rw [operate, he, he, ih d.2 ha.1 hm, jointLift_seenBy d.1.property
      (s.struck_avoids ht ha.2) (t.net.ideal_seenBy hm), Rows.net, Net.ideal_seq]
    rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
