/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CodeCounting
import FTQCLean.Stabilizer.Distance
import FTQCLean.Symplectic.Reindex

/-!
# Propagation rules for qubit stabilizer codes

The rules of Calderbank, Rains, Shor and Sloane (*Quantum error correction via codes over
GF(4)*, Theorem 6) that build new stabilizer codes from old ones, in the symplectic picture:

* **Direct sum** (`StabCode.directSum`): from `[[n₁, k₁, d₁]]` and `[[n₂, k₂, d₂]]` to
  `[[n₁ + n₂, k₁ + k₂, min(d₁, d₂)]]`. The symplectic classes are `V₁ ⊕ V₂`; a vector of the dual
  splits into vectors of the two duals of no larger weight.
* **Lengthening** (`StabCode.exists_lengthen`): from `[[n, k, d]]` to `[[n + 1, k, d]]`, by
  adding a qubit in the state `|0⟩` (the direct sum with the `[[1, 0]]` code `⟨Z⟩`).
* **Subcode** (`StabCode.exists_subcode`): from `[[n, k, d]]` with `k ≥ 1` to
  `[[n, k - 1, d]]`, by moving a logical operator into the stabilizer: a vector `L` of
  `V^⊥ \ V` exists because `dim V^⊥ = 2n - r > r`, `V + ⟨L⟩` is isotropic, and its dual lies in
  `V^⊥`.
-/

open Module

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A stabilizer code with prescribed symplectic classes. -/
noncomputable def ofHat (V : Submodule F2 (Symp ι F2)) (hV : Symp.IsIsotropic V) : StabCode ι :=
  ofSigns hV fun _ => true

theorem hat_ofHat (V : Submodule F2 (Symp ι F2)) (hV : Symp.IsIsotropic V) :
    (ofHat V hV).hat = V :=
  hat_ofSigns _ _

theorem numLogical_ofHat (V : Submodule F2 (Symp ι F2)) (hV : Symp.IsIsotropic V) :
    (ofHat V hV).numLogical + finrank F2 V = Fintype.card ι := by
  have h := (ofHat V hV).rank_add_numLogical
  rw [rank, hat_ofHat] at h
  omega

/-! ### Direct sum -/

/-- The symplectic classes of the direct sum. -/
noncomputable def sumHat (V : Submodule F2 (Symp ι F2)) (W : Submodule F2 (Symp κ F2)) :
    Submodule F2 (Symp (ι ⊕ κ) F2) :=
  (V.prod W).map Symp.sumEquiv.toLinearMap

omit [Fintype ι] [Fintype κ] in
theorem mem_sumHat {V : Submodule F2 (Symp ι F2)} {W : Submodule F2 (Symp κ F2)}
    {u : Symp (ι ⊕ κ) F2} : u ∈ sumHat V W ↔ Symp.fst u ∈ V ∧ Symp.snd u ∈ W := by
  constructor
  · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    simpa using ⟨hv, hw⟩
  · rintro ⟨hv, hw⟩
    exact ⟨(Symp.fst u, Symp.snd u), ⟨hv, hw⟩, by simp⟩

omit [Fintype ι] [Fintype κ] in
theorem finrank_sumHat [Finite ι] [Finite κ] (V : Submodule F2 (Symp ι F2))
    (W : Submodule F2 (Symp κ F2)) :
    finrank F2 (sumHat V W) = finrank F2 V + finrank F2 W := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [sumHat, ← (Submodule.equivMapOfInjective _ Symp.sumEquiv.injective _).finrank_eq,
    (Submodule.prodEquiv V W).finrank_eq, Module.finrank_prod]

theorem form_eq (u u' : Symp (ι ⊕ κ) F2) :
    Symp.form u u' = Symp.form (Symp.fst u) (Symp.fst u') +
      Symp.form (Symp.snd u) (Symp.snd u') := by
  conv_lhs => rw [← Symp.sumElim_fst_snd u, ← Symp.sumElim_fst_snd u']
  exact Symp.form_sumElim _ _ _ _

theorem isIsotropic_sumHat {V : Submodule F2 (Symp ι F2)} {W : Submodule F2 (Symp κ F2)}
    (hV : Symp.IsIsotropic V) (hW : Symp.IsIsotropic W) : Symp.IsIsotropic (sumHat V W) := by
  rw [Symp.isIsotropic_iff] at *
  intro u hu u' hu'
  rw [mem_sumHat] at hu hu'
  rw [form_eq, hV _ hu.1 _ hu'.1, hW _ hu.2 _ hu'.2, add_zero]

theorem fst_mem_dual {V : Submodule F2 (Symp ι F2)} {W : Submodule F2 (Symp κ F2)}
    {u : Symp (ι ⊕ κ) F2} (hu : u ∈ Symp.dual (sumHat V W)) : Symp.fst u ∈ Symp.dual V := by
  rw [Symp.mem_dual] at *
  intro v hv
  have := hu (Symp.sumElim v 0) (mem_sumHat.2 (by
    simp only [Symp.fst_sumElim, Symp.snd_sumElim]; exact ⟨hv, W.zero_mem⟩))
  rwa [form_eq, Symp.fst_sumElim, Symp.snd_sumElim, map_zero, LinearMap.zero_apply,
    add_zero] at this

theorem snd_mem_dual {V : Submodule F2 (Symp ι F2)} {W : Submodule F2 (Symp κ F2)}
    {u : Symp (ι ⊕ κ) F2} (hu : u ∈ Symp.dual (sumHat V W)) : Symp.snd u ∈ Symp.dual W := by
  rw [Symp.mem_dual] at *
  intro w hw
  have := hu (Symp.sumElim 0 w) (mem_sumHat.2 (by
    simp only [Symp.fst_sumElim, Symp.snd_sumElim]; exact ⟨V.zero_mem, hw⟩))
  rwa [form_eq, Symp.fst_sumElim, Symp.snd_sumElim, map_zero, LinearMap.zero_apply,
    zero_add] at this

/-- The direct sum of two stabilizer codes. -/
noncomputable def directSum (S : StabCode ι) (T : StabCode κ) : StabCode (ι ⊕ κ) :=
  ofHat (sumHat S.hat T.hat) (isIsotropic_sumHat S.isIsotropic_hat T.isIsotropic_hat)

theorem hat_directSum (S : StabCode ι) (T : StabCode κ) :
    (directSum S T).hat = sumHat S.hat T.hat :=
  hat_ofHat _ _

/-- The direct sum encodes `k₁ + k₂` qubits. -/
theorem numLogical_directSum (S : StabCode ι) (T : StabCode κ) :
    (directSum S T).numLogical = S.numLogical + T.numLogical := by
  have h := numLogical_ofHat (sumHat S.hat T.hat)
    (isIsotropic_sumHat S.isIsotropic_hat T.isIsotropic_hat)
  rw [finrank_sumHat, Fintype.card_sum] at h
  have h1 := S.rank_add_numLogical
  have h2 := T.rank_add_numLogical
  rw [rank] at h1 h2
  change (directSum S T).numLogical + _ = _ at h
  omega

/-- **Distance of the direct sum.** `min(d₁, d₂)`. -/
theorem distGE_directSum {S : StabCode ι} {T : StabCode κ}
    {d₁ d₂ : ℕ} (hS : S.DistGE d₁) (hT : T.DistGE d₂) : (directSum S T).DistGE (min d₁ d₂) := by
  classical
  rw [distGE_iff_symp] at *
  rw [hat_directSum]
  intro u hu hw
  have hwt := Symp.weight_sumElim (Symp.fst u) (Symp.snd u)
  rw [Symp.sumElim_fst_snd] at hwt
  refine mem_sumHat.2 ⟨hS _ (fst_mem_dual hu) ?_, hT _ (snd_mem_dual hu) ?_⟩ <;> omega

/-! ### Lengthening -/

/-- The symplectic class of `Z` on one qubit. -/
def zLine : Submodule F2 (Symp Unit F2) := Submodule.span F2 {Symp.mk 0 1}

theorem isIsotropic_zLine : Symp.IsIsotropic zLine := by
  rw [Symp.isIsotropic_iff]
  intro v hv w hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp [Symp.form_apply, Symp.smul_mk]

/-- The single-qubit code `⟨Z⟩`, encoding nothing. -/
noncomputable def zeroCode : StabCode Unit := ofHat zLine isIsotropic_zLine

theorem finrank_zLine : finrank F2 zLine = 1 :=
  finrank_span_singleton (by simp [funext_iff])

theorem numLogical_zeroCode : zeroCode.numLogical = 0 := by
  have := numLogical_ofHat zLine isIsotropic_zLine
  rw [finrank_zLine, Fintype.card_unit] at this
  change zeroCode.numLogical + 1 = 1 at this
  omega

theorem dual_zLine : Symp.dual zLine = zLine := by
  refine (Submodule.eq_of_le_of_finrank_le
    (Symp.isIsotropic_iff_le_dual.1 isIsotropic_zLine) ?_).symm
  have := Symp.finrank_add_finrank_dual zLine
  rw [finrank_zLine, Fintype.card_unit] at this
  rw [finrank_zLine]
  omega

theorem distGE_zeroCode (d : ℕ) : zeroCode.DistGE d := by
  rw [distGE_iff_symp]
  intro v hv _
  rw [zeroCode, hat_ofHat, ← dual_zLine]
  rwa [zeroCode, hat_ofHat] at hv

/-- **Lengthening.** An `[[n, k, d]]` code gives an `[[n + 1, k, d]]` code. -/
theorem exists_lengthen (S : StabCode ι) {d : ℕ} (hS : S.DistGE d) :
    ∃ T : StabCode (ι ⊕ Unit), T.numLogical = S.numLogical ∧ T.DistGE d := by
  refine ⟨directSum S zeroCode, by rw [numLogical_directSum, numLogical_zeroCode, add_zero], ?_⟩
  have := distGE_directSum hS (distGE_zeroCode d)
  rwa [min_self] at this

/-! ### Subcodes -/

/-- **Subcode.** An `[[n, k, d]]` code with `k ≥ 1` gives an `[[n, k - 1, d]]` code on the same
qubits. -/
theorem exists_subcode (S : StabCode ι) (hk : 1 ≤ S.numLogical) {d : ℕ} (hS : S.DistGE d) :
    ∃ T : StabCode ι, T.numLogical + 1 = S.numLogical ∧ T.DistGE d := by
  have hdim := Symp.finrank_add_finrank_dual S.hat
  have hr := S.rank_add_numLogical
  rw [rank] at hr
  have hlt : S.hat < Symp.dual S.hat := by
    refine lt_of_le_of_ne (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat) fun h => ?_
    rw [← h] at hdim
    omega
  obtain ⟨L, hL, hLS⟩ := IsConcreteLE.exists_of_lt hlt
  set V := S.hat ⊔ Submodule.span F2 {L}
  have hVdual : Symp.dual V ≤ Symp.dual S.hat := Symp.dual_le_dual le_sup_left
  have hV : Symp.IsIsotropic V := by
    rw [Symp.isIsotropic_iff_le_dual]
    refine sup_le ?_ ?_
    · intro w hw
      have hw' := Symp.mem_dual.1 (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat hw)
      rw [Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, hw' a ha, map_smul, LinearMap.smul_apply,
        Symp.form_eq_zero_comm.1 (Symp.mem_dual.1 hL w hw), smul_zero, add_zero]
    · rw [Submodule.span_singleton_le_iff_mem, Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, Symp.mem_dual.1 hL a ha, map_smul,
        LinearMap.smul_apply, Symp.form_self, smul_zero, add_zero]
  refine ⟨ofHat V hV, ?_, ?_⟩
  · have h1 := numLogical_ofHat V hV
    have h2 : finrank F2 V = finrank F2 S.hat + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq S.hat (Submodule.span F2 {L})
      have hinf : S.hat ⊓ Submodule.span F2 {L} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, hxL⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxL
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((S.hat.smul_mem_iff hc).1 hx) hLS
      have hL0 : L ≠ 0 := fun h => hLS (h ▸ S.hat.zero_mem)
      rw [hinf, finrank_bot, finrank_span_singleton hL0] at this
      omega
    omega
  · rw [distGE_iff_symp] at *
    rw [hat_ofHat]
    intro v hv hw
    exact le_sup_left (a := S.hat) (hS v (hVdual hv) hw)

end StabCode
