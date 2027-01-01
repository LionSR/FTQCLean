/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Supports
import FTQCLean.FT.Noise.Risk.MinimalRisk

/-!
# Finite certificates for whole-memory risk

Select a family `H` of supports. At each split of every nontrivial
logical support, some member of `H` must be contained in one of
the sides. Charge `p^|U|` per selected support `U`. A family of
cost at most `ε/m` certifies the full `m`-stage run for arbitrary
local-stochastic rates `p`. This test is also necessary for small
`p`, with no quantifier over decoders, labels or noise laws.
-/

open Finset IsLocalStochastic

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ} {block : J → B}
  {q : StageDecoder ι κ} {U V : Finset ι} {H : Finset (Finset ι)} {t : ℕ}

/-- A failure certificate fires when the fault set contains
one of the selected supports. -/
def Hit (H : Finset (Finset ι)) (U : Finset ι) : Prop := ∃ A ∈ H, A ⊆ U

/-- Marked supports meet every split obstruction. -/
def Blocks (S : StabCode ι) (H : Finset (Finset ι)) : Prop := ObstructionCover S (Hit H)

omit [Fintype ι] [DecidableEq ι] in
theorem Hit.mono (h : Hit H U) (h' : U ⊆ V) : Hit H V := by
  obtain ⟨A, ha, hh⟩ := h
  exact ⟨A, ha, hh.trans h'⟩

theorem Blocks.pair (h : Blocks S H) (hu : ¬S.CorrectsErasure (U ∪ V)) :
    Hit H U ∨ Hit H V := or_iff_not_imp_left.mpr fun hh => by_contra fun h' => hu (h U V hh h')

/-- Only splits into disjoint sets need to be checked. -/
theorem blocks_iff_disjoint :
    Blocks S H ↔ ∀ U V, Disjoint U V → ¬S.CorrectsErasure (U ∪ V) → Hit H U ∨ Hit H V := by
  refine ⟨fun h _ _ _ => h.pair, ?_⟩
  intro h U V hu hv
  by_contra hh
  have he : U ∪ (V \ U) = U ∪ V := by ext; simp
  obtain h' | h' := h U (V \ U) Finset.disjoint_sdiff (by rwa [he])
  · exact hu h'
  exact hv (h'.mono sdiff_subset)

/-- Equivalently one may inspect only logical supports and
their bipartitions. -/
theorem blocks_iff_logical :
    Blocks S H ↔ ∀ v ∈ Symp.dual S.hat, v ∉ S.hat →
      ∀ U ⊆ v.support, Hit H U ∨ Hit H (v.support \ U) := by
  constructor
  · intro h v hv hn U hu
    apply h.pair
    intro he
    apply hn
    rw [union_sdiff_of_subset hu] at he
    exact correctsErasure_iff_symp.mp he ⟨hv, Symp.mem_supported_iff.mpr (Set.Subset.refl _)⟩
  intro h U V hu hv
  rw [correctsErasure_iff_symp]
  intro v hm
  have hs : v.support ⊆ U ∪ V := coe_subset.mp (Symp.mem_supported_iff.mp hm.2)
  by_contra hn
  rcases h v hm.1 hn (v.support ∩ U) inter_subset_left with ha | ha
  · exact hu (ha.mono inter_subset_right)
  apply hv (ha.mono ?_)
  intro i hi
  obtain ⟨hi, he⟩ := mem_sdiff.mp hi
  exact (mem_union.mp (hs hi)).resolve_left fun h => he (mem_inter.mpr ⟨hi, h⟩)

theorem blocks_seeds (hm : S.IsGeneratedBy M) (q : StageDecoder ι κ) :
    Blocks S (seeds (BadSupport S M q)) := by
  intro U V hu hv
  exact union_correctable hm (q := q) (fun h => hu (exists_seed h)) (fun h => hv (exists_seed h))

theorem Blocks.single (h : Blocks S H) (hm : S.IsGeneratedBy M) (hc : cost H p ≤ δ) :
    SingleStage S M p δ :=
  (singleStage_iff_cover hm).mpr ⟨Hit H, h, .of_cover (fun _ h => h) hc⟩

theorem Blocks.reliable [Nonempty J] (h : Blocks S H) (hm : S.IsGeneratedBy M)
    (he : ε < 1) (hc : Fintype.card J * cost H p ≤ ε) : Reliable S M block p ε := by
  apply (reliable_iff_singleStage he).mpr
  exact h.single hm ((le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm]))

/-- At very low failure targets, all selected supports can be
taken to have size at least `t`. This enlarges the exact range. -/
theorem singleStage_iff_blocks_order (hm : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : δ < p ^ (t - 1)) (hn : ((Fintype.card ι - (t - 1) : ℕ) : ℝ) * p ≤ 1) :
    SingleStage S M p δ ↔
      ∃ H, Blocks S H ∧ (∀ U ∈ H, t ≤ U.card) ∧ cost H p ≤ δ := by
  refine ⟨?_, fun ⟨_, hb, _, he⟩ => hb.single hm he⟩
  rintro ⟨q, hq⟩
  have ht' (U) (hu : BadSupport S M q U) : t ≤ U.card := by
    obtain ⟨v, hv, he⟩ := hu
    by_contra! hh
    exact he (correct_small hq hp hp' ht ((card_le_card hv).trans (by omega)))
  exact ⟨_, blocks_seeds hm q, fun U hu => ht' U (mem_seeds.mp hu).1,
    (eventBudget_iff_order hp hp' (ht.trans_le (pow_le_one₀ hp hp')) ht' hn).mp hq⟩

theorem singleStage_iff_blocks (hm : S.IsGeneratedBy M) (hp : 0 ≤ p) (he : δ < 1)
    (hn : ((Fintype.card ι - 1 : ℕ) : ℝ) * p ≤ 1) :
    SingleStage S M p δ ↔ ∃ H, Blocks S H ∧ cost H p ≤ δ := by
  refine ⟨?_, fun ⟨_, hb, he⟩ => hb.single hm he⟩
  rintro ⟨q, hq⟩
  exact ⟨_, blocks_seeds hm q, (eventBudget_iff_small hp he hn).mp hq⟩

/-- **Exact finite optimization.** The number of stages occurs
only as a multiplier in one scalar inequality. The feasible
families depend solely on which erasures are correctable. -/
theorem reliable_iff_blocks [Nonempty J] (hm : S.IsGeneratedBy M) (hp : 0 ≤ p) (he : ε < 1)
    (hn : ((Fintype.card ι - 1 : ℕ) : ℝ) * p ≤ 1) :
    Reliable S M block p ε ↔ ∃ H, Blocks S H ∧ Fintype.card J * cost H p ≤ ε := by
  have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hd : ε / Fintype.card J < 1 := (div_lt_one (by positivity)).mpr (he.trans_le ha)
  rw [reliable_iff_singleStage he, singleStage_iff_blocks hm hp hd hn]
  simp_rw [le_div_iff₀ (by positivity : 0 < (Fintype.card J : ℝ)), mul_comm _ (Fintype.card J : ℝ)]

end StabCode.Memory
