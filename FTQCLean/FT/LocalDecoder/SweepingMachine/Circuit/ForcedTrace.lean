/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ForcedMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ChannelMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.BoxHierarchyNonAdj
import FTQCLean.FT.Hamiltonian.FaultPaths.BathAmplitudesOn
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoiseBoolean

/-!
# The memory with forced locations inside declared boxes

The circuit of `ForcedMemory.lean` has forced locations, where the noise may be of any strength,
and the rate `q` elsewhere. If every forced location lies in a declared box
(`SignedNoise.Declared.Bad`) of a level at most `K`, the state is close to the encoded state, with
a bound by the weights of the boxes of level `K`
(`docs/research/baths/quantum_dephasing_bath.md`, route B).

* `restores_of_no_declaredBad`: **without bad boxes of level `K` the machine restores the state**,
  for any declared boxes.
* `Expands.restrict`: an expansion of a function that does not see the locations outside `A` has
  one in the subsets of `A`.
* `traceDistance_forced_le`: **the trace distance for a fixed realization of the forced noise** is
  at most `3 ∑_{∅ ≠ T ⊆ top boxes} 2^#T ∏_{b ∈ T} w_K(b)`.
-/

open Finset Matrix SignedNoise SignedNoise.Declared LocalFamilies BathFamilies BathAmplitudes
  PeriodAmplitudes Peeling UnionFind
open scoped ComplexOrder

namespace SignedNoise

variable {Loc : Type*} {p : ℝ}

/-- **An expansion in the subsets of `A`**, for a function that depends only on the faults in `A`.
-/
theorem Expands.restrict {V A : Set Loc} [DecidablePred (· ∈ A)] {f : Finset Loc → ℝ}
    {ε : ℝ} (hp : 0 ≤ p) (h : Expands p V f ε) (hf : ∀ Φ, f Φ = f (Φ.filter (· ∈ A))) :
    Expands p (V ∩ A) f ε := by
  classical
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  refine ⟨ι, inferInstance, fun i => if (S i : Set Loc) ⊆ A then a i else 0,
    fun i => if (S i : Set Loc) ⊆ A then S i else ∅, fun i l hl => ?_, fun Φ => ?_, ?_⟩
  · by_cases hA : (S i : Set Loc) ⊆ A
    · simp only [hA, ↓reduceIte] at hl; exact ⟨h1 i l hl, hA hl⟩
    · simp only [hA, ↓reduceIte, notMem_empty] at hl
  · rw [hf, h2]
    refine sum_congr rfl fun i _ => ?_
    by_cases hA : (S i : Set Loc) ⊆ A
    · simp only [hA, ↓reduceIte]
      congr 1
      exact ind_congr ⟨fun h l hl => (mem_filter.1 (h hl)).1, fun h l hl =>
        mem_filter.2 ⟨h hl, hA hl⟩⟩
    · simp only [hA, ↓reduceIte, zero_mul]
      rw [ind_false fun h => hA fun l hl => (mem_filter.1 (h hl)).2, mul_zero]
  · refine (sum_le_sum fun i _ => ?_).trans h3
    by_cases hA : (S i : Set Loc) ⊆ A
    · simp only [hA, ↓reduceIte, le_refl]
    · simp only [hA, ↓reduceIte, abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (pow_nonneg hp _)

end SignedNoise

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ}

section Boxes

variable {Loc β : Type*} {cell : Loc → β} {kids : β → Finset β} {adj : ℕ → β → β → Prop}

/-- The locations of a box lie in the box. -/
theorem region_subset {box : ℕ → Loc → β} (hbox0 : ∀ l, box 0 l = cell l)
    (hup : ∀ k b c l, c ∈ kids b → box k l = c → box (k + 1) l = b) :
    ∀ k b, region cell kids k b ⊆ {l | box k l = b}
  | 0, b, l, hl => by rw [Set.mem_ofPred_eq, hbox0]; exact hl
  | k + 1, b, l, ⟨c, hc, hl⟩ => hup k b c l hc (region_subset hbox0 hup k c hl)

/-- A box that is bad without declared boxes contains a faulty location. -/
theorem exists_of_bad_bot {box : ℕ → Loc → β} (hbox0 : ∀ l, box 0 l = cell l)
    (hup : ∀ k b c l, c ∈ kids b → box k l = c → box (k + 1) l = b) {Φ : Finset Loc} :
    ∀ k b, Bad cell kids adj (fun _ _ => False) k b Φ → ∃ l ∈ Φ, box k l = b
  | 0, b, h => by
    rcases h with h | ⟨l, hl, e⟩
    · exact h.elim
    · exact ⟨l, hl, by rw [hbox0, e]⟩
  | k + 1, b, h => by
    rcases h with h | ⟨c, hc, -, -, -, -, h1, -⟩
    · exact h.elim
    · obtain ⟨l, hl, e⟩ := exists_of_bad_bot hbox0 hup k c h1
      exact ⟨l, hl, hup k b c l hc e⟩

end Boxes

variable [NeZero L]

/-- The box of level `k` of a location. -/
def locBox (k : ℕ) (l : Fin T × Slot L) : ℕ × ℕ × ℕ := boxUp^[k] (boxOf (placeOf l))

theorem locBox_succ {k : ℕ} {b c : ℕ × ℕ × ℕ} {l : Fin T × Slot L} (hc : c ∈ kidsOf b)
    (hl : locBox k l = c) : locBox (k + 1) l = b :=
  (Function.iterate_succ_apply' boxUp k _).trans ((congrArg boxUp hl).trans (mem_kidsOf.1 hc))

theorem locBox_mem_topBoxes (k : ℕ) (l : Fin T × Slot L) : locBox k l ∈ topBoxes L T := by
  unfold locBox
  rw [boxUp_iterate]
  refine mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩⟩
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.1.isLt.trans (Nat.lt_succ_self _))
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)

/-- **The frame circuit does not fail without bad boxes**, for any declared boxes. -/
theorem not_circuitFails_of_no_declaredBad {Φ : Finset (Fin T × Slot L)} {K m : ℕ}
    (hm : m + 1 = 20 * K) (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L)
    (D : ℕ → ℕ × ℕ × ℕ → Prop)
    (h : ∀ b ∈ topBoxes L T, ¬ Bad (fun l => boxOf (placeOf l)) kidsOf (boxAdj (L := L)) D K b Φ)
    {hs : List (List (Toric.Extraction.Fault L))} {Φ' : Finset (Fin T × Slot L)}
    (hat : At Φ' hs) (hnear : ∀ l ∈ Φ', ∃ l' ∈ Φ, Nr₂ 1 (placeOf l) (placeOf l')) :
    ¬ CircuitFails (planeSweeper m) (2000 * 128 ^ m + 30) T (errorsOf hs) := by
  classical
  have hbot : ∀ b, ¬ Bad (fun l => boxOf (placeOf l)) kidsOf (boxAdj (L := L))
      (fun _ _ => False) K b Φ := fun b hb => by
    obtain ⟨l, -, rfl⟩ := exists_of_bad_bot (box := locBox) (fun l => rfl)
      (fun k b c l hc hl => locBox_succ hc hl) K b hb
    exact h _ (locBox_mem_topBoxes K l) (bad_mono_declared (fun _ _ h => h.elim) K _ hb)
  rw [circuitFails_iff]
  set Ψ : Finset (Fault 2 L T) := univ.filter fun f => phen (errorsOf hs) T f = 1 with hΨ
  have e : F2.indicator Ψ = phen (errorsOf hs) T := by
    funext f
    unfold F2.indicator
    rcases F2.eq_zero_or_eq_one (phen (errorsOf hs) T f) with h0 | h0
    · rw [ite_eq_right (by simp [hΨ, h0]), h0]
    · rw [ite_eq_left (by simp [hΨ, h0]), h0]
  have hE : ∀ p ∈ Ψ.image point₂, ∃ l ∈ Φ, Nr₂ 128 p (placeOf l) := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
    obtain ⟨l, hl, hfl⟩ := cause (compat_errorsOf hat) (mem_filter.1 hf).2
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.1 hl
    obtain ⟨l', hl', h2⟩ := hnear l₀ hl₀
    have h1 := near_of_touch hfl
    rw [site_locOf, round_locOf] at h1
    exact ⟨l', hl', (h1.trans h2).mono (by norm_num)⟩
  rw [← e]
  refine planeSweeper_corrects hL (hierarchy_of_no_declaredBad hE _ hK hm hbot) (fun q hq => ?_)
    fun q hq => ?_
  · exact on_faults₂ hq
  · obtain ⟨f, -, rfl⟩ := mem_image.1 (show q ∈ Ψ.image point₂ from hq)
    exact point_le₂ f

/-- **Without bad boxes the physical memory restores every encoded state**, for any declared
boxes. -/
theorem restores_of_no_declaredBad (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) (D : ℕ → ℕ × ℕ × ℕ → Prop)
    {Φ : Finset (Fin T × Slot L)}
    (h : ∀ b ∈ topBoxes L T, ¬ Bad (fun l => boxOf (placeOf l)) kidsOf (boxAdj (L := L)) D K b Φ) :
    ¬ PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ := by
  classical
  rintro ⟨hs, hat, hf⟩
  refine hf (restores_of_not_fails h2 hat.length_eq
    (not_circuitFails_of_no_declaredBad hm hL hK D h hat fun l hl => ⟨l, hl, nr₂_refl _ _⟩)
    (not_circuitFails_of_no_declaredBad hm hL hK D h hat.dual fun l hl => ?_))
  obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
  exact ⟨l', hl', near_dual l'⟩

section Trace

variable {E : Type} [Fintype E] [DecidableEq E]

attribute [local instance] Classical.propDecidable

/-- **The memory with forced locations inside declared boxes, for a fixed realization of the
noise.** The circuit of `ForcedMemory.lean` has forced slots `F t` in the round `t` and the rate
`p` elsewhere. If every forced location lies in a declared box of a level at most `K`, the state
decoded by the machine of `period_memory` has trace distance at most
`min(1, 3 ∑_{∅ ≠ T' ⊆ top boxes} 2^#T' ∏_{b ∈ T'} w_K(b))` to `ψ`, where `w` are the weights of
`SignedNoise.Declared.weight` for the declared boxes `D`. -/
theorem traceDistance_forced_le (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) {p : ℝ} (hp : 0 ≤ p)
    {F : Fin T → Finset (Slot L)} (N : (t : Fin T) → ForcedPeriodNoise L E p (F t))
    (D : ℕ → ℕ × ℕ × ℕ → Prop) (hF : ∀ l ∈ forcedLocs F, ∃ j ≤ K, D j (locBox j l))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (e : E → ℂ) (he : star e ⬝ᵥ e = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (periodState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N t).U)
        (fun t => (N t).D) ψ e) ≤
      min 1 (3 * ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
        2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D p (boxRatio ^ 3) K b) := by
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  set A := univ \ forcedLocs F with hA
  set cell : Fin T × Slot L → ℕ × ℕ × ℕ := fun l => boxOf (placeOf l)
  have hΨ := withBath_dotProduct hψ1 he
  obtain ⟨Km, hKm⟩ := forcedAmplitudes_memory N
  let C : (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E)
    ((Toric.Edge L → F2) × E) ℂ := fun rs =>
      onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs)))
  let y : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) × E → (Toric.Edge L → F2) → ℂ :=
    fun Φ k x => if Φ ⊆ A then ((C k.1 * Km Φ k.1) *ᵥ withBath ψ e) (x, k.2) else 0
  have hsum : ∀ (s : Finset (Finset (Fin T × Slot L))) k, ∑ Φ ∈ s, y Φ k = fun x =>
      ((C k.1 * ∑ Φ ∈ s with Φ ⊆ A, Km Φ k.1) *ᵥ withBath ψ e) (x, k.2) := by
    intro s k
    funext x
    rw [Matrix.mul_sum, sum_mulVec, Finset.sum_apply, Finset.sum_apply, sum_filter]
  have hpow : ∀ Q : Finset (Fin T × Slot L), (univ.filter fun Φ => Q ⊆ Φ).filter (· ⊆ A) =
      A.powerset.filter (Q ⊆ ·) := fun Q => by
    ext Φ; simp only [mem_filter, mem_univ, true_and, mem_powerset]; tauto
  have hall : ∀ k, ∑ Φ, y Φ k = fun x => (periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D)
      k.1 *ᵥ withBath ψ e) (x, k.2) := by
    intro k
    have h := hpow ∅
    simp only [empty_subset, filter_true] at h
    rw [hsum, h, hKm.total]
    rfl
  have hy : ∀ S : Finset (Fin T × Slot L), (∀ l ∈ S, l ∈ (A : Set (Fin T × Slot L))) →
      nsq (fun k => ∑ Φ with S ⊆ Φ, y Φ k) ≤ (p ^ #S) ^ 2 := by
    intro S hS
    simp only [hsum, hpow]
    rw [nsq_slice fun rs => (C rs * ∑ Φ ∈ A.powerset with S ⊆ Φ, Km Φ rs) *ᵥ withBath ψ e,
      nsq_correction M ℓ fun rs => ∑ Φ ∈ A.powerset with S ⊆ Φ, Km Φ rs]
    have hb := (hKm.bounded S fun l hl => hS l hl).2 (withBath ψ e)
    rwa [hΨ, Complex.one_re, mul_one] at hb
  have htotal : ∑ k, star (∑ Φ, y Φ k) ⬝ᵥ ∑ Φ, y Φ k = 1 := by
    have h4 : nsq (fun k => ∑ Φ, y Φ k) = 1 := by
      simp only [hall]
      rw [nsq_slice fun rs => periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D) rs *ᵥ
        withBath ψ e]
      exact (nsq_correction M ℓ _ _).trans ((hKm.preserves _).trans (by rw [hΨ, Complex.one_re]))
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum]; exact h4
    · rw [Complex.im_sum, Complex.one_im]
      exact sum_eq_zero fun k _ =>
        (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (∑ Φ, y Φ k))).2.symm
  have hstate : periodState M ℓ (fun t => (N t).U) (fun t => (N t).D) ψ e =
      ∑ k, vecMulVec (∑ Φ, y Φ k) (star (∑ Φ, y Φ k)) := by
    simp only [hall]; rfl
  -- the boxes
  have hbox0 : ∀ l, locBox (T := T) (L := L) 0 l = cell l := fun l => rfl
  have hup : ∀ k b c l, c ∈ kidsOf b → locBox (T := T) (L := L) k l = c →
      locBox (k + 1) l = b := fun k b c l hc hl => locBox_succ hc hl
  -- forced faults do not change the bad boxes
  have hunion : ∀ (Φ G : Finset (Fin T × Slot L)), G ⊆ forcedLocs F → ∀ b,
      Bad cell kidsOf (boxAdj (L := L)) D K b (Φ ∪ G) ↔
        Bad cell kidsOf (boxAdj (L := L)) D K b Φ := fun Φ G hG b =>
    bad_union_iff hbox0 hup K b fun l hl _ => hF l (hG hl)
  -- the expansion of the failure
  set w := weight kidsOf (boxAdj (L := L)) D p (boxRatio ^ 3) K
  have hexp0 := expands_monotone (P := fun b Φ => Bad cell kidsOf (boxAdj (L := L)) D K b Φ)
    (R := fun b => region cell kidsOf K b) (w := w) hp (topBoxes L T)
    (fun b _ => expands_bad hp card_place_le (fun k b c _ c' _ hne =>
      Set.disjoint_left.2 fun l hl hl' => hne ((region_subset hbox0 hup k c hl).symm.trans
        (region_subset hbox0 hup k c' hl'))) K b)
    (fun b _ => weight_nonneg hp _ K b)
    (fun b _ b' _ hne => Set.disjoint_left.2 fun l hl hl' =>
      hne ((region_subset hbox0 hup K b hl).symm.trans (region_subset hbox0 hup K b' hl')))
    (fun U => U.Nonempty) (fun U V h hU => hU.mono h)
  set f : Finset (Fin T × Slot L) → ℝ := fun Φ =>
    ind (∃ b ∈ topBoxes L T, Bad cell kidsOf (boxAdj (L := L)) D K b Φ)
  have hf : ∀ Φ, f Φ = ind (((topBoxes L T).filter
      fun b => Bad cell kidsOf (boxAdj (L := L)) D K b Φ).Nonempty) := fun Φ =>
    ind_congr ⟨fun ⟨b, hb, h⟩ => ⟨b, mem_filter.2 ⟨hb, h⟩⟩,
      fun ⟨b, hb⟩ => ⟨b, (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩⟩
  have hexp1 := (hexp0.congr hf).restrict (A := (A : Set (Fin T × Slot L))) hp fun Φ => by
    simp only [f]
    refine ind_congr (exists_congr fun b => and_congr_right fun _ => ?_)
    have e1 : Φ = Φ.filter (· ∈ (A : Set (Fin T × Slot L))) ∪
        Φ.filter (· ∉ (A : Set (Fin T × Slot L))) := (filter_union_filter_not_eq _ Φ).symm
    conv_lhs => rw [e1]
    refine hunion _ _ (fun l hl => ?_) b
    have h1 := (mem_filter.1 hl).2
    simp only [hA, coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, not_not,
      mem_coe] at h1
    exact h1
  have hgood : ∀ Φ, f Φ ≠ 1 → ∀ k, ∃ c : ℂ, y Φ k = c • ψ := by
    intro Φ hΦ k
    by_cases hΦA : Φ ⊆ A
    · simp only [y, hΦA, ↓reduceIte]
      have hno : ∀ b ∈ topBoxes L T, ¬ Bad cell kidsOf (boxAdj (L := L)) D K b
          (Φ ∩ A ∪ forcedLocs F) := fun b hb h => by
        rw [hunion _ _ subset_rfl b] at h
        exact hΦ (ind_true ⟨b, hb, bad_mono_faults inter_subset_left K b h⟩)
      exact good_span (restores_of_no_declaredBad h2 hm hL hK D hno) hψ e k.1 k.2 (hKm.mem Φ k.1)
    · exact ⟨0, by simp only [y, hΦA, ↓reduceIte, zero_smul]; rfl⟩
  rw [hstate]
  refine le_min ?_ (traceDistance_le_of_amplitudes_on hψ1 hy hp
    (hexp1.mono Set.inter_subset_right le_rfl) hgood htotal)
  -- the trace distance of two states is at most `1`
  have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ1]
  have htr' : (∑ k, vecMulVec (∑ Φ, y Φ k) (star (∑ Φ, y Φ k))).trace = 1 := by
    rw [trace_sum, ← htotal]
    exact sum_congr rfl fun k _ => by rw [trace_vecMulVec, dotProduct_comm]
  refine (IndependentNoise.traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ)
    (posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _)
    (htr.trans htr'.symm)).trans ?_
  rw [htr, Complex.one_re]

end Trace

end LocalDecoder.Sweep.Circuit
