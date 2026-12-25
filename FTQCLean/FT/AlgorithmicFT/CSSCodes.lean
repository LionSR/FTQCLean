/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.LogicalLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# Algorithmic fault tolerance for codes with sparse checks and for the surface code

We state the threshold theorem for a CSS code with the check matrices `HX` and `HZ` and with logical
operators `GX` and `GZ`. The gates of the syndrome extraction need a schedule: the gates of one
check, and the gates of the checks of one type on one qubit, are in different steps. A greedy
colouring gives a schedule with `(r - 1) + (c - 1) + 1` steps for each type if the checks have
weight at most `r` and each qubit is in at most `c` checks of each type. For the surface code of
distance `d` this gives five steps, and the total variation distance of the decoded outputs from the
ideal outputs decays as `(p / p₀) ^ (d / 4)`.

Source: Zhou et al. (`2406.17653v2`), Theorem 1 and Supplementary Theorem 11.

## Main definitions

* `AlgorithmicFT.checkType`, `AlgorithmicFT.logicalOperators`: the types of the checks and the
  logical operators of a CSS code.

## Main statements

* `TimedCircuit.exists_isSchedule`: the greedy schedule.
* `AlgorithmicFT.tvDist_css_le`: the threshold theorem for CSS codes.
* `AlgorithmicFT.tvDist_surfaceCode_le`: the threshold theorem for the surface code.
* `AlgorithmicFT.le_aftThreshold_surfaceCode`: its threshold is at least `10⁻¹⁶`.
-/

open Matrix Finset FlatCircuit QuantumCircuit ComposableFT

namespace TimedCircuit

variable {ι K : Type} [Fintype ι] [Fintype K] {τ : K → CheckBasis} {H : Matrix K ι F2} {r c : ℕ}

/-- **A schedule for the gates of the syndrome extraction.** If the checks have weight at most `r`
and each qubit is in at most `c` checks of each type, `(r - 1) + (c - 1) + 1` steps suffice. -/
theorem exists_isSchedule (hr : ∀ j, hammingNorm (H j) ≤ r)
    (hc : ∀ t i, #{j | τ j = t ∧ H j i ≠ 0} ≤ c) :
    ∃ col : K → ι → Fin ((r - 1) + (c - 1) + 1), IsSchedule τ H col := by
  classical
  let E := {p : K × ι // H p.1 p.2 ≠ 0}
  let g : SimpleGraph E :=
    { Adj := fun p q => p ≠ q ∧ (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2 ∧ τ p.val.1 = τ q.val.1)
      symm := ⟨fun p q h => ⟨h.1.symm, h.2.imp Eq.symm fun h => ⟨h.1.symm, h.2.symm⟩⟩⟩
      loopless := ⟨fun p h => h.1 rfl⟩ }
  have hdeg : ∀ p : E, g.degree p ≤ (r - 1) + (c - 1) := by
    rintro ⟨⟨j, i⟩, hp⟩
    have h1 : #(g.neighborFinset ⟨(j, i), hp⟩) ≤
        #((({i' | H j i' ≠ 0} : Finset ι).erase i).image (Prod.mk j) ∪
          (({j' | τ j' = τ j ∧ H j' i ≠ 0} : Finset K).erase j).image fun j' => (j', i)) := by
      refine card_le_card_of_injOn Subtype.val (fun q hq => ?_) Subtype.val_injective.injOn
      obtain ⟨⟨j', i'⟩, hq'⟩ := q
      obtain ⟨hne, h | h⟩ : _ ∧ _ := (g.mem_neighborFinset _ _).1 hq
      · obtain rfl : j = j' := h
        refine mem_coe.2 (mem_union_left _ (mem_image.2 ⟨i', mem_erase.2 ⟨?_, ?_⟩, rfl⟩))
        · rintro rfl
          exact hne rfl
        · exact mem_filter.2 ⟨mem_univ _, hq'⟩
      · obtain ⟨h1, h2⟩ := h
        obtain rfl : i = i' := h1
        refine mem_coe.2 (mem_union_right _ (mem_image.2 ⟨j', mem_erase.2 ⟨?_, ?_⟩, rfl⟩))
        · rintro rfl
          exact hne rfl
        · exact mem_filter.2 ⟨mem_univ _, h2.symm, hq'⟩
    refine h1.trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
    · refine card_image_le.trans ?_
      rw [card_erase_of_mem (show i ∈ ({i' | H j i' ≠ 0} : Finset ι) from
        mem_filter.2 ⟨mem_univ _, hp⟩)]
      exact Nat.sub_le_sub_right (hr j) 1
    · refine card_image_le.trans ?_
      rw [card_erase_of_mem (show j ∈ ({j' | τ j' = τ j ∧ H j' i ≠ 0} : Finset K) from
        mem_filter.2 ⟨mem_univ _, rfl, hp⟩)]
      exact Nat.sub_le_sub_right (hc _ i) 1
  obtain ⟨C⟩ := g.colorable_succ_of_forall_degree_le hdeg
  refine ⟨fun j i => if h : H j i ≠ 0 then C ⟨(j, i), h⟩ else 0, fun j i i' h h' heq => ?_,
    fun i j j' ht h h' heq => ?_⟩
  · by_contra hne
    simp only [ne_eq, h, h', not_false_eq_true, dite_true] at heq
    exact C.valid (v := ⟨(j, i), h⟩) (w := ⟨(j, i'), h'⟩)
      ⟨fun h => hne (congrArg (fun p : E => p.val.2) h), .inl rfl⟩ heq
  · by_contra hne
    simp only [ne_eq, h, h', not_false_eq_true, dite_true] at heq
    exact C.valid (v := ⟨(j, i), h⟩) (w := ⟨(j', i), h'⟩)
      ⟨fun h => hne (congrArg (fun p : E => p.val.1) h), .inr ⟨rfl, ht⟩⟩ heq

end TimedCircuit

namespace AlgorithmicFT

open TimedCircuit

variable {β ι κX κZ Λ : Type} [DecidableEq β] [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
  [Fintype β] [Fintype ι] [Fintype κX] [Fintype κZ] [Fintype Λ] [DecidableEq Λ]

/-- The types of the checks of a CSS code. -/
def checkType : κX ⊕ κZ → CheckBasis := Sum.elim (fun _ => .X) fun _ => .Z

/-- The logical operators of both types: the logical qubit `ℓ` has the operators `GX ℓ` and
`GZ ℓ`. -/
def logicalOperators (GX GZ : Matrix Λ ι F2) : CheckBasis → Matrix Λ ι F2
  | .X => GX
  | .Z => GZ

variable {HX : Matrix κX ι F2} {HZ : Matrix κZ ι F2} {GX GZ : Matrix Λ ι F2} {r c d D : ℕ}

omit [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ] [Fintype κX] [Fintype κZ] in
theorem dotProduct_checks (h : HX * HZᵀ = 0) (j j' : κX ⊕ κZ)
    (hne : checkType j ≠ checkType j') : fromRows HX HZ j ⬝ᵥ fromRows HX HZ j' = 0 := by
  have h1 : ∀ x z, HX x ⬝ᵥ HZ z = 0 := fun x z => congrFun (congrFun h x) z
  rcases j with x | z <;> rcases j' with x' | z'
  · exact absurd rfl hne
  · exact h1 x z'
  · exact (dotProduct_comm _ _).trans (h1 x' z)
  · exact absurd rfl hne

omit [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ] [Fintype κX] [Fintype κZ] [Fintype Λ]
  [DecidableEq Λ] in
theorem dotProduct_logicalOperators (hX : HZ * GXᵀ = 0) (hZ : HX * GZᵀ = 0) (t : CheckBasis) (l : Λ)
    (j : κX ⊕ κZ) (hne : checkType j ≠ t) : fromRows HX HZ j ⬝ᵥ logicalOperators GX GZ t l = 0 := by
  rcases j with x | z <;> cases t
  · exact absurd rfl hne
  · exact congrFun (congrFun hZ x) l
  · exact congrFun (congrFun hX z) l
  · exact absurd rfl hne

omit [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ] [Fintype Λ] [DecidableEq Λ] in
/-- An error that commutes with the checks of a type and flips a logical operator of this type has
at least the weight of the distance. -/
theorem le_hammingNorm_of_logicalOperators (h : HX * HZᵀ = 0) (hX : HZ * GXᵀ = 0)
    (hZ : HX * GZᵀ = 0) (hdX : (CSSCode.ofCheck HX HZ h).XDistGE d)
    (hdZ : (CSSCode.ofCheck HX HZ h).ZDistGE d) (t : CheckBasis) (l : Λ) (e : ι → F2)
    (he : ∀ j : κX ⊕ κZ, checkType j = t → e ⬝ᵥ fromRows HX HZ j = 0)
    (hl : e ⬝ᵥ logicalOperators GX GZ t l ≠ 0) : d ≤ hammingNorm e := by
  by_contra hlt
  have key : ∀ {κ : Type} [Fintype κ] {M : Matrix κ ι F2} {G : Matrix Λ ι F2}, M * Gᵀ = 0 →
      e ∈ LinearCode.ofGenerator M → e ⬝ᵥ G l = 0 := by
    intro κ _ M G hMG he
    obtain ⟨a, rfl⟩ := LinearCode.mem_ofGenerator.1 he
    rw [← dotProduct_mulVec]
    exact (congrArg _ (funext fun k => congrFun (congrFun hMG k) l)).trans (dotProduct_zero a)
  cases t with
  | X =>
    exact hl (key hX ((CSSCode.zDistGE_ofCheck_iff HX HZ h).1 hdZ e
      (funext fun x => (dotProduct_comm _ _).trans (he (.inl x) rfl)) (not_le.1 hlt)))
  | Z =>
    exact hl (key hZ ((CSSCode.xDistGE_ofCheck_iff HX HZ h).1 hdX e
      (funext fun z => (dotProduct_comm _ _).trans (he (.inr z) rfl)) (not_le.1 hlt)))

/-- **Algorithmic fault tolerance for CSS codes with sparse checks.** Let `HX` and `HZ` be the check
matrices of a CSS code with distance at least `d`, checks of weight at most `r`, and at most `c`
checks of each type on each qubit, and let the rows of `GX` and `GZ` be its logical operators. Let
`L` be a logical circuit of transversal gates on blocks of this code. With one round of noisy
syndrome extraction after each step, and with local stochastic noise of rate `p` below the
threshold, the joint law of the decoded logical outputs approaches the law of the ideal logical
circuit exponentially fast in `d`. -/
theorem tvDist_css_le (h : HX * HZᵀ = 0) (hX : HZ * GXᵀ = 0) (hZ : HX * GZᵀ = 0)
    (hGX : LinearIndependent F2 GX) (hGZ : LinearIndependent F2 GZ)
    (hrX : HX.RowWeightLe r) (hrZ : HZ.RowWeightLe r) (hcX : HX.ColWeightLe c)
    (hcZ : HZ.ColWeightLe c) (hd0 : 0 < d) (hdX : (d : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).xDistance)
    (hdZ : (d : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).zDistance)
    {L : TimedCircuit β} {pb mb : β → CheckBasis} (hL : L.IsTransversal pb mb)
    {col : κX ⊕ κZ → ι → Fin D} (hcol : IsSchedule checkType (fromRows HX HZ) col)
    {dec : Decoder (dem _
      (L.detectorData pb mb checkType (fromRows HX HZ) col hcol (logicalOperators GX GZ))
      (L.withExtraction checkType (fromRows HX HZ) col hcol).faultModel)}
    (hdec : dec.IsClusterHalving)
    {w : Finset (L.withExtraction checkType (fromRows HX HZ) col hcol).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : p < aftThreshold D r (2 * c)) :
    statDist (mixedDecodedOutLaw _
        (L.detectorData pb mb checkType (fromRows HX HZ) col hcol (logicalOperators GX GZ))
        (L.withExtraction checkType (fromRows HX HZ) col hcol).faultModel dec 0
        (L.physicalInput pb checkType) w)
      (liftIdeal fun o => ∏ l, L.outcomeLaw pb fun b => o (b, l)) ≤
      16 * L.spacetimeVolume ι (κX ⊕ κZ) D / (1 - √(p / aftThreshold D r (2 * c))) *
          (p / aftThreshold D r (2 * c)) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
  refine tvDist_withExtraction_outcomeLaw_le hcol hL (fun t => ?_)
    (dotProduct_logicalOperators hX hZ) (dotProduct_checks h) (fun j => ?_) (fun i => ?_) hd0
    (le_hammingNorm_of_logicalOperators h hX hZ (CSSCode.le_xDistance_iff.1 hdX)
      (CSSCode.le_zDistance_iff.1 hdZ)) hdec hw hp0 hp
  · cases t
    · exact hGX
    · exact hGZ
  · rcases j with x | z
    · exact hrX x
    · exact hrZ z
  · have h1 : #{j | fromRows HX HZ j i ≠ 0} = hammingNorm (HX.col i) + hammingNorm (HZ.col i) := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum,
        Fintype.card_subtype, Fintype.card_subtype]
      rfl
    rw [h1, two_mul]
    exact add_le_add (hcX i) (hcZ i)

/-! ### The surface code -/

open AFT

/-- The threshold for the surface code, with five gate steps for each type of check. -/
theorem le_aftThreshold_surfaceCode : (1e-16 : ℝ) ≤ aftThreshold 5 4 4 := by
  have h : decodingDegree 5 4 4 = 15321600 := by decide
  have h1 := Real.exp_one_lt_three
  have h2 : 2 * Real.exp 1 * (15321600 : ℝ) ≤ 10 ^ 8 := by linarith
  rw [aftThreshold, h]
  push_cast
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  calc (2 * Real.exp 1 * (15321600 : ℝ)) ^ 2 ≤ (10 ^ 8) ^ 2 := by gcongr
    _ = (1e-16 : ℝ)⁻¹ := by norm_num

/-- The gates of the syndrome extraction for the surface code fit into five steps for each type of
check. -/
theorem exists_isSchedule_surfaceCode (m : ℕ) : ∃ col : _ → SurfaceQubit m → Fin 5,
    IsSchedule checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col := by
  refine exists_isSchedule (r := 4) (c := 2) (fun j => ?_) fun t i => ?_
  · rcases j with x | z
    · exact rowWeightLe_surfaceCodeHX m x
    · exact rowWeightLe_surfaceCodeHZ m z
  · cases t with
    | X =>
      refine le_trans ?_ (colWeightLe_surfaceCodeHX m i)
      refine card_le_card_of_surjOn Sum.inl ?_
      rintro (x | z) hj
      · exact ⟨x, mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hj)).2.2⟩), rfl⟩
      · exact absurd (mem_filter.1 (mem_coe.1 hj)).2.1 (by simp [checkType])
    | Z =>
      refine le_trans ?_ (colWeightLe_surfaceCodeHZ m i)
      refine card_le_card_of_surjOn Sum.inr ?_
      rintro (x | z) hj
      · exact absurd (mem_filter.1 (mem_coe.1 hj)).2.1 (by simp [checkType])
      · exact ⟨z, mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hj)).2.2⟩), rfl⟩

/-- **Algorithmic fault tolerance for the surface code.** Let a logical circuit of transversal gates
act on patches of the surface code of distance `m + 1`, with one round of noisy syndrome extraction
after each step. For local stochastic noise of rate `p < p₀ = aftThreshold 5 4 4`, the joint law of
the decoded logical outputs is within the spacetime volume times
`16 (p / p₀) ^ ((m + 1) / 4) / (1 - √(p / p₀))` of the law of the ideal logical circuit. -/
theorem tvDist_surfaceCode_le (m : ℕ) {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hL : L.IsTransversal pb mb) {col : _ → SurfaceQubit m → Fin 5}
    (hcol : IsSchedule checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col)
    {dec : Decoder (dem _
      (L.detectorData pb mb checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col hcol
        (logicalOperators (fun _ : Unit => surfaceCodeXLog m) fun _ => surfaceCodeZLog m))
      (L.withExtraction checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col
        hcol).faultModel)} (hdec : dec.IsClusterHalving)
    {w : Finset (L.withExtraction checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col
      hcol).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : p < aftThreshold 5 4 4) :
    statDist (mixedDecodedOutLaw _
        (L.detectorData pb mb checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col hcol
          (logicalOperators (fun _ : Unit => surfaceCodeXLog m) fun _ => surfaceCodeZLog m))
        (L.withExtraction checkType (fromRows (surfaceCodeHX m) (surfaceCodeHZ m)) col
          hcol).faultModel dec 0 (L.physicalInput pb checkType) w)
      (liftIdeal fun o => L.outcomeLaw pb fun b => o (b, ())) ≤
      16 * L.spacetimeVolume (SurfaceQubit m) (Fin (surfaceNumX m) ⊕ Fin (surfaceNumZ m)) 5 /
        (1 - √(p / aftThreshold 5 4 4)) * (p / aftThreshold 5 4 4) ^ (((m + 1 : ℕ) : ℝ) / 4) := by
  have hind : ∀ v : SurfaceQubit m → F2, v ≠ 0 → LinearIndependent F2 fun _ : Unit => v :=
    fun v hv => linearIndependent_unique_iff.2 hv
  have hne := surfaceCodeZLog_dotProduct_xLog m
  have h1 := tvDist_css_le (d := m + 1) (surfaceCodeHX_mul_surfaceCodeHZ_transpose m)
    (GX := fun _ : Unit => surfaceCodeXLog m) (GZ := fun _ => surfaceCodeZLog m)
    (by
      ext z u
      exact congrFun (surfaceCodeHZ_mulVec_xLog m) z)
    (by
      ext x u
      exact congrFun (surfaceCodeHX_mulVec_zLog m) x)
    (hind _ fun h => by simp [h] at hne) (hind _ fun h => by simp [h] at hne)
    (rowWeightLe_surfaceCodeHX m) (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHX m)
    (colWeightLe_surfaceCodeHZ m) m.succ_pos
    (by rw [← surfaceCode_eq_ofCheck, xDistance_surfaceCode])
    (by rw [← surfaceCode_eq_ofCheck, zDistance_surfaceCode]) hL hcol hdec hw hp0 hp
  have h2 : (2 * (max 1 (4 / 2) : ℕ) : ℝ) = 4 := by norm_num
  rw [h2] at h1
  simpa using h1

end AlgorithmicFT
