/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Acceptance
import FTQCLean.FT.Magic.Cultivation.OctagonComb

/-!
# The probability that a round of cultivation accepts

A sequence of checks is a list of finite families of branches (`VerifiedCat.Branches`): for a
check, one branch for each accepted string of outcomes and each value of the other registers, a
linear map of the data. The probability that all the checks accept (`VerifiedCat.accProb`) is the
sum over the sequences of branches of the squared norm of the final data.

## Main statements

* `VerifiedCat.accProb_line`: checks that keep a state on its line and accept it with certainty
  accept it together with certainty.
* `VerifiedCat.accProb_mono`: a noisy check whose branches contain those of a check without faults,
  scaled by `√c`, accepts with probability at least `c` times as large; over a sequence the factors
  multiply. With independent faults of rate `p` at the `L` locations of a check, the branch with no
  fault has `c = (1 - p)^L`.
* `VerifiedCat.octagon_round_accept`: without faults, any number of rounds of cultivation on the
  octagon codes accept the magic state with certainty.
* `VerifiedCat.octagon_round_accept_noisy`: with noisy checks as above, at least
  `∏ (1 - p)^{L_i}` over the checks.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

/-- A check as a finite family of linear maps of the data, one for each accepted branch. -/
structure Branches (κ : Type) where
  /-- The branches. -/
  I : Type
  [fin : Fintype I]
  /-- The data after the branch. -/
  f : I → ((κ → F2) → ℂ) → ((κ → F2) → ℂ)
  smul : ∀ i (a : ℂ) v, f i (a • v) = a • f i v

attribute [instance] Branches.fin

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The probability that all the checks accept. -/
noncomputable def accProb : List (Branches κ) → ((κ → F2) → ℂ) → ℝ
  | [], v => vecNormSq v
  | b :: bs, v => ∑ i, accProb bs (b.f i v)

theorem accProb_nonneg : ∀ (bs : List (Branches κ)) v, 0 ≤ accProb bs v
  | [], v => vecNormSq_nonneg v
  | _ :: bs, _ => Finset.sum_nonneg fun _ _ => accProb_nonneg bs _

theorem accProb_smul : ∀ (bs : List (Branches κ)) (a : ℂ) v,
    accProb bs (a • v) = Complex.normSq a * accProb bs v
  | [], a, v => by simp only [accProb]; exact vecNormSq_smul a v
  | b :: bs, a, v => by
    simp only [accProb, b.smul, accProb_smul bs, Finset.mul_sum]

/-- **Checks that keep a state on its line and accept it with certainty accept it together with
certainty.** -/
theorem accProb_line (ψ : (κ → F2) → ℂ) : ∀ bs : List (Branches κ),
    (∀ b ∈ bs, (∀ i, ∃ μ : ℂ, b.f i ψ = μ • ψ) ∧ ∑ i, vecNormSq (b.f i ψ) = vecNormSq ψ) →
      accProb bs ψ = vecNormSq ψ
  | [], _ => rfl
  | b :: bs, h => by
    obtain ⟨h1, h2⟩ := h b List.mem_cons_self
    have ih := accProb_line ψ bs fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    choose μ hμ using h1
    calc accProb (b :: bs) ψ = ∑ i, Complex.normSq (μ i) * vecNormSq ψ := by
          simp only [accProb, hμ, accProb_smul, ih]
      _ = ∑ i, vecNormSq (b.f i ψ) := Finset.sum_congr rfl fun i _ => by rw [hμ, vecNormSq_smul]
      _ = vecNormSq ψ := h2

/-- A family `b'` contains the branches of `b` scaled by `√c`. -/
def Branches.Dom (c : ℝ) (b' b : Branches κ) : Prop :=
  ∃ e : b.I → b'.I, Function.Injective e ∧ ∀ i v, b'.f (e i) v = ((√c : ℝ) : ℂ) • b.f i v

/-- **Noisy checks accept at least as often as the factors say.** For a list of triples
`(c, b', b)`, with `b'` containing the branches of `b` scaled by `√c`, the families `b'` accept with
at least `∏ c` times the probability of the families `b`. -/
theorem accProb_mono : ∀ (l : List (ℝ × Branches κ × Branches κ)),
    (∀ x ∈ l, 0 ≤ x.1 ∧ Branches.Dom x.1 x.2.1 x.2.2) → ∀ v,
      (l.map (·.1)).prod * accProb (l.map (·.2.2)) v ≤ accProb (l.map (·.2.1)) v
  | [], _, v => by simp [accProb]
  | ⟨c, b', b⟩ :: l, h, v => by
    classical
    obtain ⟨hc0, e, he, hf⟩ := h _ List.mem_cons_self
    have ih := accProb_mono l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, accProb, List.prod_cons]
    calc c * (l.map (·.1)).prod * ∑ i, accProb (l.map (·.2.2)) (b.f i v)
        = ∑ i, c * ((l.map (·.1)).prod * accProb (l.map (·.2.2)) (b.f i v)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, c * accProb (l.map (·.2.1)) (b.f i v) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _) hc0
      _ = ∑ i, accProb (l.map (·.2.1)) (b'.f (e i) v) := Finset.sum_congr rfl fun i _ => by
          rw [hf, accProb_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hc0]
      _ = ∑ i' ∈ Finset.univ.image e, accProb (l.map (·.2.1)) (b'.f i' v) :=
          (Finset.sum_image (f := fun i' => accProb (l.map (·.2.1)) (b'.f i' v))
            fun i _ j _ hij => he hij).symm
      _ ≤ ∑ i', accProb (l.map (·.2.1)) (b'.f i' v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => accProb_nonneg _ _

/-! ### Checks laid out from a template -/

section Gadget

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]

omit [Fintype ι] [DecidableEq ι] in
theorem input_smul {E : Type} (a : ℂ) (w : (ι → F2) → ℂ) :
    (input (a • w) : (Site ι E → F2) → ℂ) = a • input w := by
  funext σ
  simp only [input, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem vecNormSq_ext (v : (ι → F2) → ℂ) : vecNormSq (ext (κ := B) v) = vecNormSq v := by
  unfold vecNormSq
  rw [← (Equiv.sumArrowEquivProdArrow ι B F2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single 0]
  · change Complex.normSq (ext v (Sum.elim x 0)) = _
    have h0 : (fun b => (Sum.elim x 0 : ι ⊕ B → F2) (Sum.inr b)) = 0 := rfl
    simp only [ext, h0, ↓reduceIte]
    rfl
  · intro y _ hy
    change Complex.normSq (ext v (Sum.elim x y)) = 0
    have : (fun b => (Sum.elim x y : ι ⊕ B → F2) (Sum.inr b)) ≠ 0 := by simpa using hy
    simp only [ext, this, ↓reduceIte, map_zero]
  · simp

variable (L : Layout ι B) (t : Tmpl) (c : ℤ × ℤ) (ht : t.Valid) (htN : t.N ≤ L.NB)
  (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (hT : Fits L t c T)
  (R : ℕ)

omit [Fintype ι] [Fintype B] in
include ht htN in
theorem gTree : IsTreeFrom {lab L t c 0} (gGrow L t c) := by
  have h := isTreeFrom_of_par (lab L t c) (fun k => if k < t.N then t.par k else 0)
    (fun k hk => by split_ifs with h; exacts [ht.par_lt k h hk, hk]) (t.N - 1) 1 one_pos
    (by
      refine (lab_injOn L t c ht htN).mono fun k hk => ?_
      rw [Set.mem_Iio] at hk ⊢
      have := ht.pos
      omega)
  have h1 : (Finset.range 1).image (lab L t c) = {lab L t c 0} := by simp
  rw [h1] at h
  convert h using 1
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  simp only [show k < t.N by omega, ↓reduceIte]

/-- **The branches of a check laid out from a template, without faults**: one for each accepted
string of outcomes of the cat qubits and each value of the other registers. -/
noncomputable def gFam : Branches (ι ⊕ B) where
  I := {s // s ∈ accSigns (lab L t c 0 :: (gGrow L t c).map Prod.snd).toFinset} ×
    ((ι ⊕ B) ⊕ (Fin R × Fin t.P) → F2)
  f i w := slice ((gCheckS L t c ht htN U hU T hT R i.1.val).ideal
    (gCheckS L t c ht htN U hU T hT R i.1.val).circuit *ᵥ input w) i.2
  smul i a w := by rw [input_smul, Matrix.mulVec_smul, slice_smul]

/-- A check without faults keeps an eigenvector of what it measures, with eigenvalue `+1`, on its
line, and accepts it with certainty. -/
theorem gFam_line {w : (ι ⊕ B → F2) → ℂ}
    (hw : (gCheck L t c ht htN U hU T hT R).measured *ᵥ w = w) :
    (∀ i, ∃ μ : ℂ, (gFam L t c ht htN U hU T hT R).f i w = μ • w) ∧
      ∑ i, vecNormSq ((gFam L t c ht htN U hU T hT R).f i w) = vecNormSq w := by
  have hends : ∀ e : Fin R × Fin t.P, (gEnds L t c e).1 ∈ lab L t c 0 :: (gGrow L t c).map
      Prod.snd ∧ (gEnds L t c e).2 ∈ lab L t c 0 :: (gGrow L t c).map Prod.snd :=
    fun e => ⟨mem_gCat L t c ht (ht.pa_lt _ e.2.isLt), mem_gCat L t c ht (ht.pb_lt _ e.2.isLt)⟩
  constructor
  · rintro ⟨⟨s, hs⟩, m⟩
    have h := Check.tree_ideal_eq (Sum.elim U fun _ => 1) (by rintro (q | b) <;> simp [hU])
      (gEnds L t c) s (lab L t c 0) (gGrow L t c) (gCat_nodup L t c ht htN) (gSupp T)
      (gSupp_mem L t c ht hT) (gridRounds R t.P).flatten (nodup_gridRounds_flatten _ _)
      mem_gridRounds_flatten hends (gTree L t c ht htN) w m
    have heps := (Finset.mem_filter.1 hs).2
    change _ = 1 at heps
    unfold eps at heps
    change slice ((gCheckS L t c ht htN U hU T hT R s).ideal
      (gCheckS L t c ht htN U hU T hT R s).circuit *ᵥ input w) m = _ at h
    have h2 : ∀ a : ℂ, a • (w + (1 : ℂ) • (gCheck L t c ht htN U hU T hT R).measured *ᵥ w) =
        (a * 2) • w := fun a => by rw [one_smul, hw, ← two_smul ℂ w, smul_smul]
    rw [heps] at h
    exact ⟨_, h.trans (h2 _)⟩
  · have h1 : ∑ i, vecNormSq ((gFam L t c ht htN U hU T hT R).f i w) =
        ∑ s : {s // s ∈ accSigns (lab L t c 0 :: (gGrow L t c).map Prod.snd).toFinset},
          ∑ m : (ι ⊕ B) ⊕ (Fin R × Fin t.P) → F2,
            vecNormSq (slice ((gCheckS L t c ht htN U hU T hT R s.val).ideal
              (gCheckS L t c ht htN U hU T hT R s.val).circuit *ᵥ input w) m) :=
      Fintype.sum_prod_type _
    rw [h1, Finset.sum_coe_sort (accSigns _) fun s =>
      ∑ m, vecNormSq (slice ((gCheckS L t c ht htN U hU T hT R s).ideal
        (gCheckS L t c ht htN U hU T hT R s).circuit *ᵥ input w) m)]
    exact tree_accept_eig _ _ _ _ _ _ _ _ _ _ _ hends (gTree L t c ht htN) hw

/-- The same for a code state `ψ` with the bridges in `|0⟩`. -/
theorem gFam_line_ext {ψ : (ι → F2) → ℂ}
    (hψ : compress (κ := B) (gAny L t c ht htN U hU T hT R).check.measured *ᵥ ψ = ψ) :
    (∀ i, ∃ μ : ℂ, (gFam L t c ht htN U hU T hT R).f i (ext ψ) = μ • ext ψ) ∧
      ∑ i, vecNormSq ((gFam L t c ht htN U hU T hT R).f i (ext ψ)) =
        vecNormSq (ext (κ := B) ψ) := by
  refine gFam_line L t c ht htN U hU T hT R ?_
  have h := gAny_onData L t c ht htN U hU T hT R ψ
  rw [hψ] at h
  exact h

end Gadget

/-! ### The octagon codes -/

section Octagon

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitAcceptRound (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

variable (k : ℕ)

/-- The branches of the check of a face without faults. -/
noncomputable def faceFam (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ)
    (f : Face k) : Branches (Qubit k ⊕ Fin (octNB k)) :=
  gFam (octLayout k) (faceTmpl f) (faceCentre f) (faceTmpl_valid f) (faceTmpl_N_le f) U hU
    (faceSupp (check k) f) (faceFits f) R

/-- The branches of the check of `M` without faults. -/
noncomputable def combFam (D : Finset (Qubit k)) (R : ℕ) : Branches (Qubit k ⊕ Fin (octNB k)) :=
  gFam (octLayout k) (combTmpl k) 0 combTmpl_valid combTmpl_N_le (patGate D)
    (patGate_unitary D) Finset.univ combFits R

/-- The branches of one round without faults, in the order of `VerifiedCat.planeRound`. -/
noncomputable def roundFam (D : Finset (Qubit k)) (R : ℕ) :
    List (Branches (Qubit k ⊕ Fin (octNB k))) :=
  Finset.univ.toList.map (faceFam k (fun _ => 1) (fun _ => by simp) R) ++
    Finset.univ.toList.map (faceFam k (fun _ => hadamard) (fun _ => hadamard_unitary) R) ++
      [combFam k D R]

/-- **Without faults, rounds of cultivation on the octagon codes accept the magic state with
certainty; with faults, at least the product of the factors.** For every `k` there are a pattern
`D` and a magic state `ψ` such that any number `r` of rounds `roundFam` without faults, every check
summed over its accepted strings of outcomes, accept `ψ` (with the bridges in `|0⟩`) with
probability `‖ψ‖²`; and noisy checks whose branches contain those without faults scaled by `√c_i`
accept with probability at least `∏ c_i ‖ψ‖²`. With independent faults of rate `p` at each of the
`L_i` locations of the check `i` (`VerifiedCat.gCheck_length`), the branch with no fault gives
`c_i = (1 - p)^{L_i}`. -/
theorem octagon_round_accept :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧ ∀ R r : ℕ,
        accProb (List.replicate r (roundFam k D R)).flatten (ext (κ := Fin (octNB k)) ψ) =
          vecNormSq ψ ∧
        ∀ l : List (ℝ × Branches (Qubit k ⊕ Fin (octNB k)) × Branches (Qubit k ⊕ Fin (octNB k))),
          l.map (·.2.2) = (List.replicate r (roundFam k D R)).flatten →
          (∀ x ∈ l, 0 ≤ x.1 ∧ Branches.Dom x.1 x.2.1 x.2.2) →
          (l.map (·.1)).prod * vecNormSq ψ ≤
            accProb (l.map (·.2.1)) (ext (κ := Fin (octNB k)) ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  have hgenby := CSSCode.ofCheck_isGeneratedBy (check k) (check k) check_mul_transpose
  refine ⟨D, ψ, h1, h2, h3, fun R r => ?_⟩
  suffices hid : accProb (List.replicate r (roundFam k D R)).flatten
      (ext (κ := Fin (octNB k)) ψ) = vecNormSq ψ by
    refine ⟨hid, fun l hl hdom => ?_⟩
    have := accProb_mono l hdom (ext ψ)
    rwa [hl, hid] at this
  rw [← vecNormSq_ext (B := Fin (octNB k)) ψ]
  refine accProb_line _ _ fun b hb => ?_
  obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
  rw [List.eq_of_mem_replicate hl] at hbl
  rcases List.mem_append.1 hbl with hbl | hbl
  · rcases List.mem_append.1 hbl with hbl | hbl <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hbl
    · refine gFam_line_ext _ _ _ _ _ _ _ _ _ _ ?_
      rw [compress_gAny_measured, piKron_X, colorIndicator_faceSupp]
      exact hgenby.mem_codeSpace_iff.1 h1 (.inl f)
    · refine gFam_line_ext _ _ _ _ _ _ _ _ _ _ ?_
      rw [compress_gAny_measured, piKron_Z, colorIndicator_faceSupp]
      exact hgenby.mem_codeSpace_iff.1 h1 (.inr f)
  · obtain rfl := List.mem_singleton.1 hbl
    refine gFam_line_ext _ _ _ _ _ _ _ _ _ _ ?_
    rw [compress_gAny_measured]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact h3

end Octagon

end VerifiedCat
