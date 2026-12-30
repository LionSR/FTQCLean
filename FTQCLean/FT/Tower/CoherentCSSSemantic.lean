/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.MalignantPairsOverlapping
import FTQCLean.FT.Tower.CoherentCliffordExact
import FTQCLean.FT.Tower.SemanticMalignantCount

/-!
# Theorem 15.5 for the coherent Steane CSS tower with semantic malignant pairs

This file wires the overlapping truncated-exRec malignant-pair amplitude reduction of
`FTQCLean.FT.Assumptions.MalignantPairsOverlapping` (AGP Lemma 10 with exact leading coefficients,
steps 2–3 of `docs/research/coherent_exact_coefficients.md`) directly into the concrete Steane
7-qubit CSS tower (`CSSTower.towerQ`) using the kernel-verified semantic malignant-pair count
`#(CSSTower.SemMal.semPairs false D j) ≤ 206985` (`FTQCLean.FT.Tower.SemanticMalignantCount`).

For every CSS circuit `C : CSSTower.Circuit Out` acting on prepared qubits (`PrepFirst ∅ C.prog`),
we embed `towerQ C L` into `STower.Circuit Out` via `QCoh.SemMal.ofCSS` (zero Hadamard/phase
flags, identical Kraus operators and Born-rule outcome law) and prove Theorem 15.5 under
`QCoh.QNoise` (coherent non-Markovian noise with an arbitrary shared Hilbert-space bath `H`) and
arbitrary Pauli-confined `QCoh.FaultWeights`:

* `QCoh.SemMal.isLocallyBounded_semBad`: one-level exact-coefficient overlapping malignant-pair
  reduction for `CSSTower.SemMal.semBad` with `A = 810` and `B = 206985`.
* `QCoh.SemMal.cohSem`: effective power-law constant
  `AGPLemma10.overlapConst 810 206985 1 (1008 / 1000) (1004 / 1000) (1 / 211600) < 211600`.
* `QCoh.SemMal.wrongProbQ_tower_sem_le` and `QCoh.SemMal.exists_level_wrongProbQ_sem`: **Theorem
  15.5 for the Steane CSS tower below `q₀ < 1 / 211600` (`≈ 4.726 × 10⁻⁶`)**, beating
  `CoherentCliffordExact.exists_level_wrongProbQ_exact` (`1 / 344291`, all pairs) by `1.627×`,
  beating `CoherentCliffordTower.exists_level_wrongProbQ` (`1 / 10484640`) by `49.5×`, and lying
  within `2.2%` of the Pauli-stochastic semantic-malignant threshold `1 / 206985`.
* `QCoh.SemMal.exists_level_wrongProbQ_sem_rot`: coherent over-rotations `exp(-i θ Z)` at every
  location for every `|θ| < 1 / 211600`.
* `QCoh.SemMal.exists_level_polylog_sem`: polylogarithmic overhead `450 x ^ (log₂ 450) T` below
  `1 / 211600`.

## Restrictions

* Applies to CSS circuits (`CSSTower.Circuit`: preparations of `|0⟩`/`|+⟩`, `CNOT`, waits, and
  `Z`/`X` measurements) acting on prepared qubits (`PrepFirst ∅ C.prog`), where the semantic
  malignant-pair count `206985` is certified. General Clifford circuits (`H`, `S`, `S†`) use the
  all-pairs exact-coefficient threshold `1 / 344291` in `CoherentCliffordExact.lean`.
* As in `CoherentCliffordTower.lean` and `CoherentCliffordExact.lean`, `wrongProbQ` bounds the
  probability of outcomes outside the ideal support (`C.bornLaw 0 o = 0`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7), with Aliferis–Gottesman–Preskill
(arXiv:quant-ph/0504218v3, §11.5, Lemma 10).
-/

open Matrix Finset

namespace QCoh

namespace SemMal

open CSSTower CSSTower.SemMal HTower STower CoherentTower

/-! ### Embedding CSS circuits into `STower.Circuit` -/

section Embed

variable {Out : Type}

/-- View a CSS circuit as a Clifford circuit with no Hadamard or phase gates. -/
abbrev ofCSS (C : CSSTower.Circuit Out) : STower.Circuit Out where
  toHCircuit := { toCircuit := C, had := fun _ => false }
  ph := fun _ => false
  dg := fun _ => false

theorem skraus_ofCSS {Q : Type} [Fintype Q] [DecidableEq Q] (β : Bool) (op : Op Q) (f : Fault)
    (m : Bool) :
    skraus β false false false op f m = kraus β op f m := by
  cases op <;> rfl

theorem skprod_ofCSS {L Q : Type} [Fintype Q] [DecidableEq Q] (β : L → Bool) (F : L → Fault)
    (P : List (L × Op Q)) (m : L → Bool) :
    skprod β (fun _ => false) (fun _ => false) (fun _ => false) F P m = kprod β F P m := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih => rw [skprod_snoc, kprod_snoc, skraus_ofCSS, ih]

theorem ofCSS_branchProb (C : CSSTower.Circuit Out) (F : C.L → Fault) (m : C.L → Bool) :
    (ofCSS C).branchProb F m = C.branchProb F m := by
  change ∑ u, Complex.normSq (skprod C.basis (fun _ => false) (fun _ => false) (fun _ => false)
    F C.prog m u 0) = ∑ u, Complex.normSq (kprod C.basis F C.prog m u 0)
  rw [skprod_ofCSS]

/-- The Born-rule outcome distribution of `ofCSS C` coincides with that of `C`. -/
theorem ofCSS_bornLaw [DecidableEq Out] (C : CSSTower.Circuit Out) (F : C.L → Fault) :
    (ofCSS C).bornLaw F = C.bornLaw F := by
  funext x
  simp only [STower.Circuit.bornLaw, STower.Circuit.recDist, CSSTower.Circuit.bornLaw,
    ofCSS_branchProb]
  change ∑ r : C.L → Bool, (if C.readout r = x then
        ∑ m : C.L → Bool, if C.qrecord F m = r then C.branchProb F m else 0 else 0) =
      ∑ m with C.readout (C.qrecord F m) = x, C.branchProb F m
  have hcomm :
      ∑ r : C.L → Bool, (if C.readout r = x then
        ∑ m : C.L → Bool, if C.qrecord F m = r then C.branchProb F m else 0 else 0) =
      ∑ m : C.L → Bool, ∑ r : C.L → Bool,
        if C.readout r = x then (if C.qrecord F m = r then C.branchProb F m else 0) else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hcomm, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single (C.qrecord F m)]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · simp

end Embed

/-! ### Semantic bad locations along the CSS tower -/

section Tower

variable {Out : Type}

/-- The level-`0` fault path of a fault path of `towerQ C m`, using Procedure 14.1 with the
semantic criterion `CSSTower.SemMal.semBad` at every level. -/
noncomputable def cbadSem (C : CSSTower.Circuit Out) :
    (m : ℕ) → Finset (towerQ C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadSem C m (semBad (fixC (towerQ C m)).nodup (fixC (towerQ C m)).basis false Φ)

/-- **Lemma 14.5 and Theorem 14.6 with semantic badness, iterated**: Pauli faults confined to a
fault path of `towerQ C m` whose semantic level-`0` fault path is empty give the ideal Born-rule
outcome distribution of `C`. -/
theorem bornLaw_eq_of_cbadSem_eq_empty [DecidableEq Out] (C : CSSTower.Circuit Out)
    (hC : PrepFirst ∅ C.prog) :
    ∀ (m : ℕ) (Φ : Finset (towerQ C m).L) (F : (towerQ C m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadSem C m Φ = ∅ → (towerQ C m).bornLaw F = C.bornLaw 0
  | 0, Φ, F, hF, h => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    set D := towerQ C m
    have hD : PrepFirst ∅ D.prog := prepFirst_towerQ C hC m
    have hDm1 : PrepFirst ∅ (towerQ C (m + 1)).prog := prepFirst_towerQ C hC (m + 1)
    obtain ⟨G, hG, hshift, hout⟩ := exists_sim_sem false (fixC D) (Φ := Φ) hF
    have hlaw : lawOf ((ft false (fixC D)).outcome F) = lawOf (D.outcome G) := by
      have hfun : (ft false (fixC D)).outcome F =
          fun ω : CSSTower.Site (fixC D).prog → Bool =>
            (fixC D).outcome G (piHom (fixC D).prog ω + hshift) := funext hout
      change lawOf (α := CSSTower.Site (fixC D).prog) ((ft false (fixC D)).outcome F) =
        lawOf (D.outcome G)
      rw [hfun, lawOf_comp_add (piHom (fixC D).prog) piHom_surjective hshift, outcome_fixC D hD]
      rfl
    have hborn : (towerQ C (m + 1)).bornLaw F = D.bornLaw G := by
      rw [CSSTower.Circuit.bornLaw_eq_lawOf (towerQ C (m + 1)) hDm1 F,
        CSSTower.Circuit.bornLaw_eq_lawOf D hD G]
      exact hlaw
    rw [hborn]
    exact bornLaw_eq_of_cbadSem_eq_empty C hC m _ G hG h

/-- **Truncated-exRec witness for semantic badness**: if every location of `T` is semantically
bad for `Φ`, then for each `j ∈ T` there is a semantic malignant pair `U ∈ semPairs false D j`
contained in `Φ ∩ (wir D.nodup).trR T j`. -/
theorem mem_semPairs_inter_trR_of_subset_semBad (D : CSSTower.Circuit Out) {T : Finset D.L}
    {Φ : Finset (CSSTower.Site D.prog)}
    (hT : T ⊆ semBad D.nodup D.basis false Φ) {j : D.L} (hj : j ∈ T) :
    AGPLemma10.MalSetCrit 1 (semPairs false D) j
      (Φ ∩ (wir D.nodup).trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j) := by
  classical
  set W := wir D.nodup
  have hsub : W.faultsIn Φ j (W.cutBy (semCrit D.prog D.basis false) Φ j) ⊆
      Φ ∩ W.trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j := by
    intro x hx
    obtain ⟨hxΦ, hin⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨hxΦ, W.mem_exRec.mpr (W.inExRec_anti (fun k hk => ?_) hin)⟩
    obtain ⟨hp, hc⟩ := of_decide_eq_true hk
    exact W.cutBy_eq_true_iff.mpr ⟨hp, hT hc⟩
  have key : ∀ (E : CSSTower.Site D.prog → Bool),
      (∀ j' S, 2 ≤ #(S.filter fun s => E s = true) → semCrit D.prog D.basis false j'
        (W.cutBy (semCrit D.prog D.basis false) Φ j') S) →
      2 ≤ #((W.faultsIn Φ j (W.cutBy (semCrit D.prog D.basis false) Φ j)).filter
        fun s => E s = true) →
      ∃ U ⊆ W.faultsIn Φ j (W.cutBy (semCrit D.prog D.basis false) Φ j), #U = 2 ∧
        (∀ s ∈ U, E s = true) ∧ U ∈ (W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
          (fun _ => false)).powersetCard 2 ∧
        ∀ k : Lnk D.prog, W.prod k = j → ¬ U ⊆ ecSites k := by
    intro E hE h2
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq h2
    have hU' : U ⊆ W.faultsIn Φ j _ := hU.trans (filter_subset _ _)
    refine ⟨U, hU', hc, fun s hs => (mem_filter.mp (hU hs)).2, mem_powersetCard.mpr
      ⟨fun x hx => W.mem_exRec.mpr (W.inExRec_mono (mem_filter.mp (hU' hx)).2), hc⟩,
      fun k hk hS => ?_⟩
    obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hS hx)
    have hin := (mem_filter.mp (hU' hx)).2
    change W.inExRec j _ (DagExRec.Site.ec k a) = true at hin
    rw [DagExRec.Wiring.inExRec_ec] at hin
    rcases hin with hc' | ⟨-, hcut⟩
    · have := W.rk_lt k
      rw [hk, hc'] at this
      exact lt_irrefl _ this
    · have hbad : W.cons k ∈ semBad D.nodup D.basis false Φ := by
        refine W.mem_badBy_iff.mpr (hE _ _ ?_)
        refine hc.symm.le.trans (card_le_card fun y hy => mem_filter.mpr
          ⟨?_, (mem_filter.mp (hU hy)).2⟩)
        obtain ⟨b, -, rfl⟩ := mem_map.mp (hS hy)
        exact mem_filter.mpr ⟨(mem_filter.mp (hU' hy)).1,
          (W.inExRec_ec _ _ k b).mpr (Or.inl rfl)⟩
      have : W.cutBy (semCrit D.prog D.basis false) Φ j k = true :=
        W.cutBy_eq_true_iff.mpr ⟨hk, hbad⟩
      rw [this] at hcut
      exact Bool.noConfusion hcut
  rcases W.mem_badBy_iff.mp (hT hj) with h2 | h2
  · obtain ⟨U, hU, -, hE, hpw, htr⟩ := key _ (fun _ _ h => Or.inl h) h2
    exact Or.inl ⟨U, mem_semPairs.mpr ⟨hpw, Or.inl hE, htr⟩, hU.trans hsub⟩
  · obtain ⟨U, hU, -, hE, hpw, htr⟩ := key _ (fun _ _ h => Or.inr h) h2
    exact Or.inl ⟨U, mem_semPairs.mpr ⟨hpw, Or.inr hE, htr⟩, hU.trans hsub⟩

private theorem flagBy_congr {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : DagExRec.Wiring Loc Lk)
    [DecidableEq Loc]
    (Bad₁ Bad₂ : Loc → (Lk → Bool) → Finset (DagExRec.Site Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad₁ j cut S)] [∀ j cut S, Decidable (Bad₂ j cut S)]
    (h : ∀ j cut S, Bad₁ j cut S ↔ Bad₂ j cut S)
    (Φ : Finset (DagExRec.Site Lk Le Lg)) (j : Loc) :
    W.flagBy Bad₁ Φ j = W.flagBy Bad₂ Φ j := by
  suffices H : ∀ n j, W.depth - W.rk j = n → W.flagBy Bad₁ Φ j = W.flagBy Bad₂ Φ j from H _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hj
  rw [W.flagBy_eq, W.flagBy_eq]
  have hcut : W.cutBy Bad₁ Φ j = W.cutBy Bad₂ Φ j := by
    funext k
    unfold DagExRec.Wiring.cutBy
    split_ifs with hp
    · have hlt := W.rk_lt k
      rw [hp] at hlt
      have hd := W.rk_lt_depth (W.cons k)
      exact ih _ (by omega) _ rfl
    · rfl
  rw [hcut, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact h j _ _

/-- **One-level exact-coefficient overlapping malignant-pair reduction for `semBad`** (`A = 810`,
`B = 206985`). -/
theorem isLocallyBounded_semBad {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (D : CSSTower.Circuit Out) {Wt : Finset (CSSTower.Site D.prog) → E} {q K : ℝ}
    (hq : 0 ≤ q) (hK : 1 ≤ K) (hW : IsLocallyBounded Wt fun _ => q)
    (hKA : (1 + 2 * K * q) ^ 810 ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (semBad D.nodup D.basis false)
      (AddMonoidHom.id E) Wt) fun _ => AGPLemma10.overlapRate 810 206985 1 K q := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let Crit : D.L → Finset (CSSTower.Site D.prog) → Prop := fun _ S =>
    2 ≤ #(S.filter fun s => eff D.prog (ftBasis D.prog D.basis false) s = true) ∨
    2 ≤ #(S.filter fun s => eff D.prog (ftBasis D.prog (fun l => !D.basis l) true) s = true)
  have hcrit : semBad D.nodup D.basis false = (wir D.nodup).badCrit Crit := by
    funext Φ
    ext j
    rw [DagExRec.Wiring.badCrit, DagExRec.Wiring.mem_badBy_iff_flagBy,
      DagExRec.Wiring.mem_badBy_iff_flagBy]
    rw [flagBy_congr (wir D.nodup) (semCrit D.prog D.basis false) (fun j _ S => Crit j S)
      (fun _ _ _ => Iff.rfl)]
  rw [hcrit]
  unfold AGPLemma10.overlapRate
  have : ∀ j S, Decidable (AGPLemma10.MalSetCrit 1 (semPairs false D) j S) :=
    fun _ _ => Classical.propDecidable _
  refine (wir D.nodup).isLocallyBounded_badCrit_of_witness Crit
    (AGPLemma10.MalSetCrit 1 (semPairs false D))
    (AGPLemma10.malSetCrit_mono 1 (semPairs false D))
    (fun T Φ hT j hj => mem_semPairs_inter_trR_of_subset_semBad D (hcrit ▸ hT) hj)
    hq hK hW (fun j => card_exRec_le D j _) hKA (by positivity) fun v => ?_
  set C := (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) v fun _ => false
  have hsum :
      ∑ Ξ ∈ C.powerset with AGPLemma10.MalSetCrit 1 (semPairs false D) v Ξ, (K * q) ^ #Ξ =
      ∑ Ξ ∈ C.powerset with ((∃ P ∈ semPairs false D v, P ⊆ Ξ) ∨ 1 + 2 ≤ #Ξ), (K * q) ^ #Ξ :=
    sum_congr (by ext Ξ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl
  rw [hsum]
  exact AGPLemma10.sum_powerset_malSetCrit_le
    (fun P hP => by
      have hm := mem_powersetCard.mp (mem_semPairs.mp hP).1
      exact ⟨hm.1, hm.2⟩)
    (card_semPairs_le false D v) (card_exRec_le D v _) (by positivity)

/-! ### The constant `cohSem < 211600` (`> 1 / 211600 ≈ 4.726 × 10⁻⁶`) -/

/-- Effective power-law constant for the coherent Steane CSS tower with semantic malignant pairs
(`A = 810`, `B = 206985`, `K = 1008 / 1000`, `M = 1004 / 1000`, `q₀ = 1 / 211600`). -/
noncomputable def cohSem : ℝ :=
  AGPLemma10.overlapConst 810 206985 1 (1008 / 1000) (1004 / 1000) (1 / 211600)

theorem cohSem_pos : 0 < cohSem :=
  AGPLemma10.overlapConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem small_cohSem_K :
    (1 + 2 * ((1008 : ℝ) / 1000) * ((1 : ℝ) / 211600)) ^ 810 ≤ (1008 : ℝ) / 1000 :=
  AGPLemma10.one_add_two_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

theorem small_cohSem_M :
    (1 + ((1008 : ℝ) / 1000) * ((1 : ℝ) / 211600)) ^ 810 ≤ (1004 : ℝ) / 1000 :=
  AGPLemma10.one_add_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

/-- `cohSem < 211600`, strictly beating `cohX ≈ 344291` by `1.627×` and sitting within `2.2%` of
the Pauli-stochastic semantic-malignant count `206985`. -/
theorem cohSem_lt : cohSem < 211600 := by
  have h2 : Nat.choose 810 2 = 327645 := by rw [Nat.choose_two_right]
  have h3 : Nat.choose 810 3 = 88245720 := by
    have hrec := Nat.choose_succ_right_eq 810 2
    rw [h2] at hrec
    norm_num at hrec
    omega
  have hch : (Nat.choose 810 3 : ℝ) = 88245720 := by exact_mod_cast h3
  unfold cohSem AGPLemma10.overlapConst
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, hch]
  norm_num

theorem lt_thresholdRate_cohSem : (1 : ℝ) / 211600 < thresholdRate cohSem 1 := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  have hinv := inv_strictAnti₀ cohSem_pos cohSem_lt
  simpa only [one_div] using hinv

/-- Multi-level pushforward of fault-path operators along `towerQ C` using semantic malignant pairs.
-/
theorem isLocallyBounded_pushSem {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : CSSTower.Circuit Out) :
    ∀ (m : ℕ) (Wt : Finset (towerQ C m).L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 211600 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadSem C m Φ = Ω, Wt Φ)
          fun _ => NonMarkovianLevel.towerRate cohSem 1 q m :=
  AGPLemma10.isLocallyBounded_push_malSet (L := fun m => (towerQ C m).L)
    (fun m => semBad (fixC (towerQ C m)).nodup (fixC (towerQ C m)).basis false)
    (cbadSem C) (fun _ => rfl) (fun _ _ => rfl) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun m _ _ hq hsq hW => isLocallyBounded_semBad (fixC (towerQ C m)) hq (by norm_num) hW hsq)
    small_cohSem_K small_cohSem_M lt_thresholdRate_cohSem.le

theorem norm_sum_cbadSem_ne_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : CSSTower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 211600) (m : ℕ)
    (Wt : Finset (towerQ C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadSem C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohSem 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_pushSem C m Wt q₀ hq₀ hle hW)
  rwa [prod_const, card_univ] at h

end Tower

/-! ### Theorem 15.5 for the coherent Steane CSS tower (`q₀ < 1 / 211600`) -/

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **Theorem 15.5 for the coherent Steane CSS tower with semantic malignant pairs, the bound**
(for arbitrary Pauli-confined fault-path weights `FaultWeights`): below `1 / 211600`, from
`|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an outcome outside the ideal support with probability at
most `(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`, `p_th = 1 / cohSem >
1 / 211600`. -/
theorem wrongProbQ_tower_sem_le_weights (C : CSSTower.Circuit Out) (hC : PrepFirst ∅ C.prog)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 211600)
    (N : FaultWeights (ofCSS (towerQ C L)) H q₀) (h₀ : H) :
    wrongProbQ (ofCSS C) (ofCSS (towerQ C L)) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohSem 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  classical
  have hsum : ∑ Φ, N.W Φ = N.evolution := rfl
  have hW := N.isLocallyBounded
  set ψ₀ := initVec (ofCSS (towerQ C L)).L (ofCSS (towerQ C L)).Q h₀
  set good := ∑ Φ with cbadSem C L Φ = ∅, N.W Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadSem C L Φ = ∅, N.W Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohSem 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadSem_ne_le C hq₀ hle L N.W hW
  have hgood : ∀ p, (ofCSS C).bornLaw 0
      ((ofCSS (towerQ C L)).readout (regRec (ofCSS (towerQ C L)).prog p.1)) = 0 →
      good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := N.pauli Φ h₀ p hne
    rw [ofCSS_bornLaw] at hpos hp
    rw [bornLaw_eq_of_cbadSem_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2, hp] at hpos
    exact lt_irrefl _ hpos
  rw [hev]
  have h1 : wrongProbQ (ofCSS C) (ofCSS (towerQ C L)) ((good + bad) ψ₀) =
      ∑ p with (ofCSS C).bornLaw 0
          ((ofCSS (towerQ C L)).readout (regRec (ofCSS (towerQ C L)).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with (ofCSS C).bornLaw 0
          ((ofCSS (towerQ C L)).readout (regRec (ofCSS (towerQ C L)).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀
    _ ≤ _ := by
        rw [norm_initVec]
        gcongr

variable [Nontrivial H]

/-- **Theorem 15.5 for the coherent Steane CSS tower with semantic malignant pairs, the bound**
(for coherent non-Markovian noise `QNoise` with an arbitrary shared bath `H`). -/
theorem wrongProbQ_tower_sem_le (C : CSSTower.Circuit Out) (hC : PrepFirst ∅ C.prog) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 211600)
    (N : QNoise (ofCSS (towerQ C L)) H q₀) (h₀ : H) :
    wrongProbQ (ofCSS C) (ofCSS (towerQ C L)) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohSem 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  rw [← N.toFaultWeights_evolution]
  exact wrongProbQ_tower_sem_le_weights C hC L hq₀ hle N.toFaultWeights h₀

/-- **Theorem 15.5 for the Steane CSS tower under coherent non-Markovian noise with semantic
malignant pairs (`206,985`)**: every coherent amplitude `q₀ ≤ 1 / 211600` (`≈ 4.726 × 10⁻⁶`) per
location is unconditionally below threshold for every CSS circuit on prepared qubits and every
shared bath `H` (1.627× above `CoherentCliffordExact.exists_level_wrongProbQ_exact`, 49.5× above
`CoherentCliffordTower.exists_level_wrongProbQ`, and within 2.2% of the Pauli-stochastic
threshold `1 / 206985`). -/
theorem exists_level_wrongProbQ_sem (C : CSSTower.Circuit Out) (hC : PrepFirst ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 211600) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (ofCSS (towerQ C L)) H q₀) (h₀ : H),
      wrongProbQ (ofCSS C) (ofCSS (towerQ C L)) (N.evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohSem_pos one_ne_zero hq₀
    (hle.trans_lt lt_thresholdRate_cohSem) (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL N h₀ => ?_⟩
  refine (wrongProbQ_tower_sem_le C hC L hq₀ hle N h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohSem 1 q₀ L) ^ Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohSem_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohSem 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- **Theorem 15.5 with polylogarithmic overhead on the Steane CSS tower** (Gottesman, Theorem 15.5
with semantic malignant pairs `B = 206985`): for every `0 < q < 1 / 211600` and every `0 < δ ≤ 1`,
there is a level `L` with at most `450 x ^ (log₂ 450) T` locations such that every coherent
non-Markovian noise of amplitude `q` gives wrong-outcome probability at most `(δ ‖h₀‖) ^ 2`. -/
theorem exists_level_polylog_sem (C : CSSTower.Circuit Out) (hC : PrepFirst ∅ C.prog) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1 / 211600) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (ofCSS (towerQ C L)) H q) (h₀ : H),
        wrongProbQ (ofCSS C) (ofCSS (towerQ C L)) (N.evolution (initVec _ _ h₀)) ≤
          (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerQ C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohSem * δ)) /
          Real.log (1 / (cohSem * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  have hqc : cohSem * q < 1 := by
    have hlt : q < 1 / cohSem := hq1.trans (by
      have h := lt_thresholdRate_cohSem
      rwa [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, ← one_div] at h)
    have := (lt_div_iff₀ cohSem_pos).mp hlt
    rwa [mul_comm] at this
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohSem * δ)) /
    Real.log (1 / (cohSem * q)))
  refine ⟨⌈Real.logb 2 x⌉₊, fun N h₀ => ?_, ?_⟩
  · refine (wrongProbQ_tower_sem_le C hC _ hq.le hq1.le N h₀).trans ?_
    have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohSem 1 q ⌈Real.logb 2 x⌉₊) ^
        Fintype.card C.L - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohSem_pos hq.le _)))
    have hle := CoherentTower.one_add_towerRate_pow_sub_one_le cohSem_pos (Fintype.card C.L)
      hq hqc hδ hδ1
    gcongr
  · have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450)
      (le_max_left _ _ : 1 ≤ x)
    calc (Fintype.card (towerQ C ⌈Real.logb 2 x⌉₊).L : ℝ)
        ≤ 450 ^ ⌈Real.logb 2 x⌉₊ * Fintype.card C.L := by
          exact_mod_cast card_towerQ_le C ⌈Real.logb 2 x⌉₊
      _ ≤ 450 * x ^ Real.logb 2 450 * Fintype.card C.L := by gcongr

/-- **Theorem 15.5 for approximate gates on the Steane CSS tower**: every coherent over-rotation
angle `|θ| ≤ 1 / 211600` (`exp(-i θ Z)` after every location) is unconditionally below threshold.
-/
theorem exists_level_wrongProbQ_sem_rot (C : CSSTower.Circuit Out) (hC : PrepFirst ∅ C.prog)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 211600) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H,
      wrongProbQ (ofCSS C) (ofCSS (towerQ C L))
        ((rotNoise (ofCSS (towerQ C L)) θ).evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  have hamp : Real.sqrt (2 - 2 * Real.cos θ) ≤ 1 / 211600 := by
    have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hsq : 2 - 2 * Real.cos θ ≤ |θ| ^ 2 := by
      rw [sq_abs]
      linarith
    calc Real.sqrt (2 - 2 * Real.cos θ) ≤ Real.sqrt (|θ| ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |θ| := Real.sqrt_sq (abs_nonneg θ)
      _ ≤ 1 / 211600 := hθ
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ_sem (H := H) C hC (Real.sqrt_nonneg _) hamp hε
  exact ⟨L₀, fun L hL h₀ => hL₀ L hL (rotNoise (ofCSS (towerQ C L)) θ) h₀⟩

end Threshold

end SemMal

end QCoh
