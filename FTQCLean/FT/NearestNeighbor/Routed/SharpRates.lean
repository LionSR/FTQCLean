/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Confined
import FTQCLean.FT.Generic.Compiled.SharpCompile
import FTQCLean.FT.Hamiltonian.Coherent.WaitTower
import FTQCLean.FT.Tower.Coherent.TruncatedFrag

/-!
# The two rates of coherent noise under the compilation of one level

Gottesman, Section 15.8.3 with Sections 13.2 and 15.2.2. The fault-path operators of a level of a
tower of routed circuits are locally bounded with one rate at the ordinary locations and one at the
injections of magic states. This file states the step of the level reduction for the two rates:
the compilation changes the rates by `fragStep`: the rate of an ordinary location becomes quadratic
in it, and the rate of an injection grows by terms with the rate of the ordinary locations.

## Main statements

* `AmplitudeRep.isLocallyBounded_attr`: the rates of locations to which others are attributed.
* `HilbertMB.MemTower.QSpec.SharpClose.compile`: the step for the compilation.
* `HilbertMB.MemTower.of_iterate_fragStep`: the iteration of a level reduction with two rates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, eqs. (15.59)-(15.96)), Sections 13.2, 13.5 and 15.2.2.
-/

open Finset

/-! ### Attributed locations -/

namespace AmplitudeRep

variable {Loc Loc' : Type*} [DecidableEq Loc] [Fintype Loc'] {V : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The reduction step from representations** (Lemma 15.7): if "all of `T` is bad" has a
representation of cost `∏_T ρ` for every `T`, the sums over the fault paths with the same bad
locations are locally bounded with the rates `ρ`. -/
theorem isLocallyBounded_fibre [Fintype Loc] [DecidableEq Loc'] (bad : Finset Loc' → Finset Loc)
    {ρ' : Loc' → ℝ} {ρ : Loc → ℝ}
    (h : ∀ T, HasRepW ρ' univ (fun Φ => if T ⊆ bad Φ then 1 else 0) (∏ j ∈ T, ρ j))
    {W : Finset Loc' → V} (hW : IsLocallyBounded W ρ') :
    IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) ρ := by
  refine NonMarkovianLevel.isLocallyBounded_levelWeight (AddMonoidHom.id V) (fun _ => le_rfl)
    fun T => ?_
  refine le_of_eq_of_le (congrArg norm ?_) (norm_sum_smul_le_of_hasRepW hW (h T))
  rw [sum_filter]
  exact sum_congr rfl fun Φ _ => by split_ifs <;> simp

/-- **"Every location of `T` has an attributed fault"** has a representation at the cost of the
product over `T` of `∏ (1 + ρ') - 1`, the product over the attributed locations. -/
theorem hasRepW_subset_attr (f : Loc' → Option Loc) {bad : Finset Loc' → Finset Loc}
    (hbad : ∀ Φ j, j ∈ bad Φ ↔ ∃ y ∈ Φ, f y = some j) {ρ' : Loc' → ℝ} (hρ' : ∀ y, 0 ≤ ρ' y)
    (T : Finset Loc) :
    HasRepW ρ' univ (fun Φ => if T ⊆ bad Φ then 1 else 0)
      (∏ j ∈ T, (∏ y with f y = some j, (1 + ρ' y) - 1)) := by
  classical
  have hd : (T : Set Loc).PairwiseDisjoint fun j => univ.filter fun y => f y = some j :=
    fun i _ j _ hij => disjoint_filter.2 fun y _ hi hj => hij (Option.some_inj.1 (hi.symm.trans hj))
  have h := HasRepW.prod (ρ := ρ') T (Cs := fun j => (univ.filter fun y => f y = some j).biUnion
    fun y => {y}) (fun j _ => hasRepW_one_sub_prod _ (fun y _ => hasRepW_mem ρ' y)
      (fun a _ b _ hab => disjoint_singleton.2 hab) hρ') (by simpa using hd) hρ'
  refine (h.mono (subset_univ _) le_rfl).congr fun Φ => ?_
  have hj : ∀ j, (1 : ℝ) - ∏ y with f y = some j, (1 - if y ∈ Φ then 1 else 0) =
      if j ∈ bad Φ then 1 else 0 := by
    intro j
    split_ifs with hjb
    · obtain ⟨y, hy, hyj⟩ := (hbad Φ j).1 hjb
      rw [prod_eq_zero (mem_filter.2 ⟨mem_univ y, hyj⟩) (by simp [hy]), sub_zero]
    · rw [prod_eq_one fun y hy => ?_, sub_self]
      rw [ite_eq_right fun hyΦ => hjb ((hbad Φ j).2 ⟨y, hyΦ, (mem_filter.1 hy).2⟩), sub_zero]
  simp only [hj]
  by_cases hT : T ⊆ bad Φ
  · rw [ite_eq_left hT]
    exact prod_eq_one fun j hjT => ite_eq_left (hT hjT)
  · rw [ite_eq_right hT]
    obtain ⟨j, hjT, hjb⟩ := not_subset.1 hT
    exact prod_eq_zero hjT (ite_eq_right hjb)

/-- **The rates of locations to which others are attributed**: at most
`∏ (1 + ρ') - 1` over the attributed locations. -/
theorem isLocallyBounded_attr [Fintype Loc] [DecidableEq Loc'] (f : Loc' → Option Loc)
    {bad : Finset Loc' → Finset Loc}
    (hbad : ∀ Φ j, j ∈ bad Φ ↔ ∃ y ∈ Φ, f y = some j) {ρ' : Loc' → ℝ} (hρ' : ∀ y, 0 ≤ ρ' y)
    {ρ : Loc → ℝ} (hρ : ∀ j, ∏ y with f y = some j, (1 + ρ' y) ≤ 1 + ρ j)
    {W : Finset Loc' → V} (hW : IsLocallyBounded W ρ') :
    IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) ρ :=
  isLocallyBounded_fibre bad (fun T => (hasRepW_subset_attr f hbad hρ' T).mono subset_rfl
    (prod_le_prod₀ (fun _ _ => sub_nonneg.2 (one_le_prod₀ fun y _ =>
      le_add_of_nonneg_right (hρ' y))) fun j _ => sub_le_iff_le_add'.2 (hρ j))) hW

end AmplitudeRep

section Pairs

variable {α : Type*} [DecidableEq α] {C : Finset α} {a : α → ℝ} {q w : ℝ}

omit [DecidableEq α] in
/-- The sets of at least two elements, for weights at most `q`. -/
theorem sum_two_le (ha : ∀ x, 0 ≤ a x) (hq : 0 ≤ q) (h : ∀ x ∈ C, a x ≤ q) :
    ∑ Y ∈ C.powerset with 2 ≤ #Y, ∏ x ∈ Y, a x ≤ (#C).choose 2 * q ^ 2 * (1 + q) ^ #C := by
  refine (sum_le_sum fun Y hY => ?_).trans (CoherentTower.sum_powerset_card_ge_le C 2 hq)
  rw [← prod_const]
  exact prod_le_prod₀ (fun x _ => ha x) fun x hx => h x (mem_powerset.1 (mem_filter.1 hY).1 hx)

/-- The sets of at least two elements, for weights at most `q` except one of at most `w`. -/
theorem sum_two_insert_le {y : α} (hy : y ∉ C) (ha : ∀ x, 0 ≤ a x) (hq : 0 ≤ q)
    (h : ∀ x ∈ C, a x ≤ q) (hw : a y ≤ w) :
    ∑ Y ∈ (insert y C).powerset with 2 ≤ #Y, ∏ x ∈ Y, a x ≤
      (#C).choose 2 * q ^ 2 * (1 + q) ^ #C + w * (#C * q * (1 + q) ^ #C) := by
  rw [sum_filter, sum_powerset_insert hy]
  refine add_le_add (by rw [← sum_filter]; exact sum_two_le ha hq h) ?_
  have h1 := CoherentTower.sum_powerset_card_ge_le C 1 hq
  rw [Nat.choose_one_right, pow_one, sum_filter] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ((ha y).trans hw))
  rw [mul_sum]
  refine sum_le_sum fun Y hY => ?_
  have hyY : y ∉ Y := fun h' => hy (mem_powerset.1 hY h')
  rw [card_insert_of_notMem hyY, prod_insert hyY]
  by_cases h2 : 1 ≤ #Y
  · rw [ite_eq_left h2, ite_eq_left (Nat.succ_le_succ h2), ← prod_const]
    exact mul_le_mul hw (prod_le_prod₀ (fun x _ => ha x) fun x hx => h x (mem_powerset.1 hY hx))
      (prod_nonneg fun x _ => ha x) ((ha y).trans hw)
  · rw [ite_eq_right h2, ite_eq_right fun h' => h2 (Nat.le_of_succ_le_succ h'), mul_zero]

end Pairs

namespace HilbertMB

namespace MemTower

universe w

/-- **The iteration of a level reduction with two rates**: if a level `k + 1` has a property at the
rates `r` when the level `k` has it at `fragStep C N 1 r`, then every level `k` has it at the rates
`r` when the level `0` has it at the rates iterated `k` times. -/
theorem of_iterate_fragStep {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N) {P : ℕ → (Bool → ℝ) → Prop}
    (hP : ∀ k {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      8 * (r true + 2 * (N + 1) * r false) ≤ 1 → P k (fragStep C N 1 r) → P (k + 1) r) :
    ∀ (k : ℕ) {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      8 * (r true + 2 * (N + 1) * r false) ≤ 1 → P 0 ((fragStep C N 1)^[k] r) → P k r
  | 0, _, _, _, _, h => h
  | k + 1, r, hr, hc, hω, h => by
    have hc0 : 0 ≤ r false := hr false
    have hNc : 0 ≤ N * r false := mul_nonneg hN hc0
    have h1 : C * r false ^ 2 ≤ r false / 2 := by nlinarith
    have h2 : 0 ≤ C * r false ^ 2 := by positivity
    refine hP k hr hc hω
      (of_iterate_fragStep hC hN hP k (mapsTo_fragStep hC.le hN 1 hr) ?_ ?_ ?_)
    · simp only [fragStep]
      nlinarith
    · simp only [fragStep]
      rw [show 1 + 1 = 2 from rfl]
      nlinarith
    · rwa [← Function.iterate_succ_apply]

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {S : QSpec Q n Out} {ν : Out → ℝ} {e : ℝ}

/-- The bounds at some rates hold at smaller ones. -/
theorem SharpClose.anti {ρ ρ' : Fin (n + 2) → ℝ} (h : SharpClose.{w} S ρ ν e)
    (h0 : ∀ j, 0 ≤ ρ' j) (hle : ∀ j, ρ' j ≤ ρ j) : SharpClose.{w} S ρ' ν e := by
  obtain ⟨𝒢, h1, h2⟩ := h
  exact ⟨𝒢, h1, fun V _ _ W hW => h2 V W fun T =>
    (hW T).trans (prod_le_prod₀ (fun j _ => h0 j) fun j _ => hle j)⟩

/-! ### The compilation -/

omit [DecidableEq Out] in
/-- Confinement under more faults is confinement under fewer. -/
theorem Confined.mono {Φ Φ' : Finset (Fin (n + 2))}
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} (h : S.Confined Φ' E) (hΦ : Φ ⊆ Φ') :
    S.Confined Φ E := fun r m e z =>
  h ⟨r.Eb, { r.real with ideal := fun j hj => r.real.ideal j fun h' => hj (hΦ h') }⟩ m e z

/-- The outcome law passes to a family each member of which is contained in one of `𝒢`. -/
theorem SharpOn.mono {𝒢 𝒢' : Set (Finset (Fin (n + 2)))} (h : S.SharpOn 𝒢 ν)
    (h' : ∀ Φ ∈ 𝒢', ∃ Φ' ∈ 𝒢, Φ ⊆ Φ') : S.SharpOn 𝒢' ν := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E, hE, fun Φ hΦ => ?_⟩
  obtain ⟨Φ', h1, h2⟩ := h' Φ hΦ
  exact (h Φ' h1).mono h2

variable (S) in
/-- **The bad locations with injections, for the filled faults**: a faulty encoder location of an
injection counts as faults at all its encoder locations. -/
noncomputable def badSetF (Φ : Finset (Fin (S.nc + 2))) : Finset (Fin (n + 2)) :=
  S.layout.W.bad 1 (DagExRec.Wiring.fillFrag (Lg := fun _ => Fin 459) S.fragSites (Φ.map S.siteE))

omit [DecidableEq Out] in
/-- An encoder location of an injection is a location of the compiled circuit. -/
theorem exists_siteE_of_mem_fragSites {j : Fin (n + 2)} {a : Fin 459} (ha : a ∈ S.fragSites j) :
    ∃ x, S.siteE x = DagExRec.Site.gad (Lg := fun _ => Fin 459) j a := by
  obtain ⟨hI, ha⟩ := S.mem_fragSites ha
  have hlt : a.val < (S.kind j).len := by
    cases hk : S.kind j with
    | inj q => simp only [QK.len]; omega
    | _ => rw [hk] at hI; exact hI.elim
  have h1 : S.locEq.symm (S.locEq ⟨j, ⟨a.val, hlt⟩⟩) = ⟨j, ⟨a.val, hlt⟩⟩ :=
    Equiv.symm_apply_apply _ _
  refine ⟨S.locEq ⟨j, ⟨a.val, hlt⟩⟩, ?_⟩
  change S.siteOf (S.locEq.symm (S.locEq ⟨j, ⟨a.val, hlt⟩⟩)).1
    (S.locEq.symm (S.locEq ⟨j, ⟨a.val, hlt⟩⟩)).2 = _
  have hn : ¬ ∃ y, ecPos (S.kind j) a.val = some y ∧ Layout.HasNext S.blk j.val y.1 := by
    rintro ⟨y, hy, -⟩
    rw [ecPos_eq_none hI ha] at hy
    cases hy
  rw [h1]
  simp only [siteOf, hn, ↓reduceDIte]

omit [DecidableEq Out] in
/-- A fault path is contained in one whose bad locations, with injections, are the bad ones for the
filled faults. -/
theorem exists_superset_badSetI (Φ : Finset (Fin (S.nc + 2))) :
    ∃ Φ', Φ ⊆ Φ' ∧ S.badSetI Φ' ⊆ S.badSetF Φ := by
  classical
  set Y := DagExRec.Wiring.fillFrag (Lg := fun _ => Fin 459) S.fragSites (Φ.map S.siteE) with hY
  have hr : ∀ s ∈ Y, ∃ x, S.siteE x = s := by
    intro s hs
    simp only [hY, DagExRec.Wiring.fillFrag, mem_union, mem_filter, mem_univ, true_and] at hs
    rcases hs with hs | ⟨j, -, a, ha, rfl⟩
    · obtain ⟨x, -, rfl⟩ := mem_map.1 hs
      exact ⟨x, rfl⟩
    · exact exists_siteE_of_mem_fragSites ha
  have hmap : (Y.preimage S.siteE S.siteE.injective.injOn).map S.siteE = Y := by
    ext s
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_preimage.1 hx
    · intro hs
      obtain ⟨x, rfl⟩ := hr s hs
      exact ⟨x, mem_preimage.2 hs, rfl⟩
  refine ⟨Y.preimage S.siteE S.siteE.injective.injOn, fun x hx => mem_preimage.2
    (mem_union_left _ (mem_map_of_mem _ hx)), ?_⟩
  unfold badSetI badSet fragBad
  rw [hmap]
  refine union_subset subset_rfl fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj
  obtain ⟨a, ha, haY⟩ := hj
  have hhit : ∃ b ∈ S.fragSites j, (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b :
      Site n (Layout.ULink S.blk) (Fin 226) (Fin 459)) ∈ Φ.map S.siteE :=
    (DagExRec.Wiring.gad_mem_fillFrag.1 haY).elim (fun h => ⟨a, ha, h⟩) fun h => h.2
  refine S.layout.W.mem_bad_iff.2 ?_
  have h2 : 1 + 1 ≤ #(S.fragSites j) := by
    have hm : ∀ t (ht : t < 21), (⟨t, by omega⟩ : Fin 459) ∈ S.fragSites j := fun t ht => by
      simp only [fragSites, (S.mem_fragSites ha).1, ite_true, mem_filter, mem_univ, true_and]
      exact ht
    exact one_lt_card.2 ⟨_, hm 0 (by norm_num), _, hm 1 (by norm_num), fun h =>
      absurd (congrArg Fin.val h) zero_ne_one⟩
  refine h2.trans (card_le_card_of_injOn (fun b => DagExRec.Site.gad (Lg := fun _ => Fin 459) j b)
    (fun b hb => mem_filter.2 ⟨DagExRec.Wiring.gad_mem_fillFrag.2 (Or.inr ⟨hb, hhit⟩),
      (S.layout.W.inExRec_gad _ _ _ _).2 rfl⟩) fun b _ b' _ hbb => ?_)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective hbb)).2

/-- **The outcome law passes to the compiled circuit**, the bad locations read from the filled
faults. -/
theorem SharpOn.compile_fill [Nonempty Q] {𝒢 : Set (Finset (Fin (n + 2)))} (h : S.SharpOn 𝒢 ν) :
    S.compile.SharpOn {Φ | S.badSetF Φ ∈ 𝒢} ν := by
  have h1 : S.SharpOn {Ω | ∃ Ω' ∈ 𝒢, Ω ⊆ Ω'} ν := h.mono fun _ hΩ => hΩ
  refine h1.compile.mono fun Φ hΦ => ?_
  obtain ⟨Φ', h2, h3⟩ := S.exists_superset_badSetI Φ
  exact ⟨Φ', ⟨_, hΦ, h3⟩, h2⟩

section Compile

variable (S) in
/-- The rate of a location of the compiled circuit at its place in the extended rectangles. -/
noncomputable def siteRate (r : Bool → ℝ) : Site n (Layout.ULink S.blk) (Fin 226) (Fin 459) → ℝ :=
  Function.extend S.siteE (fun x => r (S.compile.injKind x)) 0

omit [DecidableEq Out] in
theorem siteRate_siteE (r : Bool → ℝ) (x : Fin (S.nc + 2)) :
    S.siteRate r (S.siteE x) = r (S.compile.injKind x) :=
  S.siteE.injective.extend_apply _ _ x

omit [DecidableEq Out] in
theorem siteRate_nonneg {r : Bool → ℝ} (hr : 0 ≤ r) (s) : 0 ≤ S.siteRate r s := by
  by_cases h : ∃ x, S.siteE x = s
  · obtain ⟨x, rfl⟩ := h
    rw [siteRate_siteE]
    exact hr _
  · rw [siteRate, Function.extend_apply' _ _ _ h]
    exact le_rfl

omit [DecidableEq Out] in
/-- **The only injection of an extended rectangle** is the location `1` of the encoder of an
injection. -/
theorem siteRate_le {r : Bool → ℝ} (hr : 0 ≤ r) {j : Fin (n + 2)}
    {s : Site n (Layout.ULink S.blk) (Fin 226) (Fin 459)}
    (hs : s ∈ S.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false) :
    S.siteRate r s ≤ r false ∨ S.injKind j = true ∧
      s = DagExRec.Site.gad (Lg := fun _ => Fin 459) j 1 ∧ S.siteRate r s = r true := by
  by_cases h : ∃ x, S.siteE x = s
  swap
  · left
    rw [siteRate, Function.extend_apply' _ _ _ h]
    exact hr false
  obtain ⟨x, rfl⟩ := h
  rw [siteRate_siteE]
  cases hk : S.compile.injKind x with
  | false => exact Or.inl le_rfl
  | true =>
    right
    obtain ⟨hI, h1⟩ := S.compile_isInj (x := x) (by simpa [injKind] using hk)
    have he := S.siteE_of_isInj hI (by omega)
    rw [he, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad] at hs
    subst hs
    refine ⟨by simpa [injKind] using hI, he.trans ?_, rfl⟩
    exact congrArg _ (Fin.ext h1)

/-- The arithmetic of `compile_rates`. -/
theorem pair_rates {c : ℝ} (hc0 : 0 ≤ c) (hc : 32712 * c ≤ 1) :
    (∀ m ≤ 1363, (1 + 4 * c) ^ m ≤ 4 / 3) ∧
      ∀ m ≤ 1363, ((m.choose 2 : ℕ) : ℝ) * (4 * c) ^ 2 * (1 + 4 * c) ^ m ≤ 29702496 * c ^ 2 := by
  have hchoose : ((1363).choose 2 : ℝ) = 928203 := by norm_num [Nat.choose_two_right]
  have hpow : ∀ m ≤ 1363, (1 + 4 * c) ^ m ≤ 4 / 3 := by
    intro m hm
    have h1 : (m : ℝ) ≤ 1363 := by exact_mod_cast hm
    have h2 : (m : ℝ) * (4 * c) ≤ 1363 * (4 * c) := by gcongr
    have h := QHam.one_add_pow_sub_one_le m (q := 4 * c) (by positivity) (by linarith)
    linarith
  refine ⟨hpow, fun m hm => ?_⟩
  have h1 : ((m.choose 2 : ℕ) : ℝ) ≤ 928203 := by
    rw [← hchoose]
    exact_mod_cast Nat.choose_le_choose 2 hm
  calc _ ≤ 928203 * (4 * c) ^ 2 * (4 / 3) := by
        gcongr
        exact hpow m hm
    _ ≤ _ := by nlinarith [sq_nonneg c]

omit [DecidableEq Out] in
/-- **The two rates of the compilation**: below the stated bounds the faults of an extended
rectangle weigh at most `2`, and the rate of a location is at most `fragStep`. -/
theorem compile_rates {r : Bool → ℝ} (hr : 0 ≤ r) (hc : 32712 * r false ≤ 1)
    (hω : 8 * r true ≤ 1) (j : Fin (n + 2)) :
    ∏ s ∈ S.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false,
        (1 + 4 * S.siteRate r s) ≤ 2 ∧
      S.layout.W.fragRate S.fragSites (S.siteRate r) j ≤
        fragStep 29702496 5472 1 r (S.injKind j) := by
  classical
  have hc0 := hr false
  have hω0 := hr true
  change (0 : ℝ) ≤ r false at hc0
  change (0 : ℝ) ≤ r true at hω0
  have hs0 := siteRate_nonneg (S := S) hr
  have h40 : ∀ s, 0 ≤ 4 * S.siteRate r s := fun s => mul_nonneg (by norm_num) (hs0 s)
  set E := S.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false with hE
  have hcard : #E ≤ 1363 := S.card_exRec_le j _
  obtain ⟨hpow, hpair⟩ := pair_rates hc0 hc
  obtain ⟨A, hA, hcard, hpow, hpair⟩ : ∃ A : ℕ, A ≤ 1363 ∧ #E ≤ A ∧
      (∀ m ≤ A, (1 + 4 * r false) ^ m ≤ 4 / 3) ∧ ∀ m ≤ A, ((m.choose 2 : ℕ) : ℝ) *
        (4 * r false) ^ 2 * (1 + 4 * r false) ^ m ≤ 29702496 * r false ^ 2 :=
    ⟨_, le_rfl, hcard, hpow, hpair⟩
  unfold DagExRec.Wiring.fragRate
  rw [← hE]
  cases hk : S.injKind j with
  | false =>
    have hle : ∀ s ∈ E, S.siteRate r s ≤ r false := fun s hs =>
      (siteRate_le hr hs).resolve_right fun h => by simp [hk] at h
    have hfr : S.fragSites j = ∅ := by
      have : ¬ (S.kind j).IsInj := by simpa [injKind] using hk
      simp only [fragSites, this, ite_false]
    constructor
    · calc _ ≤ ∏ _s ∈ E, (1 + 4 * r false) := prod_le_prod₀ (fun s _ => by linarith [h40 s])
            fun s hs => by linarith [hle s hs]
        _ ≤ 2 := by
          rw [prod_const]
          linarith [hpow _ hcard]
    · rw [hfr, sum_empty, zero_add]
      exact (sum_two_le h40 (by positivity) fun s hs => by linarith [hle s hs]).trans
        (hpair _ hcard)
  | true =>
    set y : Site n (Layout.ULink S.blk) (Fin 226) (Fin 459) :=
      DagExRec.Site.gad (Lg := fun _ => Fin 459) j 1 with hy
    have hyE : y ∈ E := S.layout.W.mem_exRec.2 ((S.layout.W.inExRec_gad _ _ _ _).2 rfl)
    have hI : (S.kind j).IsInj := by simpa [injKind] using hk
    have hle : ∀ s ∈ E, s ≠ y → S.siteRate r s ≤ r false := fun s hs hsy =>
      (siteRate_le hr hs).resolve_right fun h => hsy h.2.1
    have hyr : S.siteRate r y ≤ r true := by
      rcases siteRate_le hr hyE with h | h
      · obtain ⟨x, hx⟩ := exists_siteE_of_mem_fragSites (S := S) (j := j) (a := 1) (by
          simp only [fragSites, hI, ite_true, mem_filter, mem_univ, true_and]
          exact (by norm_num : 1 < 21))
        have h1 := S.siteE_eq_gad hx
        have h2 : S.compile.injKind x = true := by
          simpa [injKind] using S.compile_isInj_of (h1.1 ▸ hI) h1.2
        rw [hy, ← hx, siteRate_siteE, h2]
      · exact h.2.2.le
    have hmE : #(E.erase y) ≤ A := (card_le_card (erase_subset _ _)).trans hcard
    constructor
    · rw [← mul_prod_erase _ _ hyE]
      have h1 : ∏ s ∈ E.erase y, (1 + 4 * S.siteRate r s) ≤ 4 / 3 := by
        refine le_trans (prod_le_prod₀ (g := fun _ => 1 + 4 * r false)
          (fun s _ => by linarith [h40 s]) fun s hs => ?_) ?_
        · have h := hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)
          linarith
        · rw [prod_const]
          exact hpow _ hmE
      calc _ ≤ (3 / 2 : ℝ) * (4 / 3) := mul_le_mul (by linarith) h1
            (prod_nonneg fun s _ => by linarith [h40 s]) (by norm_num)
        _ = 2 := by norm_num
    · have h1 : ∑ b ∈ S.fragSites j, S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) ≤
          r true + 20 * r false := by
        have hb1 : (1 : Fin 459) ∈ S.fragSites j := by
          simp only [fragSites, hI, ite_true, mem_filter, mem_univ, true_and]
          exact (by norm_num : 1 < 21)
        have hcf : #((S.fragSites j).erase 1) ≤ 20 := by
          have h : #((S.fragSites j).erase 1) ≤ #((range 21).erase 1) :=
            card_le_card_of_injOn (fun b => b.val) (fun b hb => by
              obtain ⟨h1, h2⟩ := mem_erase.1 hb
              exact mem_erase.2 ⟨fun h => h1 (Fin.ext h), mem_range.2 (S.mem_fragSites h2).2⟩)
              fun b _ b' _ h => Fin.ext h
          simpa using h
        rw [← add_sum_erase _ _ hb1]
        refine add_le_add hyr ((sum_le_card_nsmul _ _ (r false) fun b hb => ?_).trans ?_)
        · refine hle _ (S.layout.W.mem_exRec.2 ((S.layout.W.inExRec_gad _ _ _ _).2 rfl))
            fun h => (ne_of_mem_erase hb) ?_
          exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective h)).2
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcf) hc0
      have h2 := sum_two_insert_le (notMem_erase y E) h40 (q := 4 * r false) (w := 4 * r true)
        (by positivity) (fun s hs => by
          linarith [hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)]) (by linarith)
      rw [insert_erase hyE] at h2
      have h3 := hpair _ hmE
      have h4 : 4 * r true * (#(E.erase y) * (4 * r false) * (1 + 4 * r false) ^ #(E.erase y)) ≤
          5452 * r false := by
        have h5 : (#(E.erase y) : ℝ) ≤ 1363 := by exact_mod_cast hmE.trans hA
        calc _ ≤ (1 / 2 : ℝ) * (1363 * (4 * r false) * (4 / 3)) := by
              gcongr
              · linarith
              · exact hpow _ hmE
          _ ≤ _ := by linarith
      simp only [fragStep]
      rw [show 1 + 1 = 2 from rfl]
      linarith

/-- **The step for the compilation** with two rates (Lemma 15.7 with fragile locations). -/
theorem SharpClose.compile [Nonempty Q] {r : Bool → ℝ} (hr : 0 ≤ r) (hc : 32712 * r false ≤ 1)
    (hω : 8 * r true ≤ 1)
    (h : SharpClose.{w} S (fun j => fragStep 29702496 5472 1 r (S.injKind j)) ν e) :
    SharpClose.{w} S.compile (fun y => r (S.compile.injKind y)) ν e := by
  classical
  refine h.step S.badSetF (fun 𝒢 hg => hg.compile_fill) fun V _ _ W hW =>
    AmplitudeRep.isLocallyBounded_fibre S.badSetF (fun T => ?_) hW
  have h1 := (DagExRec.Wiring.hasRepW_subset_badFrag (W := S.layout.W) (frag := S.fragSites)
    (siteRate_nonneg hr) (fun j => (compile_rates hr hc hω j).1) T).map S.siteE
    (siteRate_nonneg hr)
  simp only [siteRate_siteE] at h1
  exact h1.mono subset_rfl (prod_le_prod₀ (fun j _ => DagExRec.Wiring.fragRate_nonneg
    (siteRate_nonneg hr) j) fun j _ => (compile_rates hr hc hω j).2)

end Compile

end QSpec

end MemTower

end HilbertMB
