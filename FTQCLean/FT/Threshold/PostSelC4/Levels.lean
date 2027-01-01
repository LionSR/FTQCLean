/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Postselection.LevelPieces
import FTQCLean.FT.Threshold.PostSelC4.MalPairs
import FTQCLean.FT.Threshold.PostSelC4.Separate
import FTQCLean.FT.Threshold.Postselection.PostselectedPeeling

/-!
# The levels of the postselected `[[4, 2, 2]]` simulation

The level-`k` simulation `FT^k(C)` of `FTQCLean.FT.Threshold.PostSelC4.Compile` reduces, one level
at a time, to `C` with the reduced faults of `FTQCLean.FT.Threshold.PostSelC4.Frame`. This file
puts the locations of all levels `0, …, k` into one type (`PostSelC4.Compile.LevLoc`), with the
reduction of all levels at once (`PostSelC4.Compile.levRed`), and proves for it the hypotheses of
`LevelPieces.exists_piece`:

* an accepted fault reduces to faults at its bad locations only
  (`PostSelC4.Compile.mem_levBad_of_levRed_ne_zero`, from
  `PostSelC4.Compile.redF_eq_zero_of_notMem_badSet`);
* there are at most half as many bad locations as faults
  (`PostSelC4.Compile.two_mul_card_levBad_le`), since a bad location has at least two faults in
  its truncated extended rectangle (`PostSelC4.Compile.two_le_card_of_mem_badSet`) and these are
  disjoint for distinct bad locations;
* a bad location has a fault in its extended rectangle one level up
  (`PostSelC4.Compile.exists_levPar_of_mem_levBad`), and two such faults are near each other;
* separated faults are accepted and reduced separately (`PostSelC4.Compile.levAcc_levRed_add`,
  from `PostSelC4.Compile.accF_redF_add_of_sep`).

The law of the outcome of `FT^n(C)` is that of `C` with the faults reduced through the `n` levels
when every level accepts, and the rejection otherwise (`PostSelC4.Compile.lawOf_towerUp_eq`). Two
locations of the top level on one wire, or with a common neighbour on the wires, are near each
other as well (`PostSelC4.Compile.LevNear`), so the pieces of `LevelPieces.exists_piece` are
unions of the clusters of the noise of AGP-PS §4.2 (`PostSelC4.Compile.exists_levPiece`).

## Main definitions

* `PostSelC4.Compile.towerUp`: the circuits `FT^n(C)` by recursion on `n`.
* `PostSelC4.Compile.LevLoc`, `PostSelC4.Compile.levRed`, `PostSelC4.Compile.LevAcc`,
  `PostSelC4.Compile.levBad`, `PostSelC4.Compile.LevPar`, `PostSelC4.Compile.LevNear`: the
  locations, the reduction, the acceptance, the bad locations, the parents and nearness of all
  levels.
* `PostSelC4.Compile.levFam`: the admissible sets of faults of a location, three locations of
  its extended rectangle or a malignant pair.

## Main statements

* `PostSelC4.Compile.lawOf_towerUp_eq`: the outcome of `FT^n(C)` through the levels.
* `PostSelC4.Compile.exists_levPiece`: the piece of an accepted fault of `FT^(k+1)(C)` that
  reaches `C`, a union of clusters.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§4.2, 6–8, 12.1; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Procedure 14.1, L8909–8921.
-/

open Finset CSSTower

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk) [DecidableEq Loc]
  [Fintype Loc]

/-- **Procedure 14.1 separates the bad exRecs**: when each bad exRec holds at least `t` faults of
the fault path of its own, at most `|Φ| / t` locations are bad. -/
theorem card_badBy_mul_le (Bad : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (t : ℕ) (Φ : Finset (Site Lk Le Lg))
    (h : ∀ j ∈ W.badBy Bad Φ, t ≤ (W.faultsIn Φ j (W.cutBy Bad Φ j)).card) :
    (W.badBy Bad Φ).card * t ≤ Φ.card := by
  classical
  calc (W.badBy Bad Φ).card * t = ∑ _j ∈ W.badBy Bad Φ, t := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ W.badBy Bad Φ, (W.faultsIn Φ j (W.cutBy Bad Φ j)).card := sum_le_sum h
    _ = ((W.badBy Bad Φ).biUnion fun j => W.faultsIn Φ j (W.cutBy Bad Φ j)).card := by
        rw [card_biUnion]
        intro j hj j' hj' hne
        exact W.disjoint_faultsIn_of_mem_badBy hj hj' hne
    _ ≤ Φ.card := card_le_card (biUnion_subset.mpr fun j _ => W.faultsIn_subset _ _ _)

end DagExRec.Wiring

namespace PostSelC4.Compile


/-! ### The circuits and the locations of the levels -/

variable {Out : Type}

/-- **The circuits of the levels**: `FT^n(C)` by recursion on `n`, with
`towerUp C (n + 1) = FT(towerUp C n)` by definition. It is `tower C n` (`towerUp_eq_tower`). -/
noncomputable def towerUp (C : Circuit (Option Out)) : ℕ → Circuit (Option Out)
  | 0 => C
  | n + 1 => ft (towerUp C n)

theorem towerUp_eq_tower (C : Circuit (Option Out)) (n : ℕ) : towerUp C n = tower C n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower_succ, ← ih]; rfl

/-- Every level of the tower is a circuit of the model. -/
theorem isPrepInit_towerUp {C : Circuit (Option Out)} (hPI : C.IsPrepInit)
    (hMD : C.IsMeasDestructive) (n : ℕ) :
    (towerUp C n).IsPrepInit ∧ (towerUp C n).IsMeasDestructive := by
  induction n with
  | zero => exact ⟨hPI, hMD⟩
  | succ n ih => exact ⟨isPrepInit_ft _ ih.1 ih.2, isMeasDestructive_ft _ ih.1 ih.2⟩

/-- **The locations of the levels** `0, …, k`: the locations of `FT^i(C)` for `i ≤ k`. -/
abbrev LevLoc (C : Circuit (Option Out)) (k : ℕ) : Type :=
  Σ i : Fin (k + 1), (towerUp C i).L

variable {C : Circuit (Option Out)} {k : ℕ}

/-- The location `x` of the level `n`. -/
def LevLoc.emb (n : ℕ) (hn : n ≤ k) (x : (towerUp C n).L) : LevLoc C k :=
  ⟨⟨n, Nat.lt_succ_of_le hn⟩, x⟩

/-- The location `s` of the level `i + 1`, a site of `FT(FT^i(C))`. -/
def LevLoc.up (i : ℕ) (h : i + 1 ≤ k) (s : Site (towerUp C i).prog) : LevLoc C k :=
  LevLoc.emb (i + 1) h s

theorem LevLoc.emb_injective (n : ℕ) (hn : n ≤ k) :
    Function.Injective (LevLoc.emb (C := C) n hn) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem LevLoc.up_injective (i : ℕ) (h : i + 1 ≤ k) :
    Function.Injective (LevLoc.up (C := C) i h) :=
  LevLoc.emb_injective (i + 1) h

/-- The faults of the level `i + 1` of a fault of all levels. -/
def levF (i : ℕ) (h : i + 1 ≤ k) (G : LevLoc C k → Fault) : Site (towerUp C i).prog → Fault :=
  fun s => G (LevLoc.up i h s)

/-- **The reduction of all levels**: at every level `i < k` the reduced faults of `FT^i(C)` for
the faults of the level `i + 1`, and no fault at the level `k`. -/
noncomputable def levRed (G : LevLoc C k → Fault) (x : LevLoc C k) : Fault :=
  if h : (x.1 : ℕ) + 1 ≤ k then
    redF (towerUp C x.1).nodup (towerUp C x.1).basis (levF x.1 h G) x.2 else 0

/-- **Acceptance at all levels**: the faults of every level `i + 1` pass the checks of
`FT(FT^i(C))`. -/
def LevAcc (G : LevLoc C k → Fault) : Prop :=
  ∀ i (h : i + 1 ≤ k), AccF (towerUp C i).prog (towerUp C i).basis (levF i h G)

/-- The bad locations of all levels: at the level `i < k`, the bad locations of `FT^i(C)` for the
faults of the level `i + 1`. -/
noncomputable def levBad (G : LevLoc C k → Fault) : Finset (LevLoc C k) :=
  univ.sigma fun i => if h : (i : ℕ) + 1 ≤ k then
    badSet (towerUp C i).nodup (towerUp C i).basis (levF i h G) else ∅

/-- **The parents**: `b` lies one level above `a`, in the extended rectangle of `a`. -/
def LevPar (a b : LevLoc C k) : Prop :=
  ∃ (h : (a.1 : ℕ) + 1 ≤ k) (s : Site (towerUp C a.1).prog), b = LevLoc.up a.1 h s ∧ InExt a.2 s

/-- **Nearness of all levels**: two locations of one level `i + 1` that are near, and two
locations of the top level `k` on one wire of `FT^k(C)` or with a common neighbour on its wires
(`DagExRec.Wiring.Linked`). -/
def LevNear (a b : LevLoc C k) : Prop :=
  (∃ (i : ℕ) (h : i + 1 ≤ k) (s s' : Site (towerUp C i).prog),
    a = LevLoc.up i h s ∧ b = LevLoc.up i h s' ∧ Near s s') ∨
  ∃ l l' : (towerUp C k).L, a = LevLoc.emb k le_rfl l ∧ b = LevLoc.emb k le_rfl l' ∧
    (towerUp C k).wiring.Linked l l'

/-! ### The hypotheses of `LevelPieces.exists_piece` -/

/-- An accepted fault reduces to faults at its bad locations. -/
theorem mem_levBad_of_levRed_ne_zero (hH : ∀ n, SimHyp (towerUp C n).prog)
    {G : LevLoc C k → Fault} (hA : LevAcc G) (x : LevLoc C k) (hx : levRed G x ≠ 0) :
    x ∈ levBad G := by
  unfold levRed at hx
  split_ifs at hx with h
  · refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    simp only [h, ↓reduceDIte]
    by_contra hb
    exact hx (redF_eq_zero_of_notMem_badSet _ _ (hH x.1) (hA x.1 h) hb)
  · exact absurd rfl hx

/-- There are at most half as many bad locations as faults. -/
theorem two_mul_card_levBad_le (hH : ∀ n, SimHyp (towerUp C n).prog) (G : LevLoc C k → Fault) :
    2 * (levBad G).card ≤ (LevelPieces.supp G).card := by
  classical
  let u : Fin (k + 1) → Finset (LevLoc C k) := fun i =>
    if h : (i : ℕ) + 1 ≤ k then
      (faultSupp (levF i h G)).map ⟨LevLoc.up i h, LevLoc.up_injective _ _⟩ else ∅
  have hu : ∀ i : Fin (k + 1), 2 * (if h : (i : ℕ) + 1 ≤ k then
      badSet (towerUp C i).nodup (towerUp C i).basis (levF i h G) else ∅).card ≤ (u i).card :=
      fun i => by
    by_cases h : (i : ℕ) + 1 ≤ k
    · simp only [u, h, ↓reduceDIte, card_map]
      have := (edWiring _ (towerUp C i).nodup).card_badBy_mul_le _ 2 (faultSupp (levF i h G))
        fun j hj =>
          two_le_card_of_mem_badSet (towerUp C i).basis (towerUp C i).nodup (hH i) hj
      rw [badSet]
      omega
    · simp [h]
  calc 2 * (levBad G).card = ∑ i : Fin (k + 1), 2 * (if h : (i : ℕ) + 1 ≤ k then
        badSet (towerUp C i).nodup (towerUp C i).basis (levF i h G) else ∅).card := by
        rw [levBad, card_sigma, mul_sum]
    _ ≤ ∑ i, (u i).card := sum_le_sum fun i _ => hu i
    _ = (univ.biUnion u).card := by
        refine (card_biUnion fun i _ j _ hij => disjoint_left.mpr fun x hx hx' => ?_).symm
        simp only [u] at hx hx'
        split_ifs at hx hx' with h h'
        · obtain ⟨s, -, rfl⟩ := mem_map.mp hx
          obtain ⟨s', -, he⟩ := mem_map.mp hx'
          have : (j : ℕ) + 1 = (i : ℕ) + 1 := congrArg (fun y : LevLoc C k => (y.1 : ℕ)) he
          exact hij (Fin.ext (by omega))
        all_goals simp at hx hx'
    _ ≤ (LevelPieces.supp G).card := card_le_card fun x hx => by
        obtain ⟨i, -, hx⟩ := mem_biUnion.mp hx
        simp only [u] at hx
        split_ifs at hx with h
        · obtain ⟨s, hs, rfl⟩ := mem_map.mp hx
          exact LevelPieces.mem_supp.mpr (mem_faultSupp.mp hs)
        · simp at hx

/-- A bad location has a fault in its extended rectangle one level up. -/
theorem exists_levPar_of_mem_levBad (hH : ∀ n, SimHyp (towerUp C n).prog)
    {G : LevLoc C k → Fault} {x : LevLoc C k} (hx : x ∈ levBad G) : ∃ s, G s ≠ 0 ∧ LevPar x s := by
  obtain ⟨-, hx⟩ := mem_sigma.mp hx
  split_ifs at hx with h
  · have h2 := two_le_card_of_mem_badSet (towerUp C x.1).basis (towerUp C x.1).nodup (hH x.1) hx
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) h2)
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact ⟨LevLoc.up x.1 h s, mem_faultSupp.mp hs1, h, s, rfl, inExt_of_inExRec _ hs2⟩
  · simp at hx

/-- Two locations with a common parent are near. -/
theorem levNear_of_levPar {x s s' : LevLoc C k} (h : LevPar x s) (h' : LevPar x s') :
    LevNear s s' := by
  obtain ⟨hi, t, rfl, ht⟩ := h
  obtain ⟨-, t', rfl, ht'⟩ := h'
  exact Or.inl ⟨x.1, hi, t, t', rfl, rfl, near_of_inExt ht ht'⟩

/-- **Separated faults are accepted and reduced separately**, at every level. -/
theorem levAcc_levRed_add (hH : ∀ n, SimHyp (towerUp C n).prog) {G₁ G₂ : LevLoc C k → Fault}
    (h : ∀ a b, G₁ a ≠ 0 → G₂ b ≠ 0 → a ≠ b ∧ ¬LevNear a b ∧ ¬LevNear b a)
    (hA : LevAcc (G₁ + G₂)) : LevAcc G₁ ∧ levRed (G₁ + G₂) = levRed G₁ + levRed G₂ := by
  have key : ∀ i (hi : i + 1 ≤ k),
      AccF (towerUp C i).prog (towerUp C i).basis (levF i hi G₁) ∧
        redF (towerUp C i).nodup (towerUp C i).basis (levF i hi G₁ + levF i hi G₂) =
          redF (towerUp C i).nodup (towerUp C i).basis (levF i hi G₁) +
            redF (towerUp C i).nodup (towerUp C i).basis (levF i hi G₂) := fun i hi =>
    accF_redF_add_of_sep _ _ (hH i)
      (fun a b ha hb hn => (h _ _ ha hb).2.1 (Or.inl ⟨i, hi, a, b, rfl, rfl, hn⟩)) (hA i hi)
  refine ⟨fun i hi => (key i hi).1, funext fun x => ?_⟩
  simp only [levRed, Pi.add_apply]
  split_ifs with hi
  · exact congrFun (key x.1 hi).2 x.2
  · rw [add_zero]

/-! ### The faults of one level -/

/-- The faults `F` at the level `n`, and no fault at the other levels. -/
noncomputable def embF (n : ℕ) (hn : n ≤ k) (F : (towerUp C n).L → Fault) :
    LevLoc C k → Fault :=
  Function.extend (LevLoc.emb n hn) F 0

theorem embF_emb (n : ℕ) (hn : n ≤ k) (F : (towerUp C n).L → Fault) (x : (towerUp C n).L) :
    embF n hn F (LevLoc.emb n hn x) = F x :=
  (LevLoc.emb_injective n hn).extend_apply F 0 x

theorem embF_eq_zero (n : ℕ) (hn : n ≤ k) (F : (towerUp C n).L → Fault) {x : LevLoc C k}
    (hx : (x.1 : ℕ) ≠ n) : embF n hn F x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, hy⟩ => hx (hy ▸ rfl)

theorem fst_eq_of_embF_ne_zero {n : ℕ} {hn : n ≤ k} {F : (towerUp C n).L → Fault}
    {x : LevLoc C k} (hx : embF n hn F x ≠ 0) : (x.1 : ℕ) = n := by
  by_contra h
  exact hx (embF_eq_zero n hn F h)

theorem levF_embF_self (i : ℕ) (hi : i + 1 ≤ k) (hn : i + 1 ≤ k)
    (F : (towerUp C (i + 1)).L → Fault) : levF i hi (embF (i + 1) hn F) = F :=
  funext fun s => embF_emb (i + 1) hn F s

theorem levF_embF_of_ne {i n : ℕ} (hi : i + 1 ≤ k) (hn : n ≤ k) (F : (towerUp C n).L → Fault)
    (h : n ≠ i + 1) : levF i hi (embF n hn F) = 0 :=
  funext fun _ => embF_eq_zero n hn F (Ne.symm h)

/-- The faults of the level `n + 1` are accepted at all levels when they pass the checks of
`FT(FT^n(C))`. -/
theorem levAcc_embF_iff (n : ℕ) (hn : n + 1 ≤ k) (F : (towerUp C (n + 1)).L → Fault) :
    LevAcc (embF (n + 1) hn F) ↔ AccF (towerUp C n).prog (towerUp C n).basis F := by
  refine ⟨fun h => ?_, fun h i hi => ?_⟩
  · have := h n hn
    rwa [levF_embF_self] at this
  · by_cases hin : i = n
    · subst hin
      rwa [levF_embF_self]
    · rw [levF_embF_of_ne hi hn F (by omega)]
      exact accF_zero _

/-- **One level of reduction**: the faults of the level `n + 1` reduce to the reduced faults of
`FT^n(C)` at the level `n`. -/
theorem levRed_embF (hH : ∀ n, SimHyp (towerUp C n).prog) (n : ℕ) (hn : n + 1 ≤ k)
    (F : (towerUp C (n + 1)).L → Fault) :
    levRed (embF (n + 1) hn F) =
      embF n (by omega) (redF (towerUp C n).nodup (towerUp C n).basis F) := by
  funext ⟨i, x⟩
  simp only [levRed]
  split_ifs with hi
  · by_cases hin : (i : ℕ) = n
    · subst hin
      rw [levF_embF_self]
      exact (embF_emb (i : ℕ) _ _ x).symm
    · rw [levF_embF_of_ne hi hn F (by omega), redF_zero _ _ (hH i), embF_eq_zero _ _ _ hin]
      rfl
  · exact (embF_eq_zero _ _ _ (show (i : ℕ) ≠ n by omega)).symm

/-- The reduction moves the faults one level down. -/
theorem fst_eq_of_levRed_ne_zero (hH : ∀ n, SimHyp (towerUp C n).prog) {G : LevLoc C k → Fault}
    {j : ℕ} (hG : ∀ x, G x ≠ 0 → (x.1 : ℕ) = j + 1) {x : LevLoc C k} (hx : levRed G x ≠ 0) :
    (x.1 : ℕ) = j := by
  unfold levRed at hx
  split_ifs at hx with hi
  · have hne : levF x.1 hi G ≠ 0 := fun h0 => hx (by rw [h0, redF_zero _ _ (hH x.1)]; rfl)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have : (x.1 : ℕ) + 1 = j + 1 := hG _ hs
    omega
  · exact absurd rfl hx

open Classical in
/-- **The outcome of `FT^n(C)` through the levels**: the law of the outcome of `C` with the faults
reduced through the `n` levels when every level accepts, and the rejection otherwise. -/
theorem lawOf_towerUp_eq [DecidableEq Out] (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (n : ℕ) (hn : n ≤ k) (F : (towerUp C n).L → Fault) :
    lawOf ((towerUp C n).outcome F) =
      if ∀ m < n, LevAcc (levRed^[m] (embF n hn F)) then
        lawOf (C.outcome fun x => levRed^[n] (embF n hn F) (LevLoc.emb 0 (Nat.zero_le k) x))
      else fun x => if x = none then 1 else 0 := by
  have hH : ∀ n, SimHyp (towerUp C n).prog := fun n =>
    simHyp_of _ (isPrepInit_towerUp hPI hMD n).1 (isPrepInit_towerUp hPI hMD n).2
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Function.iterate_zero, id_eq]
    exact congrArg lawOf (congrArg C.outcome (funext fun x => (embF_emb 0 hn F x).symm))
  | succ n ih =>
    classical
    have hacc := levAcc_embF_iff n hn F
    have hred := levRed_embF hH n hn F
    have hPn := isPrepInit_towerUp hPI hMD n
    refine (lawOf_ft_eq (towerUp C n) hPn.1 hPn.2 F).trans ?_
    rw [ih (by omega), ← hred]
    simp only [← Function.iterate_succ_apply]
    by_cases hA : AccF (towerUp C n).prog (towerUp C n).basis F
    · have hall : (∀ m < n, LevAcc (levRed^[m + 1] (embF (n + 1) hn F))) ↔
          ∀ m < n + 1, LevAcc (levRed^[m] (embF (n + 1) hn F)) := by
        refine ⟨fun h m hm => ?_, fun h m hm => h (m + 1) (by omega)⟩
        rcases m with _ | m
        · exact hacc.mpr hA
        · exact h m (by omega)
      simp only [hA, ↓reduceIte, hall]
    · have hall : ¬∀ m < n + 1, LevAcc (levRed^[m] (embF (n + 1) hn F)) :=
        fun h => hA (hacc.mp (h 0 (by omega)))
      simp only [hA, ↓reduceIte, hall]

/-- A fault of one level sits at the location of a fault of that level. -/
theorem exists_emb_of_embF_ne_zero {n : ℕ} {hn : n ≤ k} {F : (towerUp C n).L → Fault}
    {x : LevLoc C k} (hx : embF n hn F x ≠ 0) : ∃ l, LevLoc.emb n hn l = x ∧ F l ≠ 0 := by
  by_cases h : ∃ l, LevLoc.emb n hn l = x
  · obtain ⟨l, rfl⟩ := h
    exact ⟨l, rfl, by rwa [embF_emb] at hx⟩
  · exact absurd (Function.extend_apply' _ _ _ h) hx

/-- Through `m` reductions the faults of the level `n` move to the level `n - m`. -/
theorem fst_add_eq_of_iterate_ne_zero (hH : ∀ n, SimHyp (towerUp C n).prog) {n : ℕ}
    {hn : n ≤ k} {F : (towerUp C n).L → Fault} :
    ∀ m ≤ n, ∀ x, levRed^[m] (embF n hn F) x ≠ 0 → (x.1 : ℕ) + m = n := by
  intro m
  induction m with
  | zero => exact fun _ x hx => fst_eq_of_embF_ne_zero hx
  | succ m ih =>
    intro hm x hx
    rw [Function.iterate_succ_apply'] at hx
    have := fst_eq_of_levRed_ne_zero hH (j := n - m - 1)
      (fun y hy => by have := ih (by omega) y hy; omega) hx
    omega

/-- The locations of the level `k` in a set of locations of all levels. -/
noncomputable def topPart (U : Finset (LevLoc C k)) : Finset (towerUp C k).L :=
  univ.filter fun l => LevLoc.emb k le_rfl l ∈ U

theorem mem_topPart {U : Finset (LevLoc C k)} {l : (towerUp C k).L} :
    l ∈ topPart U ↔ LevLoc.emb k le_rfl l ∈ U := by
  simp [topPart]

/-- The depth of a location: the number of levels from it down to the level `k` of the faults of
the circuit. -/
def levDepth (x : LevLoc C k) : ℕ :=
  k - x.1

theorem levDepth_eq_of_levPar {a b : LevLoc C k} (h : LevPar a b) :
    levDepth a = levDepth b + 1 := by
  obtain ⟨h, s, rfl, -⟩ := h
  simp only [levDepth, LevLoc.up, LevLoc.emb]
  omega

/-- The locations of the level `k` of a set of locations of all levels are its locations of depth
zero. -/
theorem card_topPart (U : Finset (LevLoc C k)) :
    (topPart U).card = (U.filter fun x => levDepth x = 0).card := by
  refine card_bij (fun l _ => LevLoc.emb k le_rfl l) (fun l hl => mem_filter.mpr
    ⟨mem_topPart.mp hl, by simp [levDepth, LevLoc.emb]⟩)
    (fun l _ l' _ h => LevLoc.emb_injective k le_rfl h) fun x hx => ?_
  obtain ⟨hxU, hx0⟩ := mem_filter.mp hx
  obtain ⟨i, l⟩ := x
  have hi : (i : ℕ) = k := by simp only [levDepth] at hx0; omega
  obtain rfl : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
  exact ⟨l, mem_topPart.mpr hxU, rfl⟩

open Classical in
variable (C k) in
/-- **The admissible sets of faults of a location** `x` of the level `i < k`: the malignant pairs
and the sets of three locations of the extended rectangle of `x`, as locations of the level
`i + 1`. -/
noncomputable def levFam (x : LevLoc C k) : Finset (Finset (LevLoc C k)) :=
  if h : (x.1 : ℕ) + 1 ≤ k then
    ((extSites (P := (towerUp C x.1).prog) x.2).powersetCard 3 ∪
      malPairs (towerUp C x.1).basis x.2).image
        (Finset.map ⟨LevLoc.up x.1 h, LevLoc.up_injective _ h⟩)
  else ∅

open Classical in
theorem mem_levFam {x : LevLoc C k} {V : Finset (LevLoc C k)} :
    V ∈ levFam C k x ↔ ∃ h : (x.1 : ℕ) + 1 ≤ k, ∃ U ∈
      (extSites (P := (towerUp C x.1).prog) x.2).powersetCard 3 ∪
        malPairs (towerUp C x.1).basis x.2,
      U.map ⟨LevLoc.up x.1 h, LevLoc.up_injective _ h⟩ = V := by
  unfold levFam
  split_ifs with h
  · simp only [mem_image]
    exact ⟨fun ⟨U, hU, he⟩ => ⟨h, U, hU, he⟩, fun ⟨_, U, hU, he⟩ => ⟨U, hU, he⟩⟩
  · simp only [notMem_empty, false_iff]
    exact fun ⟨h', _⟩ => h h'

open Classical in
/-- **The admissible sets are sets of at least two children.** -/
theorem isFamily_levFam : WitnessTrees.IsFamily LevPar (levFam C k) := by
  intro x V hV
  obtain ⟨h, U, hU, rfl⟩ := mem_levFam.mp hV
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_map.mp hy
    have hsU : s ∈ extSites (P := (towerUp C x.1).prog) x.2 := by
      rcases mem_union.mp hU with hU | hU
      · exact (mem_powersetCard.mp hU).1 hs
      · exact (mem_powersetCard.mp (mem_filter.mp hU).1).1 hs
    exact (WitnessTrees.mem_children LevPar).mpr ⟨h, s, rfl, mem_extSites.mp hsU⟩
  · rw [card_map]
    rcases mem_union.mp hU with hU | hU
    · rw [(mem_powersetCard.mp hU).2]
      omega
    · rw [(mem_powersetCard.mp (mem_filter.mp hU).1).2]

open Classical in
/-- **An admissible set of faults of its own** (Procedure 14.1): every bad location of all levels
has three faulty locations of its extended rectangle or a faulty malignant pair, and distinct bad
locations have disjoint sets. -/
theorem exists_levWitness (hH : ∀ n, SimHyp (towerUp C n).prog) (G : LevLoc C k → Fault) :
    ∃ ω : LevLoc C k → Finset (LevLoc C k), (∀ x ∈ levBad G, ω x ⊆ LevelPieces.supp G ∧
      ω x ∈ levFam C k x) ∧
      ∀ x ∈ levBad G, ∀ y ∈ levBad G, x ≠ y → Disjoint (ω x) (ω y) := by
  have hex : ∀ (i : Fin (k + 1)) (h : (i : ℕ) + 1 ≤ k) (j : (towerUp C i).L),
      ∃ U : Finset (Site (towerUp C i).prog),
        j ∈ badSet (towerUp C i).nodup (towerUp C i).basis (levF i h G) →
          U ⊆ (edWiring _ (towerUp C i).nodup).faultsIn (faultSupp (levF i h G)) j
            ((edWiring _ (towerUp C i).nodup).cutBy (fun y _ => IsBadRect (towerUp C i).basis y)
              (faultSupp (levF i h G)) j) ∧
          U ∈ (extSites (P := (towerUp C i).prog) j).powersetCard 3 ∪
            malPairs (towerUp C i).basis j := fun i h j => by
    by_cases hj : j ∈ badSet (towerUp C i).nodup (towerUp C i).basis (levF i h G)
    · obtain ⟨U, hU, hsub⟩ := exists_mem_fam_of_mem_badSet (towerUp C i).basis
        (towerUp C i).nodup (hH i) hj
      exact ⟨U, fun _ => ⟨hsub, hU⟩⟩
    · exact ⟨∅, fun h' => absurd h' hj⟩
  choose g hg using hex
  let ω : LevLoc C k → Finset (LevLoc C k) := fun x =>
    if h : (x.1 : ℕ) + 1 ≤ k then
      (g x.1 h x.2).map ⟨LevLoc.up x.1 h, LevLoc.up_injective _ _⟩ else ∅
  have hbad : ∀ x ∈ levBad G, ∃ h : (x.1 : ℕ) + 1 ≤ k,
      x.2 ∈ badSet (towerUp C x.1).nodup (towerUp C x.1).basis (levF x.1 h G) := fun x hx => by
    obtain ⟨-, hx⟩ := mem_sigma.mp hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · simp at hx
  refine ⟨ω, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨h, hb⟩ := hbad x hx
    obtain ⟨hsub, hfam⟩ := hg x.1 h x.2 hb
    simp only [ω, h, ↓reduceDIte]
    refine ⟨fun y hy => ?_, mem_levFam.mpr ⟨h, _, hfam, rfl⟩⟩
    obtain ⟨s, hs, rfl⟩ := mem_map.mp hy
    exact LevelPieces.mem_supp.mpr (mem_faultSupp.mp (mem_filter.mp (hsub hs)).1)
  · obtain ⟨h, hb⟩ := hbad x hx
    obtain ⟨h', hb'⟩ := hbad y hy
    simp only [ω, h, h', ↓reduceDIte]
    by_cases hxy1 : x.1 = y.1
    · obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      simp only at hxy1
      subst hxy1
      have hab : a ≠ b := fun e => hxy (e ▸ rfl)
      refine (disjoint_map _).mpr ?_
      exact ((edWiring _ (towerUp C i).nodup).disjoint_faultsIn_of_mem_badBy hb hb' hab).mono
        (hg i h a hb).1 (hg i h' b hb').1
    · refine disjoint_left.mpr fun z hz hz' => hxy1 ?_
      obtain ⟨s, -, rfl⟩ := mem_map.mp hz
      obtain ⟨s', -, he⟩ := mem_map.mp hz'
      have := congrArg (fun w : LevLoc C k => (w.1 : ℕ)) he
      simp only [Function.Embedding.coeFn_mk, LevLoc.up, LevLoc.emb] at this
      exact Fin.ext (by omega)

variable (C k) in
/-- **The graph of the levels** (`LevelPieces.graph`): near locations are joined, and a location
to its parents. -/
abbrev levGraph : SimpleGraph (LevLoc C k) :=
  LevelPieces.graph LevNear LevPar

open Classical in
/-- **The piece of an accepted fault of `FT^(k+1)(C)` that reaches `C`** (AGP-PS §§6–8). Let the
faults `F` of `FT^(k+1)(C)`, on the fault path `Φ`, be accepted at every level with a nonzero
fault of `C` left after the `k + 1` reductions. Then there is a connected set `U` of locations of
all levels, meeting `C`, whose locations `A` at the top level lie in `Φ` and form a union of
clusters of `Φ` (for the Bell measurements `bm`), such that the faults of `Φ \ A` are accepted at
every level, with `|U| ≤ 2 |A|` and `2 ^ (k + 1) ≤ |A|`. -/
theorem exists_levPiece (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (bm : (towerUp C (k + 1)).L → Prop) {Φ : Finset (towerUp C (k + 1)).L}
    {F : (towerUp C (k + 1)).L → Fault} (hF : ∀ l, l ∉ Φ → F l = 0)
    (hacc : ∀ m < k + 1, LevAcc (levRed^[m] (embF (k + 1) le_rfl F)))
    (hne : levRed^[k + 1] (embF (k + 1) le_rfl F) ≠ 0) :
    ∃ U : Finset (LevLoc C (k + 1)), (levGraph C (k + 1)).IsConnectedFinset U ∧
      (∃ x ∈ U, (x.1 : ℕ) = 0) ∧ topPart U ⊆ Φ ∧
      (∀ a ∈ topPart U, ∀ b ∈ Φ, (towerUp C (k + 1)).wiring.SameCluster bm Φ a b →
        b ∈ topPart U) ∧
      (∀ m < k + 1, LevAcc (levRed^[m] (embF (k + 1) le_rfl
        ((towerUp C (k + 1)).restrictFaults (Φ \ topPart U) F)))) ∧
      U.card ≤ 2 * (topPart U).card ∧ 2 ^ (k + 1) ≤ (topPart U).card ∧
      ∃ ω, WitnessTrees.IsWitnessed (levFam C (k + 1)) levDepth U ω := by
  classical
  have hH : ∀ n, SimHyp (towerUp C n).prog := fun n =>
    simHyp_of _ (isPrepInit_towerUp hPI hMD n).1 (isPrepInit_towerUp hPI hMD n).2
  set emb : (towerUp C (k + 1)).L ↪ LevLoc C (k + 1) :=
    ⟨LevLoc.emb (k + 1) le_rfl, LevLoc.emb_injective _ _⟩ with hemb
  have hsupp : LevelPieces.supp (embF (k + 1) le_rfl F) ⊆ Φ.map emb := fun x hx => by
    obtain ⟨l, rfl, hl⟩ := exists_emb_of_embF_ne_zero (LevelPieces.mem_supp.mp hx)
    exact mem_map_of_mem emb (by by_contra h; exact hl (hF l h))
  obtain ⟨U, hconn, ⟨x, hxU, hx⟩, hiso, haccR, hc1, hc2, hUW, haccU, hres⟩ :=
    LevelPieces.exists_piece
    (fun _ hG => mem_levBad_of_levRed_ne_zero hH hG) (two_mul_card_levBad_le hH)
    (fun _ _ hx => exists_levPar_of_mem_levBad hH hx)
    (fun _ _ _ h h' _ => levNear_of_levPar h h')
    (fun _ _ h hA => levAcc_levRed_add hH h hA) hsupp hacc hne
  have hlev := fst_add_eq_of_iterate_ne_zero hH (hn := le_rfl) (F := F)
  -- the top part of the piece lies in the fault path
  have htop : topPart U ⊆ Φ := fun l hl => by
    rcases mem_union.mp (hUW (mem_topPart.mp hl)) with h | h
    · obtain ⟨a, ha, he⟩ := mem_map.mp h
      rwa [emb.injective he] at ha
    · obtain ⟨n, hn, h⟩ := mem_biUnion.mp h
      have := hlev (n + 1) (by have := mem_range.mp hn; omega) _ (LevelPieces.mem_supp.mp h)
      simp only [LevLoc.emb] at this
      omega
  have hinter : U ∩ Φ.map emb = (topPart U).map emb := by
    ext y
    simp only [mem_inter, mem_map]
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      exact ⟨a, mem_topPart.mpr hy, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mem_topPart.mp ha, a, htop ha, rfl⟩
  have hwit := LevelPieces.exists_isWitnessed (lev := levDepth) isFamily_levFam
    (fun _ hG => mem_levBad_of_levRed_ne_zero hH hG)
    (fun _ _ hx => exists_levPar_of_mem_levBad hH hx)
    (fun _ _ h => levDepth_eq_of_levPar h) (exists_levWitness hH) hsupp
    (fun y hy => by
      obtain ⟨l, -, rfl⟩ := mem_map.mp hy
      simp [levDepth, emb, LevLoc.emb]) hacc hUW haccU hres
  rw [hinter, card_map] at hc1 hc2
  refine ⟨U, hconn, ⟨x, hxU, ?_⟩, htop, fun a ha b hb hab => ?_, fun m hm => ?_, hc1, hc2, hwit⟩
  · have := hlev (k + 1) le_rfl x hx
    omega
  · refine DagExRec.Wiring.sameCluster_mem_of_linked (fun a ha b hb hl => ?_) ha hb hab
    by_contra hbU
    by_cases hab' : a = b
    · exact hbU (hab' ▸ ha)
    refine hiso _ (mem_topPart.mp ha) _ (mem_map_of_mem emb hb) (fun h => hbU (mem_topPart.mpr h))
      ?_
    refine ⟨fun h => hab' (emb.injective h), Or.inl (Or.inl ?_)⟩
    exact Or.inr ⟨a, b, rfl, rfl, hl⟩
  · have heq : LevelPieces.restr (Φ.map emb \ U) (embF (k + 1) le_rfl F) =
        embF (k + 1) le_rfl ((towerUp C (k + 1)).restrictFaults (Φ \ topPart U) F) := by
      funext y
      by_cases hy : ∃ l, LevLoc.emb (k + 1) le_rfl l = y
      · obtain ⟨l, rfl⟩ := hy
        have h1 : emb l ∈ Φ.map emb ↔ l ∈ Φ := mem_map' emb
        simp only [LevelPieces.restr_apply, embF_emb, Circuit.restrictFaults, mem_sdiff,
          mem_topPart]
        rw [show LevLoc.emb (k + 1) le_rfl l = emb l from rfl]
        simp only [h1]
      · rw [LevelPieces.restr_apply, show embF (k + 1) le_rfl F y = 0 from
          Function.extend_apply' _ _ _ hy, embF, Function.extend_apply' _ _ _ hy]
        simp
    rw [← heq]
    exact haccR m hm

end PostSelC4.Compile
