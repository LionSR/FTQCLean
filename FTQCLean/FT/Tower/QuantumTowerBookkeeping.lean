/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QuantumTower
import FTQCLean.FT.Tower.WaitingResets
import FTQCLean.FT.Threshold.ThresholdSurface
import FTQCLean.FT.Threshold.EnumeratorFixedPoint

/-!
# Bookkeeping for the Born-rule CSS tower

`FTQCLean.FT.Tower.QuantumTower` proves the threshold theorem for the Born-rule tower
`CSSTower.towerQ` of CSS circuits and the Steane code (`CSSTower.towerQ_born_statDist_le`,
`CSSTower.towerQ_born_toleratesRate`), by applying the generic tower theorems to the two-bit
semantics and transferring the result at the top level. This file makes the level reductions
themselves Born-rule statements, and draws from them the consequences that the book states
alongside Theorem 10.4.

1. **Born-rule level reduction** (`CSSTower.levelReductionB`, `CSSTower.towerLevelReductionB`):
   `FT(D')` and `D` form a `LevelReduction` between the *quantum* noisy circuits
   `CSSTower.qnoisy` (Born-rule outcome distributions with Pauli faults), with the bad locations
   and malignant sets of `CSSTower.levelReduction`.
2. **Theorem 10.4 with its overhead** (`CSSTower.towerQ_born_exists_level_statDist_le_and_card_le`,
   `CSSTower.towerQ_born_exists_level_card_le_pow_nine`): for `0 < p < 1 / 327645` and `ε > 0`
   some level of the quantum tower is `ε`-accurate under all adversarial local stochastic Pauli
   noise of rate `p`, and has at most `450 x ^ 9 T` locations, where
   `x = max 1 (log (T / (327645 ε)) / log (1 / (327645 p)))`: size `O(T polylog (T / ε))`.
3. **The threshold surface of Section 10.3** (`CSSTower.towerQ_profileReduces`,
   `CSSTower.towerQ_born_toleratesProfile`, `CSSTower.halfSpace_subset_thresholdRegion`). Every
   location of every level of the quantum tower has a kind (`CSSTower.Circuit.kindAt`:
   preparation, gate, wait, measurement). An exRec of `FT(D)` has at most 189 preparations,
   432 `CNOT`s, 90 waits and 189 measurements (counted with the rates,
   `CSSTower.sum_exRec_kind_le`), so a rate profile `r` is reduced to the constant profile
   `w(r) ^ 2 / 2`, `w(r) = 189 r_P + 432 r_G + 90 r_W + 189 r_M` (`CSSTower.weightedRate`).
   Every nonnegative profile with `w(r) < 1 / 450` is inside the threshold surface of this
   recurrence and is tolerated by the tower; with the box `[0, 1 / 327645)^4`
   (`CSSTower.box_subset_thresholdRegion_towerQ`) this exhibits a threshold region that is not
   a box: a wait rate of `1 / 50000` alone is tolerated (`CSSTower.toleratesProfile_wait`),
   six times the scalar threshold.
4. **Theorem 14.7 with the threshold of eq. (14.61)**
   (`CSSTower.towerQ_born_toleratesRate_of_lt_fixedThreshold`, `CSSTower.fixedThreshold_pairs`):
   the malignant-set criterion of `MalignantEnumerator.toleratesRate_of_lt_fixedThreshold` applied
   to the quantum tower, with the counts `M_2 = C(810, 2)` of its malignant family; the threshold
   of (14.61) for these counts is exactly `1 / 327645`.
   **A smaller malignant family** (`CSSTower.refinedPairs`, `CSSTower.levelReductionR`): two
   faults inside the EC gadget of one output link of `j` make the next location bad, so that
   Procedure 14.1 cuts that EC from the exRec of `j`; such pairs are never malignant for `j`
   (`CSSTower.exists_disjoint_witness_refined`). Removing them leaves at most `295425` malignant
   pairs per location (`CSSTower.card_refinedPairs_le`), and the unconditional threshold of the
   quantum tower improves to `1 / 295425` (`CSSTower.towerQ_born_statDist_le_refined`,
   `CSSTower.towerQ_born_toleratesRate_refined`,
   `CSSTower.towerQ_born_toleratesRate_of_lt_refined`).
5. **Dephasing on the quantum tower** (`CSSTower.towerQ_deph_born_statDist_le`,
   `CSSTower.towerQ_deph_born_threshold`, `CSSTower.Circuit.bornLaw_add_zflip_prep`): the
   dephasing threshold of `WaitReset.deph_tower_statDist_le`, stated for the Born-rule outcome
   distributions of the quantum tower `towerQ` (the dephasing channel is a mixture of `Z` Kraus
   operators), and a stored `|0⟩` stays fresh under `Z` faults in the Born rule.

## Restrictions

* Everything is about the CSS tower of `FTQCLean.FT.Tower.QuantumTower`: Steane code, `t = 1`,
  circuits of `|0⟩`/`|+⟩` preparations, `CNOT`s, waits and `Z`/`X` measurements that act on
  prepared qubits, Pauli faults fixed by the adversary's hidden variable. No `H`, `S` or `T`.
* The bad locations of the tower are found by counting faults (Procedure 14.1 with the criterion
  of Definition 14.4). The refined family removes only the pairs that this procedure can never
  charge to `j`; genuine minimal malignant sets (pairs that actually make the exRec incorrect,
  Definition 14.7) would need a semantic criterion for bad locations and computer-assisted counts.
* The per-kind counts bound the gadget of a location by the largest count of each kind over the
  four gadget types, and do not distinguish the kind of the simulated location (the tower turns
  some waits into preparations, `CSSTower.fixC`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Section 10.3, Section 14.3.2, Theorem 14.7 and eq. (14.61),
Section 15.4.3.
-/

open Finset

namespace CSSTower

/-! ### Born-rule level reduction -/

section Born

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Level reduction for the quantum circuits** (Gottesman, Lemma 14.5 and Theorem 14.6 for the
Born-rule semantics): `FT(D')` and `D` form a `LevelReduction` between the quantum noisy circuits
`qnoisy`, whose outcome distributions are the Born rule of the quantum circuits with Pauli
faults; bad locations and malignant sets are those of `CSSTower.levelReduction` for `D'`. -/
noncomputable def levelReductionB (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (qnoisy (ft false (fixC D))) (qnoisy D) where
  bad := (levelReductionQ D hD).bad
  malignant := (levelReductionQ D hD).malignant
  sim {Φ} r := by
    obtain ⟨r', h⟩ := (levelReductionQ D hD).sim (Φ := Φ) r
    refine ⟨r', ?_⟩
    change D.bornLaw r'.val = (ft false (fixC D)).bornLaw r.val
    rw [D.bornLaw_eq_lawOf hD,
      (ft false (fixC D)).bornLaw_eq_lawOf (prepFirst_ftProg (prepFirstS_fixC D hD))]
    exact h
  exists_disjoint_witness := (levelReductionQ D hD).exists_disjoint_witness

theorem levelReductionB_malignant (D : Circuit Out) (hD : PrepFirst ∅ D.prog) (j : D.L) :
    (levelReductionB D hD).malignant j =
      ((wir (fixC D).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        fun _ => false).powersetCard 2 := rfl

/-- The Born-rule level reductions of the levels of the quantum tower. -/
noncomputable def towerLevelReductionB (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (k : ℕ) :
    LevelReduction (qnoisy (towerQ C (k + 1))) (qnoisy (towerQ C k)) :=
  levelReductionB (towerQ C k) (prepFirst_towerQ C hC k)

variable {I : Type} [Fintype I]

/-- **Every level of the quantum tower reduces the rate `q` to `C(810, 2) q ^ 2`**, in the
Born-rule semantics. -/
theorem towerQ_levelReduces (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (k : ℕ) {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I (qnoisy (towerQ C (k + 1))) (qnoisy (towerQ C k)) q
      (((810 : ℕ).choose (1 + 1) : ℝ) * q ^ (1 + 1)) :=
  (towerLevelReductionB C hC k).levelReduces_choose
    (fun j => (wir (fixC (towerQ C k)).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ => subset_rfl) (fun j => card_exRec_le (fixC (towerQ C k)) j _) hq

theorem choose_810_two : ((810 : ℕ).choose (1 + 1) : ℝ) = 327645 := by
  norm_num [Nat.choose_two_right]

/-- **Theorem 10.4 with its overhead, for the quantum tower** (Gottesman, Theorem 10.4, p. 173,
and Section 14.3.2, pp. 271–272): for `0 < p < 1 / 327645` and `ε > 0`, some level `l` of the
quantum tower of a CSS circuit `C` with `T` locations has a Born-rule outcome distribution within
`ε` of the ideal one under every adversarial local stochastic Pauli noise of rate `p`, and has at
most `450 x ^ (log₂ 450) T` locations, `x = max 1 (log (T / (327645 ε)) / log (1 / (327645 p)))`.
-/
theorem towerQ_born_exists_level_statDist_le_and_card_le (C : Circuit Out)
    (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 327645) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (qnoisy (towerQ C l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (qnoisy C).ideal ≤ ε) ∧
      (Fintype.card (towerQ C l).L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card C.L / (327645 * ε)) / Real.log (1 / (327645 * p)))
          ^ Real.logb 2 450 * Fintype.card C.L := by
  have h := exists_level_totalVariationDistance_le_and_card_le (Loc := fun k => (towerQ C k).L)
      (I := I)
    (fun k => qnoisy (towerQ C k)) (c := 327645) (by norm_num) hp0 hp
    (fun k q hq _ => by
      have := towerQ_levelReduces (I := I) C hC k hq
      rwa [choose_810_two] at this)
    (B := 450) (by norm_num) (fun k => card_ft_le false (fixC (towerQ C k))) hε
  exact_mod_cast h

/-- `log₂ 450 ≤ 9`. -/
theorem logb_two_450_le_nine : Real.logb 2 450 ≤ 9 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
  norm_num

/-- **The polylogarithmic overhead of the quantum tower, explicitly**: for `0 < p < 1 / 327645`
and `ε > 0` some level of the quantum tower is `ε`-accurate under every adversarial local
stochastic Pauli noise of rate `p` and has at most `450 x ^ 9 T` locations, with
`x = max 1 (log (T / (327645 ε)) / log (1 / (327645 p)))`; that is, `O(T log ^ 9 (T / ε))`
locations for a fixed `p` (Gottesman, Theorem 10.4: "`O(T polylog (T / ε))`"). -/
theorem towerQ_born_exists_level_card_le_pow_nine (C : Circuit Out)
    (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 327645) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (qnoisy (towerQ C l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (qnoisy C).ideal ≤ ε) ∧
      (Fintype.card (towerQ C l).L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card C.L / (327645 * ε)) / Real.log (1 / (327645 * p))) ^ 9 *
          Fintype.card C.L := by
  obtain ⟨l, h1, h2⟩ :=
    towerQ_born_exists_level_statDist_le_and_card_le (I := I) C hC hp0 hp hε
  refine ⟨l, h1, h2.trans ?_⟩
  set x := max 1 (Real.log (Fintype.card C.L / (327645 * ε)) / Real.log (1 / (327645 * p)))
  have hx : 1 ≤ x := le_max_left _ _
  have hpow : x ^ Real.logb 2 450 ≤ x ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by exact_mod_cast logb_two_450_le_nine)
  gcongr

end Born

/-! ### Kinds of locations -/

section Kind

/-- **The kind of a location** (Gottesman, Definition 10.1): preparation, gate (`CNOT`),
measurement or wait. -/
def Op.kind {Q : Type} : Op Q → LocKind
  | .prep _ => .prep
  | .cnot _ _ _ => .gate
  | .meas _ => .meas
  | .wait _ => .wait

variable {Out : Type}

/-- **The kind of the location with label `l`** of a circuit: the kind of the unique location of
the program with this label (`CSSTower.Circuit.kindAt_eq`). -/
def Circuit.kindAt (C : Circuit Out) (l : C.L) : LocKind :=
  ((C.prog.find? fun x => decide (x.1 = l)).map fun x => x.2.kind).getD .wait

theorem Circuit.kindAt_eq {C : Circuit Out} {l : C.L} {op : Op C.Q} (h : (l, op) ∈ C.prog) :
    C.kindAt l = op.kind := by
  unfold Circuit.kindAt
  cases hf : C.prog.find? (fun x => decide (x.1 = l)) with
  | none =>
    have := List.find?_eq_none.mp hf (l, op) h
    simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hx1 : x.1 = l := by simpa using List.find?_some hf
    obtain rfl := List.inj_on_of_nodup_map C.nodup hx h hx1
    rfl

/-- The kinds of the locations of `P0` (`CSSTower.pOp`). -/
def pKind : PLoc → LocKind
  | Sum.inl (_, Sum.inl _) => .prep
  | Sum.inl (_, Sum.inr _) => .gate
  | Sum.inr (_, false, _) => .gate
  | Sum.inr (_, true, _) => .meas

/-- The kinds of the locations of a coupling gadget (`CSSTower.hOp`), and of a half of an EC
gadget: 21 preparations, 48 `CNOT`s and 21 measurements. -/
def hKind : HLoc → LocKind
  | Sum.inl p => pKind p
  | Sum.inr (false, _) => .gate
  | Sum.inr (true, _) => .meas

/-- The kinds of the locations of the gadget of a location of kind `κ` (`CSSTower.gadOp`). -/
def gadKind : LocKind → HLoc → LocKind
  | .prep, Sum.inl p => pKind p
  | .prep, Sum.inr _ => .wait
  | .gate, Sum.inl _ => .wait
  | .gate, Sum.inr (false, _) => .gate
  | .gate, Sum.inr (true, _) => .wait
  | .meas, g => hKind g
  | .wait, _ => .wait

variable {B : Type}

theorem kind_pOp (blk : Fin 3 → B) (hblk : Function.Injective blk) (p : PLoc) :
    (pOp blk hblk p).kind = pKind p := by
  rcases p with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · rfl
  · rfl
  · cases b <;> rfl

theorem kind_hOp (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (g : HLoc) : (hOp d blk hblk hd g).kind = hKind g := by
  rcases g with p | ⟨b, i⟩
  · exact kind_pOp blk hblk p
  · cases b <;> rfl

theorem kind_gadOp {Q L Lk : Type} (l : L) (op : Op Q) (g : HLoc) :
    (gadOp (Lk := Lk) l op g).kind = gadKind op.kind g := by
  cases op with
  | prep q =>
    rcases g with p | x
    · exact kind_pOp _ (prepBlk_injective q l) p
    · rfl
  | cnot a c h =>
    rcases g with p | ⟨b, i⟩
    · rfl
    · cases b <;> rfl
  | meas q => exact kind_hOp _ _ (gb_injective l) (fun c h => by simp [gb] at h) g
  | wait q =>
    rcases g with p | ⟨b, i⟩
    · rfl
    · cases b <;> rfl

/-- **The kind of a gadget location of `FT(D)`**: the location `g` of the gadget of `j` has the
kind `gadKind κ g`, where `κ` is the kind of `j`. -/
theorem kindAt_ft_gad (o : Bool) (D : Circuit Out) (j : D.L) (g : HLoc) :
    (ft o D).kindAt (Sum.inr ⟨j, g⟩) = gadKind (D.kindAt j) g := by
  obtain ⟨⟨j', op⟩, hmem, hj⟩ := List.mem_map.mp (D.complete j)
  simp only at hj
  subst hj
  have h : ((Sum.inr ⟨j', g⟩ : Site D.prog), gadOp j' op g) ∈ (ft o D).prog := by
    change _ ∈ ftProg D.prog
    refine List.mem_flatMap.mpr ⟨(j', op), hmem, ?_⟩
    rw [blockProg]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  rw [Circuit.kindAt_eq h, Circuit.kindAt_eq hmem]
  exact kind_gadOp (Q := D.Q) (L := D.L) (Lk := Lnk D.prog) j' op g

/-- **The kind of an EC location of `FT(D)`**: the location `(h, g)` of the EC gadget of a link
has the kind `hKind g`. -/
theorem kindAt_ft_ec (o : Bool) (D : Circuit Out) (k : Lnk D.prog) (a : Bool × HLoc) :
    (ft o D).kindAt (Sum.inl (k, a)) = hKind a.2 := by
  obtain ⟨⟨l, q⟩, hk⟩ := k
  obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs hk.1
  obtain ⟨⟨l', op⟩, hmem', he⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [Op.supp_toBit] at hq
  obtain ⟨h, g⟩ := a
  have hE : ((Sum.inl (⟨(l', q), hk⟩, (h, g)) : Site D.prog),
      ecOp q (⟨(l', q), hk⟩ : Lnk D.prog) h g) ∈ ecProg D.prog ⟨(l', q), hk⟩ := by
    rw [ecProg]
    cases h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  have hF : ((Sum.inl (⟨(l', q), hk⟩, (h, g)) : Site D.prog),
      ecOp q (⟨(l', q), hk⟩ : Lnk D.prog) h g) ∈ (ft o D).prog := by
    change _ ∈ ftProg D.prog
    refine List.mem_flatMap.mpr ⟨(l', op), hmem', ?_⟩
    rw [blockProg]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)
    rw [dite_eq_left hk]
    exact hE
  rw [Circuit.kindAt_eq hF]
  exact kind_hOp _ _ _ _ g

end Kind

/-! ### Counting the kinds of an exRec -/

section Count

theorem sum_hKind (r : LocKind → ℝ) :
    ∑ g : HLoc, r (hKind g) = 21 * r .prep + 48 * r .gate + 21 * r .meas := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, hKind, pKind]
  ring

/-- The gadget of a location has, counted with the rates, at most 21 preparations, 48 `CNOT`s,
90 waits and 21 measurements, whatever its kind. -/
theorem sum_gadKind_le {r : LocKind → ℝ} (hr : 0 ≤ r) (κ : LocKind) :
    ∑ g : HLoc, r (gadKind κ g) ≤
      21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas := by
  have h1 : 0 ≤ r .prep := hr .prep
  have h2 : 0 ≤ r .gate := hr .gate
  have h3 : 0 ≤ r .wait := hr .wait
  have h4 : 0 ≤ r .meas := hr .meas
  cases κ <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, gadKind, hKind, pKind] <;> linarith

/-- **The weighted rate of a profile**: `189 r_P + 432 r_G + 90 r_W + 189 r_M`, the largest
total rate of the locations of an exRec of the tower (`CSSTower.sum_exRec_kind_le`). -/
def weightedRate (r : LocKind → ℝ) : ℝ :=
  189 * r .prep + 432 * r .gate + 90 * r .wait + 189 * r .meas

theorem weightedRate_nonneg {r : LocKind → ℝ} (hr : 0 ≤ r) : 0 ≤ weightedRate r := by
  have h1 : 0 ≤ r .prep := hr .prep
  have h2 : 0 ≤ r .gate := hr .gate
  have h3 : 0 ≤ r .wait := hr .wait
  have h4 : 0 ≤ r .meas := hr .meas
  unfold weightedRate
  positivity

theorem weightedRate_const (c : ℝ) : weightedRate (fun _ => c) = 900 * c := by
  unfold weightedRate
  ring

variable {Out : Type}

/-- **The kinds of an exRec of `FT(D)`, counted with the rates**: the total rate of the locations
of the exRec of `j` (four EC gadgets of 42 preparations, 96 `CNOT`s and 42 measurements, and the
gadget of `j`) is at most `weightedRate r` when the rate of a location of kind `κ` is `r κ`. -/
theorem sum_exRec_kind_le (o : Bool) (D : Circuit Out) (j : D.L) {r : LocKind → ℝ}
    (hr : 0 ≤ r) :
    ∑ x ∈ (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false),
      r ((ft o D).kindAt x) ≤ weightedRate r := by
  classical
  set W := wir D.nodup
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j ∨ W.prod k = j with hK
  set U₁ : Finset (Site D.prog) := (K ×ˢ (univ : Finset (Bool × HLoc))).map
    ⟨fun p => DagExRec.Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := DagExRec.Site.ec_injective2 h
      exact Prod.ext h1 h2⟩
  set U₂ : Finset (Site D.prog) := (univ : Finset HLoc).map
    ⟨DagExRec.Site.gad (Lk := Lnk D.prog) (Le := Bool × HLoc) (Lg := fun _ => HLoc) j,
      DagExRec.Site.gad_injective j⟩
  set f : Site D.prog → ℝ := fun x => r ((ft o D).kindAt x)
  have hf : ∀ x, 0 ≤ f x := fun x => hr _
  have hsub : W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false) ⊆ U₁ ∪ U₂ := by
    rintro (⟨k, a⟩ | ⟨j', a⟩) hx <;> rw [DagExRec.Wiring.mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site D.prog) = DagExRec.Site.ec k a from rfl,
        DagExRec.Wiring.inExRec_ec] at hx
      exact mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j', a⟩ : Site D.prog) = DagExRec.Site.gad j' a from rfl,
        DagExRec.Wiring.inExRec_gad] at hx
      subst hx
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  have hU₁ : ∑ x ∈ U₁, f x = #K * (2 * (21 * r .prep + 48 * r .gate + 21 * r .meas)) := by
    rw [sum_map, sum_product]
    have hin : ∀ k : Lnk D.prog, ∑ a : Bool × HLoc, f (DagExRec.Site.ec k a) =
        2 * (21 * r .prep + 48 * r .gate + 21 * r .meas) := by
      intro k
      change ∑ a : Bool × HLoc, r ((ft o D).kindAt (Sum.inl (k, a))) = _
      simp_rw [kindAt_ft_ec]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_hKind]
      ring
    calc _ = ∑ _k ∈ K, 2 * (21 * r .prep + 48 * r .gate + 21 * r .meas) :=
          sum_congr rfl fun k _ => hin k
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hU₂ : ∑ x ∈ U₂, f x ≤ 21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas := by
    rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, f]
    change ∑ g : HLoc, r ((ft o D).kindAt (Sum.inr ⟨j, g⟩)) ≤ _
    simp_rw [kindAt_ft_gad]
    exact sum_gadKind_le hr _
  have hdeg : #K ≤ 4 := BitTower.deg_wiring_le (nodup_skel' D.nodup) j
  have hdeg' : (#K : ℝ) ≤ 4 := by exact_mod_cast hdeg
  have h0 : 0 ≤ 21 * r .prep + 48 * r .gate + 21 * r .meas := by
    have h1 : 0 ≤ r .prep := hr .prep
    have h2 : 0 ≤ r .gate := hr .gate
    have h4 : 0 ≤ r .meas := hr .meas
    positivity
  calc ∑ x ∈ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false), f x
      ≤ ∑ x ∈ U₁ ∪ U₂, f x := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x
    _ ≤ ∑ x ∈ U₁, f x + ∑ x ∈ U₂, f x := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)
    _ ≤ 4 * (2 * (21 * r .prep + 48 * r .gate + 21 * r .meas)) +
        (21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas) := by
        rw [hU₁]
        exact add_le_add (mul_le_mul_of_nonneg_right hdeg' (by positivity)) hU₂
    _ = weightedRate r := by unfold weightedRate; ring

end Count

/-! ### The threshold surface of the quantum tower -/

section Surface

/-- The sum over the pairs of a set of the products of nonnegative weights is at most half the
square of the total weight. -/
theorem sum_powersetCard_two_le_sq {α : Type*} (E : Finset α) (f : α → ℝ) :
    ∑ S ∈ E.powersetCard 2, ∏ x ∈ S, f x ≤ (∑ x ∈ E, f x) ^ 2 / 2 := by
  rw [PostSelect.sum_powersetCard_two]
  have : 0 ≤ ∑ x ∈ E, f x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  linarith

/-- **The recurrence of the rate profiles of the quantum tower**: a profile `r` becomes the
constant profile `weightedRate r ^ 2 / 2`. -/
noncomputable def profileStep (r : LocKind → ℝ) : LocKind → ℝ :=
  fun _ => weightedRate r ^ 2 / 2

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- The rate after reduction of every location, computed with the profile `r`, is at most
`weightedRate r ^ 2 / 2`. -/
theorem rate_levelReductionB_le (D : Circuit Out) (hD : PrepFirst ∅ D.prog) {r : LocKind → ℝ}
    (hr : 0 ≤ r) (j : D.L) :
    (levelReductionB D hD).rate (fun l => r ((ft false (fixC D)).kindAt l)) j ≤
      weightedRate r ^ 2 / 2 := by
  unfold LevelReduction.rate
  rw [levelReductionB_malignant]
  refine (sum_powersetCard_two_le_sq _ _).trans ?_
  have h := sum_exRec_kind_le false (fixC D) j hr
  have h0 : 0 ≤ ∑ x ∈ (wir (fixC D).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      (fun _ => false), r ((ft false (fixC D)).kindAt x) := sum_nonneg fun x _ => hr _
  gcongr

variable {I : Type} [Fintype I]

/-- **Level reduction with rate profiles for the quantum tower** (Gottesman, Section 10.3 and
Theorem 14.6 with rates depending on the kind of location): every level of the Born-rule tower
maps the profile `r ≥ 0` (rate at most `r κ` at a location of kind `κ`) to the profile
`profileStep r`. -/
theorem towerQ_profileReduces (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (k : ℕ)
    {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (qnoisy (towerQ C (k + 1))) (qnoisy (towerQ C k))
      (towerQ C (k + 1)).kindAt (towerQ C k).kindAt r (profileStep r) :=
  (towerLevelReductionB C hC k).profileReduces fun L =>
    rate_levelReductionB_le (towerQ C k) (prepFirst_towerQ C hC k) hr L

theorem mapsTo_profileStep : Set.MapsTo profileStep {x | 0 ≤ x} {x | 0 ≤ x} :=
  fun _ _ _ => by unfold profileStep; positivity

/-- **The profiles with `weightedRate r < 1 / 450` are inside the threshold surface** of the
recurrence `profileStep` (Gottesman, Section 14.7.6): the weighted rate `s` becomes `450 s ^ 2`,
so it decreases geometrically below `1 / 450`. -/
theorem insideThresholdSurface_profileStep {r : LocKind → ℝ} (hr : 0 ≤ r)
    (hw : weightedRate r < 1 / 450) : InsideThresholdSurface profileStep r := by
  set s₀ := weightedRate r
  set θ := 450 * s₀
  have hs₀ : 0 ≤ s₀ := weightedRate_nonneg hr
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  set b : ℕ → ℝ := fun n => weightedRate (profileStep^[n] r)
  have hb_succ : ∀ n, b (n + 1) = 450 * b n ^ 2 := fun n => by
    simp only [b, Function.iterate_succ_apply']
    unfold profileStep
    rw [weightedRate_const]
    ring
  have hb : ∀ n, 0 ≤ b n ∧ b n ≤ θ ^ n * s₀ := by
    intro n
    induction n with
    | zero => exact ⟨hs₀, by simp [b, s₀]⟩
    | succ n ih =>
      obtain ⟨h0, h1⟩ := ih
      have hle : b n ≤ s₀ := h1.trans (mul_le_of_le_one_left hs₀ (pow_le_one₀ hθ0 hθ1.le))
      refine ⟨by rw [hb_succ]; positivity, ?_⟩
      rw [hb_succ, pow_succ]
      calc 450 * b n ^ 2 = (450 * b n) * b n := by ring
        _ ≤ (450 * s₀) * (θ ^ n * s₀) := by gcongr
        _ = θ ^ n * θ * s₀ := by ring
  have hbt : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n => θ ^ n * s₀) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const s₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun n => (hb n).1)
      fun n => (hb n).2
  unfold InsideThresholdSurface
  rw [tendsto_pi_nhds]
  intro κ
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have he : (fun n => (profileStep^[n + 1] r) κ) = fun n => b n ^ 2 / 2 := by
    funext n
    rw [Function.iterate_succ_apply']
    rfl
  rw [he]
  simpa using (hbt.pow 2).div_const 2

/-- **The quantum tower tolerates every rate profile with `weightedRate r < 1 / 450`**
(Gottesman, Section 10.3: the threshold is a surface in the space of the rates
`(p_P, p_G, p_W, p_M)`): if `189 r_P + 432 r_G + 90 r_W + 189 r_M < 1 / 450`, every accuracy is
reached by all high levels of the Born-rule tower, under every adversarial local stochastic Pauli
noise whose rate at a location of kind `κ` is at most `r κ`. -/
theorem towerQ_born_toleratesProfile (C : Circuit Out) (hC : PrepFirst ∅ C.prog)
    {r : LocKind → ℝ} (hr : 0 ≤ r) (hw : weightedRate r < 1 / 450) :
    ToleratesProfile (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k))
      (fun k => (towerQ C k).kindAt) r :=
  toleratesProfile_of_insideThresholdSurface (Loc := fun k => (towerQ C k).L)
    mapsTo_profileStep (fun k _ hr' => towerQ_profileReduces C hC k hr') hr
    (insideThresholdSurface_profileStep hr hw)

/-- **A half-space inside the threshold region of the quantum tower.** -/
theorem halfSpace_subset_thresholdRegion (C : Circuit Out) (hC : PrepFirst ∅ C.prog) :
    {r : LocKind → ℝ | 0 ≤ r ∧ weightedRate r < 1 / 450} ⊆
      thresholdRegion (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k))
        (fun k => (towerQ C k).kindAt) :=
  fun _ hr => ⟨hr.1, towerQ_born_toleratesProfile C hC hr.1 hr.2⟩

/-- **The box around the noiseless point inside the threshold region of the quantum tower**:
every nonnegative profile with all rates below `p_th = 1 / 327645`. -/
theorem box_subset_thresholdRegion_towerQ (C : Circuit Out) (hC : PrepFirst ∅ C.prog) :
    {r : LocKind → ℝ | 0 ≤ r ∧ ∀ κ, r κ < towerThreshold} ⊆
      thresholdRegion (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k))
        (fun k => (towerQ C k).kindAt) := by
  intro r hr
  have : Nonempty LocKind := ⟨.prep⟩
  exact box_subset_thresholdRegion (Loc := fun k => (towerQ C k).L)
    (towerLevelReductionB C hC) (t := 1) (A := 810) one_ne_zero (by norm_num)
    (fun k j => (wir (fixC (towerQ C k)).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (fixC (towerQ C k)) j _) hr.1 hr.2

/-- **The threshold region of the quantum tower is not a box**: the profile with wait rate
`1 / 50000` and no other faults is tolerated, although `1 / 50000` exceeds six times the scalar
threshold `p_th = 1 / 327645` of the tower. -/
theorem toleratesProfile_wait (C : Circuit Out) (hC : PrepFirst ∅ C.prog) :
    6 * towerThreshold < 1 / 50000 ∧
      ToleratesProfile (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k))
        (fun k => (towerQ C k).kindAt) fun κ => if κ = .wait then 1 / 50000 else 0 := by
  refine ⟨by rw [towerThreshold_eq]; norm_num, towerQ_born_toleratesProfile C hC ?_ ?_⟩
  · intro κ
    change (0 : ℝ) ≤ if κ = .wait then 1 / 50000 else 0
    split_ifs <;> norm_num
  · simp [weightedRate]
    norm_num

end Surface

/-! ### Theorem 14.7 with the threshold of eq. (14.61) -/

section Malignant

/-- The counts of a family of malignant sets made of `c` pairs: `M_2 = c`, no other sizes. -/
noncomputable def pairCountsOf (c : ℝ) (r : ℕ) : ℝ :=
  if r = 2 then c else 0

/-- The counts of the malignant sets of the quantum tower: `M_2 = C(810, 2) = 327645` pairs of
locations of an exRec, no other sizes. -/
noncomputable abbrev pairCounts : ℕ → ℝ :=
  pairCountsOf 327645

theorem pairCountsOf_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℕ) : 0 ≤ pairCountsOf c r := by
  unfold pairCountsOf
  split_ifs <;> linarith

theorem poly_pairCountsOf (c q : ℝ) :
    MalignantEnumerator.poly (pairCountsOf c) 1 2 q = c * q ^ 2 := by
  simp [MalignantEnumerator.poly, pairCountsOf]

/-- **The threshold of eq. (14.61) for `c` pairs is `1 / c`** (for `c ≥ 1`): the largest
solution of `p > c p ^ 2` in `(0, 1)`. -/
theorem fixedThreshold_pairCountsOf {c : ℝ} (hc : 1 ≤ c) :
    MalignantEnumerator.fixedThreshold (pairCountsOf c) 1 2 = 1 / c := by
  have hc0 : 0 < c := by linarith
  have hM := pairCountsOf_nonneg hc0.le
  apply le_antisymm
  · by_contra h
    push Not at h
    have := MalignantEnumerator.poly_lt_of_lt_fixedThreshold hM le_rfl (by positivity) h
    rw [poly_pairCountsOf] at this
    have e : c * (1 / c) ^ 2 = 1 / c := by field_simp
    linarith
  · by_contra h
    push Not at h
    set f := MalignantEnumerator.fixedThreshold (pairCountsOf c) 1 2
    have hf0 : 0 < f := MalignantEnumerator.fixedThreshold_pos hM le_rfl
    have hc1 : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
    have h1 : f < (f + 1 / c) / 2 := by linarith
    have h2 : (f + 1 / c) / 2 < 1 := by linarith
    have h3 : (f + 1 / c) / 2 < 1 / c := by linarith
    have := MalignantEnumerator.le_poly_of_fixedThreshold_lt hM le_rfl h1 h2
    rw [poly_pairCountsOf] at this
    set x := (f + 1 / c) / 2
    have hx0 : 0 < x := by positivity
    have hcx : c * x < 1 := by
      calc c * x < c * (1 / c) := by gcongr
        _ = 1 := by field_simp
    nlinarith

/-- **The threshold of eq. (14.61) for the counts of the tower is `1 / 327645`**: the largest
solution of `p > 327645 p ^ 2` in `(0, 1)` is the scalar threshold of the tower. -/
theorem fixedThreshold_pairs :
    MalignantEnumerator.fixedThreshold pairCounts 1 2 = towerThreshold := by
  rw [towerThreshold_eq]
  exact fixedThreshold_pairCountsOf (by norm_num)

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Theorem 14.7 with the threshold of eq. (14.61), for the quantum tower** (Gottesman,
p. 273): the malignant-set criterion `MalignantEnumerator.toleratesRate_of_lt_fixedThreshold`
applies to the Born-rule tower with the counts `pairCounts` of its malignant sets (the pairs of
locations of an exRec, `M_2 ≤ C(810, 2)`): every rate below the threshold of (14.61) for these
counts is tolerated. That threshold is `1 / 327645` (`CSSTower.fixedThreshold_pairs`). -/
theorem towerQ_born_toleratesRate_of_lt_fixedThreshold (C : Circuit Out)
    (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold pairCounts 1 2) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (towerQ C k).L)
    (fun k => qnoisy (towerQ C k)) (towerLevelReductionB C hC) (ι := Unit)
    (fun _ => pairCounts) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2) le_rfl
    (fun k L S hS => (mem_powersetCard.mp hS).2.ge)
    (fun k L => ⟨(), fun q hq => by
      have h := (towerLevelReductionB C hC k).enumerator_le_choose_mul (t := 1) (A := 810)
        (E := (wir (fixC (towerQ C k)).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) L
          fun _ => false) subset_rfl (card_exRec_le (fixC (towerQ C k)) L _) hq
      rw [choose_810_two] at h
      rw [poly_pairCountsOf]
      exact h⟩)
    hp0 fun _ => hp

end Malignant

/-! ### A smaller malignant family: no pair inside one trailing EC -/

section Refined

variable {Out : Type}

/-- The locations of the EC gadget on the link `k` of `FT(C)` (both halves, 180 locations). -/
def ecSites {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} (k : Lnk P) :
    Finset (Site P) :=
  (univ : Finset (Bool × HLoc)).map ⟨fun a => DagExRec.Site.ec k a, fun _ _ h =>
    (DagExRec.Site.ec_injective2 h).2⟩

theorem card_ecSites {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (k : Lnk P) : #(ecSites k) = 180 := by
  simp [ecSites]

/-- **The refined malignant family of a location `j`**: the pairs of locations of its exRec that
do not both lie in the EC gadget of one output link of `j`. Two faults in a trailing EC make the
next location bad, so that Procedure 14.1 cuts this EC from the exRec of `j`
(`CSSTower.exists_disjoint_witness_refined`): such pairs are never malignant for `j`. -/
def refinedPairs (D : Circuit Out) (j : D.L) : Finset (Finset (Site D.prog)) :=
  ((wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
    fun _ => false).powersetCard 2 |>.filter fun S =>
      ∀ k : Lnk D.prog, (wir D.nodup).prod k = j → ¬ S ⊆ ecSites k

theorem mem_refinedPairs {D : Circuit Out} {j : D.L} {S : Finset (Site D.prog)} :
    S ∈ refinedPairs D j ↔
      S ∈ ((wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        fun _ => false).powersetCard 2 ∧
      ∀ k : Lnk D.prog, (wir D.nodup).prod k = j → ¬ S ⊆ ecSites k := by
  unfold refinedPairs
  exact mem_filter

/-- **Witnesses in the refined family** (Procedure 14.1, Section 14.4.1): the bad locations of a
fault path of `FT(D)` have pairwise disjoint witnesses in their refined malignant families. -/
theorem exists_disjoint_witness_refined (D : Circuit Out) (Φ : Finset (Site D.prog)) :
    ∃ g : D.L → Finset (Site D.prog),
      (∀ j ∈ badX D.nodup Φ, g j ∈ refinedPairs D j ∧ g j ⊆ Φ) ∧
        ∀ j ∈ badX D.nodup Φ, ∀ j' ∈ badX D.nodup Φ, j ≠ j' → Disjoint (g j) (g j') := by
  set W := wir D.nodup
  obtain ⟨g, hg, hd⟩ := W.exists_disjoint_witness (Le := Bool × HLoc) (Lg := fun _ => HLoc)
    (t := 1) Φ (T := badX D.nodup Φ) subset_rfl
  refine ⟨g, fun j hj => ⟨?_, (hg j hj).2⟩, hd⟩
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hg j hj).1
  refine mem_refinedPairs.mpr ⟨mem_powersetCard.mpr
    ⟨hsub.trans (W.exRec_anti fun _ h => absurd h (by simp)), hcard⟩, fun k hk hS => ?_⟩
  obtain ⟨x, hx⟩ : (g j).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, -, rfl⟩ := mem_map.mp (hS hx)
  have hin := W.mem_exRec.mp (hsub hx)
  change W.inExRec j _ (DagExRec.Site.ec k a) = true at hin
  rw [DagExRec.Wiring.inExRec_ec] at hin
  rcases hin with hc | ⟨-, hcut⟩
  · have := W.rk_lt k
    rw [hk, hc] at this
    exact lt_irrefl _ this
  · have hbad : W.cons k ∈ badX D.nodup Φ := by
      refine W.mem_bad_iff.mpr ?_
      rw [← hcard]
      refine card_le_card fun y hy => ?_
      obtain ⟨b, -, rfl⟩ := mem_map.mp (hS hy)
      exact mem_filter.mpr ⟨(hg j hj).2 hy, (W.inExRec_ec _ _ k b).mpr (Or.inl rfl)⟩
    have : decide (W.prod k = j ∧ W.cons k ∈ badX D.nodup Φ) = true :=
      decide_eq_true ⟨hk, hbad⟩
    rw [this] at hcut
    exact Bool.noConfusion hcut

/-- At most two links enter a location. -/
theorem card_in_le (D : Circuit Out) (j : D.L) :
    #(univ.filter fun k : Lnk D.prog => (wir D.nodup).cons k = j) ≤ 2 := by
  refine (card_le_card_of_injOn (fun k : Lnk D.prog => k.val.2)
    (t := (BitTower.outs (skel D.prog) j).toFinset) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)).trans
      ((List.toFinset_card_le _).trans (BitTower.length_outs_le _ j))
  · have hk := (mem_filter.mp hk).2
    rw [BitTower.wiring_cons] at hk
    rw [List.coe_toFinset]
    exact BitTower.mem_outs_of_nextUse (nodup_skel' D.nodup) (hk ▸ k.nextUse_eq)
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    rw [BitTower.wiring_cons] at hk hk'
    exact BitTower.link_eq_of_cons_eq (nodup_skel' D.nodup) h (hk.trans hk'.symm)

/-- At most two links leave a location. -/
theorem card_out_le (D : Circuit Out) (j : D.L) :
    #(univ.filter fun k : Lnk D.prog => (wir D.nodup).prod k = j) ≤ 2 := by
  refine (card_le_card_of_injOn (fun k : Lnk D.prog => k.val.2)
    (t := (BitTower.outs (skel D.prog) j).toFinset) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)).trans
      ((List.toFinset_card_le _).trans (BitTower.length_outs_le _ j))
  · have hk := (mem_filter.mp hk).2
    rw [BitTower.wiring_prod] at hk
    rw [List.coe_toFinset]
    exact hk ▸ k.property.1
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    rw [BitTower.wiring_prod] at hk hk'
    exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)

/-- **The refined count**: a location has at most `295425` refined malignant pairs, against
`C(810, 2) = 327645` pairs of its exRec. With `a ≤ 2` input and `b ≤ 2` output links the exRec
has at most `90 + 180 (a + b)` locations, and the `b C(180, 2)` pairs inside a trailing EC are
removed; the maximum is at `a = b = 2`. -/
theorem card_refinedPairs_le (D : Circuit Out) (j : D.L) : #(refinedPairs D j) ≤ 295425 := by
  classical
  set W := wir D.nodup
  set E := W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false
  set Kin := univ.filter fun k : Lnk D.prog => W.cons k = j
  set Kout := univ.filter fun k : Lnk D.prog => W.prod k = j
  set R := Kout.biUnion fun k => (ecSites k).powersetCard 2
  have hR : R ⊆ E.powersetCard 2 := by
    intro S hS
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hS
    obtain ⟨hSk, hc⟩ := mem_powersetCard.mp hS
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, hc⟩
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hSk hx)
    refine W.mem_exRec.mpr ((W.inExRec_ec _ _ k a).mpr (Or.inr ⟨(mem_filter.mp hk).2, rfl⟩))
  have hsub : refinedPairs D j ⊆ E.powersetCard 2 \ R := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_refinedPairs.mp hS
    refine mem_sdiff.mpr ⟨hS1, fun hR' => ?_⟩
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hR'
    exact hS2 k (mem_filter.mp hk).2 (mem_powersetCard.mp hS).1
  have hRcard : #R = #Kout * 16110 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k _ => by rw [card_powersetCard, card_ecSites], sum_const,
        smul_eq_mul]
      norm_num [Nat.choose_two_right]
    · intro k _ k' _ hne
      refine disjoint_left.mpr fun S hS hS' => ?_
      obtain ⟨hS1, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨a, -, ha⟩ := mem_map.mp (hS1 hx)
      obtain ⟨b, -, hb⟩ := mem_map.mp ((mem_powersetCard.mp hS').1 hx)
      exact hne (DagExRec.Site.ec_injective2 (ha.trans hb.symm)).1
  have hE : #E ≤ 90 + 180 * (#Kin + #Kout) := by
    refine (W.card_exRec_le j _).trans ?_
    have hdeg : W.deg j ≤ #Kin + #Kout := by
      unfold DagExRec.Wiring.deg
      rw [filter_or]
      exact card_union_le _ _
    simp only [Fintype.card_prod, Fintype.card_bool, card_HLoc]
    nlinarith
  have hcount : #(refinedPairs D j) ≤ (#E).choose 2 - #Kout * 16110 := by
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset hR, card_powersetCard, hRcard]
  have ha := card_in_le D j
  have hb := card_out_le D j
  have hC := Nat.choose_le_choose 2 hE
  interval_cases hKin : #Kin <;> interval_cases hKout : #Kout <;>
    norm_num [Nat.choose_two_right] at hC hcount ⊢ <;> omega

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction with the refined malignant family**, for the quantum circuits: the Born-rule
level reduction `CSSTower.levelReductionB` with the malignant pairs of `refinedPairs`. -/
noncomputable def levelReductionR (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (qnoisy (ft false (fixC D))) (qnoisy D) where
  bad := (levelReductionB D hD).bad
  malignant := refinedPairs (fixC D)
  sim := (levelReductionB D hD).sim
  exists_disjoint_witness Φ := exists_disjoint_witness_refined (fixC D) Φ

theorem enumerator_levelReductionR_le (D : Circuit Out) (hD : PrepFirst ∅ D.prog) (j : D.L)
    (q : ℝ) : (levelReductionR D hD).enumerator j q ≤ 295425 * q ^ 2 := by
  rw [(levelReductionR D hD).enumerator_eq_card_mul (t := 1)
    fun S hS => (mem_powersetCard.mp (mem_refinedPairs.mp hS).1).2]
  have h : (#(refinedPairs (fixC D) j) : ℝ) ≤ 295425 := by
    exact_mod_cast card_refinedPairs_le (fixC D) j
  change (#(refinedPairs (fixC D) j) : ℝ) * q ^ 2 ≤ _
  gcongr

variable {I : Type} [Fintype I]

/-- **The unconditional threshold of the quantum tower with the refined count**
(Gottesman, Theorem 14.7 with eq. (14.61), `M_2 ≤ 295425`): for `0 ≤ p ≤ 1 / 295425`, under
every adversarial local stochastic Pauli noise of rate at most `p` on the level `l` of the quantum
tower of `C`, the Born-rule outcome distribution is within `T (295425 p) ^ (2 ^ l) / 295425` of the
ideal one. The threshold `1 / 295425` improves on the all-pairs threshold `1 / 327645`. -/
theorem towerQ_born_statDist_le_refined (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 295425) (l : ℕ) (ν : AdvNoise (qnoisy (towerQ C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (qnoisy C).ideal ≤
      Fintype.card C.L * ((295425 * p) ^ (2 ^ l) / 295425) :=
  totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (towerQ C k).L)
    (fun k => qnoisy (towerQ C k)) (by norm_num) hp0 hp
    (fun k q hq _ => (levelReductionR (towerQ C k) (prepFirst_towerQ C hC k)).levelReduces
      fun L => enumerator_levelReductionR_le _ _ L q) l ν hν

/-- **Theorem 14.7 with the threshold of eq. (14.61) and the refined counts**: every rate below
the threshold of (14.61) for `M_2 = 295425`, which is `1 / 295425`
(`CSSTower.fixedThreshold_pairCountsOf`), is tolerated by the quantum tower. -/
theorem towerQ_born_toleratesRate_refined (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 < p) (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 295425) 1 2) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (towerQ C k).L)
    (fun k => qnoisy (towerQ C k))
    (fun k => levelReductionR (towerQ C k) (prepFirst_towerQ C hC k)) (ι := Unit)
    (fun _ => pairCountsOf 295425) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2)
    le_rfl (fun k L S hS => (mem_powersetCard.mp (mem_refinedPairs.mp hS).1).2.ge)
    (fun k L => ⟨(), fun q hq => by
      rw [poly_pairCountsOf]
      exact enumerator_levelReductionR_le _ _ L q⟩)
    hp0 fun _ => hp

/-- The refined threshold of the quantum tower, as a number: every `0 < p < 1 / 295425` is
tolerated. -/
theorem towerQ_born_toleratesRate_of_lt_refined (C : Circuit Out) (hC : PrepFirst ∅ C.prog)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 295425) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p :=
  towerQ_born_toleratesRate_refined C hC hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

end Refined

/-! ### Dephasing on the quantum tower -/

section Dephasing

open WaitReset

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The Born-rule outcome distribution under dephasing**: the quantum circuit `C` under any
adversarial local stochastic Pauli noise `ν` and, in addition, the dephasing channel
`ρ ↦ (1 - p_z) ρ + p_z Z ρ Z` on every qubit of every location; the outcome distribution of each
realization is the Born rule (`CSSTower.Circuit.bornLaw`) with the `Z` Kraus operators of the
dephasing as Pauli faults. -/
noncomputable def dephOutQ (C : Circuit Out) (pz : ℝ) (ν : AdvNoise (qnoisy C) I) (o : Out) :
    ℝ :=
  ∑ i, ∑ c : C.L → Bool × Bool, ν.w i * (∏ l, zCoin pz (c l)) *
    C.bornLaw ((ν.real i).val + fun l => zFault (c l)) o

theorem dephOutQ_eq (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (pz : ℝ)
    (ν : AdvNoise (qnoisy C) I) : dephOutQ C pz ν = dephOut C pz (advNoiseOfQ ν) := by
  funext o
  simp only [dephOutQ, dephOut, C.bornLaw_eq_lawOf hC]
  rfl

/-- **The dephasing threshold for the quantum tower** (Gottesman, Section 15.4.3, p. 295, for
the Born-rule tower `CSSTower.towerQ`): dephasing of strength `p_z` on every qubit of every
location of the level `l` of the quantum tower of a CSS circuit `C` with `T` locations, together
with any adversarial local stochastic Pauli noise of rate `p`, gives a Born-rule outcome
distribution within `T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the ideal Born-rule distribution
of `C`, provided `p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem towerQ_deph_born_statDist_le (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p pz : ℝ}
    (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (qnoisy (towerQ C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (dephOutQ (towerQ C l) pz ν) (qnoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_deph (towerQ C l) h0 h1 (advNoiseOfQ ν)
  rw [dephOutQ_eq _ (prepFirst_towerQ C hC l), ← hout, qnoisy_ideal, C.bornLaw_zero hC]
  exact towerQ_statDist_le C hC (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl

/-- **Weak dephasing is below threshold on the quantum tower**: if `p + 2 p_z < 1 / 327645`,
every accuracy `ε > 0` is reached by all high enough levels of the quantum tower, under dephasing
`p_z` and any adversarial local stochastic Pauli noise of rate `p`, in the Born rule. -/
theorem towerQ_deph_born_threshold (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p pz : ℝ}
    (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz < towerThreshold) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (J : Type) [Fintype J] (ν : AdvNoise (qnoisy (towerQ C l)) J),
      (∀ L, ν.rate L ≤ p) → totalVariationDistance (dephOutQ (towerQ C l) pz ν) (qnoisy C).ideal ≤
          ε := by
  obtain ⟨l₀, hl₀⟩ := exists_level_le 1 one_ne_zero (Nat.cast_nonneg (Fintype.card C.L))
    (thresholdRate_pos (by exact_mod_cast Nat.choose_pos (by norm_num : 2 ≤ 810)))
    (by linarith : 0 ≤ p + 2 * pz) hth hε
  refine ⟨l₀, fun l hl J _ ν hν => ?_⟩
  have h := towerQ_deph_born_statDist_le C hC hp0 h0 h1 hth.le l ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

omit [Fintype Out] in
/-- **A stored `|0⟩` stays fresh under dephasing, in the Born rule** (Gottesman, Section 15.4.3,
p. 295): for a circuit acting on prepared qubits, a `Z` fault right after a preparation of `|0⟩`
does not change the Born-rule outcome distribution, whatever the other Pauli faults. -/
theorem Circuit.bornLaw_add_zflip_prep (C : Circuit Out) (hC : PrepFirst ∅ C.prog)
    (F : C.L → Fault) {l : C.L} {q : C.Q} (hl : (l, Op.prep q) ∈ C.prog)
    (hb : C.basis l = false) :
    C.bornLaw (F + Pi.single l (zFault (true, false))) = C.bornLaw F := by
  rw [C.bornLaw_eq_lawOf hC, C.bornLaw_eq_lawOf hC]
  exact lawOf_outcome_add_zflip_prep C F hl hb

end Dephasing

end CSSTower
