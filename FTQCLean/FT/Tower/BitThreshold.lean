/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Repetition

/-!
# An unconditional concatenated threshold theorem for bit circuits

The multi-level threshold theorems of `FTQCLean.FT.GenericThreshold`
(`tvDist_le_thresholdRate_pow_of_exRecs`, `toleratesRate_of_lt_thresholdRate`) hold for any
tower of noisy circuits whose every level is a `LevelReduction` with malignant sets of `t + 1`
locations in exRecs of at most `A` locations. The generic exRec framework supplies one level only,
because its gadgets are not circuits of elementary locations. This file supplies **every** level
for a concrete class of circuits and a concrete code, so that the threshold theorem holds with no
hypothesis on the levels.

## What is proved

* **One level, for every circuit of the class** (`BitTower.levelReduction`): for every bit circuit
  `C` (`FTQCLean.FT.Tower.BitCircuit`) and every `t`, the simulation `FT(C)` by the repetition code
  of length `2 t + 1` (`FTQCLean.FT.Tower.Repetition`) and `C` form a `LevelReduction`. The bad
  locations are those of Procedure 14.1 with the criterion of Definition 14.4 on the wiring of `C`
  (`DagExRec.Wiring.bad`), the malignant sets of a location are the sets of `t + 1` locations of
  its exRec, and the exRecs have at most `A = 9 (2 t + 1)` locations (`BitTower.card_exRec_le`:
  a `CNOT` has two leading and two trailing EC gadgets of `2 (2 t + 1)` locations each).
* **Lemma 14.5** (`BitTower.exists_sim`): for every fault path `Φ` of `FT(C)` and every choice of
  faulty outputs at the locations of `Φ`, the run of `C` in which the bad locations are faulty
  (with outputs read off `FT(C)`) and all others ideal has the majority-decoded register of
  `FT(C)` as its register. The proof is the invariant of Gottesman's proof in positional form
  (`BitTower.Inv`): on every wire entering a good location, every wrong bit of the block sits at
  the position of a faulty location of the leading EC gadget of that location; Theorem 14.1 for a
  good exRec is then majority decoding of at most `t` wrong positions (`BitTower.inv_step`),
  using the positional forms of ECRP, ECCP, GPP, GCP, PCP and MCP of
  `FTQCLean.FT.Tower.Repetition` (`BitTower.ecrp`, …, `BitTower.mcp` are their counting forms).
* **The tower** (`BitTower.tower`): `C_0 = C`, `C_{k+1} = FT(C_k)` (Definition 14.9). Every level
  is a bit circuit, so every level is a `LevelReduction` of the shape the tower theorems need.
* **Theorem 14.7 and Theorem 10.4, unconditionally** (`BitTower.tower_statDist_le`,
  `BitTower.tower_toleratesRate`): below `p_th = A.choose (t + 1) ^ (-1 / t)`, the level `l`
  simulation of `C` under adversarial local stochastic noise of rate `p` has an outcome
  distribution within `T * p_th * (p / p_th) ^ ((t + 1) ^ l)` of the ideal outcome of `C`, `T` the
  number of locations of `C`. For `t = 1` (the 3-bit repetition code, `A = 27`):
  `p_th = 1 / C(27, 2) = 1 / 351`, and the bound is `T * (1 / 351) * (351 p) ^ (2 ^ l)`
  (`BitTower.tower_statDist_le_three`).
* **Correctness and overhead**: without faults every level computes the outcome of `C`
  (`BitTower.noisy_tower_ideal`); if every exRec has at most `t` faults the outcome is the ideal
  one (`BitTower.outcome_ft_eq_of_good`, Theorem 14.2); the level `l` has at most
  `(5 (2 t + 1)) ^ l * T` locations (`BitTower.card_tower_le`); and for `t = 1` the accuracy `ε`
  is reached with `O(polylog (T / ε))` overhead (`BitTower.tower_exists_level_three`, the full
  statement of Theorem 10.4).
* **The correct answer with high probability** (`BitTower.tower_prob_correct`): the outcome of the
  level `l` simulation is the ideal outcome of `C` with probability at least
  `1 - T * p_th * (p / p_th) ^ ((t + 1) ^ l)`.
* **Non-vacuity** (`BitTower.demo`, `BitTower.demo_statDist_le`): a 9-location circuit with a
  `NAND`, classical feedback and a `CNOT`, whose ideal outcome is computed by `decide`.

## Restrictions (explicit)

* **The bit-flip model.** Locations act on computational basis states (one-bit gates with
  classical control, among them `|0⟩` preparation and `X`; two-bit gates, among them `CNOT`;
  non-destructive `Z` measurement), and faults are arbitrary maps of basis states to basis states
  on the support of the faulty location (with an arbitrary recorded bit for a measurement). Phase
  errors, superpositions, `Toffoli` and non-Clifford gates are not covered; the code is the
  repetition code, which protects only against bit flips. In the classical reading this is
  von Neumann's setting with universal (`NAND`) gates. This is the smallest honest instance of the
  concatenated threshold theorem with a full tower; the quantum codes of the library (Steane,
  CSS) are used in `FTQCLean.FT.ExRec` for one level only.
* **Classical processing** (controls, majority votes, the final readout) is noiseless, as in
  Gottesman's model; there are no automatic wait locations (a bit is noisy only at the locations
  of the program acting on it; explicit `Instr.wait` locations can be inserted).
* **Adversarial local stochastic noise** with any finite hidden variable (`AdvNoise`), as in the
  library's tower theorems.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 10.6, 14.2–14.4, 14.9, 14.10, Theorem 14.1, Lemma 14.5,
Procedure 14.1, Theorems 14.6, 14.7 and eqs. (14.49), (14.50), (14.57).
-/

open Finset

namespace BitTower

/-! ### Bad exRecs and the positions of their faults -/

section Positions

variable {t : ℕ} {Q K L : Type} [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Instr Q K)}

variable (t P) in
/-- The position in its block of a location of `FT(C)`. -/
def idx : Site t P → Fin (2 * t + 1)
  | Sum.inl (_, Sum.inl i) => i
  | Sum.inl (_, Sum.inr i) => i
  | Sum.inr ⟨_, i⟩ => i

variable (t P) in
/-- The site is a location of the leading EC gadget of the location `j` on the bit `q`. -/
def leadB (j : L) (q : Q) : Site t P → Bool
  | Sum.inl (k, _) => decide (k.cons = j ∧ k.val.2 = q)
  | Sum.inr _ => false

variable (hP : (P.map Prod.fst).Nodup)

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4, on the wiring
of `C`. -/
abbrev badSet (Φ : Finset (Site t P)) : Finset L :=
  (wiring P hP).bad t Φ

/-- The positions of the faulty locations of the exRec of `j`, truncated as Procedure 14.1
decides. -/
def badIdx (Φ : Finset (Site t P)) (j : L) : Finset (Fin (2 * t + 1)) :=
  ((wiring P hP).faultsIn Φ j ((wiring P hP).cutOf t Φ j)).image (idx t P)

/-- The positions of the faulty locations of the leading EC gadget of `j` on the bit `q`. -/
def leadSet (Φ : Finset (Site t P)) (j : L) (q : Q) : Finset (Fin (2 * t + 1)) :=
  (Φ.filter fun s => leadB t P j q s = true).image (idx t P)

variable {hP}

/-- A good exRec has its faults at no more than `t` positions. -/
theorem card_badIdx_le {Φ : Finset (Site t P)} {j : L} (hj : j ∉ badSet hP Φ) :
    (badIdx hP Φ j).card ≤ t :=
  card_image_le.trans ((wiring P hP).card_faultsIn_le_of_notMem_bad hj)

omit [Fintype L] in
theorem leadSet_subset (Φ : Finset (Site t P)) (j : L) (q : Q) :
    leadSet Φ j q ⊆ badIdx hP Φ j := by
  intro i hi
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
  obtain ⟨hsΦ, hs⟩ := mem_filter.mp hs
  refine mem_image.mpr ⟨s, mem_filter.mpr ⟨hsΦ, ?_⟩, rfl⟩
  rcases s with ⟨k, a⟩ | ⟨j', i'⟩
  · simp only [leadB, decide_eq_true_eq] at hs
    exact ((wiring P hP).inExRec_ec j _ k a).mpr (Or.inl hs.1)
  · simp [leadB] at hs

theorem card_leadSet_le {Φ : Finset (Site t P)} {j : L} (hj : j ∉ badSet hP Φ) (q : Q) :
    (leadSet Φ j q).card ≤ t :=
  (card_le_card (leadSet_subset (hP := hP) Φ j q)).trans (card_badIdx_le hj)

omit [Fintype L] in
theorem gad_mem_badIdx {Φ : Finset (Site t P)} {j : L} {i : Fin (2 * t + 1)}
    (h : (DagExRec.Site.gad j i : Site t P) ∈ Φ) : i ∈ badIdx hP Φ j :=
  mem_image.mpr ⟨_, mem_filter.mpr ⟨h, ((wiring P hP).inExRec_gad (Le := ECLoc t)
    (Lg := fun _ => Fin (2 * t + 1)) j _ j i).mpr rfl⟩, rfl⟩

/-- A location of the trailing EC gadget of `l` on a link whose consumer is good lies in the exRec
of `l`, truncated as Procedure 14.1 decides. -/
theorem trail_mem_badIdx {Φ : Finset (Site t P)} {l : L} {k : Link P} (hk : k.val.1 = l)
    (hc : k.cons ∉ badSet hP Φ) {a : ECLoc t} (h : (DagExRec.Site.ec k a : Site t P) ∈ Φ) :
    idx t P (DagExRec.Site.ec k a) ∈ badIdx hP Φ l := by
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨h, ((wiring P hP).inExRec_ec l _ k a).mpr
    (Or.inr ⟨hk, ?_⟩)⟩, rfl⟩
  cases hcut : (wiring P hP).cutOf t Φ l k with
  | false => rfl
  | true =>
    exact absurd ((wiring P hP).cutBy_eq_true_iff.mp hcut).2 hc

omit [Fintype L] in
theorem ec_mem_leadSet {Φ : Finset (Site t P)} {k : Link P} {a : ECLoc t}
    (h : (DagExRec.Site.ec k a : Site t P) ∈ Φ) :
    idx t P (DagExRec.Site.ec k a) ∈ leadSet Φ k.cons k.val.2 :=
  mem_image.mpr ⟨_, mem_filter.mpr ⟨h, by simp [leadB, DagExRec.Site.ec]⟩, rfl⟩

end Positions

/-! ### Lemma 14.5 -/

section Simulation

variable {t : ℕ} {Q K L : Type} [DecidableEq Q] [DecidableEq K] [Fintype L]
  [DecidableEq L] {P : List (L × Instr Q K)}

variable (t P) in
/-- The part of `FT(C)` replacing the location `x`: its gadget and the EC gadgets of its
outgoing links. -/
def block (x : L × Instr Q K) : List (Site t P × FInstr t Q K) :=
  gadList t P x.1 x.2 ++ ecsOf t P x.1 x.2.supp

omit [DecidableEq K] [Fintype L] in
theorem ftProg_eq : ftProg t P = P.flatMap (block t P) := rfl

variable (t) in
/-- The faulty outputs given to a bad location of `C` in Lemma 14.5: the majority of every output
block of `FT(C)` after its EC gadget, and the decoded recorded bit for a measurement. -/
def faultVal : Instr Q K → St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1)) → Fault
  | .gate q _, s => (maj t fun i => s.x (q, i), false)
  | .gate2 a b _ _, s => (maj t fun i => s.x (a, i), maj t fun i => s.x (b, i))
  | .meas q c, s => (maj t fun i => s.x (q, i), dec t s.r c)

omit [DecidableEq K] in
theorem qfault_faultVal {ins : Instr Q K} {q : Q} (hq : q ∈ ins.supp)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) (x : Q → Bool) :
    ins.qfault (faultVal t ins s) x q = maj t fun i => s.x (q, i) := by
  cases ins with
  | gate2 a b h g =>
    simp only [Instr.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [Instr.qfault, faultVal, h]
    · simp [Instr.qfault, faultVal]
  | _ => simp_all [Instr.supp, Instr.qfault, faultVal]

/-- **The invariant of Lemma 14.5**, between the run of `C` with faults at the bad locations
(state `sk`) and the run of `FT(C)` (state `sf`), before the locations `rest`: the register of `C`
is the decoded register of `FT(C)`, and on every bit whose next location `j` is good, every wrong
bit of the block sits at the position of a faulty location of the leading EC gadget of `j` on
that bit. -/
def Inv (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site t P)) (rest : List (L × Instr Q K))
    (sk : St Q K) (sf : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) : Prop :=
  sk.r = dec t sf.r ∧ ∀ q j, firstUse rest q = some j → j ∉ badSet hP Φ →
    ∀ i, sf.x (q, i) ≠ sk.x q → i ∈ leadSet Φ j q

/-- The fault of the location `l` of `C` in Lemma 14.5: faulty with the outputs of `FT(C)` when
`l` is bad, ideal otherwise. -/
def stepFault (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site t P)) (l : L) (ins : Instr Q K)
    (s : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))) : Option Fault :=
  if l ∈ badSet hP Φ then some (faultVal t ins s) else none

/-- **One step of Lemma 14.5** (with Theorem 14.1 for the good exRec): the invariant is kept
through a location `l` of `C` and its part of `FT(C)`. A good location is ideal in `C`; a bad
one is faulty with the outputs of `FT(C)`. -/
theorem inv_step (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site t P)}
    {F' : Site t P → Option Fault} (hF' : ∀ s, s ∉ Φ → F' s = none)
    {pre rest : List (L × Instr Q K)} {l : L} {ins : Instr Q K}
    (hpre : pre ++ (l, ins) :: rest = P) {sk : St Q K}
    {sf : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))}
    (hinv : Inv hP Φ ((l, ins) :: rest) sk sf) :
    Inv hP Φ rest (ins.apply (stepFault hP Φ l ins (run (block t P (l, ins)) F' sf)) sk)
      (run (block t P (l, ins)) F' sf) := by
  obtain ⟨hreg, hblk⟩ := hinv
  have hconf : ∀ s, F' s ≠ none → s ∈ Φ := fun s h => by
    by_contra hs
    exact h (hF' s hs)
  have hnd : ((pre ++ (l, ins) :: rest).map Prod.fst).Nodup := hpre ▸ hP
  rw [List.map_append, List.nodup_append] at hnd
  have hlpre : l ∉ pre.map Prod.fst := fun h => hnd.2.2 l h l (by simp) rfl
  have hnext : ∀ q, nextUse P l q = firstUse rest q := fun q => hpre ▸ nextUse_append ins hlpre q
  have houts : outs P l = ins.supp := hpre ▸ outs_append ins hlpre
  set sg := run (gadList t P l ins) F' sf with hsg
  set sf₁ := run (block t P (l, ins)) F' sf with hsf₁
  have hsf₁' : sf₁ = run (ecsOf t P l ins.supp) F' sg := by
    rw [hsf₁, block, run_append]
  obtain ⟨hg1, -⟩ := slice_run_gadList t ins (fun i => (DagExRec.Site.gad l i : Site t P)) F' _
    (List.nodup_finRange _) sf
  have hgs : ∀ i, slice t i sg =
      ins.applyC (F' (DagExRec.Site.gad l i)) (dec t sf.r) (slice t i sf) := by
    intro i
    rw [hsg, gadList, hg1 i, ite_eq_left (List.mem_finRange i)]
  have hgx : ∀ q i, sg.x (q, i) =
      (ins.applyC (F' (DagExRec.Site.gad l i)) (dec t sf.r) (slice t i sf)).x q :=
    fun q i => congrArg (fun s => s.x q) (hgs i)
  have hgr : ∀ c i, sg.r (Sum.inl c, i) =
      (ins.applyC (F' (DagExRec.Site.gad l i)) (dec t sf.r) (slice t i sf)).r c :=
    fun c i => congrArg (fun s => s.r c) (hgs i)
  obtain ⟨he1, he2, he3⟩ := run_ecsOf l F' ins.supp ins.supp_nodup sg
  rw [← hsf₁'] at he1 he2 he3
  -- the inputs of a good location are correct outside the positions of its faults
  have hgood : l ∉ badSet hP Φ → ∀ q ∈ ins.supp, ∀ i, i ∉ badIdx hP Φ l →
      F' (DagExRec.Site.gad l i) = none ∧ ∀ q' ∈ ins.supp, sf.x (q', i) = sk.x q' := by
    intro hl q hq i hi
    refine ⟨?_, fun q' hq' => ?_⟩
    · by_contra h
      exact hi (gad_mem_badIdx (hconf _ h))
    · by_contra h
      have hfu : firstUse ((l, ins) :: rest) q' = some l := by simp [hq']
      exact hi (leadSet_subset Φ l q' (hblk q' l hfu hl i h))
  refine ⟨?_, fun q j hj hjb i hi => ?_⟩
  · -- the register
    funext c
    have hdec : dec t sf₁.r c = maj t fun i => sg.r (Sum.inl c, i) := by
      simp only [dec, he3]
    rw [hdec]
    cases ins with
    | meas q₀ c₀ =>
      by_cases hc : c = c₀
      · subst hc
        by_cases hl : l ∈ badSet hP Φ
        · simp only [Instr.apply, stepFault, ite_eq_left hl, Instr.applyC, Instr.rfault, faultVal,
            Function.update_self]
          rw [hdec]
        · simp only [Instr.apply, stepFault, ite_eq_right hl, Instr.applyC, Instr.ract,
            Function.update_self]
          refine (maj_eq_of_subset (W := badIdx hP Φ l) (fun i hi => ?_) (card_badIdx_le hl)).symm
          by_contra hib
          obtain ⟨h1, h2⟩ := hgood hl q₀ (by simp [Instr.supp]) i hib
          apply hi
          rw [hgr, h1]
          simp [Instr.applyC, Instr.ract, slice, h2 q₀ (by simp [Instr.supp])]
      · have hrc : ∀ i, sg.r (Sum.inl c, i) = sf.r (Sum.inl c, i) := by
          intro i
          rw [hgr]
          cases F' (DagExRec.Site.gad l i) <;>
            simp [Instr.applyC, Instr.ract, Instr.rfault, slice, hc]
        simp only [hrc]
        change _ = dec t sf.r c
        rw [← hreg]
        unfold stepFault
        split_ifs <;> simp [Instr.apply, Instr.applyC, Instr.ract, Instr.rfault, hc]
    | _ =>
      have hrc : ∀ i, sg.r (Sum.inl c, i) = sf.r (Sum.inl c, i) := by
        intro i
        rw [hgr]
        cases F' (DagExRec.Site.gad l i) <;> rfl
      simp only [hrc]
      change _ = dec t sf.r c
      rw [← hreg]
      unfold stepFault
      split_ifs <;> rfl
  · -- the blocks
    by_cases hq : q ∈ ins.supp
    · have hnq : nextUse P l q = some j := (hnext q).trans hj
      have hlink : IsLink P (l, q) := ⟨houts ▸ hq, by simp [hnq]⟩
      set k : Link P := ⟨(l, q), hlink⟩ with hk
      have hkc : k.cons = j := Option.some_inj.mp (k.nextUse_eq.symm.trans hnq)
      have hx : ∀ i, sf₁.x (q, i) =
          ecOut F' (smOf t P k) (scOf t P k) (fun i => sg.x (q, i)) i :=
        fun i => he1 q i hlink hq
      set m := maj t (recV F' (smOf t P k) fun i => sg.x (q, i)) with hm
      -- ECRP: the output block is the codeword of `m` outside the faults of the EC gadget
      have hecrp : ∀ i, sf₁.x (q, i) ≠ m → i ∈ leadSet Φ j q := by
        intro i hne
        rw [hx] at hne
        rcases ecOut_ne_maj hne with h | h
        · have := ec_mem_leadSet (hconf _ h)
          rwa [hkc] at this
        · have := ec_mem_leadSet (hconf _ h)
          rwa [hkc] at this
      have hA : (ins.apply (stepFault hP Φ l ins sf₁) sk).x q = m := by
        by_cases hl : l ∈ badSet hP Φ
        · simp only [Instr.apply, stepFault, ite_eq_left hl, Instr.applyC]
          rw [qfault_faultVal hq]
          exact maj_eq_of_subset hecrp (card_leadSet_le (hkc ▸ hjb) q |>.trans_eq'
            (by rw [hkc]))
        · simp only [Instr.apply, stepFault, ite_eq_right hl, Instr.applyC]
          symm
          refine maj_eq_of_subset (W := badIdx hP Φ l) (fun i hi => ?_) (card_badIdx_le hl)
          rcases recV_ne hi with h | h
          · exact trail_mem_badIdx (k := k) rfl (hkc ▸ hjb) (hconf _ h)
          · by_contra hib
            obtain ⟨h1, h2⟩ := hgood hl q hq i hib
            apply h
            rw [hgx, h1, Instr.applyC, ← hreg]
            exact Instr.qact_congr hq _ h2
      rw [hA] at hi
      exact hecrp i hi
    · have hfu : firstUse ((l, ins) :: rest) q = some j := by simp [hq, hj]
      have h1 : sf₁.x (q, i) = sf.x (q, i) := by
        rw [he2 q i (Or.inl hq), hgx]
        exact Instr.applyC_x_of_notMem hq _ _ _
      have h2 : (ins.apply (stepFault hP Φ l ins sf₁) sk).x q = sk.x q :=
        Instr.applyC_x_of_notMem hq _ _ _
      rw [h1, h2] at hi
      exact hblk q j hfu hjb i hi

/-- **Lemma 14.5 along the circuit**: from a state pair satisfying the invariant before the
locations `rest`, the run of `C` with faults at bad locations only ends with the decoded register
of `FT(C)`. -/
theorem exists_run_eq (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site t P)}
    {F' : Site t P → Option Fault} (hF' : ∀ s, s ∉ Φ → F' s = none) :
    ∀ (rest pre : List (L × Instr Q K)), pre ++ rest = P → ∀ (sk : St Q K)
      (sf : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))), Inv hP Φ rest sk sf →
        ∃ F : L → Option Fault, (∀ l, l ∉ badSet hP Φ → F l = none) ∧
          (run rest F sk).r = dec t (run (rest.flatMap (block t P)) F' sf).r
  | [], _, _, _, _, hinv => ⟨fun _ => none, fun _ _ => rfl, hinv.1⟩
  | (l, ins) :: rest, pre, hpre, sk, sf, hinv => by
    have hinv' := inv_step hP hF' hpre hinv
    obtain ⟨F₀, hF₀, hrun⟩ := exists_run_eq hP hF' rest (pre ++ [(l, ins)])
      (by simpa using hpre) _ _ hinv'
    have hnd : ((pre ++ (l, ins) :: rest).map Prod.fst).Nodup := hpre ▸ hP
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
    have hlrest : l ∉ rest.map Prod.fst := hnd.2.1.1
    refine ⟨Function.update F₀ l (stepFault hP Φ l ins (run (block t P (l, ins)) F' sf)),
      fun l' hl' => ?_, ?_⟩
    · by_cases h : l' = l
      · subst h
        simp [stepFault, hl']
      · simp [h, hF₀ l' hl']
    · rw [run_cons, List.flatMap_cons, run_append, Function.update_self]
      rw [run_congr (G := F₀) (fun x hx => ?_)]
      · exact hrun
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]

omit [DecidableEq Q] [DecidableEq K] in
theorem dec_init : dec t (St.init : St (Q × Fin (2 * t + 1)) ((K ⊕ Q) × Fin (2 * t + 1))).r =
    (St.init : St Q K).r := by
  funext c
  exact maj_eq_of_subset (W := ∅) (fun i h => absurd rfl h) (by simp)

/-- **Lemma 14.5** (Gottesman, p. 266) for bit circuits and the repetition code: for every fault
path `Φ` of `FT(C)` and every choice `F'` of faulty outputs confined to `Φ`, there are faulty
outputs `F` of `C`, confined to the locations whose exRecs are bad (Procedure 14.1, Definition
14.4), such that `C` run with `F` ends with the majority-decoded register of `FT(C)` run with
`F'`. -/
theorem exists_sim (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site t P)}
    {F' : Site t P → Option Fault} (hF' : ∀ s, s ∉ Φ → F' s = none) :
    ∃ F : L → Option Fault, (∀ l, l ∉ badSet hP Φ → F l = none) ∧
      (run P F St.init).r = dec t (run (ftProg t P) F' St.init).r := by
  refine exists_run_eq hP hF' P [] rfl St.init St.init ⟨dec_init.symm, ?_⟩
  intro q j _ _ i h
  exact absurd rfl h

end Simulation

/-! ### One level of the tower -/

section Level

variable (t : ℕ) {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Fintype Out] [DecidableEq Out] in
/-- **The size of an exRec**: at most four EC gadgets of `2 (2 t + 1)` locations and a gadget of
`2 t + 1` locations. -/
theorem card_exRec_le (C : BitCircuit Out) (j : C.L) (cut : Link C.prog → Bool) :
    (C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j cut).card ≤
      9 * (2 * t + 1) := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have := deg_wiring_le C.nodup j
  simp only [ECLoc, Fintype.card_sum, Fintype.card_fin]
  nlinarith

/-- **Level reduction for bit circuits** (Gottesman, Lemma 14.5 and Theorem 14.6): `FT(C)`,
the simulation of the bit circuit `C` by the repetition code of length `2 t + 1`, and `C` form a
`LevelReduction`. The bad locations are those of Procedure 14.1 with the criterion of
Definition 14.4, and the malignant sets of a location are the sets of `t + 1` locations of its
exRec. -/
def levelReduction (C : BitCircuit Out) : LevelReduction (noisy (ft t C)) (noisy C) where
  bad Φ := badSet C.nodup Φ
  malignant j :=
    (C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false).powersetCard (t + 1)
  sim {Φ} F := by
    obtain ⟨F₀, hF₀, h⟩ := exists_sim C.nodup (Φ := Φ) (F' := F.val) F.property
    refine ⟨⟨F₀, hF₀⟩, ?_⟩
    change PauliFrame.pointDistOn (C.readout (run C.prog F₀ St.init).r) =
      PauliFrame.pointDistOn (C.readout (dec t (run (ftProg t C.prog) F.val St.init).r))
    rw [h]
  exists_disjoint_witness Φ := C.wiring.exists_disjoint_witness_full Φ

theorem levelReduction_malignant (C : BitCircuit Out) (j : C.L) :
    (levelReduction t C).malignant j =
      (C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
        fun _ => false).powersetCard (t + 1) := rfl

omit [Fintype Out] [DecidableEq Out] in
/-- Without faults, `FT(C)` has the outcome of `C`. -/
theorem outcome_ft (C : BitCircuit Out) :
    (ft t C).outcome (fun _ => none) = C.outcome fun _ => none := by
  obtain ⟨F, hF, h⟩ := exists_sim (t := t) C.nodup (Φ := ∅) (F' := fun _ => none) fun _ _ => rfl
  have hbad : badSet (t := t) C.nodup ∅ = ∅ := C.wiring.bad_empty t
  have hF0 : F = fun _ => none := funext fun l => hF l (by rw [hbad]; exact notMem_empty l)
  subst hF0
  change C.readout (dec t (run (ftProg t C.prog) (fun _ => none) St.init).r) =
    C.readout (run C.prog (fun _ => none) St.init).r
  rw [h]

omit [Fintype Out] [DecidableEq Out] in
/-- **Theorem 14.2 for bit circuits**: if every exRec of `FT(C)` contains at most `t` faulty
locations, `FT(C)` has the ideal outcome of `C`, whatever the faulty locations do. -/
theorem outcome_ft_eq_of_good (C : BitCircuit Out) {Φ : Finset (ft t C).L}
    {F' : (ft t C).L → Option Fault} (hF' : (ft t C).Confined Φ F')
    (hgood : ∀ j, (C.wiring.faultsIn (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) Φ j
      fun _ => false).card ≤ t) :
    (ft t C).outcome F' = C.outcome fun _ => none := by
  obtain ⟨F, hF, h⟩ := exists_sim (t := t) C.nodup (Φ := Φ) (F' := F') hF'
  have hbad : badSet (t := t) C.nodup Φ = ∅ := C.wiring.bad_eq_empty_of_faultsIn hgood
  have hF0 : F = fun _ => none := funext fun l => hF l (by rw [hbad]; exact notMem_empty l)
  subst hF0
  change C.readout (dec t (run (ftProg t C.prog) F' St.init).r) =
    C.readout (run C.prog (fun _ => none) St.init).r
  rw [h]

omit [Fintype Out] [DecidableEq Out] in
/-- The number of links of a circuit is at most twice its number of locations. -/
theorem card_link_le (C : BitCircuit Out) :
    Fintype.card (Link C.prog) ≤ 2 * Fintype.card C.L := by
  classical
  calc Fintype.card (Link C.prog)
      = ∑ l : C.L, (univ.filter fun k : Link C.prog => k.val.1 = l).card := by
        rw [← card_univ]
        exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _l : C.L, 2 := sum_le_sum fun l _ => ?_
    _ = 2 * Fintype.card C.L := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  refine (card_le_card_of_injOn (fun k : Link C.prog => k.val.2) (t := (outs C.prog l).toFinset)
    (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
      ((List.toFinset_card_le _).trans (length_outs_le_of Instr.length_supp_le C.prog l))
  · have hk := (mem_filter.mp hk).2
    rw [List.coe_toFinset]
    exact hk ▸ k.property.1
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)

omit [DecidableEq Out] [Fintype Out] in
/-- **The size of `FT(C)`**: at most `5 (2 t + 1)` locations per location of `C` (the gadget and
at most two EC gadgets of `2 (2 t + 1)` locations). -/
theorem card_ft_le (C : BitCircuit Out) :
    Fintype.card (ft t C).L ≤ 5 * (2 * t + 1) * Fintype.card C.L := by
  have h := card_link_le C
  change Fintype.card (Site t C.prog) ≤ _
  simp only [Site, DagExRec.Site, ECLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  nlinarith

end Level

/-! ### The tower and the threshold theorem -/

section Tower

variable (t : ℕ) {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The concatenated tower** (Gottesman, Definition 14.9): `C_0 = C` and `C_{k+1} = FT(C_k)`,
the level `k + 1` simulating the level `k` with the repetition code of length `2 t + 1`. Every
level is a bit circuit. -/
def tower (C : BitCircuit Out) : ℕ → BitCircuit Out
  | 0 => C
  | k + 1 => ft t (tower C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_zero (C : BitCircuit Out) : tower t C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_succ (C : BitCircuit Out) (k : ℕ) : tower t C (k + 1) = ft t (tower t C k) := rfl

/-- The size of the largest exRec at every level, `A = 9 (2 t + 1)`. -/
abbrev exRecBound : ℕ :=
  9 * (2 * t + 1)

/-- The threshold `p_th = A.choose (t + 1) ^ (-1 / t)` of the tower (eq. (14.50)). -/
noncomputable abbrev towerThreshold : ℝ :=
  thresholdRate ((exRecBound t).choose (t + 1)) t

/-- Every level of the tower computes, without faults, the outcome of the original circuit. -/
theorem noisy_tower_ideal (C : BitCircuit Out) (l : ℕ) :
    (noisy (tower t C l)).ideal = (noisy C).ideal := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih, noisy_ideal, noisy_ideal, tower_succ, outcome_ft]

omit [DecidableEq Out] [Fintype Out] in
/-- **The overhead of the tower**: the level `l` has at most `(5 (2 t + 1)) ^ l` times as many
locations as the original circuit (Section 14.3.2). -/
theorem card_tower_le (C : BitCircuit Out) (l : ℕ) :
    Fintype.card (tower t C l).L ≤ (5 * (2 * t + 1)) ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (tower t C k).L) (fun k => card_ft_le t (tower t C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for the bit-circuit tower, unconditionally** (Gottesman, p. 273, with
eqs. (14.49), (14.50), (14.57)). Let `C` be any bit circuit with `T` locations, `t ≥ 1`, and `p`
at most the threshold `p_th = A.choose (t + 1) ^ (-1 / t)`, `A = 9 (2 t + 1)`. Under every
adversarial local stochastic noise of rate at most `p` on the level `l` simulation of `C`, the
outcome distribution is within `T * p_th * (p / p_th) ^ ((t + 1) ^ l)` of the ideal outcome
distribution of `C`. No level reduction is assumed: every level is
`BitTower.levelReduction`. -/
theorem tower_statDist_le (C : BitCircuit Out) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold t) (l : ℕ) (ν : AdvNoise (noisy (tower t C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold t * (p / towerThreshold t) ^ ((t + 1) ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (tower t C k).L)
    (A := exRecBound t)
    (fun k => noisy (tower t C k)) (fun k => levelReduction t (tower t C k)) ht
    (by simp only [exRecBound]; omega)
    (fun k j => (tower t C k).wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le t (tower t C k) j _) hp0 hp l ν hν

/-- **Theorem 10.4 for the bit-circuit tower, unconditionally** (Gottesman, p. 173): every
physical rate below the threshold `p_th = A.choose (t + 1) ^ (-1 / t)`, `A = 9 (2 t + 1)`, is
tolerated: for every `ε > 0`, all high enough levels of the tower are `ε`-close to the ideal
outcome distribution of `C` under every adversarial local stochastic noise of rate `p`. -/
theorem tower_toleratesRate (C : BitCircuit Out) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThreshold t) :
    ToleratesRate (Loc := fun k => (tower t C k).L) I (fun k => noisy (tower t C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (tower t C k).L)
    (A := exRecBound t)
    (fun k => noisy (tower t C k)) (fun k => levelReduction t (tower t C k)) ht
    (by simp only [exRecBound]; omega)
    (fun k j => (tower t C k).wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le t (tower t C k) j _) hp0 hp

/-- The statistical distance of a probability distribution to the point distribution at `a` is
the probability of the complement of `a`. -/
theorem statDist_pointDistOn_eq {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ}
    (hd : IsProbDist d) (a : α) :
    totalVariationDistance d (PauliFrame.pointDistOn a) = 1 - d a := by
  have hsum := hd.sum_eq_one
  rw [Fintype.sum_eq_add_sum_compl a] at hsum
  simp only [totalVariationDistance_eq_half_mul]
  rw [Fintype.sum_eq_add_sum_compl a]
  have hrest : ∑ x ∈ ({a}ᶜ : Finset α), |d x - PauliFrame.pointDistOn a x| =
      ∑ x ∈ ({a}ᶜ : Finset α), d x := by
    refine sum_congr rfl fun x hx => ?_
    have hxa : x ≠ a := by simpa using hx
    simp [PauliFrame.pointDistOn, hxa, abs_of_nonneg (hd.nonneg x)]
  have hda : d a ≤ 1 := by
    have := sum_nonneg fun x (_ : x ∈ ({a}ᶜ : Finset α)) => hd.nonneg x
    linarith
  rw [hrest]
  simp only [PauliFrame.pointDistOn, ↓reduceIte, abs_sub_comm (d a) 1, abs_of_nonneg (by linarith :
    (0 : ℝ) ≤ 1 - d a)]
  linarith

/-- **The level `l` simulation outputs the correct answer** except with probability at most
`T * p_th * (p / p_th) ^ ((t + 1) ^ l)`, for `p ≤ p_th`: the probability that the outcome of the
level `l` simulation is the ideal outcome of `C` is at least one minus this bound. -/
theorem tower_prob_correct (C : BitCircuit Out) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold t) (l : ℕ) (ν : AdvNoise (noisy (tower t C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    1 - Fintype.card C.L * (towerThreshold t * (p / towerThreshold t) ^ ((t + 1) ^ l)) ≤
      ν.out (C.outcome fun _ => none) := by
  have h := tower_statDist_le t C ht hp0 hp l ν hν
  rw [noisy_ideal, statDist_pointDistOn_eq ν.isProbDist_out] at h
  linarith

/-- The threshold is positive. -/
theorem towerThreshold_pos : 0 < towerThreshold t :=
  thresholdRate_pos (by exact_mod_cast Nat.choose_pos (show t + 1 ≤ 9 * (2 * t + 1) by omega))

/-- For the 3-bit repetition code (`t = 1`), the exRecs have at most `A = 27` locations and the
threshold is `p_th = 1 / C(27, 2) = 1 / 351`. -/
theorem towerThreshold_one : towerThreshold 1 = 1 / 351 := by
  rw [towerThreshold, thresholdRate, exRecBound]
  norm_num [Nat.choose_two_right]

/-- **The concatenated threshold theorem for the 3-bit repetition code** (Theorem 10.4 in the
form of eq. (14.57), `t = 1`, `A = 27`): for `p ≤ 1 / 351`, the level `l` simulation of any bit
circuit `C` with `T` locations under adversarial local stochastic noise of rate `p` is within
`T * (1 / 351) * (351 p) ^ (2 ^ l)` of the ideal outcome distribution of `C`. -/
theorem tower_statDist_le_three (C : BitCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 351)
    (l : ℕ) (ν : AdvNoise (noisy (tower 1 C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤ Fintype.card C.L * (1 / 351 * (351 * p) ^ (2 ^
        l)) := by
  have h := tower_statDist_le 1 C one_ne_zero hp0 (towerThreshold_one ▸ hp) l ν hν
  rw [towerThreshold_one] at h
  convert h using 4
  ring

/-- **Every level of the tower is a level reduction** with the rate `q` becoming at most
`A.choose (t + 1) * q ^ (t + 1)`, `A = 9 (2 t + 1)` (eq. (14.49)); this is the hypothesis of the
tower theorems of `FTQCLean.FT.Threshold.Threshold`, here proved for every level. -/
theorem tower_levelReduces (C : BitCircuit Out) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (noisy (tower t C (k + 1))) (noisy (tower t C k)) q
      ((exRecBound t).choose (t + 1) * q ^ (t + 1)) :=
  (levelReduction t (tower t C k)).levelReduces_choose
    (fun j => (tower t C k).wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false)
    (fun _ => subset_rfl) (fun j => card_exRec_le t (tower t C k) j _) hq

/-- **Theorem 10.4 with its overhead, for the 3-bit repetition code** (Gottesman, p. 173, and
Section 14.3.2): for `0 < p < 1 / 351` and every `ε > 0` there is a level `l` whose simulation of
the bit circuit `C` (with `T` locations) is `ε`-close to the ideal outcome distribution under
every adversarial local stochastic noise of rate `p`, with at most
`15 * x ^ (log₂ 15) * T` locations, `x = max 1 (log (T / (351 ε)) / log (1 / (351 p)))`: the
overhead is polylogarithmic in `T / ε`. -/
theorem tower_exists_level_three (C : BitCircuit Out) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 351)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (noisy (tower 1 C l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (noisy C).ideal ≤ ε) ∧
      (Fintype.card (tower 1 C l).L : ℝ) ≤ 15 *
        max 1 (Real.log (Fintype.card C.L / (351 * ε)) / Real.log (1 / (351 * p)))
          ^ Real.logb 2 15 * Fintype.card C.L := by
  have h351 : ((exRecBound 1).choose (1 + 1) : ℝ) = 351 := by
    norm_num [exRecBound, Nat.choose_two_right]
  have hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (noisy (tower 1 C (k + 1)))
      (noisy (tower 1 C k)) q (351 * q ^ 2) := fun k q hq _ => by
    have := tower_levelReduces (I := I) 1 C k hq
    rwa [h351] at this
  obtain ⟨l, h1, h2⟩ := exists_level_totalVariationDistance_le_and_card_le (Loc := fun k => (tower
      1 C k).L)
    (fun k => noisy (tower 1 C k)) (by norm_num : (0 : ℝ) < 351) hp0 (by simpa using hp) hred
    (B := 5 * (2 * 1 + 1)) (by norm_num) (fun k => card_ft_le 1 (tower 1 C k)) hε
  refine ⟨l, h1, ?_⟩
  simp only [tower_zero] at h2
  convert h2 using 4 <;> norm_num <;> rfl

end Tower

/-! ### A concrete circuit (non-vacuity) -/

section Example

/-- A small bit circuit with a `NAND`, classical feedback and a `CNOT`: set bit `0` to `1`, store
`NAND` of bits `0` and `1` in bit `1` and measure it, flip bit `2` controlled by that outcome,
add bit `2` to bit `0`, and measure bits `0` and `2`. Its ideal outcome is `(1, 0, 1)`. -/
def demo : BitCircuit (Bool × Bool × Bool) where
  Q := Fin 3
  K := Fin 3
  L := Fin 9
  prog := [(0, .prep 0), (1, .xGate 0), (2, .prep 1),
    (3, .gate2 0 1 (by decide) fun x y => (x, !(x && y))), (4, .meas 1 0),
    (5, .ctrlX 2 fun r => r 0), (6, .cnot 2 0 (by decide)), (7, .meas 0 1), (8, .meas 2 2)]
  nodup := by decide
  complete := by decide
  readout r := (r 0, r 1, r 2)

theorem demo_outcome : demo.outcome (fun _ => none) = (true, false, true) := by
  decide

theorem card_demo : Fintype.card demo.L = 9 := rfl

/-- Every level of the tower of `demo` computes `(1, 0, 1)` without faults. -/
theorem demo_tower_ideal (t l : ℕ) :
    (noisy (tower t demo l)).ideal = PauliFrame.pointDistOn (true, false, true) := by
  rw [noisy_tower_ideal, noisy_ideal, demo_outcome]

/-- **The threshold theorem for `demo`**: for `p ≤ 1 / 351`, the level `l` simulation of `demo`
by the 3-bit repetition code outputs `(1, 0, 1)` except with probability at most
`9 * (1 / 351) * (351 p) ^ (2 ^ l)` (in statistical distance), under every adversarial local
stochastic noise of rate `p`. -/
theorem demo_statDist_le {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 351)
    (l : ℕ) (ν : AdvNoise (noisy (tower 1 demo l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (PauliFrame.pointDistOn (true, false, true)) ≤
      9 * (1 / 351 * (351 * p) ^ (2 ^ l)) := by
  have h := tower_statDist_le_three demo hp0 hp l ν hν
  rwa [noisy_ideal, demo_outcome, card_demo, Nat.cast_ofNat] at h

end Example

end BitTower
