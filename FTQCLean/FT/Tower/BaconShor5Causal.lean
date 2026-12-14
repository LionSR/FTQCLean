/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5InjectTower

/-!
# Lemma 14.5 in time order for the `[[25, 1, 5]]` code: causal faults in the injection tower

`BS5Tower.exists_simE` (Lemma 14.5 for the `[[25, 1, 5]]` code from every encoded point) and
`BS5Inj.inj_sim` choose the faults `G` of the simulated circuit by `obtain`: nothing says that the
fault `G l` depends only on what happened up to the block of `l`. For circuits whose bases are
chosen on earlier outcomes (`BS5Tower.UCirc`) and for distillation inside the tower, the faults
produced by level reduction must be **causal**: the fault of a location may depend only on the
logical records of the locations of smaller rank than its owner (as `DistillTower.CausalG` for
the Steane code). This file is the `t = 2` analogue of `FTQCLean.FT.Tower.CausalFrame` and
`FTQCLean.FT.Tower.CausalTower`.

## The construction

`BS5Causal.simRun` re-runs the induction of `BS5Tower.exists_run` as a definition: the fault
and fresh bit of the location `x` are chosen (by `Classical.epsilon`) among those satisfying the
step of the induction (`StepOK`: trivial at a good location, and the invariant `BS5Tower.Inv`
before the rest of the program). The predicate reads the states reached before `x`, the bases
of the locations processed so far (elsewhere the recorded bits are still zero), and the faults
of `FT(C)` on the blocks before the rest of the program (the leading EC gadgets of the next uses
are produced earlier, `prod_mem_pre`). So two runs whose data agree up to `l` choose the same
fault at `l`.

## Main statements

* `simRun_spec`, `simGX_spec` (**Lemma 14.5, deterministic form**): the faults `simGX` are trivial
  at the good locations and the run of `C` with them has the decoded record of `FT(C)`.
* `sim_picD`, `exists_simD`, `inj_simD`, `bornLawI_injD`: `BS5Tower.sim_picE`,
  `BS5Tower.exists_simE`, `BS5Inj.inj_sim` and `BS5Inj.bornLawI_inj` with the explicit faults
  `simG` and `simGI` (Lemma 14.5 applied to the faults of `FT(C)` with the encoder errors moved
  to the first waits).
* `simRun_local`, `simGX_local` (**the simulated faults are local in time**): if the program is
  sorted by a rank `f`, `simGX … l` depends only on the bases of the locations of rank at most
  `f l` and on the faults of the sites of `FT(C)` owned by them (`inv_congr`,
  `run_ft_r_local`).
* `simF_causal`, `simJ_causal` (**causality**): on the tower with injection
  (`FTQCLean.FT.Tower.BaconShor5InjectTower`), if the faults of the next level are causal
  (`CausalG`) so are the faults `simJ` of the level.
* `cnoisyJ`, `cjReduction` (**the causal level reduction**): a `LevelReduction` between the
  levels with causal faults, with the bad locations and malignant sets of `BS5Inj.jReduction`.
* `causal_wl_const`: at the level `0`, causal faults on the input waits of the magic register do
  not depend on the logical record — they are fixed Pauli errors on the raw magic states, which
  is what a distillation circuit tolerates.
* `cinj_statDist_le` (**the injection tower with causal faults**): the bound
  `|L| p_th (p / p_th) ^ (3 ^ n) + 100 |R| p` of `BS5Inj.jinj_statDist_le_of_advNoise` for causal
  adversarial noise, through causal realizations at every level.

## Restrictions

* Pauli faults. The distillation circuits themselves (15-to-1 for `|A⟩`, 7-to-1 for `|Y⟩`, in
  the class `BS5Tower.UCirc`: their `S` corrections consume `|Y⟩` states) are not built here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Procedure 14.1, Sections 13.2–13.4, 14.4, 15.2.2.
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BS5Causal

open CSSTower BS5Tower CSSInput BS5Inj

/-! ### The deterministic run of Lemma 14.5 in one picture -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

/-- **The step of Lemma 14.5 at the location `x`** (X picture, orientation `o`, tape `0`): the
fault `fw.1` of `x` is trivial if `x` is good, and the invariant holds before `rest` with the
state of `C` after `x` (fault `fw.1`, fresh bit `fw.2`), the state of `FT(C)` after the block of
`x` and the decoder state after `x`. -/
def StepOK (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (BS5Tower.Site P))
    (F : BS5Tower.Site P → PF) (r' : BS5Tower.Site P → Bool) (x : L × Op Q)
    (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (BQ P) (BS5Tower.Site P)) (tr : Tr5 Q L)
    (fw : PF × Bool) : Prop :=
  (x.1 ∉ badS hP Φ → fw.1 = 0) ∧
    BS5Tower.Inv hP β o Φ F rest (step (β x.1) x.1 x.2 fw.1 fw.2 sC)
      (run (BS5Tower.ftBasis P β o) (BS5Tower.blockProg P x) F 0 sF) (BS5Tower.trStep P β o r' tr x)

/-- The fault and fresh bit chosen at the location `x`. -/
noncomputable def stepFW (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (BS5Tower.Site P)) (F : BS5Tower.Site P → PF) (r' : BS5Tower.Site P → Bool)
    (x : L × Op Q) (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (BQ P) (BS5Tower.Site P))
    (tr : Tr5 Q L) : PF × Bool :=
  Classical.epsilon (StepOK hP β o Φ F r' x rest sC sF tr)

/-- **The deterministic run of Lemma 14.5**: along the locations `rest`, from the states `sC` of
`C`, `sF` of `FT(C)` and `tr` of the decoder, the fault and fresh bit of every location are the
ones chosen by its step (`stepFW`), and the states are updated. -/
noncomputable def simRun (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (BS5Tower.Site P)) (F : BS5Tower.Site P → PF) (r' : BS5Tower.Site P → Bool) :
    List (L × Op Q) → PSt Q L → PSt (BQ P) (BS5Tower.Site P) → Tr5 Q L → (L → PF) × (L → Bool)
  | [], _, _, _ => (0, 0)
  | x :: rest, sC, sF, tr =>
    (Function.update (simRun hP β o Φ F r' rest
        (step (β x.1) x.1 x.2 (stepFW hP β o Φ F r' x rest sC sF tr).1
          (stepFW hP β o Φ F r' x rest sC sF tr).2 sC)
        (run (BS5Tower.ftBasis P β o) (BS5Tower.blockProg P x) F 0 sF)
        (BS5Tower.trStep P β o r' tr x)).1 x.1
        (stepFW hP β o Φ F r' x rest sC sF tr).1,
      Function.update (simRun hP β o Φ F r' rest
        (step (β x.1) x.1 x.2 (stepFW hP β o Φ F r' x rest sC sF tr).1
          (stepFW hP β o Φ F r' x rest sC sF tr).2 sC)
        (run (BS5Tower.ftBasis P β o) (BS5Tower.blockProg P x) F 0 sF)
        (BS5Tower.trStep P β o r' tr x)).2 x.1
        (stepFW hP β o Φ F r' x rest sC sF tr).2)

variable {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (BS5Tower.Site P)}
  {F : BS5Tower.Site P → PF}

/-- **Lemma 14.5 along the circuit, deterministic form** (X picture, `t = 2`): the faults and the
tape of the deterministic run are trivial at the good locations, and the run of `C` with them
has the decoded record of `FT(C)`. -/
theorem simRun_spec (hF : ∀ s, s ∉ Φ → F s = 0) (r' : BS5Tower.Site P → Bool) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L)
      (sF : PSt (BQ P) (BS5Tower.Site P)) (tr : Tr5 Q L),
      BS5Tower.Inv hP β o Φ F rest sC sF tr →
      (∀ s, r' s =
        (run (BS5Tower.ftBasis P β o) (rest.flatMap (BS5Tower.blockProg P)) F 0 sF).r s) →
      (∀ l, l ∉ badS hP Φ → (simRun hP β o Φ F r' rest sC sF tr).1 l = 0) ∧
      ∀ l, β l = false → (run β rest (simRun hP β o Φ F r' rest sC sF tr).1
        (simRun hP β o Φ F r' rest sC sF tr).2 sC).r l =
          (rest.foldl (BS5Tower.trStep P β o r') tr).reg l
  | [], _, _, _, _, _, hinv, _ => ⟨fun _ _ => rfl, hinv.1⟩
  | (l, op) :: rest, pre, hpre, sC, sF, tr, hinv, hr' => by
    have hlrest := (CSSTower.link_facts hP hpre).2.2
    have hmemP : ∀ y ∈ rest, y ∈ P := fun y hy =>
      hpre ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hlP : (l, op) ∈ P := hpre ▸ List.mem_append_right _ List.mem_cons_self
    have hrB : ∀ s ∈ (BS5Tower.blockProg P (l, op)).map Prod.fst,
        r' s = (run (BS5Tower.ftBasis P β o) (BS5Tower.blockProg P (l, op)) F 0 sF).r s := by
      intro s hs
      rw [hr' s, List.flatMap_cons, run_append, run_r_of_notMem]
      intro hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, hy, hsy⟩ := hm
      exact BS5Tower.blk_disj (l, op) y (fun he => hlrest (List.mem_map.mpr ⟨y, hy, he.symm⟩))
        s hs hsy
    have hex : ∃ fw, StepOK hP β o Φ F r' (l, op) rest sC sF tr fw := by
      obtain ⟨f, w, hf, -, hinv'⟩ := BS5Tower.inv_step (ω := 0) hF hpre hinv hrB
      exact ⟨(f, w), hf, hinv'⟩
    have hfw := Classical.epsilon_spec hex
    obtain ⟨hG, hrun⟩ := simRun_spec hF r' rest (pre ++ [(l, op)]) (by simpa using hpre) _ _ _
      hfw.2 (fun s => by rw [hr' s, List.flatMap_cons, run_append])
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hlrest (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩
    · simp only [simRun]
      by_cases h : l' = l
      · subst h
        rw [Function.update_self]
        exact hfw.1 hl'
      · rw [Function.update_of_ne h]
        exact hG l' hl'
    · simp only [simRun]
      rw [run_cons, List.foldl_cons]
      simp only [Function.update_self]
      rw [run_congr (β' := β) fun y hy => ⟨rfl, Function.update_of_ne (hne y hy) _ _,
        Function.update_of_ne (hne y hy) _ _⟩]
      exact hrun l' hl'

variable (hP β o Φ F) in
/-- **The faults of Lemma 14.5, deterministic** (X picture, orientation `o`). -/
noncomputable def simGX : L → PF :=
  (simRun hP β o Φ F (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r P 0 0 ⟨0, 0⟩).1

variable (hP β o Φ F) in
/-- The tape of the deterministic run. -/
noncomputable def simTX : L → Bool :=
  (simRun hP β o Φ F (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r P 0 0 ⟨0, 0⟩).2

theorem simGX_spec (hF : ∀ s, s ∉ Φ → F s = 0) :
    (∀ l, l ∉ badS hP Φ → simGX hP β o Φ F l = 0) ∧
      ∀ l, β l = false → (run β P (simGX hP β o Φ F) (simTX hP β o Φ F) 0).r l =
        (BS5Tower.track P β o (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r).reg l :=
  simRun_spec hF _ P [] rfl 0 0 ⟨0, 0⟩ (BS5Tower.inv_init hP β o Φ F) fun _ => rfl

/-- **Lemma 14.5 and the frame decomposition in one picture, from every encoded initial point,
with the deterministic faults** (`BS5Tower.sim_picE` with `G = simGX`, `h = simTX`). -/
theorem sim_picD (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∀ (s : Q → Bool) (X : BQ P → Bool), EncP o s X → ∀ (ω : BS5Tower.Site P → Bool) (l : L),
      β l = false →
      (BS5Tower.track P β o (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F ω ⟨X, 0⟩).r).reg
          l =
        (run β P (simGX hP β o Φ F) (BS5Tower.phHom P o ω + simTX hP β o Φ F) ⟨s, 0⟩).r l := by
  obtain ⟨-, hrun0⟩ := simGX_spec (hP := hP) (β := β) (o := o) hF
  intro s X hX ω l hl
  obtain ⟨G0, τ1, hG0, hrun1, hid⟩ := BS5Tower.exists_runE hP β o (Φ := ∅) (F := 0) ω
    (fun _ _ => rfl) hX
  have hGz : ∀ l, G0 l = 0 := fun l =>
    hG0 l (by rw [BS5Tower.badS_empty]; exact Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid rfl
  have hsplit : (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F ω ⟨X, 0⟩).r =
      (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r +
        (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) 0 ω ⟨X, 0⟩).r := by
    have e : (0 : PSt (BQ P) (BS5Tower.Site P)) + ⟨X, 0⟩ = ⟨X, 0⟩ := by ext x <;> simp
    have := run_add (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0 ω
      (0 : PSt (BQ P) (BS5Tower.Site P)) ⟨X, 0⟩
    rw [add_zero, zero_add, e] at this
    rw [this]
    rfl
  rw [hsplit, BS5Tower.track_add _ _ hval, Pi.add_apply]
  have e0 : (BS5Tower.track P β o
      (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r).reg l =
      (run β P (simGX hP β o Φ F) (simTX hP β o Φ F) 0).r l := (hrun0 l hl).symm
  have e1 : (BS5Tower.track P β o
      (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) 0 ω ⟨X, 0⟩).r).reg l =
      (run β P 0 (BS5Tower.phHom P o ω) ⟨s, 0⟩).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (β := β) (β' := β) (P := P) (F := G0) (F' := 0) (ω := τ1)
        (ω' := BS5Tower.phHom P o ω)
        (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) _))
  rw [e0, e1]
  have e : (0 : PSt Q L) + ⟨s, 0⟩ = ⟨s, 0⟩ := by ext x <;> simp
  have := run_add β P (simGX hP β o Φ F) 0 (simTX hP β o Φ F) (BS5Tower.phHom P o ω) (0 : PSt Q L)
    ⟨s, 0⟩
  rw [add_zero, e] at this
  rw [add_comm (BS5Tower.phHom P o ω), this]
  rfl

end Run

/-! ### The deterministic run is local -/

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

omit [DecidableEq Q] in
theorem outs_append_of_notMem {K : Type} {pre R : List (L × BitTower.Instr Q K)} {l : L}
    (hl : l ∉ pre.map Prod.fst) : BitTower.outs (pre ++ R) l = BitTower.outs R l := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, BitTower.outs, Ne.symm hl.1, ↓reduceIte]
    exact ih hl.2

theorem nextUse_append_of_notMem {K : Type} {pre R : List (L × BitTower.Instr Q K)} {l : L}
    (hl : l ∉ pre.map Prod.fst) (q : Q) :
    BitTower.nextUse (pre ++ R) l q = BitTower.nextUse R l q := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, BitTower.nextUse, Ne.symm hl.1, ↓reduceIte]
    exact ih hl.2

/-- **The producer of the link entering the first use of a qubit in `rest` is before `rest`.** -/
theorem prod_mem_pre_of (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)}
    (hpre : pre ++ rest = P) {l : L} {q : Q} {j : L}
    (hn : BitTower.nextUse (skel P) l q = some j) (ho : q ∈ BitTower.outs (skel P) l)
    (hj : BitTower.firstUse (skel rest) q = some j) : l ∈ pre.map Prod.fst := by
  by_contra hl
  have hl' : l ∉ (skel pre).map Prod.fst := by rwa [map_fst_skel]
  rw [← hpre, skel_append] at hn ho
  rw [nextUse_append_of_notMem hl'] at hn
  rw [outs_append_of_notMem hl'] at ho
  have hnd : ((skel rest).map Prod.fst).Nodup := by
    rw [map_fst_skel]
    have h := hpre ▸ hP
    rw [List.map_append] at h
    exact (List.nodup_append.mp h).2.1
  have h1 := BitTower.lpos_lt_of_nextUse hnd hn
  have h2 := BitTower.lpos_firstUse_le hnd hj ho
  omega

theorem prod_mem_pre (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)}
    (hpre : pre ++ rest = P) {k : Lnk P} {q : Q} {j : L} (hc : k.cons = j) (hq : k.val.2 = q)
    (hj : BitTower.firstUse (skel rest) q = some j) : k.val.1 ∈ pre.map Prod.fst := by
  refine prod_mem_pre_of hP hpre (q := q) (j := j) ?_ ?_ hj
  · rw [← hq, ← hc]
    exact k.nextUse_eq
  · rw [← hq]
    exact k.property.1

variable [Fintype L] {hP : (P.map Prod.fst).Nodup} {o : Bool} {Φ : Finset (BS5Tower.Site P)}

/-- **The invariant of Lemma 14.5 before `rest` reads the bases only where they differ from the
recorded zeros, and the faults of `FT(C)` only on the blocks before `rest`** (through the leading
EC gadgets of the first uses in `rest`). -/
theorem inv_congr {β β' : L → Bool} {F F' : BS5Tower.Site P → PF} {pre rest : List (L × Op Q)}
    (hpre : pre ++ rest = P) {sC : PSt Q L} {sF : PSt (BQ P) (BS5Tower.Site P)} {tr : Tr5 Q L}
    (hβ : ∀ l, β l ≠ β' l → sC.r l = 0 ∧ tr.reg l = 0)
    (hF : ∀ k : Lnk P, k.val.1 ∈ pre.map Prod.fst → ∀ e, F (es P k e) = F' (es P k e)) :
    BS5Tower.Inv hP β o Φ F rest sC sF tr ↔ BS5Tower.Inv hP β' o Φ F' rest sC sF tr := by
  unfold BS5Tower.Inv
  refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun q => forall_congr' fun j =>
    imp_congr_right fun hj => imp_congr_right fun _ => ?_)
  · by_cases h : β l = β' l
    · rw [h]
    · obtain ⟨h1, h2⟩ := hβ l h
      rw [h1, h2]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · have e : nL Φ F j q = nL Φ F' j q := by
      unfold nL cnt
      congr 1
      ext s
      rw [mem_cntSet, mem_cntSet]
      refine and_congr Iff.rfl ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      · obtain ⟨k, e, hc, hq, rfl⟩ := h2
        rwa [← hF k (prod_mem_pre hP hpre hc hq hj) e]
      · obtain ⟨k, e, hc, hq, rfl⟩ := h2
        rwa [hF k (prod_mem_pre hP hpre hc hq hj) e]
    rw [e]

/-- The bases and faults of `FT(C)` and the records agree on the block of `x`. -/
def Agree (β β' : L → Bool) (F F' : BS5Tower.Site P → PF) (r₁ r₂ : BS5Tower.Site P → Bool)
    (x : L × Op Q) : Prop :=
  β x.1 = β' x.1 ∧ ∀ s, BS5Tower.owner P s = x.1 → F s = F' s ∧ r₁ s = r₂ s

omit [Fintype L] in
theorem ftBasis_congr {β β' : L → Bool} {s : BS5Tower.Site P} {l : L}
    (hs : BS5Tower.owner P s = l) (h : β l = β' l) :
    BS5Tower.ftBasis P β o s = BS5Tower.ftBasis P β' o s := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · rfl
  · simp only [BS5Tower.owner] at hs
    subst hs
    exact h

/-- **The deterministic run is local**: the fault it chooses at `l` depends only on the bases,
the faults of `FT(C)` and the records of the blocks of the locations up to `l`. -/
theorem simRun_local {β β' : L → Bool} {F F' : BS5Tower.Site P → PF}
    {r₁ r₂ : BS5Tower.Site P → Bool} (l : L)
    (H : ∀ pre x rest, pre ++ x :: rest = P → l ∈ (x :: rest).map Prod.fst →
      Agree β β' F F' r₁ r₂ x) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → l ∈ rest.map Prod.fst →
      (∀ y ∈ pre, Agree β β' F F' r₁ r₂ y) → ∀ (sC : PSt Q L)
      (sF : PSt (BQ P) (BS5Tower.Site P)) (tr : Tr5 Q L),
      (∀ l', l' ∉ pre.map Prod.fst → sC.r l' = 0 ∧ tr.reg l' = 0) →
      (simRun hP β o Φ F r₁ rest sC sF tr).1 l = (simRun hP β' o Φ F' r₂ rest sC sF tr).1 l
  | [], _, _, hl, _, _, _, _, _ => absurd hl List.not_mem_nil
  | x :: rest, pre, hpre, hl, hA, sC, sF, tr, hz => by
    have hx := H pre x rest hpre hl
    have hb : run (BS5Tower.ftBasis P β o) (BS5Tower.blockProg P x) F 0 sF =
        run (BS5Tower.ftBasis P β' o) (BS5Tower.blockProg P x) F' 0 sF := by
      refine run_congr (fun y hy => ?_) sF
      have hown := BS5Tower.owner_of_mem_block (List.mem_map_of_mem hy)
      exact ⟨ftBasis_congr hown hx.1, (hx.2 y.1 hown).1, rfl⟩
    have ht : BS5Tower.trStep P β o r₁ tr x = BS5Tower.trStep P β' o r₂ tr x :=
      BS5Tower.trStep_congr o tr x hx.1 fun s hs => (hx.2 s hs).2
    have hA' : ∀ y ∈ pre ++ [x], Agree β β' F F' r₁ r₂ y := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hA y hy
      · rw [List.mem_singleton.mp hy]
        exact hx
    have hstep : stepFW hP β o Φ F r₁ x rest sC sF tr =
        stepFW hP β' o Φ F' r₂ x rest sC sF tr := by
      unfold stepFW
      congr 1
      funext fw
      unfold StepOK
      rw [hb, ht, hx.1]
      refine propext (and_congr Iff.rfl (inv_congr (pre := pre ++ [x])
        (by simpa using hpre) (fun l' hne => ?_) fun k hk e => ?_))
      · have hl' : l' ∉ (pre ++ [x]).map Prod.fst := by
          intro hm
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
          exact hne (hA' y hy).1
        have hne' : l' ≠ x.1 := fun he => hl' (by simp [he])
        have hpre' : l' ∉ pre.map Prod.fst := fun hm => hl' (by simp [hm])
        rw [step_r_of_ne hne', BS5Tower.trStep_reg_ne _ _ _ _ _ hne']
        exact hz l' hpre'
      · obtain ⟨y, hy, hky⟩ := List.mem_map.mp hk
        exact ((hA' y hy).2 _ (by rw [hky]; rfl)).1
    by_cases hxl : x.1 = l
    · simp only [simRun]
      rw [← hxl, Function.update_self, Function.update_self, hstep]
    · simp only [simRun]
      rw [Function.update_of_ne (Ne.symm hxl), Function.update_of_ne (Ne.symm hxl), hstep, hb,
        ht, hx.1]
      refine simRun_local l H rest (pre ++ [x]) (by simpa using hpre) ?_ hA' _ _ _ ?_
      · rcases List.mem_cons.mp (List.mem_map.mp hl).choose_spec.1 with h | h
        · exact absurd (by rw [← (List.mem_map.mp hl).choose_spec.2, h]) hxl
        · exact List.mem_map.mpr ⟨_, h, (List.mem_map.mp hl).choose_spec.2⟩
      · intro l' hl'
        have hne' : l' ≠ x.1 := fun he => hl' (by simp [he])
        have hpre' : l' ∉ pre.map Prod.fst := fun hm => hl' (by simp [hm])
        rw [step_r_of_ne hne', BS5Tower.trStep_reg_ne _ _ _ _ _ hne']
        exact hz l' hpre'

theorem simRun_notMem {β : L → Bool} {F : BS5Tower.Site P → PF} {r' : BS5Tower.Site P → Bool}
    {l : L} : ∀ (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (BQ P) (BS5Tower.Site P))
    (tr : Tr5 Q L), l ∉ rest.map Prod.fst → (simRun hP β o Φ F r' rest sC sF tr).1 l = 0
  | [], _, _, _, _ => rfl
  | x :: rest, sC, sF, tr, hl => by
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [simRun]
    rw [Function.update_of_ne hl.1]
    exact simRun_notMem rest _ _ _ hl.2

omit [Fintype L] in
/-- **The record of `FT(C)` on the block of `x` depends only on the blocks up to `x`.** -/
theorem run_ft_r_local (hPn : (P.map Prod.fst).Nodup) {β β' : L → Bool}
    {F F' : BS5Tower.Site P → PF}
    {pre post : List (L × Op Q)} {x : L × Op Q} (hpre : pre ++ x :: post = P)
    (hag : ∀ y ∈ pre ++ [x], β y.1 = β' y.1 ∧ ∀ s, BS5Tower.owner P s = y.1 → F s = F' s)
    {s : BS5Tower.Site P} (hs : BS5Tower.owner P s = x.1) :
    (run (BS5Tower.ftBasis P β o) (BS5Tower.ftProg P) F 0 0).r s =
      (run (BS5Tower.ftBasis P β' o) (BS5Tower.ftProg P) F' 0 0).r s := by
  obtain ⟨xl, xop⟩ := x
  have hlpost := (CSSTower.link_facts hPn hpre).2.2
  have e : BS5Tower.ftProg P = ((pre ++ [(xl, xop)]).flatMap (BS5Tower.blockProg P)) ++
      post.flatMap (BS5Tower.blockProg P) := by
    rw [BS5Tower.ftProg, ← hpre]
    simp
  have hnot : s ∉ (post.flatMap (BS5Tower.blockProg P)).map Prod.fst := by
    intro hm
    rw [List.map_flatMap, List.mem_flatMap] at hm
    obtain ⟨y, hy, hsy⟩ := hm
    have := BS5Tower.owner_of_mem_block hsy
    exact hlpost (List.mem_map.mpr ⟨y, hy, this.symm.trans hs⟩)
  rw [e, run_append, run_append, run_r_of_notMem hnot, run_r_of_notMem hnot]
  congr 1
  refine run_congr (fun z hz => ?_) 0
  obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz
  have hown := BS5Tower.owner_of_mem_block (List.mem_map_of_mem hzy)
  exact ⟨ftBasis_congr hown (hag y hy).1, (hag y hy).2 _ hown, rfl⟩

/-- **Lemma 14.5 run in time order is causal** (one picture): if the program is sorted by `f`,
the deterministic fault `simGX` at `l` depends only on the bases of the locations `x` with
`f x ≤ f l` and on the faults of the sites of `FT(C)` owned by them. -/
theorem simGX_local (f : L → ℕ) (hs : P.Pairwise fun x y => f x.1 ≤ f y.1)
    {β β' : L → Bool} {F F' : BS5Tower.Site P → PF} (l : L)
    (h : ∀ x ∈ P, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, BS5Tower.owner P s = x.1 → F s = F' s) :
    simGX hP β o Φ F l = simGX hP β' o Φ F' l := by
  by_cases hl : l ∈ P.map Prod.fst
  · refine simRun_local l (fun pre x rest hpre hlx => ?_) P [] rfl hl (by simp) 0 0 ⟨0, 0⟩
      fun _ _ => ⟨rfl, rfl⟩
    replace hpre : pre ++ x :: rest = P := by simpa using hpre
    have hsort : (pre ++ x :: rest).Pairwise fun x y => f x.1 ≤ f y.1 := hpre ▸ hs
    have hfx : ∀ y ∈ pre ++ [x], f y.1 ≤ f l := by
      have hxl : f x.1 ≤ f l := by
        obtain ⟨z, hz, hzl⟩ := List.mem_map.mp hlx
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [hzl]
        · have := (List.pairwise_cons.mp (List.pairwise_append.mp hsort).2.1).1 z hz
          rwa [hzl] at this
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact le_trans ((List.pairwise_append.mp hsort).2.2 y hy x List.mem_cons_self) hxl
      · rw [List.mem_singleton.mp hy]
        exact hxl
    have hmem : ∀ y ∈ pre ++ [x], y ∈ P := fun y hy => by
      rw [← hpre]
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · rw [List.mem_singleton.mp hy]
        exact List.mem_append_right _ List.mem_cons_self
    have hag : ∀ y ∈ pre ++ [x], β y.1 = β' y.1 ∧
        ∀ s, BS5Tower.owner P s = y.1 → F s = F' s := fun y hy => h y (hmem y hy) (hfx y hy)
    have hx := hag x (by simp)
    exact ⟨hx.1, fun s hs => ⟨hx.2 s hs, run_ft_r_local hP hpre hag hs⟩⟩
  · unfold simGX
    rw [simRun_notMem _ _ _ _ hl, simRun_notMem _ _ _ _ hl]

end Local

/-! ### Both pictures, and injection, with the deterministic faults -/

section Circ

variable {Out : Type}

/-- **The faults of Lemma 14.5, deterministic** (both pictures): the X picture in the
orientation `o` with the bases of `C`, the Z picture in the orientation `!o` with the opposite
bases. -/
noncomputable def simG (o : Bool) (C : Circuit Out) (Φ : Finset (BS5Tower.Site C.prog))
    (F : BS5Tower.Site C.prog → Fault) : C.L → Fault := fun l =>
  (simGX C.nodup C.basis o Φ (fun s => (F s).1) l,
    simGX C.nodup (fun l => !C.basis l) (!o) Φ (fun s => (F s).2) l)

/-- **Lemma 14.5 for the `[[25, 1, 5]]` code from every encoded point, with the deterministic
faults `simG`** (`BS5Tower.exists_simE` made explicit). -/
theorem exists_simD (o : Bool) (C : Circuit Out) {Φ : Finset (BS5Tower.Site C.prog)}
    {F : BS5Tower.Site C.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    (∀ l, l ∉ badS C.nodup Φ → simG o C Φ F l = 0) ∧ ∃ h : C.L → Bool,
      ∀ (x z : C.Q → Bool) (X Z : BQ C.prog → Bool), EncP o x X → EncP (!o) z Z →
        ∀ ω, (ftR o C).readout (grecord (ftR o C) X Z F ω) =
          C.readout (grecord C x z (simG o C Φ F) (BS5Tower.piHom C.prog C.basis o ω + h)) := by
  have hFx : ∀ s, s ∉ Φ → (fun s => (F s).1) s = 0 := fun s hs => by simp only [hF s hs]; rfl
  have hFz : ∀ s, s ∉ Φ → (fun s => (F s).2) s = 0 := fun s hs => by simp only [hF s hs]; rfl
  have cx := (simGX_spec (hP := C.nodup) (β := C.basis) (o := o) hFx).1
  have cz := (simGX_spec (hP := C.nodup) (β := fun l => !C.basis l) (o := !o) hFz).1
  have ex := sim_picD (hP := C.nodup) (β := C.basis) (o := o) hFx
  have ez := sim_picD (hP := C.nodup) (β := fun l => !C.basis l) (o := !o) hFz
  refine ⟨fun l hl => by simp only [simG, cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then simTX C.nodup C.basis o Φ (fun s => (F s).1) l
      else simTX C.nodup (fun l => !C.basis l) (!o) Φ (fun s => (F s).2) l,
    fun x z X Z hX hZ ω => ?_⟩
  have hdual : (fun s => !(BS5Tower.ft o C).basis s) =
      BS5Tower.ftBasis C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (BS5Tower.ftBasis_dual C.prog C.basis o s).symm
  have tz : BS5Tower.track C.prog (fun l => !C.basis l) (!o) (grecord (BS5Tower.ft o C) X Z F ω) =
      BS5Tower.track C.prog (fun l => !C.basis l) (!o)
        (run (BS5Tower.ftBasis C.prog (fun l => !C.basis l) (!o))
        (BS5Tower.ftProg C.prog) (fun s => (F s).2) ω ⟨Z, 0⟩).r := by
    refine BS5Tower.track_congr fun s hs => ?_
    have hb : (BS5Tower.ft o C).basis s = true := by
      rw [BS5Tower.ftBasis_dual] at hs
      have h2 : BS5Tower.ftBasis C.prog C.basis o s = true := by simpa using hs
      exact h2
    simp only [grecord, grec, grun, hb, ↓reduceIte, hdual]
    rfl
  have tx : BS5Tower.track C.prog C.basis o (grecord (BS5Tower.ft o C) X Z F ω) =
      BS5Tower.track C.prog C.basis o (run (BS5Tower.ftBasis C.prog C.basis o)
        (BS5Tower.ftProg C.prog) (fun s => (F s).1) ω ⟨X, 0⟩).r := by
    refine BS5Tower.track_congr fun s hs => ?_
    have hb : (BS5Tower.ft o C).basis s = false := hs
    simp only [grecord, grec, grun, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  change (BS5Tower.ft o C).readout (grecord (BS5Tower.ft o C) X Z F ω) = _
  rw [BS5Tower.ft_readout, tz, tx]
  congr 1
  funext l
  simp only [grecord, grec, grun]
  split_ifs with hb
  · rw [ez z Z hZ ω l (by simp [hb])]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) _
    have : C.basis x.1 = false := by simpa using hx'
    simp [BS5Tower.piHom, this]
  · rw [ex x X hX ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) _
    simp [BS5Tower.piHom, hx']

variable (C : Circuit Out) (R : Finset C.Q)

/-- **The faults of `C` simulated by the injected circuit, deterministic**: Lemma 14.5 (`simG`)
applied to the faults of `FT(C)` with the encoder errors moved to the first waits (`simF`). -/
noncomputable def simGI (wl : C.Q → C.L) (Φ : Finset (IL C R)) (F : IL C R → Fault) :
    C.L → Fault :=
  simG false C (phiS C R wl Φ) (simF C R wl F)

/-- **Lemma 14.5 with injection, two-bit model, deterministic faults** (`BS5Inj.inj_sim` with
the faults `simGI`). -/
theorem inj_simD {wl : C.Q → C.L} (hok : InjOK C R wl) {Φ : Finset (IL C R)}
    {F : IL C R → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → simGI C R wl Φ F l = 0) ∧ ∃ h : C.L → Bool,
      ∀ (X Z : BQ C.prog → Bool) (x z : C.Q → Bool), (∀ r ∈ R, X (.inl (r, (0, 0))) = x r) →
        (∀ r ∈ R, Z (.inl (r, (0, 0))) = z r) → ∀ ω : IL C R → Bool,
          (injC C R).readout (grecord (injC C R) X Z F ω) =
            C.readout (grecord C x z (simGI C R wl Φ F)
              (BS5Tower.piHom C.prog C.basis false (fun s => ω (.inr s)) + h)) := by
  obtain ⟨hG, h, hsim⟩ := exists_simD false C (Φ := phiS C R wl Φ) (F := simF C R wl F)
    (simF_eq_zero C R wl hF)
  refine ⟨hG, h, fun X Z x z hx hz ω => ?_⟩
  set ω' : BS5Tower.Site C.prog → Bool := fun s => ω (.inr s)
  set VX := vStar C R encB ω X
  set VZ := vStar C R (fun e => !encB e) ω Z
  have hX : EncP false (fun q => if q ∈ R then X (.inl (q, (0, 0))) else false) VX :=
    encP_vStar C R encB false encX ω X
  have hZ : EncP (!false) (fun q => if q ∈ R then Z (.inl (q, (0, 0))) else false) VZ :=
    encP_vStar C R (fun e => !encB e) true encZ ω Z
  have key := hsim _ _ VX VZ hX hZ ω'
  have hrec : (fun s => grecord (injC C R) X Z F ω (.inr s)) =
      grecord (BS5Tower.ftR false C) VX VZ (simF C R wl F) ω' := by
    have cX := picture_core C R hok encB (BS5Tower.ftBasis C.prog C.basis false)
      (fun l => (F l).1) ω X
    have cZ := picture_core C R hok (fun e => !encB e)
      (fun s => !BS5Tower.ftBasis C.prog C.basis false s) (fun l => (F l).2) ω Z
    have bX : pBasis C R encB (BS5Tower.ftBasis C.prog C.basis false) = (injC C R).basis := by
      funext l
      rcases l with e | s <;> rfl
    have bZ : pBasis C R (fun e => !encB e) (fun s => !BS5Tower.ftBasis C.prog C.basis false s) =
        fun l => !(injC C R).basis l := by
      funext l
      rcases l with e | s <;> rfl
    rw [bX] at cX
    rw [bZ] at cZ
    funext s
    have eX := congrFun cX s
    have eZ := congrFun cZ s
    change (if (injC C R).basis (.inr s) then
        (run (fun l => !(injC C R).basis l) (injC C R).prog (fun l => (F l).2) ω ⟨Z, 0⟩).r
          (.inr s)
      else (run (injC C R).basis (injC C R).prog (fun l => (F l).1) ω ⟨X, 0⟩).r (.inr s)) =
      (if (BS5Tower.ftR false C).basis s then
        (run (fun l => !(BS5Tower.ftR false C).basis l) (BS5Tower.ftR false C).prog
          (fun l => (simF C R wl F l).2) ω' ⟨VZ, 0⟩).r s
      else (run (BS5Tower.ftR false C).basis (BS5Tower.ftR false C).prog
          (fun l => (simF C R wl F l).1) ω' ⟨VX, 0⟩).r s)
    have hb : (injC C R).basis (.inr s) = (BS5Tower.ftR false C).basis s := rfl
    rw [hb]
    split_ifs
    · exact eZ
    · exact eX
  change (BS5Tower.ftR false C).readout (fun s => grecord (injC C R) X Z F ω (.inr s)) = _
  rw [hrec, key]
  congr 1
  refine grecord_fresh C R hok _ _ (fun r hr => ?_) (fun r hr => ?_)
  · simp [hr, hx r hr]
  · simp [hr, hz r hr]

/-- **Lemma 14.5 and Theorem 14.6 with injection, Born rule, deterministic faults**
(`BS5Inj.bornLawI_inj` with the faults `simGI`). -/
theorem bornLawI_injD [DecidableEq Out] {wl : C.Q → C.L} (hok : InjOK C R wl)
    {Φ : Finset (IL C R)} {F : IL C R → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) (ρ) :
    bornLawI (injC C R) (liftM C ρ) F = bornLawI C ρ (simGI C R wl Φ F) := by
  obtain ⟨-, h, hsim⟩ := inj_simD C R hok hF
  set G := simGI C R wl Φ F
  funext out
  rw [bornLawI_eq_wtr, bornLawI_eq_wtr, liftM_sum]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum, wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wtr_sum, wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [liftM_ppoB, wtr_smul, wtr_finsum]
  have hpt : ∀ w : BQ C.prog → Bool,
      wtr (injC C R) F (fun r => if (injC C R).readout r = out then 1 else 0)
        (ppoB (liftB C x) (extZ C z w)) =
      wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z) := by
    intro w
    rw [wtr_ppoB, wtr_ppoB]
    have e1 := lawOf_eq_avg
      (fun ω => (injC C R).readout (grecord (injC C R) (liftB C x) (extZ C z w) F ω)) out
    have e2 := lawOf_eq_avg (fun τ => C.readout (grecord C x z G τ)) out
    rw [← e1, ← e2]
    refine congrArg Complex.ofReal ?_
    have e3 : (fun ω => (injC C R).readout (grecord (injC C R) (liftB C x) (extZ C z w) F ω)) =
        fun ω => C.readout (grecord C x z G
          (((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) ω + h)) :=
      funext fun ω => hsim _ _ x z (fun r _ => by simp [liftB]) (fun r _ => by simp [extZ]) ω
    rw [e3]
    have hs : Function.Surjective ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) := by
      rw [AddMonoidHom.coe_comp]
      exact (BS5Tower.piHom_surjective C.basis false).comp (resH_surjective C R)
    exact congrFun (lawOf_comp_add ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) hs h
      fun τ => C.readout (grecord C x z G τ)) out
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

theorem simF_reb {O : Type} (b : C.L → Bool) (ro : (C.L → Bool) → O) (wl : C.Q → C.L)
    (F : IL C R → Fault) : simF (reb C b ro) R wl F = simF C R wl F := by
  funext s
  rfl

end Circ

/-! ### The causal level reduction of the tower with injection -/

section CausalTower

variable {Out : Type} {A : UCirc Out}

/-- **Causal faults** on a level of the tower with injection: the fault of a location depends
only on the logical records of the locations of smaller rank than its owner. -/
def CausalG (X : JLevel A) (G : (A.C.L → Bool) → X.lv.B.L → Fault) : Prop :=
  ∀ κ κ' l, (∀ i, A.rk i < A.rk (X.lv.own l) → κ i = κ' i) → G κ l = G κ' l

/-- **The faults of the level simulated by the next level, on the logical record `κ`**: Lemma 14.5
in time order (`simGX`, both pictures) on the slice of `κ`, applied to the faults of `FT` with
the encoder errors moved to the first waits (`simF`). -/
noncomputable def simJ (X : JLevel A) (Φ : Finset X.next.lv.B.L)
    (G : (A.C.L → Bool) → X.next.lv.B.L → Fault) (κ : A.C.L → Bool) : X.lv.B.L → Fault :=
  fun l => (simGX X.lv.B.nodup (X.lv.basK κ) false (phiS X.lv.B X.R X.wl Φ)
      (fun s => (simF X.lv.B X.R X.wl (G κ) s).1) l,
    simGX X.lv.B.nodup (fun l => !X.lv.basK κ l) true (phiS X.lv.B X.R X.wl Φ)
      (fun s => (simF X.lv.B X.R X.wl (G κ) s).2) l)

theorem simJ_eq (X : JLevel A) (Φ : Finset X.next.lv.B.L)
    (G : (A.C.L → Bool) → X.next.lv.B.L → Fault) (κ : A.C.L → Bool) :
    simGI (X.lv.slice κ) X.R X.wl Φ (G κ) = simJ X Φ G κ :=
  rfl

theorem simF_causal (X : JLevel A) {G : (A.C.L → Bool) → X.next.lv.B.L → Fault}
    (hG : CausalG X.next G) {κ κ' : A.C.L → Bool} {s : BS5Tower.Site X.lv.B.prog}
    (h : ∀ i, A.rk i < A.rk (X.lv.own (BS5Tower.owner X.lv.B.prog s)) → κ i = κ' i) :
    simF X.lv.B X.R X.wl (G κ) s = simF X.lv.B X.R X.wl (G κ') s := by
  have hd : ∀ (βe : EL → Bool) (pr : Fault → PF),
      dltAll X.lv.B X.R X.wl βe (fun l => pr (G κ l)) s =
        dltAll X.lv.B X.R X.wl βe (fun l => pr (G κ' l)) s := by
    intro βe pr
    simp only [dltAll, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : BS5Tower.owner X.lv.B.prog s = X.wl r.val
    · have he : encErr X.lv.B X.R βe (fun l => pr (G κ l)) r =
          encErr X.lv.B X.R βe (fun l => pr (G κ' l)) r := by
        unfold encErr
        rw [run_congr (β' := βe) (F' := fun e => pr (G κ' (.inl (r, e)))) (ω' := 0)
          fun x _ => ⟨rfl, ?_, rfl⟩]
        have hx : G κ (.inl (r, x.1)) = G κ' (.inl (r, x.1)) := by
          refine hG κ κ' _ fun i hi => h i ?_
          change A.rk i < A.rk (X.lv.own (X.wl r.val)) at hi
          rwa [hr]
        exact congrArg pr hx
      rw [he]
    · rw [dltF_of_owner _ hr, dltF_of_owner _ hr]
  have hs : G κ (.inr s) = G κ' (.inr s) := hG κ κ' _ h
  have h1 := hd encB fun f => f.1
  have h2 := hd (fun e => !encB e) fun f => f.2
  simp only [simF]
  rw [hs, h1, h2]

/-- **The simulated faults are causal** (`CFrame.simG_local` for the `[[25, 1, 5]]` code with
injection): if the faults of the next level are causal, so are the faults of the level given by
Lemma 14.5 run in time order on every slice. -/
theorem simJ_causal (X : JLevel A) (hg : JGood X) (Φ : Finset X.next.lv.B.L)
    {G : (A.C.L → Bool) → X.next.lv.B.L → Fault} (hG : CausalG X.next G) :
    CausalG X (simJ X Φ G) := by
  intro κ κ' l h
  have hag : ∀ x ∈ X.lv.B.prog, A.rk (X.lv.own x.1) ≤ A.rk (X.lv.own l) →
      X.lv.basK κ x.1 = X.lv.basK κ' x.1 ∧ ∀ s, BS5Tower.owner X.lv.B.prog s = x.1 →
        simF X.lv.B X.R X.wl (G κ) s = simF X.lv.B X.R X.wl (G κ') s := by
    intro x _ hx
    refine ⟨hg.ug.bas κ κ' x.1 fun i hi => h i (lt_of_lt_of_le hi hx), fun s hs => ?_⟩
    refine simF_causal X hG fun i hi => h i ?_
    rw [hs] at hi
    exact lt_of_lt_of_le hi hx
  have hs := hg.ug.sorted
  refine Prod.ext ?_ ?_
  · exact simGX_local (fun l => A.rk (X.lv.own l)) hs l fun x hx hxl =>
      ⟨(hag x hx hxl).1, fun s hs' => by rw [(hag x hx hxl).2 s hs']⟩
  · exact simGX_local (fun l => A.rk (X.lv.own l)) hs l fun x hx hxl =>
      ⟨by simp only [(hag x hx hxl).1], fun s hs' => by rw [(hag x hx hxl).2 s hs']⟩

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit of a level with causal faults**: the realizations of `BS5Tower.unoisy`
whose faults are causal (`CausalG`). Physical faults, fixed in advance, are causal. -/
noncomputable def cnoisyJ (X : JLevel A) (hg : JGood X) : NoisyCircuit X.lv.B.L Out where
  Real Φ := {G : (A.C.L → Bool) → X.lv.B.L → Fault //
    (∀ κ l, l ∉ Φ → G κ l = 0) ∧ CausalG X G ∧ IsProbDist (X.lv.lawG G)}
  out G := X.lv.lawG G.val
  ideal := X.lv.lawG fun _ => 0
  isProbDist_out G := G.property.2.2
  isProbDist_ideal := (unoisy X.lv hg.ug).isProbDist_ideal
  out_empty G := by
    have : G.val = fun _ => 0 :=
      funext fun κ => funext fun l => G.property.1 κ l (Finset.notMem_empty l)
    change X.lv.lawG G.val = _
    rw [this]

/-- **The causal level reduction of the tower with injection** (Lemma 14.5 in time order,
Theorem 14.6, injection by noisy encoders, `[[25, 1, 5]]` code): the next level and a level,
both with causal faults, form a `LevelReduction`, with the bad locations and malignant sets of
`BS5Inj.jReduction`. The faults of the level are explicit (`simJ`) and causal (`simJ_causal`). -/
noncomputable def cjReduction (X : JLevel A) (hg : JGood X) :
    LevelReduction (cnoisyJ X.next hg.next) (cnoisyJ X hg) where
  bad := (jReduction X hg).bad
  malignant := (jReduction X hg).malignant
  sim {Φ} G := by
    have hlaw : ∀ κ, bornLawI (X.lv.slice κ) X.lv.inp (simJ X Φ G.val κ) =
        bornLawI (X.next.lv.slice κ) X.next.lv.inp (G.val κ) := by
      intro κ
      have h := bornLawI_injD (X.lv.slice κ) X.R (hg.ok_slice κ) (G.property.1 κ) X.lv.inp
      rw [liftM_reb, simJ_eq] at h
      exact h.symm
    have he : X.lv.lawG (simJ X Φ G.val) = X.next.lv.lawG G.val := by
      funext x
      simp only [ULevel.lawG, hlaw]
    refine ⟨⟨simJ X Φ G.val, fun κ l hl => ?_, simJ_causal X hg Φ G.property.2.1,
      he ▸ G.property.2.2⟩, he⟩
    have := (inj_simD (X.lv.slice κ) X.R (hg.ok_slice κ) (G.property.1 κ)).1 l hl
    rwa [simJ_eq] at this
  exists_disjoint_witness := (jReduction X hg).exists_disjoint_witness

/-! ### The threshold theorem with causal faults -/

variable (M : MagicU A)

/-- The noisy level `k` of the tower with injection, with causal faults. -/
noncomputable abbrev jcn (k : ℕ) : NoisyCircuit (jlevel M k).lv.B.L Out :=
  cnoisyJ (jlevel M k) (jgood_level M k)

/-- The causal level reductions of the tower with injection. -/
noncomputable abbrev cjred (k : ℕ) : LevelReduction (jcn M (k + 1)) (jcn M k) :=
  cjReduction (jlevel M k) (jgood_level M k)

theorem jcn_zero_ideal : (jcn M 0).ideal = A.bornLaw :=
  unoisy_level_zero_ideal

omit [Fintype Out] [DecidableEq Out] in
/-- **At the level `0`, causal faults on the input waits of the magic register do not depend on
the logical record**: they are fixed Pauli errors on the raw magic states (the first locations
of the register have minimal rank). This is what a distillation circuit consuming the injected
states needs. -/
theorem causal_wl_const {G : (A.C.L → Bool) → (jlevel M 0).lv.B.L → Fault}
    (hG : CausalG (jlevel M 0) G) {r : A.C.Q} (hr : r ∈ M.R) (κ κ' : A.C.L → Bool) :
    G κ (M.wl r) = G κ' (M.wl r) :=
  hG κ κ' _ fun i hi => absurd hi (Nat.not_lt.mpr (M.minr r hr i))

variable {I : Type} [Fintype I]

/-- **Causal level reduction from the level `n` to the level `0`**. -/
noncomputable def credTo : (n : ℕ) → AdvNoise (jcn M n) I → AdvNoise (jcn M 0) I
  | 0, ν => ν
  | n + 1, ν => credTo n ((cjred M n).reduce ν)

theorem credTo_out : ∀ (n : ℕ) (ν : AdvNoise (jcn M n) I), (credTo M n ν).out = ν.out
  | 0, _ => rfl
  | n + 1, ν => (credTo_out n _).trans ((cjred M n).reduce_out ν)

/-- **The rates after causal level reduction to the level `0`** (as `BS5Inj.rate_redTo`). -/
theorem rate_credTo : ∀ (n : ℕ) (ν : AdvNoise (jcn M n) I) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
    (∀ l, (∀ r ∈ (jlevel M n).R, l ≠ (jlevel M n).wl r) → ν.rate l ≤ c) →
    (∀ r ∈ (jlevel M n).R, ν.rate ((jlevel M n).wl r) ≤ ω) →
    (∀ l, (∀ r ∈ M.R, l ≠ M.wl r) → (credTo M n ν).rate l ≤ cR n c) ∧
      ∀ r ∈ M.R, (credTo M n ν).rate (M.wl r) ≤ ωR n c ω
  | 0, _, _, _, _, _, hc, hω => ⟨hc, hω⟩
  | n + 1, ν, c, ω, hc0, hω0, hc, hω => by
    have hg := jgood_level M n
    set X := jlevel M n with hX
    have hwl : ∀ r ∈ (jlevel M (n + 1)).R, ∃ r0 : RQ X.lv.B X.R,
        (jlevel M (n + 1)).wl r = Sum.inl (r0, Sum.inl (0, 0)) := by
      intro r hr
      obtain ⟨r0, hr0, rfl⟩ := (mem_regN (X.lv.slice 0) X.R).mp hr
      exact ⟨⟨r0, hr0⟩, wlN_inp (X.lv.slice 0) X.R X.wl hr0⟩
    have hle : ∀ l, (cjred M n).rate ν.rate l ≤
        kC * c ^ 3 + if ∃ r ∈ X.R, X.wl r = l then 49 * c + ω else 0 := by
      intro l
      refine sum_malInj_le X.lv.B X.R hg.ok ν.rate_nonneg hc0 hω0 (fun s => hc _ ?_)
        (fun r e he => hc _ ?_) (fun r => ?_) l
      · intro r hr h
        obtain ⟨r0, h0⟩ := hwl r hr
        rw [h0] at h
        exact Sum.inr_ne_inl h
      · intro r' hr' h
        obtain ⟨r0, h0⟩ := hwl r' hr'
        rw [h0] at h
        exact he (Prod.mk.inj (Sum.inl_injective h)).2
      · have hm : inp (X.lv.slice 0) r.val ∈ (jlevel M (n + 1)).R :=
          (mem_regN (X.lv.slice 0) X.R).mpr ⟨r.val, r.property, rfl⟩
        have := hω _ hm
        have e : (jlevel M (n + 1)).wl (inp (X.lv.slice 0) r.val) = Sum.inl (r, Sum.inl (0, 0)) :=
          wlN_inp (X.lv.slice 0) X.R X.wl r.property
        rwa [e] at this
    have hc' : 0 ≤ kC * c ^ 3 := by have := kC_pos; positivity
    refine rate_credTo n ((cjred M n).reduce ν) hc' (by positivity) (fun l hl => ?_) fun r hr => ?_
    · rw [LevelReduction.reduce_rate]
      refine (hle l).trans ?_
      rw [ite_eq_right fun ⟨r, hr, he⟩ => hl r hr he.symm, add_zero]
    · rw [LevelReduction.reduce_rate]
      refine (hle _).trans ?_
      rw [ite_eq_left ⟨r, hr, rfl⟩]
      linarith

/-- **The universal threshold theorem with injected magic states, causal form** (`[[25, 1, 5]]`
code, `t = 2`): for every adversarial local stochastic noise of rate at most `p ≤ p_th / 2` on the
level `n` whose faults are causal in the logical record (`CausalG`; physical faults fixed in
advance are), the outcome distribution is within `|L| p_th (p / p_th) ^ (3 ^ n) + 100 |R| p` of
the ideal adaptive Born law, and the reduction to the level `0` keeps the faults causal: the
faults reaching the raw magic states are fixed Pauli errors (`causal_wl_const`). -/
theorem cinj_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ BS5Tower.towerThreshold / 2)
    (n : ℕ) (ν : AdvNoise (jcn M n) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      Fintype.card A.C.L * (BS5Tower.towerThreshold * (p / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        #M.R * (100 * p) := by
  have hth := thresholdRate_pos (t := 2) kC_pos
  have hK : kC * p ^ 2 ≤ 1 / 2 := by
    have h1 : p ^ 2 ≤ (BS5Tower.towerThreshold / 2) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    have h2 := kC_mul_sq_towerThreshold
    have := kC_pos
    nlinarith
  rw [← jcn_zero_ideal M, ← credTo_out M n ν]
  refine (AdvNoise.totalVariationDistance_out_ideal_le_sum_rate _).trans ?_
  obtain ⟨hC, hΩ⟩ := rate_credTo M n ν hp0 hp0 (fun l _ => hν l) fun r _ => hν _
  have hω : ωR n p p ≤ 100 * p := by
    have := ωR_le n p hp0 hK
    linarith
  have hc0 : 0 ≤ cR n p := by rw [cR_eq]; positivity
  calc ∑ l : A.C.L, (credTo M n ν).rate l
      ≤ ∑ l : A.C.L, (cR n p + if l ∈ M.R.image M.wl then 100 * p else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with h
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
          linarith [hΩ r hr]
        · have : ∀ r ∈ M.R, l ≠ M.wl r := fun r hr he =>
            h (Finset.mem_image.mpr ⟨r, hr, he.symm⟩)
          linarith [hC l this]
    _ = Fintype.card A.C.L * cR n p + #(M.R.image M.wl) * (100 * p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [cR_eq]
        gcongr
        exact_mod_cast Finset.card_image_le

end CausalTower

end BS5Causal
