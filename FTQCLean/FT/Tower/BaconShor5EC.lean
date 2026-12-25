/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Tower

/-!
# The gadgets of the `[[25, 1, 5]]` simulation: ECRP and ECCP for two faults

This file computes, in the X picture of orientation `o` (the Z picture being the X picture of the
opposite orientation, `BS5Tower.ftBasis_dual`), what the elementary gadgets of
`FTQCLean.FT.Tower.BaconShor5Tower` do, and proves the gadget properties needed for `t = 2`, in
the counting form: the error left on the line parities has weight at most the number of faulty
locations. No kernel enumeration of fault patterns is used; everything is proved check by check
and position by position.

## Main statements

* `BS5Tower.chk_run`, `BS5Tower.chks_run`, `BS5Tower.chks_rec`: a gauge check, and a list of
  gauge checks, on any state: the data move by a word depending on the faults and the tape only,
  the records of the `Z ⊗ Z` checks are the parities of the data.
* `BS5Tower.round_lp_clean`, `BS5Tower.round_syn_clean`: a fault-free round keeps the line
  parities (the `X ⊗ X` gauge noise cancels) and records their syndrome.
* `BS5Tower.wt_eRd_le`: the faults of a round move the line parities by a word of weight at most
  their number.
* `BS5Tower.pick_spec` (**the window decoder**): if the rounds with at most two faults in total
  record the true syndrome when fault-free, the window decoder returns the syndrome of the data
  at some round.
* `BS5Tower.ec_core`, `BS5Tower.ec_x` (**ECRP and ECCP for `t = 2`**): with `N ≤ 2` faults the
  output of the EC gadget is within `N` errors of a codeword; with minimum-weight decoding an
  input within `2 - N` errors of a codeword `x` gives an output within `N` errors of `x`; without
  faults the records are those of an ideal run and the output is the decoded codeword (the first
  line with anchored decoding).
* `BS5Tower.ecs_x`: the EC gadgets of the outgoing links of a location.
* `BS5Tower.run_trans`, `BS5Tower.gad_prep`, `BS5Tower.gad_cnot`, `BS5Tower.gad_meas`,
  `BS5Tower.gad_wait`: the transversal gadgets, position by position.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.7–10.14 (the gadget properties, here for `t = 2`), Section 12.3 (repeated syndrome
measurement), Section 18.3; P. Aliferis, A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BS5Tower

open CSSTower PhaseTower

/-! ### Weights of sums -/

theorem wt_single (j : Fin 5) (x : Bool) : wt (Pi.single j x) = if x then 1 else 0 := by
  revert j x; decide

theorem wt_single_le (j : Fin 5) (x : Bool) : wt (Pi.single j x) ≤ 1 := by
  rw [wt_single]
  split_ifs <;> omega

theorem wt_listSum_le (l : List W5) : wt l.sum ≤ (l.map wt).sum := by
  induction l with
  | nil => simp [wt_zero]
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem wt_sum_le {ι : Type} (s : Finset ι) (f : ι → W5) :
    wt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem lp_listSum (o : Bool) (l : List (Pos → Bool)) : lp o l.sum = (l.map (lp o)).sum := by
  induction l with
  | nil => simp [lp_zero]
  | cons a l ih => rw [List.sum_cons, lp_add, ih, List.map_cons, List.sum_cons]

theorem add_self5 (v : W5) : v + v = 0 := by
  revert v; decide

theorem wt_add_cst5_self (v : W5) (y : Bool) : wt (v + cst5 y + cst5 y) = wt v := by
  revert v y; decide

/-! ### A gauge check on its local qubits -/

/-- The data block of a local EC state. -/
def dw (s : PSt EQ ELab) : Pos → Bool := fun p => s.v (.inl p)

theorem dw_add (s s' : PSt EQ ELab) : dw (s + s') = dw s + dw s' := rfl

/-- The change of the first qubit of a check of basis `bb`. -/
def dA1 (bb : Bool) (F : ELab → PF) (ω : ELab → Bool) (c : Chk) : Bool :=
  if bb then ω (c, 0) + (F (c, 0)).1.1 + (F (c, 1)).1.1 else (F (c, 1)).1.1

/-- The change of the second qubit of a check of basis `bb`. -/
def dA2 (bb : Bool) (F : ELab → PF) (ω : ELab → Bool) (c : Chk) : Bool :=
  if bb then ω (c, 0) + (F (c, 0)).1.1 + (F (c, 1)).1.2 + (F (c, 2)).1.1 else (F (c, 2)).1.1

/-- The change of the data block by a check: it depends on the faults and the tape of the check
only, not on the state. -/
def dChk (bb : Bool) (F : ELab → PF) (ω : ELab → Bool) (c : Chk) : Pos → Bool :=
  Pi.single (p1 c) (dA1 bb F ω c) + Pi.single (p2 c) (dA2 bb F ω c)

theorem chkProg_eq (c : Chk) : chkProg c =
    [((c, 0), chkOp c 0), ((c, 1), chkOp c 1), ((c, 2), chkOp c 2), ((c, 3), chkOp c 3)] := rfl

/-- **A gauge check, on any state**: the data move by `dChk`, the other ancillas and the records
of the other checks are untouched, and the record of a `Z ⊗ Z` check is the parity of its pair
plus a sum of faults. -/
theorem chk_run {β : ELab → Bool} {F : ELab → PF} {ω : ELab → Bool} (c : Chk) (bb : Bool)
    (hβ : ∀ i, β (c, i) = bb) (s : PSt EQ ELab) :
    dw (run β (chkProg c) F ω s) = dw s + dChk bb F ω c ∧
    (∀ c', c' ≠ c → (run β (chkProg c) F ω s).v (.inr c') = s.v (.inr c')) ∧
    (∀ e : ELab, e.1 ≠ c → (run β (chkProg c) F ω s).r e = s.r e) ∧
    (bb = false → (run β (chkProg c) F ω s).r (c, 3) = dw s (p1 c) + dw s (p2 c) +
      ((F (c, 0)).1.1 + (F (c, 1)).1.2 + (F (c, 2)).1.2 + (F (c, 3)).2)) := by
  have h12 := p1_ne_p2 c
  rw [chkProg_eq]
  simp only [run_cons, run_nil, chkOp, hβ]
  refine ⟨?_, fun c' hc' => ?_, fun e he => ?_, fun hb => ?_⟩
  · funext p
    cases bb <;> simp [step, dw, dChk, dA1, dA2, Function.update_apply, Pi.single_apply] <;>
      split_ifs <;> simp_all <;> grind
  · cases bb <;> simp [step, Function.update_apply, hc']
  · have : e ≠ (c, 3) := fun h => he (by rw [h])
    cases bb <;> simp [step, Function.update_apply, this]
  · subst hb
    simp [step, dw, Ne.symm h12]
    grind

theorem dChk_of_zero {F : ELab → PF} {ω : ELab → Bool} {c : Chk} (h : ∀ i, F (c, i) = 0) :
    dChk false F ω c = 0 := by
  simp [dChk, dA1, dA2, h]

/-- **A list of checks of one basis, on any state**: the data move by the sum of the changes of
the checks; the records of the other checks are untouched. -/
theorem chks_run {β : ELab → Bool} {F : ELab → PF} {ω : ELab → Bool} (bb : Bool) :
    ∀ (cs : List Chk), (∀ c ∈ cs, ∀ i, β (c, i) = bb) → ∀ s : PSt EQ ELab,
      dw (run β (cs.flatMap chkProg) F ω s) = dw s + (cs.map (dChk bb F ω)).sum ∧
      (∀ e : ELab, e.1 ∉ cs → (run β (cs.flatMap chkProg) F ω s).r e = s.r e)
  | [], _, s => ⟨by simp, fun _ _ => rfl⟩
  | c :: cs, hβ, s => by
    rw [List.flatMap_cons, run_append]
    obtain ⟨a1, -, a3, -⟩ := chk_run c bb (hβ c List.mem_cons_self) s
    obtain ⟨b1, b3⟩ := chks_run bb cs (fun c' h => hβ c' (List.mem_cons_of_mem _ h))
      (run β (chkProg c) F ω s)
    refine ⟨by rw [b1, a1, List.map_cons, List.sum_cons]; abel, fun e he => ?_⟩
    rw [List.mem_cons, not_or] at he
    rw [b3 e he.2, a3 e he.1]

/-- **Fault-free `Z ⊗ Z` checks** keep the data and record the parities of their pairs. -/
theorem chks_rec {β : ELab → Bool} {F : ELab → PF} {ω : ELab → Bool} :
    ∀ (cs : List Chk), cs.Nodup → (∀ c ∈ cs, ∀ i, β (c, i) = false) →
      (∀ c ∈ cs, ∀ i, F (c, i) = 0) → ∀ s : PSt EQ ELab,
      dw (run β (cs.flatMap chkProg) F ω s) = dw s ∧
      ∀ c ∈ cs, (run β (cs.flatMap chkProg) F ω s).r (c, 3) = dw s (p1 c) + dw s (p2 c)
  | [], _, _, _, s => ⟨rfl, fun _ h => by simp at h⟩
  | c :: cs, hnd, hβ, hF, s => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, run_append]
    obtain ⟨a1, -, a3, a4⟩ := chk_run (F := F) (ω := ω) c false (hβ c List.mem_cons_self) s
    have hd : dw (run β (chkProg c) F ω s) = dw s := by
      rw [a1, dChk_of_zero (hF c List.mem_cons_self), add_zero]
    obtain ⟨b1, b2⟩ := chks_rec cs hnd.2 (fun c' h => hβ c' (List.mem_cons_of_mem _ h))
      (fun c' h => hF c' (List.mem_cons_of_mem _ h)) (run β (chkProg c) F ω s)
    refine ⟨b1.trans hd, fun c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have hr := (chks_run (β := β) (F := F) (ω := ω) false cs
        (fun c'' h => hβ c'' (List.mem_cons_of_mem _ h)) (run β (chkProg c') F ω s)).2 (c', 3)
        hnd.1
      rw [hr, a4 rfl]
      have h0 := hF c' List.mem_cons_self
      simp [h0]
    · rw [b2 c' hc', hd]

/-! ### A round of gauge checks on its local qubits -/

/-- The checks of the round `r`. -/
def roundList (r : Fin 9) : List Chk :=
  halfList r false ++ halfList r true

theorem roundOps_eq (r : Fin 9) :
    roundOps r = (halfList r false).flatMap chkProg ++ (halfList r true).flatMap chkProg := rfl

theorem mem_halfList {r : Fin 9} {d : Bool} {c : Chk} (h : c ∈ halfList r d) :
    c.1 = r ∧ c.2.1 = d := by
  simp only [halfList, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem nodup_halfList (r : Fin 9) (d : Bool) : (halfList r d).Nodup :=
  List.Nodup.map (fun x y h => by simpa using h)
    (List.Nodup.product (List.nodup_finRange 4) (List.nodup_finRange 5))

theorem nodup_roundList (r : Fin 9) : (roundList r).Nodup := by
  rw [roundList, List.nodup_append]
  refine ⟨nodup_halfList r false, nodup_halfList r true, fun a ha b hb he => ?_⟩
  have h1 := (mem_halfList ha).2
  have h2 := (mem_halfList hb).2
  rw [he] at h1
  rw [h1] at h2
  exact Bool.false_ne_true h2

theorem mem_roundList (c : Chk) : c ∈ roundList c.1 := by
  obtain ⟨r, d, k, m⟩ := c
  cases d <;> simp [roundList, halfList, List.mem_product]

/-- The two qubits of an `X ⊗ X` check (direction other than `o`) lie on one line of direction
`o`. -/
theorem lineOf_p1_p2 {o : Bool} {c : Chk} (h : c.2.1 ≠ o) :
    lineOf o (p1 c) = lineOf o (p2 c) := by
  obtain ⟨r, d, k, m⟩ := c
  simp only at h
  have hd : d = !o := by cases d <;> cases o <;> simp_all
  subst hd
  cases o <;> rfl

/-- The line parities of the change of an `X ⊗ X` check. -/
theorem lp_dChk_true {o : Bool} {c : Chk} (h : c.2.1 ≠ o) (F : ELab → PF) (ω : ELab → Bool) :
    lp o (dChk true F ω c) = Pi.single (lineOf o (p1 c)) (dA1 true F ω c + dA2 true F ω c) := by
  rw [dChk, lp_add, lp_single, lp_single, ← lineOf_p1_p2 h, ← Pi.single_add]

/-- **A fault-free round of gauge checks keeps the line parities**, whatever the tape and the
state: the `Z ⊗ Z` checks do not move the data, the `X ⊗ X` checks flip two qubits of one line. -/
theorem round_lp_clean (o : Bool) (r : Fin 9) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps r) 0 ω s)) = lp o (dw s) := by
  have half : ∀ (d : Bool) (s : PSt EQ ELab),
      lp o (dw (run (ecBasisL o) ((halfList r d).flatMap chkProg) 0 ω s)) = lp o (dw s) := by
    intro d s
    have hβ : ∀ c ∈ halfList r d, ∀ i, ecBasisL o (c, i) = xor d o := fun c hc i => by
      simp [ecBasisL, (mem_halfList hc).2]
    rw [(chks_run (F := 0) (ω := ω) _ _ hβ s).1, lp_add, lp_listSum, List.map_map]
    suffices h : ∀ c ∈ halfList r d, (lp o ∘ dChk (xor d o) 0 ω) c = 0 by
      rw [List.map_congr_left h]
      simp
    intro c hc
    have hcd := (mem_halfList hc).2
    simp only [Function.comp_apply]
    by_cases hdo : d = o
    · subst hdo
      rw [Bool.xor_self, dChk_of_zero fun _ => rfl, lp_zero]
    · have hx : xor d o = true := by cases d <;> cases o <;> simp_all
      rw [hx, lp_dChk_true (hcd ▸ hdo)]
      simp [dA1, dA2, CharTwo.add_self_eq_zero]
  rw [roundOps_eq, run_append, half, half]

theorem rSyn_eq_lp (o : Bool) (r : Fin 9) (rec : ELab → Bool) (v : Pos → Bool)
    (h : ∀ c ∈ halfList r o, rec (c, 3) = v (p1 c) + v (p2 c)) :
    rSyn o r rec = synW5 (lp o v) := by
  funext k
  simp only [rSyn, synW5, lp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  refine h (r, o, k, m) ?_
  simp [halfList, List.mem_product]

/-- **A fault-free round of gauge checks records the syndrome** of the line parities of its input,
whatever the tape and the state. -/
theorem round_syn_clean (o : Bool) (r : Fin 9) (ω : ELab → Bool) (s : PSt EQ ELab) :
    rSyn o r (run (ecBasisL o) (roundOps r) 0 ω s).r = synW5 (lp o (dw s)) := by
  have hβ : ∀ d, ∀ c ∈ halfList r d, ∀ i, ecBasisL o (c, i) = xor d o := fun d c hc i => by
    simp [ecBasisL, (mem_halfList hc).2]
  have hsyn : ∀ (s' : PSt EQ ELab), (∀ c ∈ halfList r o, ∀ i, ecBasisL o (c, i) = false) →
      ∀ c ∈ halfList r o, (run (ecBasisL o) ((halfList r o).flatMap chkProg) 0 ω s').r (c, 3) =
        dw s' (p1 c) + dw s' (p2 c) := fun s' hb =>
    (chks_rec (F := 0) (ω := ω) _ (nodup_halfList r o) hb (fun _ _ _ => rfl) s').2
  have hb : ∀ c ∈ halfList r o, ∀ i, ecBasisL o (c, i) = false := fun c hc i => by
    rw [hβ o c hc i, Bool.xor_self]
  have hother : ∀ (s' : PSt EQ ELab), ∀ c ∈ halfList r o,
      (run (ecBasisL o) ((halfList r (!o)).flatMap chkProg) 0 ω s').r (c, 3) = s'.r (c, 3) :=
    fun s' c hc => (chks_run (F := 0) (ω := ω) _ _ (hβ (!o)) s').2 (c, 3) fun h => by
      have h1 := (mem_halfList h).2
      have h2 := (mem_halfList hc).2
      rw [h1] at h2
      cases o <;> simp at h2
  have hlp : lp o (dw (run (ecBasisL o) ((halfList r (!o)).flatMap chkProg) 0 ω s)) =
      lp o (dw s) := by
    rw [(chks_run (F := 0) (ω := ω) _ _ (hβ (!o)) s).1, lp_add, lp_listSum, List.map_map]
    suffices h : ∀ c ∈ halfList r (!o), (lp o ∘ dChk (xor (!o) o) 0 ω) c = 0 by
      rw [List.map_congr_left h]
      simp
    intro c hc
    have hcd := (mem_halfList hc).2
    have hx : xor (!o) o = true := by cases o <;> rfl
    simp only [Function.comp_apply]
    rw [hx, lp_dChk_true (by rw [hcd]; cases o <;> simp)]
    simp [dA1, dA2, CharTwo.add_self_eq_zero]
  rw [roundOps_eq, run_append]
  cases o
  · -- the syndrome checks come first
    simp only [Bool.not_false] at hother
    refine rSyn_eq_lp false r _ (dw s) fun c hc => ?_
    rw [hother _ c hc, hsyn s hb c hc]
  · -- the gauge checks come first
    simp only [Bool.not_true] at hlp
    rw [← hlp]
    exact rSyn_eq_lp true r _ _ fun c hc => hsyn _ hb c hc

/-! ### The faults of a round -/

/-- The line parities left by the faults of the round `r`, from the zero state with the zero
tape. -/
def eRd (o : Bool) (r : Fin 9) (F : ELab → PF) : W5 :=
  lp o (dw (run (ecBasisL o) (roundOps r) F 0 0))

/-- The number of faulty locations of a check. -/
def nC (F : ELab → PF) (c : Chk) : ℕ := #{i : Fin 4 | F (c, i) ≠ 0}

theorem wt_lp_dChk_le (o : Bool) (F : ELab → PF) (c : Chk) :
    wt (lp o (dChk (xor c.2.1 o) F 0 c)) ≤ nC F c := by
  by_cases hdo : c.2.1 = o
  · rw [hdo, Bool.xor_self, dChk, lp_add, lp_single, lp_single]
    refine (wt_add_le _ _).trans ?_
    rw [wt_single, wt_single]
    simp only [dA1, dA2, Bool.false_eq_true, ↓reduceIte]
    have h1 : (F (c, 1)).1.1 = true → (1 : Fin 4) ∈ (univ.filter fun i => F (c, i) ≠ 0) :=
      fun h => by simp only [mem_filter, mem_univ, true_and]; intro h0; simp [h0] at h
    have h2 : (F (c, 2)).1.1 = true → (2 : Fin 4) ∈ (univ.filter fun i => F (c, i) ≠ 0) :=
      fun h => by simp only [mem_filter, mem_univ, true_and]; intro h0; simp [h0] at h
    unfold nC
    by_cases a : (F (c, 1)).1.1 = true <;> by_cases b : (F (c, 2)).1.1 = true
    · simp only [a, b, ↓reduceIte]
      have : ({1, 2} : Finset (Fin 4)) ⊆ (univ.filter fun i => F (c, i) ≠ 0) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h1 a
        · exact h2 b
      exact (card_le_card this).trans' (by decide)
    · simp only [a, ↓reduceIte, Bool.not_eq_true] at b ⊢
      simp only [b]
      exact card_pos.mpr ⟨1, h1 a⟩
    · simp only [b, ↓reduceIte, Bool.not_eq_true] at a ⊢
      simp only [a]
      exact card_pos.mpr ⟨2, h2 b⟩
    · simp only [Bool.not_eq_true] at a b
      simp [a, b]
  · have hx : xor c.2.1 o = true := by cases h : c.2.1 <;> cases o <;> simp_all
    rw [hx, lp_dChk_true hdo, wt_single]
    split_ifs with h
    · unfold nC
      refine card_pos.mpr ?_
      by_contra hn
      simp only [filter_nonempty_iff, mem_univ, true_and, not_exists, not_not] at hn
      simp [dA1, dA2, hn] at h
    · exact Nat.zero_le _

set_option maxRecDepth 100000 in
/-- The faulty locations of a round, counted check by check. -/
theorem card_round (F : ELab → PF) (r : Fin 9) :
    #{e : ELab | e.1.1 = r ∧ F e ≠ 0} = ((roundList r).map (nC F)).sum := by
  rw [← List.sum_toFinset _ (nodup_roundList r)]
  have hmaps : ∀ e ∈ (univ.filter fun e : ELab => e.1.1 = r ∧ F e ≠ 0),
      e.1 ∈ (roundList r).toFinset := by
    intro e he
    rw [mem_filter] at he
    rw [List.mem_toFinset, ← he.2.1]
    exact mem_roundList e.1
  rw [card_eq_sum_card_fiberwise fun e he => hmaps e he]
  refine sum_congr rfl fun c hc => ?_
  have hcr : c.1 = r := by
    simp only [List.mem_toFinset, roundList, List.mem_append] at hc
    rcases hc with hc | hc <;> exact (mem_halfList hc).1
  unfold nC
  refine card_nbij' (fun e => e.2) (fun i => (c, i)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [coe_filter, mem_filter, mem_univ, true_and] at he
    simp only [coe_filter, mem_univ, true_and]
    obtain ⟨⟨-, h⟩, rfl⟩ := he
    exact h
  · intro i hi
    simp only [coe_filter, mem_univ, true_and] at hi
    simp only [coe_filter, mem_filter, mem_univ, true_and]
    exact ⟨⟨hcr, hi⟩, rfl⟩
  · intro e he
    simp only [coe_filter, mem_filter, mem_univ, true_and] at he
    obtain ⟨-, rfl⟩ := he
    rfl
  · intro i _
    rfl

/-- **The faults of a round move the line parities by a word of weight at most their number.** -/
theorem wt_eRd_le (o : Bool) (r : Fin 9) (F : ELab → PF) :
    wt (eRd o r F) ≤ #{e : ELab | e.1.1 = r ∧ F e ≠ 0} := by
  have hβ : ∀ d, ∀ c ∈ halfList r d, ∀ i, ecBasisL o (c, i) = xor d o := fun d c hc i => by
    simp [ecBasisL, (mem_halfList hc).2]
  have h1 := (chks_run (F := F) (ω := 0) _ _ (hβ false) 0).1
  have h2 := (chks_run (F := F) (ω := 0) _ _ (hβ true)
    (run (ecBasisL o) ((halfList r false).flatMap chkProg) F 0 0)).1
  have e : eRd o r F = ((roundList r).map fun c => lp o (dChk (xor c.2.1 o) F 0 c)).sum := by
    rw [eRd, roundOps_eq, run_append, h2, h1, show dw (0 : PSt EQ ELab) = 0 from rfl, zero_add,
      lp_add, lp_listSum, lp_listSum, roundList, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    congr 1
  rw [e, card_round]
  refine (wt_listSum_le _).trans ?_
  rw [List.map_map]
  exact List.sum_le_sum fun c _ => wt_lp_dChk_le o F c

/-- **A round of gauge checks, locally**: the line parities move by the error of its faults; if it
has no fault, its records give the syndrome of the input. -/
theorem roundL (o : Bool) (r : Fin 9) (F : ELab → PF) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps r) F ω s)) = lp o (dw s) + eRd o r F ∧
    ((∀ e : ELab, e.1.1 = r → F e = 0) →
      rSyn o r (run (ecBasisL o) (roundOps r) F ω s).r = synW5 (lp o (dw s))) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [BSTower.run_split, dw_add, lp_add, round_lp_clean, eRd]
  · rw [run_congr (β' := ecBasisL o) (F' := 0) (ω' := ω) fun x hx =>
      ⟨rfl, h x.1 (mem_roundOps hx), rfl⟩]
    exact round_syn_clean o r ω s

/-! ### The window decoder -/

/-- Three consecutive rounds with equal syndromes, from the round `r`. -/
def Win (σ : ℕ → Fin 4 → Bool) (r : ℕ) : Prop :=
  σ r = σ (r + 1) ∧ σ (r + 1) = σ (r + 2)

theorem pickAux_spec (σ : ℕ → Fin 4 → Bool) {r0 : ℕ} (h0 : Win σ r0) :
    ∀ (f r : ℕ), r ≤ r0 → r0 < r + f →
      ∃ r', r ≤ r' ∧ r' ≤ r0 ∧ Win σ r' ∧ pickAux σ f r = σ r'
  | 0, r, h1, h2 => absurd h2 (by omega)
  | f + 1, r, h1, h2 => by
    by_cases hw : Win σ r
    · refine ⟨r, le_rfl, h1, hw, ?_⟩
      rw [pickAux]
      split_ifs with h
      · rfl
      · exact absurd hw h
    · have hr : r ≠ r0 := fun h => hw (h ▸ h0)
      obtain ⟨r', a, b, c, d⟩ := pickAux_spec σ h0 f (r + 1) (by omega) (by omega)
      refine ⟨r', by omega, b, c, ?_⟩
      rw [pickAux]
      split_ifs with h
      · exact absurd h hw
      · exact d

theorem pickAux_add_const (σ : ℕ → Fin 4 → Bool) (c : Fin 4 → Bool) :
    ∀ f r, pickAux (fun i => σ i + c) f r = pickAux σ f r + c
  | 0, _ => rfl
  | f + 1, r => by
    simp only [pickAux, add_left_inj]
    split_ifs <;> first | rfl | exact pickAux_add_const σ c f (r + 1)

theorem pickAux_congr (σ τ : ℕ → Fin 4 → Bool) (h : ∀ i < 9, σ i = τ i) :
    ∀ f r, r + f ≤ 7 → pickAux σ f r = pickAux τ f r
  | 0, _, _ => h 8 (by norm_num)
  | f + 1, r, hr => by
    simp only [pickAux, h r (by omega), h (r + 1) (by omega), h (r + 2) (by omega),
      pickAux_congr σ τ h f (r + 1) (by omega)]

/-- **The window decoder commutes with a constant shift of the syndromes.** -/
theorem pick_add_const (σ : ℕ → Fin 4 → Bool) (c : Fin 4 → Bool) :
    pick (fun i => σ i + c) = pick σ + c :=
  pickAux_add_const σ c 7 0

/-- The window decoder returns a constant syndrome. -/
theorem pick_const (c : Fin 4 → Bool) : pick (fun _ => c) = c := by
  have := pick_add_const (fun _ => 0) c
  simp only [zero_add] at this
  rw [this]
  simp [pick, pickAux]

/-- The data at the round `r`: the input moved by the errors of the earlier rounds. -/
def dat (u : W5) (e : ℕ → W5) (r : ℕ) : W5 :=
  u + ∑ j ∈ range r, e j

theorem dat_succ_of (u : W5) (e : ℕ → W5) (r : ℕ) (h : e r = 0) : dat u e (r + 1) = dat u e r := by
  rw [dat, dat, sum_range_succ, h, add_zero]

/-- **The window decoder**: if every round with no fault records the syndrome of the data at that
round, and there are at most two faults in all, the window decoder returns the syndrome of the
data at some round. -/
theorem pick_spec (u : W5) (e : ℕ → W5) (n : ℕ → ℕ) (σ : ℕ → Fin 4 → Bool)
    (he : ∀ i, wt (e i) ≤ n i) (hσ : ∀ i < 9, n i = 0 → σ i = synW5 (dat u e i))
    (hN : ∑ i ∈ range 9, n i ≤ 2) : ∃ r < 9, pick σ = synW5 (dat u e r) := by
  have hz : ∀ i, n i = 0 → e i = 0 := fun i hi => eq_zero_of_wt _ (by have := he i; omega)
  have hN' := hN
  simp only [sum_range_succ, sum_range_zero, zero_add] at hN'
  -- three consecutive fault-free rounds
  obtain ⟨r0, hr0, c0, c1, c2⟩ : ∃ r0, r0 ≤ 6 ∧ n r0 = 0 ∧ n (r0 + 1) = 0 ∧ n (r0 + 2) = 0 := by
    by_cases a : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0
    · exact ⟨0, by omega, a.1, a.2.1, a.2.2⟩
    by_cases b : n 3 = 0 ∧ n 4 = 0 ∧ n 5 = 0
    · exact ⟨3, by omega, b.1, b.2.1, b.2.2⟩
    refine ⟨6, le_rfl, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reduceAdd]) <;> omega
  have hw0 : Win σ r0 := by
    refine ⟨?_, ?_⟩
    · rw [hσ r0 (by omega) c0, hσ (r0 + 1) (by omega) c1, dat_succ_of u e r0 (hz r0 c0)]
    · rw [hσ (r0 + 1) (by omega) c1, hσ (r0 + 2) (by omega) c2,
        dat_succ_of u e (r0 + 1) (hz _ c1)]
  obtain ⟨r1, -, hr1, ⟨w1, w2⟩, hp⟩ := pickAux_spec σ hw0 7 0 (Nat.zero_le _) (by omega)
  -- one of the three rounds of the window is fault-free
  have h3 : n r1 + n (r1 + 1) + n (r1 + 2) ≤ 2 := by
    refine le_trans ?_ hN
    have hs : ({r1, r1 + 1, r1 + 2} : Finset ℕ) ⊆ range 9 := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      simp only [mem_range]
      omega
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset hs)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]
  have hpick : pick σ = σ r1 := hp
  by_cases a : n r1 = 0
  · exact ⟨r1, by omega, by rw [hpick, hσ r1 (by omega) a]⟩
  by_cases b : n (r1 + 1) = 0
  · exact ⟨r1 + 1, by omega, by rw [hpick, w1, hσ (r1 + 1) (by omega) b]⟩
  have c : n (r1 + 2) = 0 := by omega
  exact ⟨r1 + 2, by omega, by rw [hpick, w1, w2, hσ (r1 + 2) (by omega) c]⟩

/-- **The specification of an EC gadget** (ECRP and ECCP for `t = 2`, and the ideal case), for
the input word `u`, the output word `out`, the number `N` of faults and the frame-corrected
syndromes `σ`. -/
def ECSpec (anch : Bool) (u out : W5) (N : ℕ) (σ : ℕ → Fin 4 → Bool) : Prop :=
  (N ≤ 2 → wt (out + cst5 (maj5 out)) ≤ N) ∧
  (anch = false → ∀ x, wt (u + cst5 x) + N ≤ 2 → wt (out + cst5 x) ≤ N) ∧
  (N = 0 → (∀ i < 9, σ i = synW5 u) ∧ out = cst5 (if anch then u 0 else maj5 u))

theorem add_cor_synW5 (anch : Bool) (v : W5) :
    v + cor anch (synW5 v) = cst5 (if anch then v 0 else maj5 v) := by
  cases anch
  · exact add_corr5_synW5 v
  · exact add_corrA_synW5 v

/-- **ECRP and ECCP for two faults, abstractly**: the input `u` moved by the errors `e i` of the
nine rounds, corrected by the window decoder, satisfies the specification of an EC gadget. -/
theorem ec_core (anch : Bool) (u : W5) (e : ℕ → W5) (n : ℕ → ℕ) (σ : ℕ → Fin 4 → Bool)
    (he : ∀ i, wt (e i) ≤ n i) (hσ : ∀ i < 9, n i = 0 → σ i = synW5 (dat u e i)) :
    ECSpec anch u (dat u e 9 + cor anch (pick σ)) (∑ i ∈ range 9, n i) σ := by
  have key : ∑ i ∈ range 9, n i ≤ 2 → ∃ r < 9,
      wt (dat u e 9 + cor anch (pick σ) + cst5 (if anch then dat u e r 0 else maj5 (dat u e r)))
        ≤ ∑ i ∈ range 9, n i ∧ wt (dat u e r + u) ≤ ∑ i ∈ range 9, n i := by
    intro hN
    obtain ⟨r, hr, hp⟩ := pick_spec u e n σ he hσ hN
    have hsplit : ∀ g : ℕ → W5, ∑ j ∈ range 9, g j = ∑ j ∈ range r, g j + ∑ j ∈ Ico r 9, g j :=
      fun g => (sum_range_add_sum_Ico g hr.le).symm
    have hsplitn : ∑ j ∈ range 9, n j = ∑ j ∈ range r, n j + ∑ j ∈ Ico r 9, n j :=
      (sum_range_add_sum_Ico n hr.le).symm
    refine ⟨r, hr, ?_, ?_⟩
    · have e1 : dat u e 9 + cor anch (pick σ) +
          cst5 (if anch then dat u e r 0 else maj5 (dat u e r)) = ∑ j ∈ Ico r 9, e j := by
        rw [hp, ← add_cor_synW5, dat, dat, hsplit]
        have : ∀ a b c d : W5, a + (b + c) + d + (a + b + d) = c := fun a b c d => by
          funext i
          simp only [Pi.add_apply]
          grind
        exact this _ _ _ _
      rw [e1]
      refine (wt_sum_le _ _).trans ((sum_le_sum fun i _ => he i).trans ?_)
      rw [hsplitn]
      omega
    · have e1 : dat u e r + u = ∑ j ∈ range r, e j := by
        rw [dat, add_comm u, add_assoc, add_self5, add_zero]
      rw [e1]
      refine (wt_sum_le _ _).trans ((sum_le_sum fun i _ => he i).trans ?_)
      rw [hsplitn]
      omega
  refine ⟨fun hN => ?_, fun ha x hx => ?_, fun h0 => ?_⟩
  · obtain ⟨r, -, h1, -⟩ := key hN
    have hm := maj5_of_wt _ _ (h1.trans hN)
    rwa [hm]
  · subst ha
    obtain ⟨r, -, h1, h2⟩ := key (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hx' : maj5 (dat u e r) = x := maj5_of_wt _ _ (by
      have : dat u e r + cst5 x = (dat u e r + u) + (u + cst5 x) := by
        rw [add_assoc, ← add_assoc u, add_self5, zero_add]
      rw [this]
      exact (wt_add_le _ _).trans (by omega))
    rwa [hx'] at h1
  · have hn0 : ∀ i ∈ range 9, n i = 0 := fun i hi => (sum_eq_zero_iff.mp h0) i hi
    have he0 : ∀ i < 9, e i = 0 := fun i hi =>
      eq_zero_of_wt _ (by have := he i; have := hn0 i (mem_range.mpr hi); omega)
    have hd : ∀ i ≤ 9, dat u e i = u := by
      intro i hi
      rw [dat, sum_eq_zero fun j hj => he0 j (by simp at hj; omega), add_zero]
    have hσ' : ∀ i < 9, σ i = synW5 u := fun i hi => by
      rw [hσ i hi (hn0 i (mem_range.mpr hi)), hd i hi.le]
    refine ⟨hσ', ?_⟩
    have hp : pick σ = synW5 u := by
      rw [show pick σ = pick (fun _ => synW5 u) from ?_, pick_const]
      unfold pick
      exact pickAux_congr σ _ hσ' 7 0 le_rfl
    rw [hd 9 le_rfl, hp, add_cor_synW5]

/-! ### The EC gadget placed in `FT(C)` -/

section Placed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {βf : Site P → Bool} {F : Site P → PF} {ω : Site P → Bool}

/-- The data block `q` in a state of `FT(C)`. -/
def bw (s : PSt (BQ P) (Site P)) (q : Q) : Pos → Bool :=
  fun p => s.v (.inl (q, p))

theorem bw_add (s s' : PSt (BQ P) (Site P)) (q : Q) : bw (s + s') q = bw s q + bw s' q := rfl

variable (P) in
/-- The program of the round `r` of the EC gadget of `k`. -/
def rProg (k : Lnk P) (r : Fin 9) : List (Site P × Op (BQ P)) :=
  (roundOps r).map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

variable (P) in
/-- The first `n` rounds of the EC gadget of `k`. -/
def ecPre (k : Lnk P) (n : ℕ) : List (Site P × Op (BQ P)) :=
  (ecUpTo n).map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

theorem ecPre_succ (k : Lnk P) (n : ℕ) : ecPre P k (n + 1) = ecPre P k n ++ rProg P k (rd n) := by
  simp only [ecPre, ecUpTo, List.map_append, rProg]

theorem ecProg_eq_ecPre (k : Lnk P) : ecProg P k = ecPre P k 9 := rfl

theorem rSyn_congr (o : Bool) (r : Fin 9) {f g : ELab → Bool}
    (h : ∀ e : ELab, e.1.1 = r → f e = g e) : rSyn o r f = rSyn o r g := by
  funext k
  simp only [rSyn]
  exact sum_congr rfl fun m _ => h _ rfl

/-- **A round of the EC gadget of `k`** in the X picture of orientation `o`: the line parities of
its block move by the error of the faults of the round; without fault in the round its records
give the syndrome of the input; it acts on its block and its own records only. -/
theorem round_x (o : Bool) (k : Lnk P) (r : Fin 9) (hβ : ∀ e, βf (es P k e) = ecBasisL o e)
    (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (rProg P k r) F ω s) k.val.2) = lp o (bw s k.val.2) + eRd o r (F ∘ es P k) ∧
    ((∀ e : ELab, e.1.1 = r → F (es P k e) = 0) →
      rSyn o r (fun e => (run βf (rProg P k r) F ω s).r (es P k e)) =
        synW5 (lp o (bw s k.val.2))) ∧
    (∀ q, q ≠ k.val.2 → bw (run βf (rProg P k r) F ω s) q = bw s q) ∧
    (∀ l', (∀ e : ELab, e.1.1 = r → l' ≠ es P k e) →
      (run βf (rProg P k r) F ω s).r l' = s.r l') := by
  have hb : βf ∘ es P k = ecBasisL o := funext hβ
  have hv : bw (run βf (rProg P k r) F ω s) k.val.2 = dw (run (ecBasisL o) (roundOps r)
      (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩) := funext fun p => by
    have := run_loc_v (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) (es_injective P k) βf
      (roundOps r) F ω s (.inl p)
    rw [hb] at this
    exact this
  have hr : (fun e => (run βf (rProg P k r) F ω s).r (es P k e)) = (run (ecBasisL o) (roundOps r)
      (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩).r := funext fun e => by
    have := run_loc_r (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) (es_injective P k) βf
      (roundOps r) F ω s e
    rw [hb] at this
    exact this
  obtain ⟨h1, h2⟩ := roundL o r (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩
  refine ⟨by rw [hv, h1]; rfl, fun hc => by rw [hr, h2 hc]; rfl, fun q hq => funext fun p => ?_,
    fun l' hl' => ?_⟩
  · refine run_loc_v_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ιE]
  · refine run_r_of_notMem (fun hm => ?_) s
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl' y.1 (mem_roundOps hy) rfl

/-- **The rounds of the EC gadget of `k`, one after the other**: after `n` rounds the line
parities have moved by the errors of their faults, and the syndrome recorded by a fault-free
round is that of the data at that round. -/
theorem ec_rounds (o : Bool) (k : Lnk P) (hβ : ∀ e, βf (es P k e) = ecBasisL o e)
    (s : PSt (BQ P) (Site P)) : ∀ n ≤ 9,
    lp o (bw (run βf (ecPre P k n) F ω s) k.val.2) =
        lp o (bw s k.val.2) + ∑ i ∈ range n, eRd o (rd i) (F ∘ es P k) ∧
    (∀ q, q ≠ k.val.2 → bw (run βf (ecPre P k n) F ω s) q = bw s q) ∧
    (∀ l', (∀ e : ELab, (e.1.1 : ℕ) < n → l' ≠ es P k e) →
      (run βf (ecPre P k n) F ω s).r l' = s.r l') ∧
    (∀ i < n, (∀ e : ELab, e.1.1 = rd i → F (es P k e) = 0) →
      rSyn o (rd i) (fun e => (run βf (ecPre P k n) F ω s).r (es P k e)) =
        synW5 (lp o (bw (run βf (ecPre P k i) F ω s) k.val.2)))
  | 0, _ => ⟨by simp [ecPre, ecUpTo], fun _ _ => rfl, fun _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    obtain ⟨a1, a2, a3, a4⟩ := ec_rounds o k hβ s n (by omega)
    rw [ecPre_succ, run_append]
    obtain ⟨b1, b2, b3, b4⟩ := round_x (F := F) (ω := ω) o k (rd n) hβ
      (run βf (ecPre P k n) F ω s)
    refine ⟨by rw [b1, a1, sum_range_succ, add_assoc], fun q hq => by rw [b3 q hq, a2 q hq],
      fun l' hl' => ?_, fun i hi hc => ?_⟩
    · rw [b4 l' fun e he => hl' e (by rw [he, rd_val (by omega)]; omega),
        a3 l' fun e he => hl' e (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← a4 i hi hc]
        refine rSyn_congr o (rd i) fun e he => b4 _ fun e' he' h => ?_
        have := es_injective P k h
        subst this
        rw [he] at he'
        have := congrArg Fin.val he'
        rw [rd_val (by omega), rd_val (by omega)] at this
        omega
      · exact b2 hc

variable (F) in
/-- The number of faulty locations of the EC gadget of `k`. -/
def nE (k : Lnk P) : ℕ := #{e : ELab | F (es P k e) ≠ 0}

set_option maxRecDepth 100000 in
theorem nE_eq_sum (k : Lnk P) :
    nE F k = ∑ i ∈ range 9, #{e : ELab | e.1.1 = rd i ∧ F (es P k e) ≠ 0} := by
  rw [nE, card_eq_sum_card_fiberwise (f := fun e : ELab => e.1.1) (t := univ)
    fun _ _ => mem_univ _]
  rw [← Fin.sum_univ_eq_sum_range (fun i => #{e : ELab | e.1.1 = rd i ∧ F (es P k e) ≠ 0}) 9]
  refine sum_congr rfl fun r _ => ?_
  have hr : rd (r : ℕ) = r := Fin.ext (rd_val r.isLt)
  rw [hr, filter_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

variable (o) in
/-- The data block `q`, corrected by the frame of the decoder. -/
def cw (s : PSt (BQ P) (Site P)) (tr : Tr5 Q L) (q : Q) : W5 :=
  lp o (bw s q) + tr.est q

set_option maxRecDepth 100000 in
/-- **The EC gadget of the link `k`** in the X picture (ECRP and ECCP for `t = 2`): it satisfies
the specification `ECSpec` (input: the data block corrected by the frame; output: the same after
the gadget and its decoder), acts on its data block, its ancillas and its records only. -/
theorem ec_x {β : L → Bool} {o : Bool} (anch : Bool) (k : Lnk P) (s : PSt (BQ P) (Site P))
    (tr : Tr5 Q L) (r' : Site P → Bool)
    (hr : ∀ e, r' (es P k e) = (run (ftBasis P β o) (ecProg P k) F ω s).r (es P k e)) :
    (∀ q', q' ≠ k.val.2 → bw (run (ftBasis P β o) (ecProg P k) F ω s) q' = bw s q') ∧
    (∀ q', q' ≠ k.val.2 → (trEC P anch o k r' tr).est q' = tr.est q') ∧
    (trEC P anch o k r' tr).reg = tr.reg ∧
    (∀ l', (∀ e, l' ≠ es P k e) → (run (ftBasis P β o) (ecProg P k) F ω s).r l' = s.r l') ∧
    ECSpec anch (cw o s tr k.val.2)
      (cw o (run (ftBasis P β o) (ecProg P k) F ω s) (trEC P anch o k r' tr) k.val.2) (nE F k)
      (fun i => eSyn P o k i r' + synW5 (tr.est k.val.2)) := by
  have hβ : ∀ e, ftBasis P β o (es P k e) = ecBasisL o e := fun _ => rfl
  rw [ecProg_eq_ecPre] at hr ⊢
  obtain ⟨a1, a2, a3, a4⟩ := ec_rounds (F := F) (ω := ω) o k hβ s 9 le_rfl
  refine ⟨a2, fun q' hq' => by simp [trEC, Function.update_of_ne hq'], rfl,
    fun l' hl' => a3 l' fun e _ => hl' e, ?_⟩
  set q := k.val.2
  set u := cw o s tr q
  set e : ℕ → W5 := fun i => eRd o (rd i) (F ∘ es P k)
  set n : ℕ → ℕ := fun i => #{e : ELab | e.1.1 = rd i ∧ F (es P k e) ≠ 0}
  set σ : ℕ → Fin 4 → Bool := fun i => eSyn P o k i r' + synW5 (tr.est q)
  have hout : cw o (run (ftBasis P β o) (ecPre P k 9) F ω s) (trEC P anch o k r' tr) q =
      dat u e 9 + cor anch (pick σ) := by
    simp only [cw, trEC, Function.update_self, a1, dat, u, e, σ, q]
    abel
  have he : ∀ i, wt (e i) ≤ n i := fun i => wt_eRd_le o (rd i) (F ∘ es P k)
  have hσ : ∀ i < 9, n i = 0 → σ i = synW5 (dat u e i) := by
    intro i hi hn
    have hc : ∀ e' : ELab, e'.1.1 = rd i → F (es P k e') = 0 := by
      intro e' he'
      by_contra hne
      have hm : e' ∈ (univ.filter fun e : ELab => e.1.1 = rd i ∧ F (es P k e) ≠ 0) := by
        simp [he', hne]
      have h0 : (univ.filter fun e : ELab => e.1.1 = rd i ∧ F (es P k e) ≠ 0) = ∅ :=
        card_eq_zero.mp hn
      rw [h0] at hm
      exact notMem_empty _ hm
    have h4 := a4 i hi hc
    have hrec : eSyn P o k i r' = rSyn o (rd i)
        (fun e => (run (ftBasis P β o) (ecPre P k 9) F ω s).r (es P k e)) := by
      unfold eSyn
      exact rSyn_congr o (rd i) fun e' _ => hr e'
    have h1 := (ec_rounds (F := F) (ω := ω) o k hβ s i (by omega)).1
    change eSyn P o k i r' + synW5 (tr.est q) = synW5 (dat u e i)
    rw [hrec, h4, h1, ← synW5_add]
    refine congrArg synW5 ?_
    simp only [dat, u, cw, e]
    abel
  have hN : nE F k = ∑ i ∈ range 9, n i := nE_eq_sum k
  rw [hout, hN]
  exact ec_core anch u e n σ he hσ

theorem ec_ne_of_snd_ne {k k' : Lnk P} (h : k.val.2 ≠ k'.val.2) (e e' : ELab) :
    es P k e ≠ es P k' e' := fun he => h (by rw [(DagExRec.Site.ec_injective2 he).1])

/-- **The EC gadgets of the outgoing links of `l`**, on its qubits `qs`: each satisfies the
specification of an EC gadget on its block, and nothing else changes. -/
theorem ecs_x {β : L → Bool} {o : Bool} (anch : Bool) (l : L) : ∀ (qs : List Q), qs.Nodup →
    ∀ (s : PSt (BQ P) (Site P)) (tr : Tr5 Q L) (r' : Site P → Bool),
    (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs →
      r' (es P k e) = (run (ftBasis P β o) (ecsOf P l qs) F ω s).r (es P k e)) →
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q)) →
      bw (run (ftBasis P β o) (ecsOf P l qs) F ω s) q = bw s q ∧
        (trEcs P anch o l r' tr qs).est q = tr.est q) ∧
    (trEcs P anch o l r' tr qs).reg = tr.reg ∧
    (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ es P k e) →
      (run (ftBasis P β o) (ecsOf P l qs) F ω s).r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q),
      ECSpec anch (cw o s tr q)
        (cw o (run (ftBasis P β o) (ecsOf P l qs) F ω s) (trEcs P anch o l r' tr qs) q)
        (nE F ⟨(l, q), hk⟩) (fun i => eSyn P o ⟨(l, q), hk⟩ i r' + synW5 (tr.est q))
  | [], _, s, tr, r', _ => ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, s, tr, r', hr => by
    rw [List.nodup_cons] at hnd
    have hrun : run (ftBasis P β o) (ecsOf P l (q₀ :: qs)) F ω s = run (ftBasis P β o)
        (ecsOf P l qs) F ω (run (ftBasis P β o) (if h : BitTower.IsLink (skel P) (l, q₀) then
          ecProg P ⟨(l, q₀), h⟩ else []) F ω s) := by
      rw [← run_append]
      rfl
    have htr : trEcs P anch o l r' tr (q₀ :: qs) = trEcs P anch o l r'
        (if h : BitTower.IsLink (skel P) (l, q₀) then trEC P anch o ⟨(l, q₀), h⟩ r' tr
          else tr) qs := rfl
    rw [hrun, htr]
    set s1 := run (ftBasis P β o) (if h : BitTower.IsLink (skel P) (l, q₀) then
      ecProg P ⟨(l, q₀), h⟩ else []) F ω s
    set tr1 := if h : BitTower.IsLink (skel P) (l, q₀) then trEC P anch o ⟨(l, q₀), h⟩ r' tr
      else tr
    obtain ⟨i1, i2, i3, i4⟩ := ecs_x anch l qs hnd.2 s1 tr1 r' fun k e hk hq => by
      rw [hr k e hk (List.mem_cons_of_mem _ hq), hrun]
    have hfirst : (∀ q, q ≠ q₀ → bw s1 q = bw s q ∧ tr1.est q = tr.est q) ∧ tr1.reg = tr.reg ∧
        (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ es P k e) →
          s1.r l' = s.r l') := by
      by_cases hl : BitTower.IsLink (skel P) (l, q₀)
      · have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q₀), hl⟩) F ω s := by
          simp only [s1, dite_eq_left hl]
        have e2 : tr1 = trEC P anch o ⟨(l, q₀), hl⟩ r' tr := by simp only [tr1, dite_eq_left hl]
        obtain ⟨c1, c2, c3, c4, -⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) anch
          ⟨(l, q₀), hl⟩ s tr r' fun e => by
            rw [hr _ e rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k e' hk hq => ec_ne_of_snd_ne (k := ⟨(l, q₀), hl⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q₀ = k.val.2 from he]; exact hq)) e e').trans rfl
        rw [e1, e2]
        exact ⟨fun q hq => ⟨c1 q hq, c2 q hq⟩, c3, fun l' hl' => c4 l' fun e => hl' _ e rfl rfl⟩
      · have e1 : s1 = s := by simp only [s1, dite_eq_right hl]; rfl
        have e2 : tr1 = tr := by simp only [tr1, dite_eq_right hl]
        rw [e1, e2]
        exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
    refine ⟨fun q hq => ?_, by rw [i2, hfirst.2.1], fun l' hl' => ?_, fun q hq hk => ?_⟩
    · have hq' : q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q) := by
        rcases hq with hq | hq
        · exact Or.inl fun h => hq (List.mem_cons_of_mem _ h)
        · exact Or.inr hq
      obtain ⟨j1, j2⟩ := i1 q hq'
      rw [j1, j2]
      by_cases hqq : q = q₀
      · subst hqq
        rcases hq with hq | hq
        · exact absurd List.mem_cons_self hq
        · have e1 : s1 = s := by simp only [s1, dite_eq_right hq]; rfl
          have e2 : tr1 = tr := by simp only [tr1, dite_eq_right hq]
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
      · exact hfirst.1 q hqq
    · rw [i3 l' fun k e hk hq => hl' k e hk (List.mem_cons_of_mem _ hq)]
      exact hfirst.2.2 l' fun k e hk hq => hl' k e hk (hq ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨j1, j2⟩ := i1 q (Or.inl hnd.1)
        have hcw : cw o (run (ftBasis P β o) (ecsOf P l qs) F ω s1)
            (trEcs P anch o l r' tr1 qs) q = cw o s1 tr1 q := by
          unfold cw
          rw [j1, j2]
        rw [hcw]
        have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q), hk⟩) F ω s := by
          simp only [s1, dite_eq_left hk]
        have e2 : tr1 = trEC P anch o ⟨(l, q), hk⟩ r' tr := by simp only [tr1, dite_eq_left hk]
        obtain ⟨-, -, -, -, c5⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) anch ⟨(l, q), hk⟩
          s tr r' fun e => by
            rw [hr _ e rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k e' hk' hq' => ec_ne_of_snd_ne (k := ⟨(l, q), hk⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q = k.val.2 from he]; exact hq')) e e').trans rfl
        rw [e1, e2]
        exact c5
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨f1, f2⟩ := hfirst.1 q hne
        have k5 := i4 q hq hk
        have hc : cw o s1 tr1 q = cw o s tr q := by
          unfold cw
          rw [f1, f2]
        rw [hc, f2] at k5
        exact k5

end Placed

/-! ### The transversal gadgets -/

section Trans

/-- **A transversal program acts position by position**: the location at the position `p` acts on
the qubits at the position `p` only. -/
theorem run_trans {X L' : Type} [DecidableEq X] [DecidableEq L'] {β : L' → Bool} {F : L' → PF}
    {ω : L' → Bool} (lab : Pos → L') (hlab : Function.Injective lab) (posOf : X → Option Pos)
    (mk : Pos → Op X) (hsupp : ∀ p, ∀ u ∈ (mk p).supp, posOf u = some p) :
    ∀ (ps : List Pos), ps.Nodup → ∀ s : PSt X L',
      (∀ u p, posOf u = some p → p ∈ ps → (run β (ps.map fun p => (lab p, mk p)) F ω s).v u =
          (step (β (lab p)) (lab p) (mk p) (F (lab p)) (ω (lab p)) s).v u) ∧
      (∀ u, (∀ p ∈ ps, posOf u ≠ some p) →
        (run β (ps.map fun p => (lab p, mk p)) F ω s).v u = s.v u) ∧
      (∀ p ∈ ps, (run β (ps.map fun p => (lab p, mk p)) F ω s).r (lab p) =
          (step (β (lab p)) (lab p) (mk p) (F (lab p)) (ω (lab p)) s).r (lab p)) ∧
      (∀ l, (∀ p ∈ ps, l ≠ lab p) → (run β (ps.map fun p => (lab p, mk p)) F ω s).r l = s.r l)
  | [], _, s => ⟨fun _ _ _ h => by simp at h, fun _ _ => rfl, fun _ h => by simp at h,
      fun _ _ => rfl⟩
  | p₀ :: ps, hnd, s => by
    rw [List.nodup_cons] at hnd
    set s₁ := step (β (lab p₀)) (lab p₀) (mk p₀) (F (lab p₀)) (ω (lab p₀)) s
    obtain ⟨ih1, ih2, ih3, ih4⟩ := run_trans lab hlab posOf mk hsupp ps hnd.2 s₁
    have hoff : ∀ u, posOf u ≠ some p₀ → s₁.v u = s.v u := fun u hu =>
      step_v_of_notMem fun hm => hu (hsupp p₀ u hm)
    have hagree : ∀ p, p ≠ p₀ → ∀ u ∈ (mk p).supp, s₁.v u = s.v u := fun p hp u hu =>
      hoff u (by rw [hsupp p u hu]; simpa using hp)
    simp only [List.map_cons, run_cons]
    refine ⟨fun u p hu hp => ?_, fun u hu => ?_, fun p hp => ?_, fun l hl => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [ih2 u fun p' hp' he => hnd.1 (by
          rw [Option.some_injective _ (hu.symm.trans he)]; exact hp')]
      · have hne : p ≠ p₀ := fun h => hnd.1 (h ▸ hp)
        rw [ih1 u p hu hp]
        by_cases hus : u ∈ (mk p).supp
        · exact step_v_congr (hagree p hne) hus
        · rw [step_v_of_notMem hus, step_v_of_notMem hus, hoff u (by rw [hu]; simpa using hne)]
    · rw [ih2 u fun p hp => hu p (List.mem_cons_of_mem _ hp)]
      exact hoff u (hu p₀ List.mem_cons_self)
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [ih4 (lab p) fun p' hp' he => hnd.1 (hlab he ▸ hp')]
      · have hne : p ≠ p₀ := fun h => hnd.1 (h ▸ hp)
        rw [ih3 p hp]
        refine step_r_congr (hagree p hne) ?_
        exact step_r_of_ne fun he => hne (hlab he)
    · rw [ih4 l fun p hp => hl p (List.mem_cons_of_mem _ hp)]
      exact step_r_of_ne (hl p₀ List.mem_cons_self)

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {βf : Site P → Bool} {F : Site P → PF} {ω : Site P → Bool}

/-- The position of a qubit of `FT(C)`: that of a data qubit, none for an ancilla. -/
def posOf : BQ P → Option Pos
  | .inl (_, p) => some p
  | .inr _ => none

theorem posOf_gadOp (op : Op Q) (p : Pos) : ∀ u ∈ (gadOp P op p).supp, posOf u = some p := by
  intro u hu
  cases op <;> simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    rcases hu with rfl | rfl <;> rfl

/-- **The gadget of `l`, placed in `FT(C)`**, acts position by position. -/
theorem gad_run (l : L) (op : Op Q) (s : PSt (BQ P) (Site P)) :
    (∀ q p, (run βf (gadProg P l op) F ω s).v (.inl (q, p)) = (step (βf (gs P l p)) (gs P l p)
      (gadOp P op p) (F (gs P l p)) (ω (gs P l p)) s).v (.inl (q, p))) ∧
    (∀ x, (run βf (gadProg P l op) F ω s).v (.inr x) = s.v (.inr x)) ∧
    (∀ p, (run βf (gadProg P l op) F ω s).r (gs P l p) = (step (βf (gs P l p)) (gs P l p)
      (gadOp P op p) (F (gs P l p)) (ω (gs P l p)) s).r (gs P l p)) ∧
    (∀ l', (∀ p, l' ≠ gs P l p) → (run βf (gadProg P l op) F ω s).r l' = s.r l') := by
  obtain ⟨h1, h2, h3, h4⟩ := run_trans (β := βf) (F := F) (ω := ω) (gs P l) (gs_injective P l)
    posOf (gadOp P op) (posOf_gadOp op) posList nodup_posList s
  exact ⟨fun q p => h1 _ p rfl (mem_posList p), fun x => h2 _ fun _ _ h => (by cases h),
    fun p => h3 p (mem_posList p), fun l' hl' => h4 l' fun p _ => hl' p⟩

/-- The `X` flips of the first qubits of the gadget of `l`. -/
def fX1 (F : Site P → PF) (l : L) : Pos → Bool := fun p => (F (gs P l p)).1.1

/-- The `X` flips of the second qubits of the gadget of `l`. -/
def fX2 (F : Site P → PF) (l : L) : Pos → Bool := fun p => (F (gs P l p)).1.2

/-- The flips of the records of the gadget of `l`. -/
def fR (F : Site P → PF) (l : L) : Pos → Bool := fun p => (F (gs P l p)).2

/-- The fresh bits of the gadget of `l`. -/
def ωG (ω : Site P → Bool) (l : L) : Pos → Bool := fun p => ω (gs P l p)

variable (F) in
/-- The number of faulty locations of the gadget of `l`. -/
def nG (l : L) : ℕ := #{p : Pos | F (gs P l p) ≠ 0}

theorem wt_fX1 (o : Bool) (l : L) : wt (lp o (fX1 F l)) ≤ nG F l :=
  (wt_lp_le o _).trans (card_le_card fun p hp => by
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, fun h => ?_⟩
    have h2 := hp.2
    unfold fX1 at h2
    rw [h] at h2
    exact absurd h2 (by decide))

theorem wt_fX2 (o : Bool) (l : L) : wt (lp o (fX2 F l)) ≤ nG F l :=
  (wt_lp_le o _).trans (card_le_card fun p hp => by
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, fun h => ?_⟩
    have h2 := hp.2
    unfold fX2 at h2
    rw [h] at h2
    exact absurd h2 (by decide))

theorem wt_fR (o : Bool) (l : L) : wt (lp o (fR F l)) ≤ nG F l :=
  (wt_lp_le o _).trans (card_le_card fun p hp => by
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, fun h => ?_⟩
    have h2 := hp.2
    unfold fR at h2
    rw [h] at h2
    exact absurd h2 (by decide))

theorem fX1_zero {l : L} (h : nG F l = 0) : fX1 F l = 0 := by
  funext p
  have : F (gs P l p) = 0 := by
    by_contra hne
    have hm : p ∈ (univ.filter fun p => F (gs P l p) ≠ 0) := by simp [hne]
    rw [nG, card_eq_zero] at h
    rw [h] at hm
    exact notMem_empty p hm
  simp [fX1, this]

theorem fR_zero {l : L} (h : nG F l = 0) : fR F l = 0 := by
  funext p
  have : F (gs P l p) = 0 := by
    by_contra hne
    have hm : p ∈ (univ.filter fun p => F (gs P l p) ≠ 0) := by simp [hne]
    rw [nG, card_eq_zero] at h
    rw [h] at hm
    exact notMem_empty p hm
  simp [fR, this]

theorem fX2_zero {l : L} (h : nG F l = 0) : fX2 F l = 0 := by
  funext p
  have : F (gs P l p) = 0 := by
    by_contra hne
    have hm : p ∈ (univ.filter fun p => F (gs P l p) ≠ 0) := by simp [hne]
    rw [nG, card_eq_zero] at h
    rw [h] at hm
    exact notMem_empty p hm
  simp [fX2, this]

variable {l : L} {b : Bool}

/-- **A gadget acts on the blocks of its location only.** -/
theorem gad_bw_of_notMem (l : L) (op : Op Q) {q : Q} (hq : q ∉ op.supp)
    (s : PSt (BQ P) (Site P)) : bw (run βf (gadProg P l op) F ω s) q = bw s q := by
  funext p
  simp only [bw]
  rw [(gad_run (βf := βf) (F := F) (ω := ω) l op s).1 q p]
  refine step_v_of_notMem fun hm => hq ?_
  cases op <;> simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false,
    Sum.inl.injEq, Prod.mk.injEq, and_true] at hm ⊢ <;> tauto

/-- **A gadget writes the records of its own sites only.** -/
theorem gad_r_of_notMem (l : L) (op : Op Q) {l' : Site P} (hl : ∀ g, l' ≠ gs P l g)
    (s : PSt (BQ P) (Site P)) : (run βf (gadProg P l op) F ω s).r l' = s.r l' :=
  (gad_run (βf := βf) (F := F) (ω := ω) l op s).2.2.2 l' hl

/-- **The transversal preparation**: the codeword of `0` (basis `false`) or the fresh bits (basis
`true`), up to the flips of its faults. -/
theorem gad_prep (hβ : ∀ p, βf (gs P l p) = b) (q : Q) (s : PSt (BQ P) (Site P)) :
    bw (run βf (gadProg P l (.prep q)) F ω s) q = (if b then ωG ω l else 0) + fX1 F l := by
  funext p
  simp only [bw]
  rw [(gad_run (βf := βf) (F := F) (ω := ω) l (.prep q) s).1 q p, hβ]
  cases b <;> simp [gadOp, step, ωG, fX1]

/-- **The transversal `CNOT`** (from `a` to `c` for basis `false`), up to the flips of its
faults. -/
theorem gad_cnot (hβ : ∀ p, βf (gs P l p) = b) (a c : Q) (h : a ≠ c)
    (s : PSt (BQ P) (Site P)) :
    bw (run βf (gadProg P l (.cnot a c h)) F ω s) a =
      bw s a + (if b then bw s c else 0) + fX1 F l ∧
    bw (run βf (gadProg P l (.cnot a c h)) F ω s) c =
      bw s c + (if b then 0 else bw s a) + fX2 F l := by
  have hne : ∀ p, (Sum.inl (a, p) : BQ P) ≠ .inl (c, p) := fun p he => h (by simpa using he)
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩ <;> simp only [bw] <;>
    rw [(gad_run (βf := βf) (F := F) (ω := ω) l _ s).1 _ p, hβ] <;>
    cases b <;> simp [gadOp, step, fX1, fX2, Function.update_of_ne (hne p),
      bw]

/-- **The transversal measurement**: basis `false` keeps the block and records it, basis `true`
adds the fresh bits to it, up to the flips of its faults. -/
theorem gad_meas (hβ : ∀ p, βf (gs P l p) = b) (q : Q) (s : PSt (BQ P) (Site P)) :
    bw (run βf (gadProg P l (.meas q)) F ω s) q =
      bw s q + (if b then ωG ω l else 0) + fX1 F l ∧
    (b = false → (fun p => (run βf (gadProg P l (.meas q)) F ω s).r (gs P l p)) =
      bw s q + fR F l) := by
  refine ⟨funext fun p => ?_, fun hb => funext fun p => ?_⟩
  · simp only [bw]
    rw [(gad_run (βf := βf) (F := F) (ω := ω) l _ s).1 q p, hβ]
    cases b <;> simp [gadOp, step, ωG, fX1, bw]
  · subst hb
    rw [(gad_run (βf := βf) (F := F) (ω := ω) l _ s).2.2.1 p, hβ]
    simp [gadOp, step, fR, bw]

/-- **The transversal wait** keeps the block, up to the flips of its faults. -/
theorem gad_wait (hβ : ∀ p, βf (gs P l p) = b) (q : Q) (s : PSt (BQ P) (Site P)) :
    bw (run βf (gadProg P l (.wait q)) F ω s) q = bw s q + fX1 F l := by
  funext p
  simp only [bw]
  rw [(gad_run (βf := βf) (F := F) (ω := ω) l _ s).1 q p, hβ]
  cases b <;> simp [gadOp, step, fX1, bw]

end Trans

end BS5Tower
