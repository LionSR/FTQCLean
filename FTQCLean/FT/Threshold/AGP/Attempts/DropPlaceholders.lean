/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Tower
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeCopies
import FTQCLean.FT.Threshold.AGP.ExRec.LeadingEC
import FTQCLean.FT.Threshold.CSSCircuit.SelectTrunc

/-!
# The placeholders at the end of the levels of the tower

The simulation with attempts `AGP.Compile.ftN D zf M` lists the locations of `FT(D)` with
attempts and then the placeholders of the attempts: a wait on every qubit of every attempt,
after which no location uses the qubit. So everything after the first `phStart D zf M`
locations is a wait on a qubit that is not used again.

If the last locations of `D`, from the location `a` on, are waits on qubits that are not used
again, their gadgets are transversal waits and no EC gadget follows them (there is no outgoing
link). In `FT(D)` with attempts they come after the gadgets and EC gadgets of the first `a`
locations of `D`, just before the placeholders. So everything after the first
`keepStart D zf M a` locations is a wait.

For the tower `AGP.Compile.towerSel C`, `towerCut C k` is the number of locations of the level
`k` before its placeholders, and `towerKeep C k` the number of locations of the level `k + 1`
before the gadgets of the placeholders of the level `k`. The locations after them may be
dropped from the circuit with classical control
(`CSSTower.SelectCircuit.noisyEnvAny_realizedDrop_trunc_routedCM`).

## Main definitions

* `AGP.Compile.phStart`, `AGP.Compile.keepStart`; `AGP.Compile.towerCut`,
  `AGP.Compile.towerKeep`.

## Main statements

* `AGP.Compile.wait_of_mem_drop_phStart`, `AGP.Compile.wait_of_mem_drop_keepStart`.
* `AGP.Compile.wait_of_mem_drop_towerCut`, `AGP.Compile.wait_of_mem_drop_towerKeep`: **after
  `towerCut C k` at the level `k`, and after `towerKeep C k` at the level `k + 1`, every location
  is a wait.**
* `AGP.Compile.towerCut_le_length`, `AGP.Compile.towerKeep_le_towerCut`,
  `AGP.Compile.two_le_towerCut`, `AGP.Compile.two_le_towerKeep`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 10.1, 10.6, 14.1.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit)
open CSSTower.Circuit (nextUse_eq_none_iff)

variable {Out : Type}

section FTN

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {M : ℕ}

/-- Every copy of a wait is a wait. -/
theorem wait_of_mem_expand {y : Site P × CSSTower.Op (FQ P)} {q : FQ P} (hy : y.2 = .wait q)
    {x : LN P M × CSSTower.Op (QN P M)} (hx : x ∈ expand M y) : ∃ q', x.2 = .wait q' := by
  unfold expand at hx
  split at hx
  · rw [List.mem_singleton] at hx
    subst hx
    rw [hy]
    exact ⟨_, rfl⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    rw [hy]
    exact ⟨_, rfl⟩

/-- Every location has at least one copy. -/
theorem length_le_length_flatMap_expand (xs : List (Site P × CSSTower.Op (FQ P))) :
    xs.length ≤ (xs.flatMap (expand M)).length := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    have h : 1 ≤ (expand M y).length := by
      unfold expand
      split <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

variable (β : L → Bool) (zf : Lnk P → Bool)

/-- **The gadget of a wait on a qubit that is not used again is its whole block**: seven
transversal waits, and no EC gadget. -/
theorem wait_of_mem_blockProg (hP : (P.map Prod.fst).Nodup) {y : L × CSSTower.Op Q} (hyP : y ∈ P)
    {q : Q} (hy : y.2 = .wait q) (hn : BitTower.nextUse (CSSTower.skel P) y.1 q = none)
    {z : Site P × CSSTower.Op (FQ P)} (hz : z ∈ blockProg P β zf y) : ∃ q', z.2 = .wait q' := by
  rw [blockProg, List.mem_append] at hz
  rcases hz with hz | hz
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
    have hl : P.lookup y.1 = some (.wait q) := by rw [← hy]; exact lookup_eq_of_mem hP hyP
    change ∃ q', siteLoc P β zf (DagExRec.Site.gad y.1 g) = .wait q'
    rw [siteLoc_gad hl g]
    simp only [gadOps, tr, List.getD_map]
    exact ⟨_, rfl⟩
  · simp only [DagExRec.trailingECs, hy, CSSTower.Op.supp, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hz
    have hlink : ¬BitTower.IsLink (CSSTower.skel P) (y.1, q) := fun h => by
      have h2 := h.2
      rw [hn] at h2
      exact absurd h2 (by simp)
    rw [dite_eq_right hlink] at hz
    exact absurd hz (List.not_mem_nil)

end FTN

section Sel

variable (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)

/-- **The number of locations of the simulation with attempts before its placeholders.** -/
def phStart : ℕ :=
  ((ftProg D.prog D.basis zf).flatMap (expand M)).length

/-- **The number of locations of the simulation with attempts replacing the first `a` locations
of `D`**: their gadgets, with attempts, and the EC gadgets of their outgoing links. -/
def keepStart (a : ℕ) : ℕ :=
  ((prefixProg D.prog D.basis zf a).flatMap (expand M)).length

/-- `FT(D)` is the part replacing the first `a` locations of `D`, then the part replacing the
others. -/
theorem ftProg_eq_prefixProg_append (a : ℕ) : ftProg D.prog D.basis zf =
    prefixProg D.prog D.basis zf a ++ (D.prog.drop a).flatMap (blockProg D.prog D.basis zf) := by
  rw [prefixProg, ← List.flatMap_append, List.take_append_drop]
  rfl

variable {D zf M}

/-- A placeholder is a wait on a qubit of an attempt. -/
theorem eq_of_mem_placeholders {x : LN D.prog M × CSSTower.Op (QN D.prog M)}
    (hx : x ∈ (ftProg D.prog D.basis zf).flatMap fun y => (chInst y.1).flatMap (phOf M D.basis)) :
    ∃ x' a i, x = (Sum.inr (x', a, i), .wait (attQ x' a (mvQ D.basis x' i))) := by
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨x', -, hx'⟩ := List.mem_flatMap.mp hy
  simp only [phOf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx'
  obtain ⟨a, i, rfl⟩ := hx'
  exact ⟨x', a, i, rfl⟩

/-- **After its placeholder, the qubit of an attempt is not used.** -/
theorem nextUse_placeholder (x : AInst D.prog) (a : Fin (M + 1)) (i : Fin 7) :
    BitTower.nextUse (CSSTower.skel (ftN D zf M).prog) (Sum.inr (x, a, i))
      (attQ x a (mvQ D.basis x i)) = none := by
  refine nextUse_eq_none_iff.mpr fun z hz hq => ?_
  rcases use_attQ hz hq with ⟨s', -, -, rfl⟩ | ⟨i', hi', rfl⟩
  · exact (time_lt_placeholder _ _ _).le
  · have : i' = i := by
      rcases x with ⟨k, h⟩ | ⟨j, u⟩ <;> exact ((Prod.mk.inj hi').2).symm
    rw [this]

/-- **After the first `phStart D zf M` locations, every location is a wait on a qubit that is not
used again**: the placeholders. -/
theorem wait_of_mem_drop_phStart {x : LN D.prog M × CSSTower.Op (QN D.prog M)}
    (hx : x ∈ (ftN D zf M).prog.drop (phStart D zf M)) :
    ∃ q, x.2 = .wait q ∧ BitTower.nextUse (CSSTower.skel (ftN D zf M).prog) x.1 q = none := by
  have hx' : x ∈ (progN M D.basis (ftProg D.prog D.basis zf)).drop (phStart D zf M) := hx
  rw [progN, phStart, List.drop_left] at hx'
  obtain ⟨x', a, i, rfl⟩ := eq_of_mem_placeholders hx'
  exact ⟨_, rfl, nextUse_placeholder x' a i⟩

/-- **After the first `keepStart D zf M a` locations, every location is a wait**, when the
locations of `D` from `a` on are waits on qubits that are not used again: the gadgets of these
waits, then the placeholders. -/
theorem wait_of_mem_drop_keepStart {a : ℕ}
    (ha : ∀ y ∈ D.prog.drop a, ∃ q, y.2 = .wait q ∧
      BitTower.nextUse (CSSTower.skel D.prog) y.1 q = none)
    {x : LN D.prog M × CSSTower.Op (QN D.prog M)}
    (hx : x ∈ (ftN D zf M).prog.drop (keepStart D zf M a)) : ∃ q, x.2 = .wait q := by
  have e : progN M D.basis (ftProg D.prog D.basis zf) =
      (prefixProg D.prog D.basis zf a).flatMap (expand M) ++
      (((D.prog.drop a).flatMap (blockProg D.prog D.basis zf)).flatMap (expand M) ++
        (ftProg D.prog D.basis zf).flatMap fun y => (chInst y.1).flatMap (phOf M D.basis)) := by
    rw [progN, ← List.append_assoc, ← List.flatMap_append, ← ftProg_eq_prefixProg_append]
  have hx' : x ∈ (progN M D.basis (ftProg D.prog D.basis zf)).drop (keepStart D zf M a) := hx
  rw [e, keepStart, List.drop_left, List.mem_append] at hx'
  rcases hx' with hx | hx
  · obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz
    obtain ⟨q, hq, hn⟩ := ha y hy
    obtain ⟨q', hq'⟩ := wait_of_mem_blockProg D.basis zf D.nodup (List.mem_of_mem_drop hy) hq hn hzy
    exact wait_of_mem_expand hq' hxz
  · obtain ⟨x', a, i, rfl⟩ := eq_of_mem_placeholders hx
    exact ⟨_, rfl⟩

theorem phStart_le_length : phStart D zf M ≤ (ftN D zf M).prog.length := by
  change phStart D zf M ≤ (progN M D.basis (ftProg D.prog D.basis zf)).length
  rw [progN, List.length_append, phStart]
  exact Nat.le_add_right _ _

theorem keepStart_le_phStart (a : ℕ) : keepStart D zf M a ≤ phStart D zf M := by
  rw [keepStart, phStart, ftProg_eq_prefixProg_append D zf a, List.flatMap_append,
    List.length_append]
  exact Nat.le_add_right _ _

theorem seven_le_gadLen {Q : Type} (op : CSSTower.Op Q) : 7 ≤ gadLen (some op) := by
  cases op <;> simp [gadLen]

/-- **The part replacing the first `a ≥ 1` locations has at least seven locations**: the gadget
of the first location. -/
theorem seven_le_keepStart {a : ℕ} (ha : 0 < a) (hD : D.prog ≠ []) : 7 ≤ keepStart D zf M a := by
  obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hD
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
  have ht : D.prog.take (0 + a + 1) = y :: ys.take a := by rw [hys]; simp
  have hl : D.prog.lookup y.1 = some y.2 :=
    lookup_eq_of_mem D.nodup (by rw [hys]; exact List.mem_cons_self)
  have hg : (gadProg D.prog D.basis zf y.1).length = gadLen (D.prog.lookup y.1) := by
    simp [gadProg]
  refine le_trans ?_ (length_le_length_flatMap_expand _)
  rw [prefixProg, ht, List.flatMap_cons, List.length_append, blockProg, List.length_append, hg,
    hl]
  exact (seven_le_gadLen y.2).trans (by omega)

end Sel

section Tower

variable (C : CSSTower.Circuit Out)

/-- **The number of locations of the level `k` of the tower before its placeholders**: all of
them at the level `0`, which has no attempts. -/
noncomputable def towerCut : ℕ → ℕ
  | 0 => (towerSel C 0).prog.length
  | k + 1 => phStart (towerSel C k) (fun _ => true) 2

/-- **The number of locations of the level `k + 1` of the tower before the gadgets of the
placeholders of the level `k`**: those replacing the first `towerCut C k` locations of the level
`k`. -/
noncomputable def towerKeep (k : ℕ) : ℕ :=
  keepStart (towerSel C k) (fun _ => true) 2 (towerCut C k)

/-- **After the first `towerCut C k` locations of the level `k`, every location is a wait on a
qubit that is not used again.** -/
theorem wait_of_mem_drop_towerCut : ∀ (k : ℕ) (x : (towerSel C k).L × CSSTower.Op (towerSel C k).Q),
    x ∈ (towerSel C k).prog.drop (towerCut C k) →
      ∃ q, x.2 = .wait q ∧ BitTower.nextUse (CSSTower.skel (towerSel C k).prog) x.1 q = none
  | 0, _, hx => by simp [towerCut] at hx
  | _ + 1, _, hx => wait_of_mem_drop_phStart hx

/-- **After the first `towerKeep C k` locations of the level `k + 1`, every location is a
wait.** -/
theorem wait_of_mem_drop_towerKeep (k : ℕ)
    (x : (towerSel C (k + 1)).L × CSSTower.Op (towerSel C (k + 1)).Q)
    (hx : x ∈ (towerSel C (k + 1)).prog.drop (towerKeep C k)) : ∃ q, x.2 = .wait q :=
  wait_of_mem_drop_keepStart (wait_of_mem_drop_towerCut C k) hx

theorem towerCut_le_length : ∀ k, towerCut C k ≤ (towerSel C k).prog.length
  | 0 => le_rfl
  | _ + 1 => phStart_le_length

theorem towerKeep_le_towerCut (k : ℕ) : towerKeep C k ≤ towerCut C (k + 1) :=
  keepStart_le_phStart _

theorem two_le_towerCut (h : 2 ≤ (towerSel C 0).prog.length) : ∀ k, 2 ≤ towerCut C k
  | 0 => h
  | k + 1 => by
    have hk := two_le_towerCut h k
    have hD : (towerSel C k).prog ≠ [] :=
      List.ne_nil_of_length_pos (by have := towerCut_le_length C k; omega)
    exact le_trans (by norm_num) ((seven_le_keepStart (by omega) hD).trans
      (keepStart_le_phStart (towerCut C k)))

theorem two_le_towerKeep (h : 2 ≤ (towerSel C 0).prog.length) (k : ℕ) : 2 ≤ towerKeep C k := by
  have hk := two_le_towerCut C h k
  have hD : (towerSel C k).prog ≠ [] :=
    List.ne_nil_of_length_pos (by have := towerCut_le_length C k; omega)
  exact le_trans (by norm_num) (seven_le_keepStart (by omega) hD)

end Tower

end Compile

end AGP
