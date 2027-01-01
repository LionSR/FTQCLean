/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Sites
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeCopies

/-!
# The encoded choices have the shape of the moves

The simulation `FT(D)` with encoded choices (`AGP.Compile.ftS`) of a circuit `D` with selected
attempts makes the encoded choices of a location `x` of `D` after the last site of the part of
`FT(D)` replacing `x`. If the choices of `D` are followed by placeholders and switches and keep
their qubits apart until they are used, so are those of `FT(D)`: a qubit `(a, i)` of the data
block of an attempt of `D` is next used by the wait gadget of the placeholder of `a`, and never
after, and a qubit of the data block of a slot by the wait gadget of its switch (P. Aliferis,
D. Gottesman and J. Preskill, §8.3). The sites of the ancillas never act on such a qubit: an
ancilla of an EC gadget lives on the blocks of its link, and that of a preparation fills the data
block of the prepared qubit.

## Main statements

* `AGP.Compile.exists_op_of_mem_supp_inl`: the sites of `FT(D)` on a qubit of a data block.
* `AGP.Compile.nextUse_ftS`: the next use of an encoded qubit after the encoded choice.
* `AGP.Compile.isSwitched_ftS`, `AGP.Compile.choiceGap_ftS`: the conditions for `FT(D)`.
* `AGP.Compile.moveShape_ftS`: **the encoded choices have the shape of the moves**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select)
open CSSTower.Circuit (nextUse_eq_some_iff nextUse_eq_none_iff eq_of_time_eq)

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool}

/-- The operation of `FT(D)` at a site. -/
local notation "opAt" => siteLoc D.prog D.basis zf

/-! ### The sites on a data block -/

/-- **A site of `FT(D)` on a qubit of a data block** lies in the part replacing a location of `D`
acting on the qubit; a site of an ancilla on it lies in the gadget of a preparation of the
qubit. -/
theorem exists_op_of_mem_supp_inl {s : Site D.prog} {a : D.Q} {i : Fin 7}
    (hq : (Sum.inl a, i) ∈ (opAt s).supp) : ∃ op, (parent s, op) ∈ D.prog ∧ a ∈ op.supp ∧
      (instOf D.prog s ≠ none → op = .prep a) := by
  cases hs : instOf D.prog s with
  | none =>
    obtain ⟨op, hop, ha⟩ := plain_data hs hq
    exact ⟨op, hop, ha, fun h => absurd rfl h⟩
  | some x =>
    rcases x with ⟨k, h⟩ | ⟨j, u⟩
    · exfalso
      obtain ⟨e, rfl, he⟩ := exists_ec_of_instOf hs
      obtain ⟨h', he', -⟩ := Option.map_eq_some_iff.mp ((instOf_ec k e).symm.trans hs)
      rw [siteLoc_ec] at hq
      obtain ⟨n, hn, hn'⟩ := (mem_supp_place _ _).mp hq
      have hq' := List.all_eq_true.mp (ecSegA_inst (zf k) e he) n hn
      rw [he', beq_iff_eq] at hq'
      have h7 : n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5 := by
        unfold ecQAnc at hq'
        split_ifs at hq' <;> omega
      have e1 := congrArg Prod.fst hn'
      simp only [at7] at e1
      rcases h7 with h7 | h7 | h7 | h7 <;> simp [h7, ecBlk, CSSTower.eb] at e1
    · obtain ⟨g, rfl, hg⟩ := exists_gad_of_instOf hs
      obtain ⟨q, hq'⟩ := exists_prep D.prog u
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
      have hx2 : x.2 = .prep q :=
        Option.some_inj.mp ((lookup_eq_of_mem D.nodup hx).symm.trans hq')
      rw [siteLoc_gad hq', gadOps_prep] at hq
      obtain ⟨n, hn, hn'⟩ := (mem_supp_place _ _).mp hq
      have hlen : g.val < (prepOps (D.basis x.1)).length := by
        rw [← gadOps_prep (D.basis x.1) q, length_gadOps]
        simp only [gadLen]
        omega
      rw [List.getD_eq_getElem _ _ hlen] at hn
      have h14 := (isCSSOn_prepOps (D.basis x.1) _ (List.getElem_mem hlen)).1 n hn
      have e1 := congrArg Prod.fst hn'
      simp only [at7] at e1
      obtain rfl : q = a := by
        rcases (show n / 7 = 0 ∨ n / 7 = 1 by omega) with h7 | h7
        · simpa [h7, gadBlk] using e1
        · simp [h7, gadBlk, CSSTower.gb] at e1
      exact ⟨x.2, hx, by simp [hx2, CSSTower.Op.supp], fun _ => hx2⟩

/-- A site on a qubit `(a, i)` in the part replacing a wait on `a` is outside the ancillas. -/
theorem instOf_eq_none_of_wait {j : D.L} {a : D.Q} (hj : (j, CSSTower.Op.wait a) ∈ D.prog)
    {s : Site D.prog} (hs : parent s = j) {i : Fin 7} (hq : (Sum.inl a, i) ∈ (opAt s).supp) :
    instOf D.prog s = none := by
  by_contra hne
  obtain ⟨op, hop, -, hp⟩ := exists_op_of_mem_supp_inl hq
  rw [hs] at hop
  cases (hp hne).symm.trans (CSSTower.Circuit.op_eq_of_mem hop hj)

/-! ### The time steps of the simulation with encoded choices -/

/-- The time steps of `FT(D)` with encoded choices are those of the sites. -/
theorem time_ftS (s : Site D.prog) : (ftS D zf).time s = siteTime zf s :=
  BitTower.lpos_map (ftProg D.prog D.basis zf) (fun y => y.2.toBit) s

/-- The order of the time steps of `FT(D)` with encoded choices is that of the sites. -/
theorem time_ftS_lt_iff {s s' : Site D.prog} :
    (ftS D zf).time s < (ftS D zf).time s' ↔ siteTime zf s < siteTime zf s' := by
  rw [time_ftS, time_ftS]

/-- The order of the time steps of `FT(D)` with encoded choices is that of the sites. -/
theorem time_ftS_le_iff {s s' : Site D.prog} :
    (ftS D zf).time s ≤ (ftS D zf).time s' ↔ siteTime zf s ≤ siteTime zf s' := by
  rw [time_ftS, time_ftS]

/-! ### The next uses of the encoded qubits -/

/-- **A qubit of the data block of an attempt or of a slot of `D` is next used, after the encoded
choice, by the wait gadget of its next use in `D`**, and never after it if that is the last use in
`D`. -/
theorem nextUse_ftS {x : D.L × CSSTower.Op D.Q} {s : Site D.prog} (h : IsLast zf x s) {a : D.Q}
    {j : D.L} (hj : BitTower.nextUse (CSSTower.skel D.prog) x.1 a = some j)
    (hjw : (j, CSSTower.Op.wait a) ∈ D.prog) (i : Fin 7) :
    ∃ w : Site D.prog, opAt w = .wait (Sum.inl a, i) ∧
      BitTower.nextUse (CSSTower.skel (ftS D zf).prog) s (Sum.inl a, i) = some w ∧
      (BitTower.nextUse (CSSTower.skel D.prog) j a = none →
        BitTower.nextUse (CSSTower.skel (ftS D zf).prog) w (Sum.inl a, i) = none) := by
  obtain ⟨hlt, -, hmin⟩ := nextUse_eq_some_iff.mp hj
  obtain ⟨w, hw, -, -, hww, -, hcov⟩ := exists_cover (zf := zf) hjw (a := a)
    (by simp [CSSTower.Op.supp]) i
  have hww' := hww (Or.inr rfl)
  have hwq : (Sum.inl a, i) ∈ (opAt w).supp := by simp [hww', CSSTower.Op.supp]
  refine ⟨w, hww', nextUse_eq_some_iff.mpr ⟨time_ftS_lt_iff.mpr (h.lt_iff.mpr (by rwa [hw])),
    ⟨_, mem_ftProgD (zf := zf) w, hwq⟩, fun z hz hq hz' => ?_⟩, fun hn =>
      nextUse_eq_none_iff.mpr fun z hz hq => ?_⟩
  · rcases z with ⟨s', o⟩
    obtain rfl : o = opAt s' := snd_eq_siteLoc_of_mem D.toCircuit zf hz
    obtain ⟨op, hop, ha, -⟩ := exists_op_of_mem_supp_inl (s := s') hq
    refine time_ftS_le_iff.mpr ?_
    rcases (hmin _ hop ha (h.lt_iff.mp (time_ftS_lt_iff.mp hz'))).lt_or_eq with h1 | h1
    · exact (siteTime_lt_of_parent (by rwa [hw])).le
    · have hp : parent s' = j := (eq_of_time_eq h1).symm
      exact (hcov s' (instOf_eq_none_of_wait hjw (s := s') hp hq) hp hq).1
  · rcases z with ⟨s', o⟩
    obtain rfl : o = opAt s' := snd_eq_siteLoc_of_mem D.toCircuit zf hz
    obtain ⟨op, hop, ha, -⟩ := exists_op_of_mem_supp_inl (s := s') hq
    refine time_ftS_le_iff.mpr ?_
    rcases (nextUse_eq_none_iff.mp hn _ hop ha).lt_or_eq with h1 | h1
    · exact (siteTime_lt_of_parent (by rwa [hw])).le
    · have hp : parent s' = j := eq_of_time_eq h1
      rw [(hcov s' (instOf_eq_none_of_wait hjw (s := s') hp hq) hp hq).2 rfl hn]

/-! ### The conditions -/

/-- The qubits of an encoded choice are the encoded qubits of the choice. -/
theorem qubits_encSel (x : D.L × CSSTower.Op D.Q) (g₀ : Select D.Q D.L) :
    (encSel D.prog D.sel D.basis zf x g₀).qubits = encBlk D.prog g₀.qubits := by
  simp [Select.qubits, Select.blocks, encSel, encBlk, List.flatMap_append, List.flatMap_assoc]

/-- The qubits of an encoded choice. -/
theorem mem_qubits_encSel {x : D.L × CSSTower.Op D.Q} {g₀ : Select D.Q D.L} {t : FQ D.prog} :
    t ∈ (encSel D.prog D.sel D.basis zf x g₀).qubits ↔
      ∃ q ∈ g₀.qubits, ∃ i : Fin 7, t = (Sum.inl q, i) := by
  rw [qubits_encSel, mem_encBlk]

/-- The slot and the attempts of an encoded choice are the encoded slot and attempts. -/
theorem slot_append_encSel (x : D.L × CSSTower.Op D.Q) (g₀ : Select D.Q D.L) :
    (encSel D.prog D.sel D.basis zf x g₀).slot ++
        (List.finRange (g₀.N + 1)).flatMap (encSel D.prog D.sel D.basis zf x g₀).blk =
      encBlk D.prog (g₀.slot ++ (List.finRange (g₀.N + 1)).flatMap g₀.blk) := by
  simp [encSel, encBlk, List.flatMap_append, List.flatMap_assoc]

variable (zf) in
/-- **The encoded choices are followed by placeholders and switches**, if those of `D` are. -/
theorem isSwitched_ftS (hS : D.IsSwitched) : (ftS D zf).IsSwitched := by
  rintro ⟨s, o⟩ - g hg
  obtain ⟨x, hx, g₀, h₀, rfl⟩ := mem_ftSel.mp hg
  obtain ⟨h1, h2, h3, h4⟩ := hS x hx.1 g₀ h₀
  refine ⟨fun i => ?_, ?_, fun i t ht => ?_, fun t ht => ?_⟩
  · change (encBlk D.prog (g₀.blk i)).length = (encBlk D.prog g₀.slot).length
    rw [length_encBlk, length_encBlk, h1 i]
  · exact (congrArg List.Nodup (slot_append_encSel x g₀)).mpr (nodup_encBlk h2)
  · obtain ⟨a, ha, i', rfl⟩ := mem_encBlk.mp ht
    obtain ⟨j, hj, hjw, hn⟩ := h3 i a ha
    obtain ⟨w, hww, hsw, hwn⟩ := nextUse_ftS hx hj hjw i'
    refine ⟨w, hsw, ?_, hwn hn⟩
    have hm := mem_ftProgD (zf := zf) w
    rw [hww] at hm
    exact hm
  · obtain ⟨a, ha, i', rfl⟩ := mem_encBlk.mp ht
    obtain ⟨j, hj, hjw⟩ := h4 a ha
    obtain ⟨w, hww, hsw, -⟩ := nextUse_ftS hx hj hjw i'
    refine ⟨w, hsw, ?_⟩
    have hm := mem_ftProgD (zf := zf) w
    rw [hww] at hm
    exact hm

/-- **The encoded choices after one site have disjoint qubits**, if those after one location of
`D` do. -/
theorem pairwise_ftSel (hG : D.ChoiceGap) (s : Site D.prog) :
    (ftSel D.prog D.sel D.basis zf s).Pairwise fun g g' => List.Disjoint g.qubits g'.qubits := by
  rw [ftSel, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, (List.pairwise_map.mp D.nodup).imp_of_mem
    fun {x y} hx hy hne g hg g' hg' => ?_⟩
  · split_ifs
    · rw [List.pairwise_map]
      refine ((CSSTower.SelectCircuit.choiceGap_iff.mp hG).1 x hx).imp fun {g g'} hd t h h' => ?_
      rw [qubits_encSel] at h h'
      obtain ⟨q, hq, i, rfl⟩ := mem_encBlk.mp h
      obtain ⟨q', hq', i', e⟩ := mem_encBlk.mp h'
      exact hd hq (Sum.inl_injective (Prod.mk.inj e).1 ▸ hq')
    · exact List.Pairwise.nil
  · exfalso
    split_ifs at hg with h1
    · split_ifs at hg' with h2
      · exact hne ((IsLast.spec (zf := zf) ⟨hx, h1⟩).1.symm.trans
          (IsLast.spec (zf := zf) ⟨hy, h2⟩).1)
      · cases hg'
    · cases hg

variable (zf) in
/-- **A qubit of an encoded choice is in no other choice until it is used**, if it is so in
`D`. -/
theorem choiceGap_ftS (hG : D.ChoiceGap) : (ftS D zf).ChoiceGap := by
  refine CSSTower.SelectCircuit.choiceGap_iff.mpr ⟨fun z _ => pairwise_ftSel hG z.1, ?_⟩
  rintro ⟨s, o⟩ - ⟨s', o'⟩ - hlt g hg g' hg' t ht ht'
  obtain ⟨x, hx, g₀, h₀, rfl⟩ := mem_ftSel.mp hg
  obtain ⟨y, hy, g₀', h₀', rfl⟩ := mem_ftSel.mp hg'
  obtain ⟨q, hq, i, rfl⟩ := mem_qubits_encSel.mp ht
  obtain ⟨q', hq', i', e⟩ := mem_qubits_encSel.mp ht'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  obtain rfl := Sum.inl_injective e1
  have h1 : siteTime zf s < siteTime zf s' := time_ftS_lt_iff.mp hlt
  have hxy : D.time x.1 < D.time y.1 := by
    rw [← hy.spec.1]
    exact hx.lt_iff.mp h1
  obtain ⟨⟨zj, zo⟩, hz, hqz, hxz, hzy⟩ := (CSSTower.SelectCircuit.choiceGap_iff.mp hG).2 x hx.1
    y hy.1 hxy g₀ h₀ g₀' h₀' q hq hq'
  obtain ⟨w, hw, -, hwq, -⟩ := exists_cover (zf := zf) hz hqz i
  have h2 : siteTime zf s < siteTime zf w := hx.lt_iff.mpr (by rwa [hw])
  have h3 : siteTime zf w ≤ siteTime zf s' := by
    rcases hzy.lt_or_eq with h | h
    · exact (siteTime_lt_of_parent (by rwa [hw, hy.spec.1])).le
    · exact hy.spec.2.2 w (hw.trans (eq_of_time_eq h))
  exact ⟨(w, opAt w), mem_ftProgD (zf := zf) w, hwq, time_ftS_lt_iff.mpr h2,
    time_ftS_le_iff.mpr h3⟩

variable (zf) in
/-- **The encoded choices have the shape of the moves**, if the choices of `D` are followed by
placeholders and switches and keep their qubits apart until they are used. -/
theorem moveShape_ftS (hS : D.IsSwitched) (hG : D.ChoiceGap) : (ftS D zf).MoveShape :=
  SelectCircuit.moveShape (isSwitched_ftS zf hS) (choiceGap_ftS zf hG)

end Compile

end AGP
