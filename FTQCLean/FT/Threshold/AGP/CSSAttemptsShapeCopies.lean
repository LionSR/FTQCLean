/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsShapeSites
import FTQCLean.FT.Threshold.AGP.CSSAttemptsSim

/-!
# The locations, their order and the choices of the simulation with attempts

The program of `FT(D)` with attempts (`AGP.Compile.ftN`) has three kinds of locations: a site of
`FT(D)` outside the verified ancillas, on the qubits of `FT(D)`; a copy of a site of an ancilla in
every attempt, on the qubits of the attempt; and the placeholders, after all of them. This file
gives the uses of each kind of qubit, the order of the locations from the order of the sites, and
the choices: that of an instance after its last site, and the encoded choices of `D` after the last
site of a block.

## Main statements

* `AGP.Compile.mem_ftN_prog`, `AGP.Compile.use_inl`, `AGP.Compile.use_attQ`: the locations.
* `AGP.Compile.time_lt_of_site`, `AGP.Compile.time_lt_placeholder`,
  `AGP.Compile.time_le_of_attempt`: their order.
* `AGP.Compile.mem_ftSel`, `AGP.Compile.sel_cases`: the choices.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select)

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- The operation of `FT(D)` at a site. -/
local notation "opAt" => siteLoc D.prog D.basis zf

/-- Whether a renamed location measures. -/
theorem isMeas_map_op {X Y : Type} (ι : X → Y) (hι : Function.Injective ι) (o : CSSTower.Op X) :
    (o.map ι hι).isMeas = o.isMeas := by
  cases o <;> rfl

/-- Whether a renamed location prepares. -/
theorem isPrep_map_op {X Y : Type} (ι : X → Y) (hι : Function.Injective ι) (o : CSSTower.Op X) :
    (o.map ι hι).isPrep = o.isPrep := by
  cases o <;> rfl

/-- The qubits of a renamed location. -/
theorem mem_supp_map_iff {X Y : Type} {ι : X → Y} (hι : Function.Injective ι)
    {o : CSSTower.Op X} {q : X} : ι q ∈ (o.map ι hι).supp ↔ q ∈ o.supp := by
  rw [CSSTower.supp_map, List.mem_map]
  exact ⟨fun ⟨q', h, e⟩ => hι e ▸ h, fun h => ⟨q, h, rfl⟩⟩

/-- The qubits of a location outside the ancillas. -/
theorem mem_supp_inl {o : CSSTower.Op (FQ D.prog)} {q : FQ D.prog} :
    (Sum.inl q : QN D.prog M) ∈ (o.map Sum.inl Sum.inl_injective).supp ↔ q ∈ o.supp :=
  mem_supp_map_iff Sum.inl_injective

/-- The qubits of a location of an attempt. -/
theorem mem_supp_attQ {o : CSSTower.Op (FQ D.prog)} {x : AInst D.prog} {a : Fin (M + 1)}
    {q : FQ D.prog} : attQ x a q ∈ (o.map (attQ x a) (attQ_injective x a)).supp ↔ q ∈ o.supp :=
  mem_supp_map_iff (attQ_injective x a)

/-! ### The locations -/

/-- Outside the ancillas all copies of a site are one. -/
theorem embA_of_none {s : Site D.prog} (hs : instOf D.prog s = none) (a : Fin (M + 1)) :
    embA M a s = embA M 0 s := by
  have h1 := embA_proj (embA M a s)
  rw [proj_embA, attIdxOf_eq_zero (by rwa [proj_embA])] at h1
  exact h1.symm

/-- **The locations of the simulation with attempts.** -/
theorem mem_ftN_prog {z : LN D.prog M × CSSTower.Op (QN D.prog M)} :
    z ∈ (ftN D zf M).prog ↔
      (∃ s, instOf D.prog s = none ∧
        z = (Sum.inl (embA M 0 s), (opAt s).map Sum.inl Sum.inl_injective)) ∨
      (∃ s x a, instOf D.prog s = some x ∧
        z = (Sum.inl (embA M a s), (opAt s).map (attQ x a) (attQ_injective x a))) ∨
      ∃ x a i, z = (Sum.inr (x, a, i), .wait (attQ x a (mvQ D.basis x i))) := by
  change z ∈ progN M D.basis (ftProg D.prog D.basis zf) ↔ _
  rw [progN, List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨y, hy, hz⟩ | ⟨y, hy, hz⟩)
    · have hy2 : y.2 = opAt y.1 := snd_eq_siteLoc_of_mem D.toCircuit zf hy
      cases hi : instOf D.prog y.1 with
      | none =>
        rw [expand_of_none hi, List.mem_singleton, hy2] at hz
        exact Or.inl ⟨y.1, hi, hz⟩
      | some x =>
        rw [expand_of_some hi] at hz
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
        exact Or.inr (Or.inl ⟨y.1, x, a, hi, by rw [hy2]⟩)
    · obtain ⟨x, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨a, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
      exact Or.inr (Or.inr ⟨x, a, i, rfl⟩)
  · rintro (⟨s, hs, rfl⟩ | ⟨s, x, a, hs, rfl⟩ | ⟨x, a, i, rfl⟩)
    · refine Or.inl ⟨_, mem_ftProgD s, ?_⟩
      rw [expand_of_none (y := (s, opAt s)) hs]
      exact List.mem_singleton_self _
    · refine Or.inl ⟨_, mem_ftProgD s, ?_⟩
      rw [expand_of_some (y := (s, opAt s)) hs]
      exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    · refine Or.inr ⟨_, mem_ftProgD (chSite x), List.mem_flatMap.mpr ⟨x, mem_chInst_chSite x, ?_⟩⟩
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem mem_plain {s : Site D.prog} (hs : instOf D.prog s = none) :
    ((Sum.inl (embA M 0 s), (opAt s).map Sum.inl Sum.inl_injective) :
      LN D.prog M × CSSTower.Op (QN D.prog M)) ∈ (ftN D zf M).prog :=
  mem_ftN_prog.mpr (Or.inl ⟨s, hs, rfl⟩)

theorem mem_copy {s : Site D.prog} {x : AInst D.prog} (hs : instOf D.prog s = some x)
    (a : Fin (M + 1)) :
    ((Sum.inl (embA M a s), (opAt s).map (attQ x a) (attQ_injective x a)) :
      LN D.prog M × CSSTower.Op (QN D.prog M)) ∈ (ftN D zf M).prog :=
  mem_ftN_prog.mpr (Or.inr (Or.inl ⟨s, x, a, hs, rfl⟩))

theorem mem_placeholder (x : AInst D.prog) (a : Fin (M + 1)) (i : Fin 7) :
    ((Sum.inr (x, a, i), .wait (attQ x a (mvQ D.basis x i))) :
      LN D.prog M × CSSTower.Op (QN D.prog M)) ∈ (ftN D zf M).prog :=
  mem_ftN_prog.mpr (Or.inr (Or.inr ⟨x, a, i, rfl⟩))

/-- **A qubit of `FT(D)` is acted on by the sites outside the ancillas only.** -/
theorem use_inl {z : LN D.prog M × CSSTower.Op (QN D.prog M)} (hz : z ∈ (ftN D zf M).prog)
    {q : FQ D.prog} (hq : Sum.inl q ∈ z.2.supp) : ∃ s, instOf D.prog s = none ∧
      q ∈ (opAt s).supp ∧ z = (Sum.inl (embA M 0 s), (opAt s).map Sum.inl Sum.inl_injective) := by
  rcases mem_ftN_prog.mp hz with ⟨s, hs, rfl⟩ | ⟨s, x, a, -, rfl⟩ | ⟨x, a, i, rfl⟩
  · exact ⟨s, hs, mem_supp_inl.mp hq, rfl⟩
  · rw [CSSTower.supp_map] at hq
    obtain ⟨q', -, h⟩ := List.mem_map.mp hq
    cases h
  · simp [CSSTower.Op.supp, attQ] at hq

/-- **A qubit of an attempt is acted on by the copies of the sites of its instance in the attempt,
and by its placeholder.** -/
theorem use_attQ {z : LN D.prog M × CSSTower.Op (QN D.prog M)} (hz : z ∈ (ftN D zf M).prog)
    {x : AInst D.prog} {a : Fin (M + 1)} {q : FQ D.prog} (hq : attQ x a q ∈ z.2.supp) :
    (∃ s, instOf D.prog s = some x ∧ q ∈ (opAt s).supp ∧
      z = (Sum.inl (embA M a s), (opAt s).map (attQ x a) (attQ_injective x a))) ∨
    ∃ i, q = mvQ D.basis x i ∧ z = (Sum.inr (x, a, i), .wait (attQ x a q)) := by
  rcases mem_ftN_prog.mp hz with ⟨s, hs, rfl⟩ | ⟨s, x', a', hs, rfl⟩ | ⟨x', a', i, rfl⟩
  · rw [CSSTower.supp_map] at hq
    obtain ⟨q', -, h⟩ := List.mem_map.mp hq
    cases h
  · rw [CSSTower.supp_map] at hq
    obtain ⟨q', hq', h⟩ := List.mem_map.mp hq
    simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨s, hs, hq', rfl⟩
  · simp only [CSSTower.Op.supp, attQ, List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    exact Or.inr ⟨i, rfl, rfl⟩

/-! ### The order of the locations -/

theorem precedes_ftN_of_flatMap {l l' : LN D.prog M}
    (h : BitTower.Precedes ((ftProg D.prog D.basis zf).flatMap (expand M)) l l') :
    (ftN D zf M).time l < (ftN D zf M).time l' :=
  CSSTower.Circuit.time_lt_of_precedes (C := (ftN D zf M).toCircuit) (h.append_right _)

theorem embA_mem_expand (a : Fin (M + 1)) (s : Site D.prog) :
    (Sum.inl (embA M a s) : LN D.prog M) ∈ (expand M (s, opAt s)).map Prod.fst := by
  cases h : instOf D.prog s with
  | none =>
    rw [embA_of_none h]
    exact embA_mem_expand_fst (s, opAt s) 0 fun _ => rfl
  | some x => exact embA_mem_expand_fst (s, opAt s) a fun h' => by simp_all

/-- **The copies of an earlier site come first.** -/
theorem time_lt_of_site {s s' : Site D.prog} (h : siteTime zf s < siteTime zf s')
    (a a' : Fin (M + 1)) : (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) <
      (ftN D zf M).time (Sum.inl (embA M a' s') : LN D.prog M) :=
  precedes_ftN_of_flatMap (BitTower.precedes_flatMap nodup_ftProgD (mem_ftProgD s) (mem_ftProgD s')
    (BitTower.precedes_of_lpos_lt (mem_ftProg D.basis zf D.complete s)
      (mem_ftProg D.basis zf D.complete s') h) (embA_mem_expand a s) (embA_mem_expand a' s'))

/-- The copies of one site come in the order of the attempts. -/
theorem time_le_of_attempt (s : Site D.prog) {a a' : Fin (M + 1)} (h : a ≤ a') :
    (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) ≤
      (ftN D zf M).time (Sum.inl (embA M a' s) : LN D.prog M) := by
  rcases h.lt_or_eq with h | rfl
  · cases hs : instOf D.prog s with
    | none => rw [embA_of_none hs a, embA_of_none hs a']
    | some x =>
      refine (precedes_ftN_of_flatMap (BitTower.Precedes.flatMap (mem_ftProgD s) ?_)).le
      rw [expand_of_some (y := (s, opAt s)) hs]
      exact BitTower.precedes_finRange (fun a => (Sum.inl (embA M a s) : LN D.prog M)) _ h
  · exact le_rfl

/-- The copies of the sites up to a site come no later than the last copy of the site. -/
theorem time_le_last {s s' : Site D.prog} (h : siteTime zf s ≤ siteTime zf s') (a : Fin (M + 1)) :
    (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) ≤
      (ftN D zf M).time (Sum.inl (embA M (Fin.last M) s') : LN D.prog M) := by
  rcases h.lt_or_eq with h | h
  · exact (time_lt_of_site h a _).le
  · rw [eq_of_siteTime_eq h]
    exact time_le_of_attempt s' (Fin.le_last a)

/-- In one attempt the copies come in the order of the sites. -/
theorem time_le_of_site {s s' : Site D.prog} (h : siteTime zf s ≤ siteTime zf s')
    (a : Fin (M + 1)) : (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) ≤
      (ftN D zf M).time (Sum.inl (embA M a s') : LN D.prog M) := by
  rcases h.lt_or_eq with h | h
  · exact (time_lt_of_site h a a).le
  · rw [eq_of_siteTime_eq h]

/-- The order of two copies gives the order of the sites. -/
theorem site_le_of_time {s s' : Site D.prog} {a a' : Fin (M + 1)}
    (h : (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) ≤
      (ftN D zf M).time (Sum.inl (embA M a' s') : LN D.prog M)) :
    siteTime zf s ≤ siteTime zf s' := by
  by_contra hlt
  exact absurd h (not_le.mpr (time_lt_of_site (by omega) a' a))

/-- **The placeholders come last.** -/
theorem time_lt_placeholder (s : Site D.prog) (a : Fin (M + 1))
    (p : AInst D.prog × Fin (M + 1) × Fin 7) :
    (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) <
      (ftN D zf M).time (Sum.inr p : LN D.prog M) := by
  refine CSSTower.Circuit.time_lt_of_precedes (C := (ftN D zf M).toCircuit) ?_
  refine BitTower.precedes_append (A := (ftProg D.prog D.basis zf).flatMap (expand M))
    (B := (ftProg D.prog D.basis zf).flatMap fun y => (chInst y.1).flatMap (phOf M D.basis)) ?_ ?_
  · rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨_, mem_ftProgD s, embA_mem_expand a s⟩
  · obtain ⟨x, a', i⟩ := p
    refine List.mem_map.mpr ⟨(Sum.inr (x, a', i), .wait (attQ x a' (mvQ D.basis x i))), ?_, rfl⟩
    refine List.mem_flatMap.mpr ⟨_, mem_ftProgD (chSite x),
      List.mem_flatMap.mpr ⟨x, mem_chInst_chSite x, ?_⟩⟩
    exact List.mem_flatMap.mpr ⟨a', List.mem_finRange a',
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

/-! ### The choices -/

/-- **A site outside the ancillas after which the encoded choices of the location `x` of `D` are
made**: the last one of the block of `x`. -/
def IsLast (zf : Lnk D.prog → Bool) (x : D.L × CSSTower.Op D.Q) (s : Site D.prog) : Prop :=
  x ∈ D.prog ∧ (blockProg D.prog D.basis zf x).getLast?.map Prod.fst = some s

theorem IsLast.spec {x : D.L × CSSTower.Op D.Q} {s : Site D.prog} (h : IsLast zf x s) :
    parent s = x.1 ∧ instOf D.prog s = none ∧
      ∀ s', parent s' = x.1 → siteTime zf s' ≤ siteTime zf s := by
  obtain ⟨s', h1, h2⟩ := exists_last h.1
  rwa [Option.some_inj.mp (h.2.symm.trans h1)]

/-- The sites after the last one of a block are those of the later blocks. -/
theorem IsLast.lt_iff {x : D.L × CSSTower.Op D.Q} {s s' : Site D.prog} (h : IsLast zf x s) :
    siteTime zf s < siteTime zf s' ↔ D.time x.1 < D.time (parent s') := by
  obtain ⟨h1, -, h3⟩ := h.spec
  constructor
  · intro hlt
    have h4 := parent_le_of_siteTime hlt.le
    rw [h1] at h4
    rcases h4.lt_or_eq with h4 | h4
    · exact h4
    · have := h3 s' (CSSTower.Circuit.eq_of_time_eq h4).symm
      omega
  · intro hlt
    exact siteTime_lt_of_parent (by rwa [h1])

/-- **The encoded choices after a site.** -/
theorem mem_ftSel {s : Site D.prog} {g : Select (FQ D.prog) (Site D.prog)} :
    g ∈ ftSel D.prog D.sel D.basis zf s ↔ ∃ x, IsLast zf x s ∧ ∃ g₀ ∈ D.sel x.1,
      g = encSel D.prog D.sel D.basis zf x g₀ := by
  simp only [ftSel, List.mem_flatMap, IsLast]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hl
    · obtain ⟨g₀, h₀, rfl⟩ := List.mem_map.mp h
      exact ⟨x, ⟨hx, hl⟩, g₀, h₀, rfl⟩
    · cases h
  · rintro ⟨x, ⟨hx, hl⟩, g₀, h₀, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [ite_eq_left hl]
    exact List.mem_map_of_mem h₀

theorem sel_ftN (l : LN D.prog M) :
    (ftN D zf M).sel l = selN M D.basis (ftSel D.prog D.sel D.basis zf) l :=
  rfl

/-- **The choices of the simulation with attempts**: the choice of an instance after the last copy
of its last site, and the encoded choices of `D` after the last site of a block. -/
theorem sel_cases {l : LN D.prog M} {g : Select (QN D.prog M) (LN D.prog M)}
    (hg : g ∈ (ftN D zf M).sel l) :
    (∃ x, l = Sum.inl (embA M (Fin.last M) (chSite x)) ∧ g = attSel M D.basis x) ∨
    ∃ x s, IsLast zf x s ∧ l = Sum.inl (embA M 0 s) ∧ ∃ g₀ ∈ D.sel x.1,
      g = liftSel M (encSel D.prog D.sel D.basis zf x g₀) := by
  rcases l with t | p
  swap
  · cases hg
  obtain ⟨a, s, rfl⟩ : ∃ a s, t = embA M a s := ⟨_, _, (embA_proj t).symm⟩
  cases hs : instOf D.prog s with
  | none =>
    rw [embA_of_none hs] at hg ⊢
    rw [sel_ftN, selN_of_none D.basis _ hs] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx, g₀, h₀, rfl⟩ := mem_ftSel.mp hg'
    exact Or.inr ⟨x, s, hx, rfl, g₀, h₀, rfl⟩
  | some x' =>
    rw [sel_ftN] at hg
    by_cases ha : a.val = M
    · obtain rfl : a = Fin.last M := Fin.ext ha
      rw [selN_of_some_last D.basis _ hs] at hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        rw [eq_chSite_of_mem_chInst hx]
        exact Or.inl ⟨x, rfl, rfl⟩
      · obtain ⟨g', hg', -⟩ := List.mem_map.mp hg
        obtain ⟨x, hx, -⟩ := mem_ftSel.mp hg'
        exact absurd (hs.symm.trans hx.spec.2.1) (by simp)
    · rw [selN_of_some_ne D.basis _ hs ha] at hg
      cases hg

theorem mem_sel_attSel (x : AInst D.prog) : attSel M D.basis x ∈
    (ftN D zf M).sel (Sum.inl (embA M (Fin.last M) (chSite x)) : LN D.prog M) := by
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp
    (instOf_ne_none_of_mem_chInst (mem_chInst_chSite x))
  rw [sel_ftN, selN_of_some_last D.basis _ hx']
  exact List.mem_append_left _ (List.mem_map_of_mem (mem_chInst_chSite x))

theorem mem_sel_liftSel {x : D.L × CSSTower.Op D.Q} {s : Site D.prog} (h : IsLast zf x s)
    {g₀ : Select D.Q D.L} (h₀ : g₀ ∈ D.sel x.1) :
    liftSel M (encSel D.prog D.sel D.basis zf x g₀) ∈
      (ftN D zf M).sel (Sum.inl (embA M 0 s) : LN D.prog M) := by
  rw [sel_ftN, selN_of_none D.basis _ h.spec.2.1]
  exact List.mem_map_of_mem (mem_ftSel.mpr ⟨x, h, g₀, h₀, rfl⟩)

/-- The location after which an instance is chosen. -/
theorem exists_mem_chSite (x : AInst D.prog) : ∃ op,
    ((Sum.inl (embA M (Fin.last M) (chSite x)), op) :
      LN D.prog M × CSSTower.Op (QN D.prog M)) ∈ (ftN D zf M).prog := by
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp
    (instOf_ne_none_of_mem_chInst (mem_chInst_chSite x))
  exact ⟨_, mem_copy hx' _⟩

/-- The qubits of the slot of an instance. -/
theorem mem_slot_attSel {x : AInst D.prog} {t : QN D.prog M} :
    t ∈ (attSel M D.basis x).slot ↔ ∃ i, t = Sum.inl (mvQ D.basis x i) := by
  simp [attSel, eq_comm]

/-- The qubits of one attempt of an instance. -/
theorem mem_blk_attSel {x : AInst D.prog} {a : Fin (M + 1)} {t : QN D.prog M} :
    t ∈ (attSel M D.basis x).blk a ↔ ∃ i, t = attQ x a (mvQ D.basis x i) := by
  simp [attSel, eq_comm]

/-- The qubits of the attempts of an instance. -/
theorem mem_blocks_attSel {x : AInst D.prog} {t : QN D.prog M} :
    t ∈ (attSel M D.basis x).blocks ↔ ∃ (a : Fin (M + 1)) (i : Fin 7),
      t = attQ x a (mvQ D.basis x i) := by
  simp only [Select.blocks, List.mem_flatMap, List.mem_finRange, true_and]
  exact exists_congr fun a => mem_blk_attSel

/-- The qubits of the encoded block of a list of qubits. -/
theorem mem_encBlk {qs : List D.Q} {t : FQ D.prog} :
    t ∈ encBlk D.prog qs ↔ ∃ q ∈ qs, ∃ i : Fin 7, t = (Sum.inl q, i) := by
  simp only [encBlk, List.mem_flatMap, List.mem_ofFn, eq_comm]

variable {x : D.L × CSSTower.Op D.Q} {g₀ : Select D.Q D.L} {t : QN D.prog M}

/-- The qubits of the slot of an encoded choice. -/
theorem mem_slot_liftSel : t ∈ (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).slot ↔
    ∃ q ∈ g₀.slot, ∃ i : Fin 7, t = Sum.inl (Sum.inl q, i) := by
  simp only [liftSel, encSel, List.mem_map, mem_encBlk]
  constructor
  · rintro ⟨-, ⟨q, hq, i, rfl⟩, rfl⟩
    exact ⟨q, hq, i, rfl⟩
  · rintro ⟨q, hq, i, rfl⟩
    exact ⟨_, ⟨q, hq, i, rfl⟩, rfl⟩

/-- The qubits of one attempt of an encoded choice. -/
theorem mem_blk_liftSel {a : Fin (g₀.N + 1)} :
    t ∈ (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blk a ↔
      ∃ q ∈ g₀.blk a, ∃ i : Fin 7, t = Sum.inl (Sum.inl q, i) := by
  simp only [liftSel, encSel, List.mem_map, mem_encBlk]
  constructor
  · rintro ⟨-, ⟨q, hq, i, rfl⟩, rfl⟩
    exact ⟨q, hq, i, rfl⟩
  · rintro ⟨q, hq, i, rfl⟩
    exact ⟨_, ⟨q, hq, i, rfl⟩, rfl⟩

/-- The qubits of the attempts of an encoded choice. -/
theorem mem_blocks_liftSel : t ∈ (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blocks ↔
    ∃ q ∈ g₀.blocks, ∃ i : Fin 7, t = Sum.inl (Sum.inl q, i) := by
  simp only [Select.blocks, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨q, hq, i, rfl⟩ := mem_blk_liftSel.mp h
    exact ⟨q, ⟨a, hq⟩, i, rfl⟩
  · rintro ⟨q, ⟨a, hq⟩, i, rfl⟩
    exact ⟨a, mem_blk_liftSel.mpr ⟨q, hq, i, rfl⟩⟩

/-- The qubits of an encoded choice. -/
theorem mem_qubits_liftSel : t ∈ (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).qubits ↔
    ∃ q ∈ g₀.qubits, ∃ i : Fin 7, t = Sum.inl (Sum.inl q, i) := by
  simp only [Select.qubits, List.mem_append, mem_slot_liftSel, mem_blocks_liftSel]
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact ⟨q, Or.inl hq, h⟩
    · exact ⟨q, Or.inr hq, h⟩
  · rintro ⟨q, hq | hq, h⟩
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr ⟨q, hq, h⟩

theorem length_blk_attSel (x : AInst D.prog) (a : Fin (M + 1)) :
    ((attSel M D.basis x).blk a).length = (attSel M D.basis x).slot.length := by
  simp [attSel]

/-- The qubits of the slot and of the attempts of an instance are distinct. -/
theorem nodup_attSel (x : AInst D.prog) : ((attSel M D.basis x).slot ++
    (List.finRange (M + 1)).flatMap (attSel M D.basis x).blk).Nodup := by
  have hmv := mvQ_injective D.basis x
  refine List.nodup_append.mpr ⟨?_, List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩, ?_⟩
  · exact (List.nodup_finRange 7).map (Sum.inl_injective.comp hmv)
  · exact (List.nodup_finRange 7).map ((attQ_injective x a).comp hmv)
  · refine (List.nodup_finRange _).imp fun {a a'} hne t ht ht' => ?_
    obtain ⟨i, rfl⟩ := mem_blk_attSel.mp ht
    obtain ⟨i', e⟩ := mem_blk_attSel.mp ht'
    exact hne (congrArg (fun p => p.2.1) (Sum.inr_injective e))
  · intro t ht t' ht' e
    obtain ⟨i, rfl⟩ := mem_slot_attSel.mp ht
    obtain ⟨a, -, h⟩ := List.mem_flatMap.mp ht'
    obtain ⟨i', rfl⟩ := mem_blk_attSel.mp h
    cases e

omit zf M in
/-- The encoded block has seven qubits for each qubit. -/
theorem length_encBlk (qs : List D.Q) : (encBlk D.prog qs).length = qs.length * 7 := by
  simp [encBlk, List.length_flatMap]

omit zf M in
/-- The encoded block of distinct qubits has distinct qubits. -/
theorem nodup_encBlk {qs : List D.Q} (h : qs.Nodup) : (encBlk D.prog qs).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, h.imp fun {q q'} hne t ht ht' => ?_⟩
  · exact List.nodup_ofFn.mpr fun i i' e => (Prod.mk.inj e).2
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨i', e⟩ := List.mem_ofFn.mp ht'
    exact hne (Sum.inl_injective (Prod.mk.inj e).1).symm

theorem length_blk_liftSel (h : ∀ a, (g₀.blk a).length = g₀.slot.length) (a : Fin (g₀.N + 1)) :
    ((liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blk a).length =
      (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).slot.length := by
  simp only [liftSel, encSel, List.length_map, length_encBlk, h a]

/-- The qubits of the slot and of the attempts of an encoded choice are distinct. -/
theorem nodup_liftSel (h : (g₀.slot ++ (List.finRange (g₀.N + 1)).flatMap g₀.blk).Nodup) :
    ((liftSel M (encSel D.prog D.sel D.basis zf x g₀)).slot ++
      (List.finRange (g₀.N + 1)).flatMap
        (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blk).Nodup := by
  have e : (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).slot ++
      (List.finRange (g₀.N + 1)).flatMap
        (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blk =
      (encBlk D.prog (g₀.slot ++ (List.finRange (g₀.N + 1)).flatMap g₀.blk)).map Sum.inl := by
    simp [liftSel, encSel, encBlk, List.map_flatMap, List.flatMap_assoc]
  rw [e]
  exact (nodup_encBlk h).map Sum.inl_injective

end Compile

end AGP
