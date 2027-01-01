/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeLocal
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeOrder
import FTQCLean.FT.Threshold.AGP.Compiled.FTRecords

/-!
# The order of the sites of `FT(D)` and the qubits of the sites outside the ancillas

The program of `FT(D)` is the list of the blocks of the locations of `D`, each the gadget of the
location followed by the EC gadgets of its outgoing links. This file gives the order of two sites
(`AGP.Compile.siteTime`) from the order of their locations in `D` and of their positions in one
gadget, and the uses of a qubit by the sites outside the verified ancillas: a qubit of the data
block of `a` is acted on in the block of a location `j` exactly when `j` acts on `a`, first by the
gadget of `j`; a qubit of a filled block of an EC gadget is acted on from its switch location to
its measurement.

## Main definitions

* `AGP.Compile.parent`: the location of `D` in whose block a site lies.
* `AGP.Compile.siteTime`: the time step of a site in `FT(D)`.

## Main statements

* `AGP.Compile.siteTime_lt_of_parent`, `AGP.Compile.siteTime_lt_of_gad_ec`,
  `AGP.Compile.siteTime_lt_of_inst`: the order of the sites.
* `AGP.Compile.exists_slot`: the first use of the block filled by an instance, after its choice.
* `AGP.Compile.exists_cover`: the uses of a data qubit in the block of a location.
* `AGP.Compile.plain_measLast`, `AGP.Compile.plain_first`, `AGP.Compile.plain_last`: the qubits of
  the sites outside the ancillas are measured last, begin with the slot of a choice, and end with a
  measurement or a placeholder of `D`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 5, 8.3.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit)

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool}

/-- **The location of `D` in whose block a site lies.** -/
def parent {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} :
    Site P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

variable (zf) in
/-- **The time step of a site of `FT(D)`.** -/
abbrev siteTime (s : Site D.prog) : ℕ :=
  BitTower.lpos (ftProg D.prog D.basis zf) s

/-- The operation of `FT(D)` at a site. -/
local notation "opAt" => siteLoc D.prog D.basis zf

/-! ### The order of the sites -/

/-- The sites of the block of a location. -/
theorem mem_blockProg_fst {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog) {s : Site D.prog} :
    s ∈ (blockProg D.prog D.basis zf x).map Prod.fst ↔ parent s = x.1 := by
  rw [blockProg, List.map_append, List.mem_append]
  constructor
  · rintro (h | h)
    · rw [gadProg_fst] at h
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
      rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk, -, hy'⟩ := mem_trailingECs_ecProg D.basis zf hy
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy'
      exact hk
  · rcases s with ⟨k, e⟩ | ⟨j, g⟩
    · intro h
      refine Or.inr ?_
      obtain ⟨op, hop, hq⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
      have hk : k.val.1 = x.1 := h
      rw [hk] at hop
      have hop' : op = x.2 := CSSTower.Circuit.op_eq_of_mem hop hx
      refine List.mem_map.mpr ⟨(DagExRec.Site.ec k e, opAt (DagExRec.Site.ec k e)), ?_, rfl⟩
      refine List.mem_flatMap.mpr ⟨k.val.2, hop' ▸ hq, ?_⟩
      rw [← hk, dite_eq_left k.property]
      exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
    · rintro rfl
      exact Or.inl (mem_gadProg_fst D.basis zf _ g)

theorem nodup_ftProgD : ((ftProg D.prog D.basis zf).map Prod.fst).Nodup :=
  nodup_ftProg D.basis zf D.nodup

/-- Every site is a location of `FT(D)`, with its operation. -/
theorem mem_ftProgD (s : Site D.prog) : (s, opAt s) ∈ ftProg D.prog D.basis zf := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_ftProg D.basis zf D.complete s)
  rwa [← snd_eq_siteLoc_of_mem D.toCircuit zf hx]

/-- Sites at the same time step are equal. -/
theorem eq_of_siteTime_eq {s s' : Site D.prog} (h : siteTime zf s = siteTime zf s') : s = s' :=
  BitTower.lpos_injOn (mem_ftProg D.basis zf D.complete s) (mem_ftProg D.basis zf D.complete s') h

theorem siteTime_lt_of_precedes {s s' : Site D.prog}
    (h : BitTower.Precedes (ftProg D.prog D.basis zf) s s') : siteTime zf s < siteTime zf s' :=
  h.lpos_lt nodup_ftProgD

/-- **The blocks of the locations of `D` come in the order of `D`.** -/
theorem siteTime_lt_of_parent {s s' : Site D.prog} (h : D.time (parent s) < D.time (parent s')) :
    siteTime zf s < siteTime zf s' := by
  obtain ⟨x, hx, hxs⟩ := List.mem_map.mp (D.complete (parent s))
  obtain ⟨y, hy, hys⟩ := List.mem_map.mp (D.complete (parent s'))
  refine siteTime_lt_of_precedes (BitTower.precedes_flatMap D.nodup hx hy ?_
    ((mem_blockProg_fst hx).mpr hxs.symm) ((mem_blockProg_fst hy).mpr hys.symm))
  rw [hxs, hys]
  exact CSSTower.Circuit.precedes_of_time_lt h

/-- A later site does not lie in an earlier block. -/
theorem parent_le_of_siteTime {s s' : Site D.prog} (h : siteTime zf s ≤ siteTime zf s') :
    D.time (parent s) ≤ D.time (parent s') := by
  by_contra hlt
  have := siteTime_lt_of_parent (zf := zf) (s := s') (s' := s) (by omega)
  omega

/-- The order inside the block of a location is the order of the sites. -/
theorem siteTime_lt_of_block {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog) {s s' : Site D.prog}
    (h : BitTower.Precedes (blockProg D.prog D.basis zf x) s s') :
    siteTime zf s < siteTime zf s' :=
  siteTime_lt_of_precedes (h.flatMap hx)

/-- **The gadget of a location comes before the EC gadgets of its outgoing links.** -/
theorem siteTime_lt_of_gad_ec {j : D.L} (g : Fin (gadLen (D.prog.lookup j))) {k : Lnk D.prog}
    (hk : k.val.1 = j) (e : Fin 142) :
    siteTime zf (DagExRec.Site.gad j g) < siteTime zf (DagExRec.Site.ec k e) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
  refine siteTime_lt_of_block hx (BitTower.precedes_append (mem_gadProg_fst D.basis zf _ g) ?_)
  have h := (mem_blockProg_fst (zf := zf) hx (s := DagExRec.Site.ec k e)).mpr hk
  rw [blockProg, List.map_append, List.mem_append] at h
  exact h.resolve_left (ec_notMem_gadProg D.basis zf k e x.1)

/-- The sites of the gadget of a location come in the order of the gadget. -/
theorem siteTime_gad_lt {j : D.L} {g g' : Fin (gadLen (D.prog.lookup j))} (h : g < g') :
    siteTime zf (DagExRec.Site.gad j g) < siteTime zf (DagExRec.Site.gad j g') := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
  refine siteTime_lt_of_block hx (BitTower.Precedes.append_right ?_ _)
  exact BitTower.precedes_finRange (fun g => (DagExRec.Site.gad x.1 g : Site D.prog)) _ h

/-- The sites of an EC gadget come in the order of the gadget. -/
theorem siteTime_ec_lt {k : Lnk D.prog} {e e' : Fin 142} (h : e < e') :
    siteTime zf (DagExRec.Site.ec k e) < siteTime zf (DagExRec.Site.ec k e') := by
  obtain ⟨op, hop, hq⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
  refine siteTime_lt_of_block hop (BitTower.Precedes.append_left ?_ _)
  refine BitTower.Precedes.flatMap hq ?_
  have hl : BitTower.IsLink (CSSTower.skel D.prog) (k.val.1, k.val.2) := k.property
  rw [dite_eq_left hl]
  exact BitTower.precedes_finRange (DagExRec.Site.ec k) _ h

/-- The sites of one instance come in the order of their gadget. -/
theorem siteTime_lt_of_inst {x : AInst D.prog} {s s' : Site D.prog}
    (hs : instOf D.prog s = some x) (hs' : instOf D.prog s' = some x) (h : gadPos s < gadPos s') :
    siteTime zf s < siteTime zf s' := by
  rcases x with ⟨k, b⟩ | ⟨j, u⟩
  · obtain ⟨e, rfl, -⟩ := exists_ec_of_instOf hs
    obtain ⟨e', rfl, -⟩ := exists_ec_of_instOf hs'
    exact siteTime_ec_lt h
  · obtain ⟨g, rfl, -⟩ := exists_gad_of_instOf hs
    obtain ⟨g', rfl, -⟩ := exists_gad_of_instOf hs'
    exact siteTime_gad_lt h

theorem siteTime_le_of_inst {x : AInst D.prog} {s s' : Site D.prog}
    (hs : instOf D.prog s = some x) (hs' : instOf D.prog s' = some x) (h : gadPos s ≤ gadPos s') :
    siteTime zf s ≤ siteTime zf s' := by
  by_contra hlt
  rcases h.lt_or_eq with h | h
  · have := siteTime_lt_of_inst (zf := zf) hs hs' h
    omega
  · refine hlt (le_of_eq (congrArg _ ?_))
    rcases x with ⟨k, b⟩ | ⟨j, u⟩
    · obtain ⟨e, rfl, -⟩ := exists_ec_of_instOf hs
      obtain ⟨e', rfl, -⟩ := exists_ec_of_instOf hs'
      rw [Fin.ext h]
    · obtain ⟨g, rfl, -⟩ := exists_gad_of_instOf hs
      obtain ⟨g', rfl, -⟩ := exists_gad_of_instOf hs'
      rw [Fin.ext h]

/-- **An instance is chosen after all its sites.** -/
theorem siteTime_le_chSite {x : AInst D.prog} {s : Site D.prog} (hs : instOf D.prog s = some x) :
    siteTime zf s ≤ siteTime zf (chSite x) := by
  rcases x with ⟨k, b⟩ | ⟨j, u⟩
  · obtain ⟨e, rfl, he⟩ := exists_ec_of_instOf hs
    rcases (show e.val < 99 ∨ e.val = 99 by omega) with h | h
    · exact (siteTime_ec_lt (e' := ⟨99, by omega⟩) h).le
    · rw [show e = ⟨99, by omega⟩ from Fin.ext h]
      exact le_rfl
  · obtain ⟨g, rfl, hg⟩ := exists_gad_of_instOf hs
    rcases (show g.val < 49 ∨ g.val = 49 by omega) with h | h
    · exact (siteTime_gad_lt (g' := prepLoc u 49 (by omega)) h).le
    · rw [show g = prepLoc u 49 (by omega) from Fin.ext h]
      exact le_rfl

/-- A site outside the ancillas in the block of a preparation comes after the choice of the
ancilla of the preparation. -/
theorem chSite_lt_of_prep {j : D.L} (u : PrepAt D.prog j) {s : Site D.prog}
    (hs : instOf D.prog s = none) (hp : parent s = j) :
    siteTime zf (chSite (Sum.inr ⟨j, u⟩ : AInst D.prog)) < siteTime zf s := by
  rcases s with ⟨k, e⟩ | ⟨j', g⟩
  · exact siteTime_lt_of_gad_ec _ hp e
  · obtain rfl : j' = j := hp
    obtain ⟨q, hq⟩ := exists_prep D.prog u
    refine siteTime_gad_lt (?_ : 49 < g.val)
    have := (instOf_gad_eq_none hq (g := g)).mp hs rfl
    omega

/-- A site outside the ancillas of an EC gadget comes after the choice of its ancillas. -/
theorem chSite_lt_of_ec {k : Lnk D.prog} (h : Bool) {e : Fin 142} (he : 100 ≤ e.val) :
    siteTime zf (chSite (Sum.inl (k, h) : AInst D.prog)) < siteTime zf (DagExRec.Site.ec k e) :=
  siteTime_ec_lt (e := ⟨99, by omega⟩) (by rw [Fin.lt_def]; simp only; omega)

/-- **The last site of the block of a location** is outside the ancillas. -/
theorem exists_last {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog) : ∃ s : Site D.prog,
    (blockProg D.prog D.basis zf x).getLast?.map Prod.fst = some s ∧ parent s = x.1 ∧
      instOf D.prog s = none ∧ ∀ s', parent s' = x.1 → siteTime zf s' ≤ siteTime zf s := by
  have hne : blockProg D.prog D.basis zf x ≠ [] := by
    obtain ⟨a, ha⟩ : ∃ a, a ∈ x.2.supp := by
      cases h : x.2 <;> simp [CSSTower.Op.supp]
    obtain ⟨g, -⟩ := exists_gad (β := D.basis) (zf := zf) (lookup_eq_of_mem D.nodup hx) ha 0
    intro h0
    have := (mem_blockProg_fst (zf := zf) hx (s := DagExRec.Site.gad x.1 g)).mpr rfl
    simp [h0] at this
  obtain ⟨ys, z, hz⟩ := List.eq_nil_or_concat _ |>.resolve_left hne
  rw [List.concat_eq_append] at hz
  have hzp : parent z.1 = x.1 := (mem_blockProg_fst (zf := zf) hx).mp (by simp [hz])
  have hmax : ∀ s', parent s' = x.1 → siteTime zf s' ≤ siteTime zf z.1 := by
    intro s' hs'
    have h := (mem_blockProg_fst (zf := zf) hx).mpr hs'
    rw [hz, List.map_append, List.mem_append] at h
    rcases h with h | h
    · refine (siteTime_lt_of_block hx ?_).le
      rw [hz]
      exact BitTower.precedes_append h (by simp)
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      rw [h]
  refine ⟨z.1, by simp [hz], hzp, ?_, hmax⟩
  cases hi : instOf D.prog z.1 with
  | none => rfl
  | some x' =>
    exfalso
    rcases x' with ⟨k, b⟩ | ⟨j, u⟩
    · obtain ⟨e, he, hlt⟩ := exists_ec_of_instOf hi
      rw [he] at hzp hmax
      have h1 := hmax (DagExRec.Site.ec k ⟨141, by omega⟩) hzp
      have h2 := siteTime_ec_lt (zf := zf) (k := k) (e := e) (e' := ⟨141, by omega⟩)
        (by rw [Fin.lt_def]; simp only; omega)
      omega
    · obtain ⟨g, hg, hlt⟩ := exists_gad_of_instOf hi
      rw [hg] at hzp hmax
      have h1 := hmax (DagExRec.Site.gad j (prepLoc u 56 (by omega))) hzp
      have h2 := siteTime_gad_lt (zf := zf) (g := g) (g' := prepLoc u 56 (by omega))
        (by rw [Fin.lt_def]; simp only [prepLoc]; omega)
      omega

/-! ### The qubits of the sites outside the ancillas -/

/-- **The qubits of a site outside the ancillas**: a qubit of the data block of a qubit of its
location, or a qubit of a filled block of its EC gadget, between its switch location and its
measurement. -/
theorem plain_supp {s : Site D.prog} (hs : instOf D.prog s = none) {q : FQ D.prog}
    (hq : q ∈ (opAt s).supp) :
    (∃ op, (parent s, op) ∈ D.prog ∧ ∃ a ∈ op.supp, ∃ i, q = (Sum.inl a, i)) ∨
    ∃ (k : Lnk D.prog) (e : Fin 142) (h : Bool) (i : Fin 7), s = DagExRec.Site.ec k e ∧
      q = (CSSTower.eb k h 0, i) ∧ swLoc h + i.val ≤ e.val ∧ e.val ≤ swLoc h + 28 + i.val ∧
      ((opAt s).isMeas = true → e.val = swLoc h + 28 + i.val) := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · rcases supp_ec (instOf_ec_eq_none.mp hs) hq with ⟨⟨i, rfl⟩, -⟩ | ⟨h, i, h1, h2⟩
    · obtain ⟨op, hop, ha⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
      exact Or.inl ⟨op, hop, _, ha, i, rfl⟩
    · exact Or.inr ⟨k, e, h, i, rfl, h1, h2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
    have hl := lookup_eq_of_mem D.nodup hx
    obtain ⟨a, ha, i, rfl, -⟩ := supp_gad hl ((instOf_gad_eq_none hl).mp hs) hq
    exact Or.inl ⟨x.2, hx, a, ha, i, rfl⟩

/-- A site outside the ancillas acting on a data qubit lies in the block of a location acting on
the qubit. -/
theorem plain_data {s : Site D.prog} (hs : instOf D.prog s = none) {a : D.Q} {i : Fin 7}
    (hq : (Sum.inl a, i) ∈ (opAt s).supp) : ∃ op, (parent s, op) ∈ D.prog ∧ a ∈ op.supp := by
  rcases plain_supp hs hq with ⟨op, hop, a', ha, i', h⟩ | ⟨k, e, h, i', -, h', -⟩
  · obtain ⟨h1, -⟩ := Prod.mk.inj h
    exact ⟨op, hop, Sum.inl_injective h1 ▸ ha⟩
  · cases (Prod.mk.inj h').1

/-- A site outside the ancillas acting on a filled block of an EC gadget is a site of the gadget,
between the switch location and the measurement of the qubit. -/
theorem plain_anc {s : Site D.prog} (hs : instOf D.prog s = none) {k : Lnk D.prog} {h : Bool}
    {i : Fin 7} (hq : (CSSTower.eb k h 0, i) ∈ (opAt s).supp) :
    ∃ e : Fin 142, s = DagExRec.Site.ec k e ∧ swLoc h + i.val ≤ e.val ∧
      e.val ≤ swLoc h + 28 + i.val := by
  rcases plain_supp hs hq with ⟨op, hop, a', ha, i', h'⟩ | ⟨k', e, b, i', rfl, h', h1, h2, -⟩
  · cases (Prod.mk.inj h').1
  · obtain ⟨h3, rfl⟩ := Prod.mk.inj h'
    simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq, and_true] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨e, rfl, h1, h2⟩

/-- **The uses of a data qubit in the block of a location** acting on it, outside the ancillas: the
gadget of the location acts on the qubit first (with a wait if the location is a preparation or a
wait, with a measurement if it is a measurement), and only there if the location is no preparation
and the last one on its qubit, for then no EC gadget follows it. -/
theorem exists_cover {j : D.L} {op : CSSTower.Op D.Q} (hj : (j, op) ∈ D.prog) {a : D.Q}
    (ha : a ∈ op.supp) (i : Fin 7) : ∃ w : Site D.prog, parent w = j ∧ instOf D.prog w = none ∧
      (Sum.inl a, i) ∈ (opAt w).supp ∧
      (op.isPrep = true ∨ op = .wait a → opAt w = .wait (Sum.inl a, i)) ∧
      (op.isMeas = true → (opAt w).isMeas = true) ∧
      ∀ s, instOf D.prog s = none → parent s = j → (Sum.inl a, i) ∈ (opAt s).supp →
        siteTime zf w ≤ siteTime zf s ∧
        (op.isPrep = false → BitTower.nextUse (CSSTower.skel D.prog) j a = none → s = w) := by
  have hl := lookup_eq_of_mem D.nodup hj
  obtain ⟨g, hg, hq, hw, hm⟩ := exists_gad (β := D.basis) (zf := zf) hl ha i
  refine ⟨DagExRec.Site.gad j g, rfl, (instOf_gad_eq_none hl).mpr fun hp => ?_, hq, hw, hm,
    fun s hs hsj hqs => ?_⟩
  · simp only [gadOff, hp, ↓reduceIte] at hg
    omega
  rcases s with ⟨k, e⟩ | ⟨j', g'⟩
  · refine ⟨(siteTime_lt_of_gad_ec g hsj e).le, fun _ hn => ?_⟩
    exfalso
    rcases supp_ec (instOf_ec_eq_none.mp hs) hqs with ⟨⟨i', h⟩, -⟩ | ⟨h, i', h', -⟩
    · have ha' : a = k.val.2 := Sum.inl_injective (Prod.mk.inj h).1
      have hk : k.val.1 = j := hsj
      have := k.property.2
      rw [hk, ← ha', hn] at this
      cases this
    · cases (Prod.mk.inj h').1
  · obtain rfl : j' = j := hsj
    obtain ⟨a', -, i', h, h1, h2, -⟩ := supp_gad hl ((instOf_gad_eq_none hl).mp hs) hqs
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    constructor
    · rcases (show g.val < g'.val ∨ g.val = g'.val by omega) with h | h
      · exact (siteTime_gad_lt h).le
      · rw [Fin.ext h]
        exact le_rfl
    · intro hp _
      have h3 : g'.val = g.val := by
        rw [h2 hp, hg]
        simp [gadOff, hp]
      rw [Fin.ext h3]
      rfl

/-- **The first use of the block that an instance fills, after its choice**: a wait outside the
ancillas, in the block of the instance. -/
theorem exists_slot (x : AInst D.prog) (i : Fin 7) : ∃ w : Site D.prog,
    instOf D.prog w = none ∧ opAt w = .wait (mvQ D.basis x i) ∧ parent w = parent (chSite x) ∧
      siteTime zf (chSite x) < siteTime zf w ∧
      ∀ s, instOf D.prog s = none → mvQ D.basis x i ∈ (opAt s).supp →
        siteTime zf (chSite x) < siteTime zf s → siteTime zf w ≤ siteTime zf s := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · have h1 := swLoc_add_lt h i
    have h2 := le_swLoc h
    refine ⟨DagExRec.Site.ec k ⟨swLoc h + i.val, by omega⟩, instOf_ec_eq_none.mpr ?_,
      siteLoc_ec_switch k h i, rfl, chSite_lt_of_ec h ?_, fun s hs hq _ => ?_⟩
    · simp only
      omega
    · simp only
      omega
    · obtain ⟨e, rfl, h3, -⟩ := plain_anc hs hq
      rcases h3.lt_or_eq with h3 | h3
      · exact (siteTime_ec_lt (e := ⟨swLoc h + i.val, by omega⟩) h3).le
      · rw [show e = ⟨swLoc h + i.val, by omega⟩ from Fin.ext h3.symm]
  · obtain ⟨q, hq⟩ := exists_prep D.prog u
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
    have hx2 : x.2 = .prep q := Option.some_inj.mp ((lookup_eq_of_mem D.nodup hx).symm.trans hq)
    have hmv : mvQ D.basis (Sum.inr ⟨x.1, u⟩ : AInst D.prog) i = (Sum.inl q, i) := by
      simp [mvQ, gadBlkAt, hq, gadBlk]
    obtain ⟨w, hw, hwi, -, hww, -, hmin⟩ := exists_cover (zf := zf) (j := x.1) (op := x.2) hx
      (a := q) (by simp [hx2, CSSTower.Op.supp]) i
    refine ⟨w, hwi, ?_, hw, chSite_lt_of_prep u hwi hw, fun s hs hqs hlt => ?_⟩
    · rw [hmv]
      exact hww (Or.inl (by rw [hx2]; rfl))
    · rw [hmv] at hqs
      have h1 : D.time x.1 ≤ D.time (parent s) := parent_le_of_siteTime hlt.le
      rcases h1.lt_or_eq with h1 | h1
      · exact (siteTime_lt_of_parent (by rw [hw]; exact h1)).le
      · exact (hmin s hs (CSSTower.Circuit.eq_of_time_eq h1).symm hqs).1

/-- **Outside the ancillas a measured qubit is not used again**, if it is so in `D`. -/
theorem plain_measLast (hD : D.MeasLast) {s : Site D.prog} (hs : instOf D.prog s = none)
    (hm : (opAt s).isMeas = true) {q : FQ D.prog} (hq : q ∈ (opAt s).supp) {s' : Site D.prog}
    (hs' : instOf D.prog s' = none) (hq' : q ∈ (opAt s').supp) :
    siteTime zf s' ≤ siteTime zf s := by
  rcases plain_supp hs hq with ⟨op, hop, a, ha, i, rfl⟩ | ⟨k, e, h, i, rfl, rfl, -, -, h3⟩
  · have hopm : op.isMeas = true := by
      rcases s with ⟨k, e⟩ | ⟨j, g⟩
      · rcases supp_ec (instOf_ec_eq_none.mp hs) hq with ⟨-, h⟩ | ⟨h, i', h', -⟩
        · cases hm.symm.trans h
        · cases (Prod.mk.inj h').1
      · have hl := lookup_eq_of_mem D.nodup hop
        obtain ⟨-, -, -, -, -, -, h⟩ := supp_gad hl ((instOf_gad_eq_none hl).mp hs) hq
        exact h hm
    have hn : BitTower.nextUse (CSSTower.skel D.prog) (parent s) a = none :=
      hD _ _ ((CSSTower.Circuit.isMeasAt_iff_of_mem hop).mpr hopm)
        (CSSTower.Circuit.mem_outs_iff.mpr ⟨op, hop, ha⟩)
    obtain ⟨op', hop', ha'⟩ := plain_data hs' hq'
    have hle := CSSTower.Circuit.nextUse_eq_none_iff.mp hn _ hop' ha'
    rcases hle.lt_or_eq with h | h
    · exact (siteTime_lt_of_parent h).le
    · obtain ⟨w, -, -, -, -, -, hw⟩ := exists_cover (zf := zf) hop ha i
      have hnp : op.isPrep = false := by cases op <;> simp_all [CSSTower.Op.isMeas,
        CSSTower.Op.isPrep]
      rw [(hw s' hs' (CSSTower.Circuit.eq_of_time_eq h) hq').2 hnp hn, (hw s hs rfl hq).2 hnp hn]
  · obtain ⟨e', rfl, -, h4⟩ := plain_anc hs' hq'
    rw [← h3 hm] at h4
    rcases h4.lt_or_eq with h4 | h4
    · exact (siteTime_ec_lt h4).le
    · rw [Fin.ext h4]

/-- **The first use of a qubit outside the ancillas** follows a choice whose slot holds the qubit:
the choice of an instance, or a choice of `D`. -/
theorem plain_first (hD : D.PrepInitOrSlot) {s : Site D.prog} (hs : instOf D.prog s = none)
    {q : FQ D.prog} (hq : q ∈ (opAt s).supp)
    (hmin : ∀ s', instOf D.prog s' = none → q ∈ (opAt s').supp → siteTime zf s ≤ siteTime zf s') :
    (∃ x i, q = mvQ D.basis x i ∧ ∀ s', instOf D.prog s' = none → q ∈ (opAt s').supp →
      siteTime zf (chSite x) < siteTime zf s') ∨
    ∃ x ∈ D.prog, ∃ g ∈ D.sel x.1, ∃ a ∈ g.slot, ∃ i, q = (Sum.inl a, i) ∧
      ∀ s', instOf D.prog s' = none → q ∈ (opAt s').supp → D.time x.1 < D.time (parent s') := by
  rcases plain_supp hs hq with ⟨op, hop, a, ha, i, rfl⟩ | ⟨k, e, h, i, rfl, rfl, -⟩
  · have hfirst : ∀ z ∈ D.prog, a ∈ z.2.supp → D.time (parent s) ≤ D.time z.1 := by
      intro z hz hza
      obtain ⟨w, hw, hwi, hwq, -⟩ := exists_cover (zf := zf) (j := z.1) (op := z.2) hz hza i
      rw [← hw]
      exact parent_le_of_siteTime (hmin w hwi hwq)
    rcases CSSTower.SelectCircuit.prepInitOrSlot_iff.mp hD _ hop a ha hfirst with
      hp | ⟨x, hx, ⟨g, hg, hag⟩, hno⟩
    · left
      obtain ⟨b, rfl⟩ : ∃ b, op = .prep b := by
        cases op <;> simp_all [CSSTower.Op.isPrep]
      obtain rfl : a = b := by simpa [CSSTower.Op.supp] using ha
      have hl := lookup_eq_of_mem D.nodup hop
      have u : PrepAt D.prog (parent s) := ⟨(), by simp only at hl; simp [isPrepAt, hl]⟩
      refine ⟨Sum.inr ⟨parent s, u⟩, i, ?_, fun s' hs' hq' => ?_⟩
      · simp only at hl
        simp [mvQ, gadBlkAt, hl, gadBlk]
      · obtain ⟨op', hop', ha'⟩ := plain_data hs' hq'
        rcases (hfirst _ hop' ha').lt_or_eq with h | h
        · exact siteTime_lt_of_parent h
        · exact chSite_lt_of_prep u hs' (CSSTower.Circuit.eq_of_time_eq h).symm
    · refine Or.inr ⟨x, hx, g, hg, a, hag, i, rfl, fun s' hs' hq' => ?_⟩
      obtain ⟨op', hop', ha'⟩ := plain_data hs' hq'
      exact hno _ hop' ha'
  · refine Or.inl ⟨Sum.inl (k, h), i, rfl, fun s' hs' hq' => ?_⟩
    obtain ⟨e', rfl, h1, -⟩ := plain_anc hs' hq'
    have := le_swLoc h
    exact chSite_lt_of_ec h (by omega)

/-- **The last use of a qubit outside the ancillas** is a measurement, or lies in the gadget of a
placeholder of `D`. -/
theorem plain_last (hS : D.IsSwitched) (hD : D.MeasFinalOrPlaceholder) {s : Site D.prog}
    (hs : instOf D.prog s = none) {q : FQ D.prog} (hq : q ∈ (opAt s).supp)
    (hmax : ∀ s', instOf D.prog s' = none → q ∈ (opAt s').supp → siteTime zf s' ≤ siteTime zf s) :
    (opAt s).isMeas = true ∨ ∃ x ∈ D.prog, ∃ g ∈ D.sel x.1, ∃ a ∈ g.blocks, ∃ i,
      q = (Sum.inl a, i) ∧ BitTower.nextUse (CSSTower.skel D.prog) x.1 a = some (parent s) := by
  rcases plain_supp hs hq with ⟨op, hop, a, ha, i, rfl⟩ | ⟨k, e, h, i, rfl, rfl, h1, h2, -⟩
  · have hlast : ∀ z ∈ D.prog, a ∈ z.2.supp → D.time z.1 ≤ D.time (parent s) := by
      intro z hz hza
      obtain ⟨w, hw, hwi, hwq, -⟩ := exists_cover (zf := zf) (j := z.1) (op := z.2) hz hza i
      rw [← hw]
      exact parent_le_of_siteTime (hmax w hwi hwq)
    have hn := CSSTower.Circuit.nextUse_eq_none_iff.mpr hlast
    rcases CSSTower.SelectCircuit.measFinalOrPlaceholder_iff.mp hD _ hop a ha hlast with hm | hph
    · left
      obtain ⟨w, -, -, -, -, hwm, hw⟩ := exists_cover (zf := zf) hop ha i
      have hnp : op.isPrep = false := by
        cases op <;> simp_all [CSSTower.Op.isMeas, CSSTower.Op.isPrep]
      rw [(hw s hs rfl hq).2 hnp hn]
      exact hwm hm
    · right
      obtain ⟨x, hx, g, hg, a', ha', hxa⟩ := CSSTower.SelectCircuit.isPlaceholder_iff.mp hph
      obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp ha'
      obtain ⟨j, hj, hjw, -⟩ := (hS x hx g hg).2.2.1 m a' hm
      obtain rfl : j = parent s := Option.some_inj.mp (hj.symm.trans hxa)
      have := CSSTower.Circuit.op_eq_of_mem hop hjw
      obtain rfl : a = a' := by simpa [this, CSSTower.Op.supp] using ha
      exact ⟨x, hx, g, hg, a, ha', i, rfl, hxa⟩
  · left
    have h3 := swLoc_add_lt h i
    have h4 := hmax (DagExRec.Site.ec k ⟨swLoc h + 28 + i.val, h3⟩)
      (instOf_ec_eq_none.mpr (by have := le_swLoc h; simp only; omega))
      (by rw [siteLoc_ec_meas]; simp [CSSTower.Op.supp])
    have h5 : e = ⟨swLoc h + 28 + i.val, h3⟩ := by
      rcases h2.lt_or_eq with h2 | h2
      · have := siteTime_ec_lt (zf := zf) (k := k) (e := e) (e' := ⟨_, h3⟩) h2
        omega
      · exact Fin.ext h2
    rw [h5, siteLoc_ec_meas]
    rfl

end Compile

end AGP
