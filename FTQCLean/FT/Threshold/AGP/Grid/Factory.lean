/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryControl
import FTQCLean.FT.Threshold.AGP.Grid.RouteCirc

/-!
# The compiled words with their distillation can be routed

The circuit of a word of `H`, `S`, `T`, `CNOT` whose gates a controller chooses on measurement
outcomes (`BS5Fac.ctlF`) and its circuits with rounds of distillation (`BS5Fac.FCirc.rounds`)
prepare every qubit at most at its first location, measure it at most at its last one, never prepare
a slot, and choose only bases of measurements on outcomes (`AGP.Grid.PlainF`).
So the routed circuit of
`FTQCLean.FT.Threshold.AGP.Grid.RouteCirc` exists for them, with the slots as the states that
arrive.

## Main definitions

* `AGP.Grid.PlainF`: the condition on a circuit with slots.

## Main statements

* `AGP.Grid.PlainF.toU`: the universal circuit of such a circuit satisfies the condition of the
  routing.
* `AGP.Grid.PlainF.rounds`: rounds of distillation keep the condition.
* `AGP.Grid.plainF_ctlF`: the circuit of a word with a controller satisfies it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 and 15.2.2.
-/

open Finset

namespace AGP

namespace Grid

open BS5Fac (FCirc yProg aProg yBas aBas YQ AQ)

/-! ### Programs that use a qubit once -/

section OneUse

variable {Q L Q' : Type}

theorem exists_mem_supp_map {g : Q → Q'} (hg : Function.Injective g) {op : CSSTower.Op Q}
    {q : Q'} (h : q ∈ (op.map g hg).supp) : ∃ q₀ ∈ op.supp, g q₀ = q := by
  cases op <;> simp only [CSSTower.Op.map, CSSTower.Op.supp, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢ <;> aesop

theorem map_eq_prep {g : Q → Q'} (hg : Function.Injective g) {op : CSSTower.Op Q} {q : Q'}
    (h : op.map g hg = .prep q) : ∃ q₀, g q₀ = q ∧ op = .prep q₀ := by
  cases op <;> simp_all [CSSTower.Op.map]

theorem map_eq_meas {g : Q → Q'} (hg : Function.Injective g) {op : CSSTower.Op Q} {q : Q'}
    (h : op.map g hg = .meas q) : ∃ q₀, g q₀ = q ∧ op = .meas q₀ := by
  cases op <;> simp_all [CSSTower.Op.map]

/-- A program moved along an injective map of the qubits. -/
theorem OneUse.map {L' : Type} {P : List (L × CSSTower.Op Q)} (h : OneUse P) {g : Q → Q'}
    (hg : Function.Injective g) (f : L → L') : OneUse (P.map fun x => (f x.1, x.2.map g hg)) := by
  refine List.pairwise_map.mpr (h.imp fun {x y} hxy q hx hy => ?_)
  obtain ⟨q₀, h1, rfl⟩ := exists_mem_supp_map hg hx
  obtain ⟨q₁, h2, h3⟩ := exists_mem_supp_map hg hy
  obtain rfl := hg h3
  constructor <;> intro h
  · obtain ⟨q₂, h4, h5⟩ := map_eq_prep hg h
    obtain rfl := hg h4
    exact (hxy _ h1 h2).1 h5
  · obtain ⟨q₂, h4, h5⟩ := map_eq_meas hg h
    obtain rfl := hg h4
    exact (hxy _ h1 h2).2 h5

end OneUse

/-! ### The rounds of distillation -/

local instance decEqPrep {Q : Type} [DecidableEq Q] (op : CSSTower.Op Q) (q : Q) :
    Decidable (op = .prep q) :=
  match op with
  | .prep a => decidable_of_iff (a = q) (by simp)
  | .cnot _ _ _ => .isFalse (by simp)
  | .meas _ => .isFalse (by simp)
  | .wait _ => .isFalse (by simp)

local instance decEqMeas {Q : Type} [DecidableEq Q] (op : CSSTower.Op Q) (q : Q) :
    Decidable (op = .meas q) :=
  match op with
  | .meas a => decidable_of_iff (a = q) (by simp)
  | .cnot _ _ _ => .isFalse (by simp)
  | .prep _ => .isFalse (by simp)
  | .wait _ => .isFalse (by simp)

local instance decOneUse {Q L : Type} [DecidableEq Q] (P : List (L × CSSTower.Op Q)) :
    Decidable (OneUse P) := by
  unfold OneUse
  infer_instance

set_option maxRecDepth 20000 in
theorem oneUse_yProg : OneUse yProg := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem oneUse_aProg : OneUse aProg := by
  decide +kernel

/-- A round neither measures its output nor prepares its inputs. -/
theorem yProg_ends : ∀ x ∈ yProg, x.2 ≠ .meas none ∧ ∀ i, x.2 ≠ .prep (YQ.y i) := by
  decide +kernel

/-- A round neither measures its output nor prepares its inputs. -/
theorem aProg_ends : ∀ x ∈ aProg, x.2 ≠ .meas none ∧
    ∀ i, x.2 ≠ .prep (AQ.a i) ∧ x.2 ≠ .prep (AQ.y i) := by
  decide +kernel

/-- An operation is a `CNOT`. -/
def isCx {Q : Type} : CSSTower.Op Q → Bool
  | .cnot _ _ _ => true
  | _ => false

theorem isCx_map {Q Q' : Type} {g : Q → Q'} (hg : Function.Injective g) (op : CSSTower.Op Q) :
    isCx (op.map g hg) = isCx op := by
  cases op <;> rfl

theorem isMeas_map {Q Q' : Type} {g : Q → Q'} (hg : Function.Injective g) (op : CSSTower.Op Q) :
    HTower.isMeas (op.map g hg) = HTower.isMeas op := by
  cases op <;> rfl

/-- The `CNOT`s of a round run from their first qubits. -/
theorem yProg_cx : ∀ x ∈ yProg, isCx x.2 = true → yBas x.1 = false := by
  decide +kernel

/-- The locations of a round `|A⟩` that are not measurements have bases that do not depend on
the outcomes. -/
theorem aProg_bas : ∀ x ∈ aProg, HTower.isMeas x.2 = false → ∀ i, x.1 ≠ .mY i := by
  decide +kernel

/-- The `CNOT`s of a round run from their first qubits. -/
theorem aProg_cx : ∀ x ∈ aProg, isCx x.2 = true → aBas (fun _ => false) x.1 = false := by
  decide +kernel

theorem aBas_congr {l : BS5Fac.ALoc} (h : ∀ i, l ≠ .mY i) (r r' : BS5Fac.ALoc → Bool) :
    aBas r l = aBas r' l := by
  cases l <;> first | rfl | exact absurd rfl (h _)

/-! ### Circuits with slots -/

variable {Out : Type}

/-- **The condition on a circuit with slots**: every qubit is prepared at most at its first location
and measured at most at its last one, a slot is never prepared, only bases of measurements are
chosen on outcomes, and the `CNOT`s run from their first qubits. -/
def PlainF (F : FCirc Out) : Prop :=
  OneUse F.prog ∧ (∀ x ∈ F.prog, ∀ s, x.2 ≠ .prep (F.sq s)) ∧
    (∀ x ∈ F.prog, HTower.isMeas x.2 = false → ∀ f f' r r', F.bas f r x.1 = F.bas f' r' x.1) ∧
      ∀ x ∈ F.prog, isCx x.2 = true → ∀ f r, F.bas f r x.1 = false

theorem PlainF.toU {F : FCirc Out} (h : PlainF F) (hF : F.WF) : Plain (F.toU hF) := by
  refine ⟨h.1, fun κ κ' l op hl hop => h.2.2.1 (l, op) hl ?_ _ _ _ _,
    fun κ l _ _ _ hl => h.2.2.2 _ hl rfl _ _⟩
  cases op with
  | meas q => exact absurd rfl (hop q)
  | _ => rfl

section Distill

variable (F : FCirc Out)

/-- The operations of a round, on its own qubits. -/
theorem mem_blockProg_cases {s : F.S} {x : F.DL × CSSTower.Op F.DQ} (hx : x ∈ F.blockProg s) :
    (∃ y, s = .inl y ∧ ∃ z ∈ yProg, x = (.inr (.inl (y, z.1)),
      z.2.map (F.yEmb y) (F.yEmb_injective y))) ∨
    ∃ a, s = .inr a ∧ ∃ z ∈ aProg, x = (.inr (.inr (a, z.1)),
      z.2.map (F.aEmb a) (F.aEmb_injective a)) := by
  rcases s with y | a <;> simp only [FCirc.blockProg, List.mem_map] at hx <;>
    obtain ⟨z, hz, rfl⟩ := hx
  · exact .inl ⟨y, rfl, z, hz, rfl⟩
  · exact .inr ⟨a, rfl, z, hz, rfl⟩

/-- The rounds of distinct slots act on distinct qubits. -/
theorem disjoint_blockProg {s t : F.S} (hst : s ≠ t) {x y : F.DL × CSSTower.Op F.DQ}
    (hx : x ∈ F.blockProg s) (hy : y ∈ F.blockProg t) {q : F.DQ} (h1 : q ∈ x.2.supp)
    (h2 : q ∈ y.2.supp) : False := by
  rcases mem_blockProg_cases F hx with ⟨a, rfl, z, -, rfl⟩ | ⟨a, rfl, z, -, rfl⟩ <;>
    rcases mem_blockProg_cases F hy with ⟨b, rfl, w, -, rfl⟩ | ⟨b, rfl, w, -, rfl⟩ <;>
    dsimp only at h1 h2 <;>
    obtain ⟨n, -, rfl⟩ := exists_mem_supp_map _ h1 <;>
    obtain ⟨n', -, h⟩ := exists_mem_supp_map _ h2
  · exact F.yEmb_ne_yEmb (fun e => hst (by rw [e])) _ _ h.symm
  · exact F.yEmb_ne_aEmb _ _ _ _ h.symm
  · exact F.yEmb_ne_aEmb _ _ _ _ h
  · exact F.aEmb_ne_aEmb (fun e => hst (by rw [e])) _ _ h.symm

/-- A round does not measure the old qubits. -/
theorem blockProg_ne_meas {s : F.S} {x : F.DL × CSSTower.Op F.DQ} (hx : x ∈ F.blockProg s)
    (q : F.Q) : x.2 ≠ .meas (.inl q) := by
  intro h
  rcases mem_blockProg_cases F hx with ⟨a, rfl, z, hz, rfl⟩ | ⟨a, rfl, z, hz, rfl⟩ <;>
    dsimp only at h <;> obtain ⟨n, hn, hz'⟩ := map_eq_meas _ h <;> rcases n with _ | n
  · exact (yProg_ends z hz).1 hz'
  · exact Sum.inr_ne_inl hn
  · exact (aProg_ends z hz).1 hz'
  · exact Sum.inr_ne_inl hn

/-- A round acts on the old qubits that are slots only. -/
theorem blockProg_inl {s : F.S} {x : F.DL × CSSTower.Op F.DQ} (hx : x ∈ F.blockProg s)
    {q : F.Q} (hq : .inl q ∈ x.2.supp) : q ∈ Set.range F.sq := by
  by_contra h
  rcases mem_blockProg_cases F hx with ⟨a, rfl, z, hz, rfl⟩ | ⟨a, rfl, z, hz, rfl⟩ <;>
    dsimp only at hq <;> obtain ⟨n, -, hn⟩ := exists_mem_supp_map _ hq
  · exact F.yEmb_ne_inl a n h hn
  · exact F.aEmb_ne_inl a n h hn

/-- A round does not prepare a new slot. -/
theorem blockProg_ne_prep {s : F.S} {x : F.DL × CSSTower.Op F.DQ} (hx : x ∈ F.blockProg s)
    (t : F.DY ⊕ F.DA) : x.2 ≠ .prep (F.dsq t) := by
  intro h
  rcases mem_blockProg_cases F hx with ⟨a, rfl, z, hz, rfl⟩ | ⟨a, rfl, z, hz, rfl⟩ <;>
    dsimp only at h <;> obtain ⟨n, hn, hz'⟩ := map_eq_prep _ h <;>
    rcases t with (⟨b, i⟩ | ⟨b, i⟩) | ⟨b, i⟩ <;>
    rcases n with _ | n <;>
    simp only [FCirc.yEmb, FCirc.aEmb, FCirc.dsq, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq] at hn <;>
    obtain ⟨rfl, rfl⟩ := hn
  · exact (yProg_ends z hz).2 i hz'
  · exact ((aProg_ends z hz).2 i).2 hz'
  · exact ((aProg_ends z hz).2 i).1 hz'

variable {F}

/-- **A round of distillation keeps the condition of the routing.** -/
theorem PlainF.distill (h : PlainF F) : PlainF F.distill := by
  have hmem : ∀ x ∈ F.dprog, (∃ s, x ∈ F.blockProg s) ∨ ∃ z ∈ F.prog,
      x = (.inl z.1, z.2.map Sum.inl Sum.inl_injective) := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hx
      exact .inl ⟨s, hs⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨z, hz, rfl⟩
  refine ⟨?_, fun x hx t ht => ?_, fun x hx hm f f' r r' => ?_, fun x hx hc f r => ?_⟩
  · change OneUse F.dprog
    refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun s _ => ?_, ?_⟩,
      h.1.map Sum.inl_injective Sum.inl, fun x hx y hy q h1 h2 => ?_⟩
    · rcases s with y | a
      · exact oneUse_yProg.map (F.yEmb_injective y) fun l => (.inr (.inl (y, l)) : F.DL)
      · exact oneUse_aProg.map (F.aEmb_injective a) fun l => (.inr (.inr (a, l)) : F.DL)
    · exact F.nodup_blocks.imp fun hst x hx y hy q h1 h2 =>
        (disjoint_blockProg F hst hx hy h1 h2).elim
    · obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨q, -, rfl⟩ := exists_mem_supp_map Sum.inl_injective h2
      refine ⟨fun e => ?_, blockProg_ne_meas F hs q⟩
      obtain ⟨q', hq', hz'⟩ := map_eq_prep Sum.inl_injective e
      obtain rfl := Sum.inl_injective hq'
      obtain ⟨t, rfl⟩ := blockProg_inl F hs h1
      exact h.2.1 z hz t hz'
  · rcases hmem x hx with ⟨s, hs⟩ | ⟨z, hz, rfl⟩
    · exact blockProg_ne_prep F hs t ht
    · obtain ⟨q', hq', -⟩ := map_eq_prep Sum.inl_injective ht
      change .inl q' = F.dsq t at hq'
      rcases t with (⟨b, i⟩ | ⟨b, i⟩) | ⟨b, i⟩ <;> simp [FCirc.dsq] at hq'
  · rcases hmem x hx with ⟨s, hs⟩ | ⟨z, hz, rfl⟩
    · rcases mem_blockProg_cases F hs with ⟨a, rfl, z, hz, rfl⟩ | ⟨a, rfl, z, hz, rfl⟩
      · rfl
      · exact aBas_congr (aProg_bas z hz
          ((isMeas_map (F.aEmb_injective a) _).symm.trans hm))
          (fun l' => r (.inr (.inr (a, l')))) fun l' => r' (.inr (.inr (a, l')))
    · exact h.2.2.1 z hz ((isMeas_map Sum.inl_injective _).symm.trans hm) _ _ _ _
  · rcases hmem x hx with ⟨s, hs⟩ | ⟨z, hz, rfl⟩
    · rcases mem_blockProg_cases F hs with ⟨a, rfl, z, hz, rfl⟩ | ⟨a, rfl, z, hz, rfl⟩
      · exact yProg_cx z hz ((isCx_map (F.yEmb_injective a) _).symm.trans hc)
      · have h' := (isCx_map (F.aEmb_injective a) _).symm.trans hc
        refine (aBas_congr (aProg_bas z hz ?_) (fun l' => r (.inr (.inr (a, l')))) _).trans
          (aProg_cx z hz h')
        cases hz2 : z.2 <;> simp_all [isCx, HTower.isMeas]
    · exact h.2.2.2 z hz ((isCx_map Sum.inl_injective _).symm.trans hc) _ _

/-- **Rounds of distillation keep the condition of the routing.** -/
theorem PlainF.rounds : ∀ (r : ℕ) {F : FCirc Out}, PlainF F → PlainF (FCirc.rounds r F)
  | 0, _, h => h
  | r + 1, _, h => PlainF.rounds r h.distill

end Distill

/-! ### The circuit of a word -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

open BS5Compile (CTGate)

omit [Fintype ι] [DecidableEq ι] in
/-- The locations of a gadget after a measurement do not touch the measured ancilla. -/
theorem ops_meas (G : CTGate ι) (i : Fin k) {j j' : Fin 6} (hj : j < j')
    {q : ι ⊕ Fin k × Fin 3} (h : G.ops i j = .meas q) : q ∉ (G.ops i j').supp := by
  cases G <;> fin_cases j <;> fin_cases j' <;>
    simp_all [CTGate.ops, CTGate.anc, CSSTower.Op.supp] <;> subst h <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- A gadget measures ancillas only. -/
theorem ops_ne_meas (G : CTGate ι) (i : Fin k) (j : Fin 6) (q : ι) :
    G.ops i j ≠ .meas (.inl q) := by
  cases G <;> fin_cases j <;> simp [CTGate.ops, CTGate.anc]

omit [Fintype ι] [DecidableEq ι] in
/-- A gadget prepares nothing. -/
theorem ops_ne_prep (G : CTGate ι) (i : Fin k) (j : Fin 6) (q : ι ⊕ Fin k × Fin 3) :
    G.ops i j ≠ .prep q := by
  cases G <;> fin_cases j <;> simp [CTGate.ops, CTGate.anc]

omit [Fintype ι] [DecidableEq ι] in
/-- A gadget acts on its own ancillas. -/
theorem ops_anc (G : CTGate ι) (i : Fin k) (j : Fin 6) {p : Fin k × Fin 3}
    (h : .inr p ∈ (G.ops i j).supp) : p.1 = i := by
  cases G <;> fin_cases j <;>
    simp_all [CTGate.ops, CTGate.anc, CSSTower.Op.supp]

omit [Fintype ι] [DecidableEq ι] in
/-- The locations of a gadget that are not measurements have the basis bit `false`. -/
theorem bs_of_not_meas (G : CTGate ι) (i : Fin k) (b : Bool) (j : Fin 6)
    (h : HTower.isMeas (G.ops i j) = false) : G.bs b j = false := by
  cases G <;> fin_cases j <;> simp_all [CTGate.ops, CTGate.bs, HTower.isMeas]

variable (g : Fin k → CTGate ι)

omit [DecidableEq ι] in
/-- The gadgets and the final measurements use every qubit once. -/
theorem oneUse_progG : OneUse (BS5Compile.progG g ++ BS5Compile.progM (ι := ι) (k := k)) := by
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · rw [BS5Compile.progG_eq]
    refine List.pairwise_flatMap.mpr ⟨fun i _ => List.pairwise_map.mpr ?_, ?_⟩
    · exact (List.pairwise_lt_finRange 6).imp fun hj q _ h2 =>
        ⟨ops_ne_prep _ _ _ _, fun h => ops_meas _ _ hj h h2⟩
    · refine (List.nodup_finRange k).imp fun {i i'} hi x hx y hy q h1 h2 => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hy
      refine ⟨ops_ne_prep _ _ _ _, fun h => ?_⟩
      rcases q with q | p
      · exact ops_ne_meas _ _ _ _ h
      · exact hi ((ops_anc _ _ _ h1).symm.trans (ops_anc _ _ _ h2))
  · rw [BS5Compile.progM, List.pairwise_map]
    refine (Finset.nodup_toList Finset.univ).imp fun {a b} hab q h1 h2 => ?_
    simp only [CSSTower.Op.supp, List.mem_singleton] at h1 h2
    exact absurd (Sum.inl_injective (h1.symm.trans h2)) hab
  · intro x hx y hy q _ h2
    simp only [BS5Compile.progG, BS5Compile.progM, List.mem_map] at hx hy
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨q', -, rfl⟩ := hy
    simp only [CSSTower.Op.supp, List.mem_singleton] at h2
    subst h2
    exact ⟨by simp, ops_ne_meas _ _ _ _⟩

omit [DecidableEq ι] in
/-- The program of a word: the first locations, one per qubit, then the gadgets. -/
theorem mem_wprep {x : ((ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) ×
    CSSTower.Op (ι ⊕ Fin k × Fin 3)} (hx : x ∈ BS5Fac.wprep g) : ∃ q, x.1 = .inl q ∧
      (x.2 = .prep q ∧ q ∉ Set.range (BS5Fac.wsq g) ∨ x.2 = .wait q) := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  refine ⟨q, rfl, ?_⟩
  rcases q with q | p
  · refine .inl ⟨rfl, ?_⟩
    rintro ⟨s | s, hs⟩ <;> simp [BS5Fac.wsq] at hs
  · by_cases h : (BS5Fac.isY (g p.1) p.2 || BS5Fac.isA (g p.1) p.2) = true
    · exact .inr (by simp [h])
    · refine .inl ⟨by simp [h], ?_⟩
      rw [Bool.or_eq_true, not_or] at h
      rintro ⟨⟨p', hp'⟩ | ⟨p', hp'⟩, hs⟩ <;> simp only [BS5Fac.wsq, Sum.elim_inl, Sum.elim_inr,
        Sum.inr.injEq] at hs <;> subst hs
      · exact h.1 hp'
      · exact h.2 hp'

omit [DecidableEq ι] in
/-- The first locations of a word followed by the gadgets and the final measurements in any order
that uses every qubit once. -/
theorem oneUse_wprep_append
    {T : List (((ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) × CSSTower.Op (ι ⊕ Fin k × Fin 3))}
    (hT : OneUse T) (hp : ∀ x ∈ T, ∀ q, x.2 ≠ .prep q) : OneUse (BS5Fac.wprep g ++ T) := by
  refine List.pairwise_append.mpr ⟨?_, hT, ?_⟩
  · rw [BS5Fac.wprep, List.pairwise_map]
    refine (Finset.nodup_toList Finset.univ).imp fun {a b} hab q h1 h2 => ?_
    have hs : ∀ (p : ι ⊕ Fin k × Fin 3), q ∈ (match p with
        | .inl _ => CSSTower.Op.prep p
        | .inr r => if BS5Fac.isY (g r.1) r.2 || BS5Fac.isA (g r.1) r.2 then
            CSSTower.Op.wait p else CSSTower.Op.prep p).supp → q = p := by
      rintro (p | p) h
      · simpa [CSSTower.Op.supp] using h
      · simp only at h
        split at h <;> simpa [CSSTower.Op.supp] using h
    exact absurd ((hs a h1).symm.trans (hs b h2)) hab
  · intro x hx y hy q _ _
    obtain ⟨q', -, h | h⟩ := mem_wprep g hx
    · exact ⟨hp y hy q, by simp [h.1]⟩
    · exact ⟨hp y hy q, by simp [h]⟩

end Word

/-! ### The circuit of a word with a controller -/

section Control

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

open BS5Compile (CTGate)
open BS5Fac (Ctl ctlF ctlTail rkT)

omit [Fintype ι] in
/-- **A relation between locations survives the sorting by time** if it holds for locations on
disjoint qubits. -/
theorem pairwise_byTime {L Q : Type} [DecidableEq Q] {τ : L → ℕ}
    {C : L × CSSTower.Op Q → L × CSSTower.Op Q → Prop}
    (hC : ∀ x y, Disjoint (QCoh.opSupp x.2) (QCoh.opSupp y.2) → C x y) :
    ∀ {P : List (L × CSSTower.Op Q)}, MTower.TimeSorted τ P → P.Pairwise C →
      (MTower.byTime τ P).Pairwise C := by
  have h1 : ∀ (x : L × CSSTower.Op Q) (P : List (L × CSSTower.Op Q)),
      (∀ y ∈ P, τ x.1 ≤ τ y.1 ∨ Disjoint (QCoh.opSupp x.2) (QCoh.opSupp y.2)) → P.Pairwise C →
        (∀ y ∈ P, C x y) → (P.orderedInsert (fun x y => τ x.1 ≤ τ y.1) x).Pairwise C := by
    intro x P
    induction P with
    | nil => exact fun _ _ _ => List.pairwise_singleton _ _
    | cons y P ih =>
      intro h1 h2 h3
      by_cases hxy : τ x.1 ≤ τ y.1
      · rw [List.orderedInsert_cons_of_le (fun x y : L × CSSTower.Op Q => τ x.1 ≤ τ y.1) _ hxy]
        exact List.pairwise_cons.mpr ⟨h3, h2⟩
      · have hd := (h1 y List.mem_cons_self).resolve_left hxy
        rw [List.orderedInsert_of_not_le (fun x y : L × CSSTower.Op Q => τ x.1 ≤ τ y.1) _ hxy]
        obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h2
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih
          (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) h5
          fun z hz => h3 z (List.mem_cons_of_mem _ hz)⟩
        rcases (List.mem_orderedInsert _).mp hz with rfl | hz
        · exact hC _ _ hd.symm
        · exact h4 z hz
  intro P
  induction P with
  | nil => exact fun _ _ => List.Pairwise.nil
  | cons x P ih =>
    intro h2 h3
    obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h2
    obtain ⟨h6, h7⟩ := List.pairwise_cons.mp h3
    have hm : ∀ y ∈ MTower.byTime τ P, y ∈ P := fun y hy =>
      (List.perm_insertionSort _ P).mem_iff.mp hy
    exact h1 x _ (fun y hy => h4 y (hm y hy)) (ih h5 h7) fun y hy => h6 y (hm y hy)

/-- **The circuit of a word with a controller satisfies the condition of the routing.** -/
theorem plainF_ctlF {W : (ι → F2) → Fin k → CTGate ι} {τ : ι → ℕ} (h : Ctl W τ)
    (out : (ι → F2) → Out) : PlainF (ctlF W τ out) := by
  have hT : ∀ x ∈ ctlTail W τ, ∃ z ∈ BS5Compile.progG (W 0) ++ BS5Compile.progM (ι := ι) (k := k),
      x = (.inr z.1, z.2) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((List.perm_insertionSort _ _).mem_iff.mp hx)
    exact ⟨z, hz, rfl⟩
  have hprep : ∀ x ∈ ctlTail W τ, ∀ q, x.2 ≠ .prep q := fun x hx q => by
    obtain ⟨z, hz, rfl⟩ := hT x hx
    rcases List.mem_append.mp hz with hz | hz <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
    · exact ops_ne_prep _ _ _ _
    · simp
  have hbas : ∀ x ∈ BS5Fac.wprep (W 0) ++ ctlTail W τ, HTower.isMeas x.2 = false → ∀ f r,
      (ctlF W τ out).bas f r x.1 = false := fun x hx hm f r => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, hq, -⟩ := mem_wprep (W 0) hx
      rw [hq]
      rfl
    · obtain ⟨z, hz, rfl⟩ := hT x hx
      rcases List.mem_append.mp hz with hz | hz <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
      · refine bs_of_not_meas _ p.1 _ p.2 ?_
        rw [BS5Fac.ops_eq_of_shape fun i => h.1 _ 0 i]
        exact hm
      · rfl
  refine ⟨?_, fun x hx s h' => ?_, fun x hx hm f f' r r' => (hbas x hx hm f r).trans
    (hbas x hx hm f' r').symm, fun x hx hc => hbas x hx ?_⟩
  · refine oneUse_wprep_append (W 0) (pairwise_byTime (fun x y hd q h1 h2 => ?_)
      (BS5Fac.timeSorted_tail h) (List.pairwise_map.mpr (oneUse_progG (W 0)))) hprep
    have hs : ∀ op : CSSTower.Op (ι ⊕ Fin k × Fin 3), q ∈ op.supp → q ∈ QCoh.opSupp op :=
      fun op hq => by cases op <;> simpa [QCoh.opSupp, CSSTower.Op.supp] using hq
    exact absurd (hs _ h2) (Finset.disjoint_left.mp hd (hs _ h1))
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, h1 | h1⟩ := mem_wprep (W 0) hx
      · exact h1.2 ⟨s, CSSTower.Op.prep.inj (h'.symm.trans h1.1)⟩
      · rw [h'] at h1
        cases h1
    · exact hprep x hx _ h'
  · cases hx2 : x.2 <;> simp_all [isCx, HTower.isMeas]

end Control

end Grid

end AGP
