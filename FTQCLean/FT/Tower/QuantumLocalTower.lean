/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QuantumLocal

/-!
# A local threshold for Clifford circuits on two lines of qubits

Gottesman, Sections 15.2.2–15.2.3 and Figure 15.3, for the Clifford circuits of `STower` with the
Steane code and the Born rule: a self-similar tower of fault-tolerant circuits whose every level
acts with nearest-neighbour `CNOT`s on two parallel lines of qubits (a `2 × n` piece of the square
lattice, `StripNN.gridAdj`), with an unconditional threshold.

## The levels

Level `0` is the logical circuit laid out on two lines (`localized`). Level `k + 1` is
`FT(C_k')` (`sft`, with the waits on unprepared qubits prepared, `ftY`), placed on reused sites
of a line (`slot`): every qubit `q` of `C_k` owns a region of 70 sites at `70 * pos q` — 7 for
its data block, 21 for the three ancilla copies of the gadgets it hosts (`host`), 42 for the six
ancilla copies of the EC gadgets of its links — and then converted to two lines (`nextC`: data
on the bottom line, SWAP walks on the top line, `QLocal.conv`). Its sites, numbered `2 j + lane`
(`stripPos`), are the line of the next level.

## Results

* `qtower_statDist_le`: for a placed logical circuit of range `r₀`, under every adversarial local
  stochastic Pauli noise of rate `p ≤ p_loc = 1 / (C(810, 2) A²)`, `A = 7 (70 max r₀ 2 + 70) + 1`,
  the Born-rule outcome distribution of the level `l` is within `T p_loc (p / p_loc) ^ (2 ^ l)` of
  the ideal one. The level reductions are not assumed: they are `levelReductionS` (Theorem 14.6
  for the Steane code) refined by the conversion (`levelRef`, `QLocal.refinement`).
* `qtower_toleratesRate`, `localize_toleratesRate`: every rate `p < 1 / 708971684445`
  (`= 1 / (327645 · 1471²)`, `thresholdRate_localConst_two`) is tolerated, for every Clifford
  circuit acting on prepared qubits; `localize_statDist_le`, the explicit bound.
* `isNN_qtower`, `isNN_conv`: every `CNOT` of every level acts on nearest neighbours of two lines;
  `rangeOK_qtower`: every level has range at most `max r₀ 2`.
* `occOK_ftY`: the reused sites are occupied consistently (`QLocal.occOK_none`).
* `phaseMinus_localize`: non-vacuity, `S² H |0⟩ = |−⟩` under the local tower at the rate `10⁻¹²`.

## Restrictions

Clifford circuits only (no `T` gate or magic states). The walks run on a second line of ancilla
sites (Figure 15.3): a single line of qubits, where a faulty SWAP can corrupt two qubits of a
block, needs a distance-5 code and gadgets with a spread (Section 16.3) and is not covered.
Circuits are sequential (no parallelism is modelled), so only space locality is enforced.
-/

open Finset STower CSSTower HTower LocalBitTower

namespace QLocal

/-! ### Two lines of qubits -/

section Strip

variable {Q : Type} {N : ℕ}

/-- The site of a qubit on two lines: the site `f q` of the bottom line. -/
def stripσ (f : Q → Fin N) (q : Q) : Fin N × Bool :=
  (f q, false)

/-- **The walk toward `a` on two lines**: from the site above `b`, along the top line to the site
above `a` (`LocalBitTower.stripPath` on the sites). -/
def stripW (f : Q → Fin N) (a b : Q) : List (Fin N × Bool) :=
  stripPath (Function.Embedding.refl (Fin N)) (f a) (f b)

theorem stripσ_eq (f : Q → Fin N) (q : Q) :
    stripσ f q = stripHome (Function.Embedding.refl (Fin N)) (f q) := rfl

theorem length_stripW (f : Q → Fin N) (a b : Q) :
    (stripW f a b).length = 1 + ((f a : ℕ) - f b + (f b - f a)) :=
  length_stripPath _ _ _

/-- **The walks on two lines are safe**: they run on the top line, which holds no qubit. -/
theorem safeWalks_strip (f : Q → Fin N) : SafeWalks (stripσ f) (stripW f) := by
  intro a b hab
  have hne : (f a : ℕ) ≠ f b := fun h => hab (by simp [stripσ, Fin.ext h])
  refine ⟨?_, fun d hd => ?_⟩
  · rw [stripσ, stripσ, stripW, stripPath]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · exact hne (congrArg (fun z : Fin N × Bool => (z.1 : ℕ)) h)
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h
        exact Bool.noConfusion (congrArg Prod.snd h)
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h
      exact Bool.noConfusion (congrArg Prod.snd h)
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (LineSpread.nodup_steps _ _)
    have h1 := val_wrap ((Function.Embedding.refl (Fin N)) (f a)) (lt_of_mem_steps hx)
    have h2 := val_wrap ((Function.Embedding.refl (Fin N)) (f a)) (lt_of_mem_steps hy)
    have := congrArg (fun z : Fin N × Bool => (z.1 : ℕ)) hxy
    simp only at this
    omega
  · rw [stripσ, stripW, stripPath] at hd
    obtain ⟨_, _, h⟩ := List.mem_map.mp hd
    exact Bool.noConfusion (congrArg Prod.snd h)

theorem stripNN_symm {u v : Fin N × Bool} (h : StripNN u v) : StripNN v u := by
  unfold StripNN Geometry.LineAdj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

theorem stripNN_of_mem_walkOps (f : Q → Fin N) (a b : Q)
    {S : List ((Fin N × Bool) × (Fin N × Bool))}
    (hS : ∀ e ∈ S, e ∈ LocalFrame.walkSwaps (stripσ f b) (stripW f a b)) {op : Op (Fin N × Bool)}
    (hop : op ∈ S.flatMap fun e => swapOps e.1 e.2) {u v : Fin N × Bool} {h : u ≠ v}
    (he : op = .cnot u v h) : StripNN u v := by
  obtain ⟨e, he', hop⟩ := List.mem_flatMap.mp hop
  have hNN : StripNN e.1 e.2 := LocalFrame.Walk.rel_of_mem
    (by rw [stripσ_eq]; exact walk_stripPath _ (f a) (f b)) (hS e he')
  unfold swapOps at hop
  split_ifs at hop
  · simp at hop
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    subst he
    rcases hop with h' | h' | h' <;> simp only [Op.cnot.injEq] at h' <;>
      obtain ⟨rfl, rfl⟩ := h'
    · exact hNN
    · exact stripNN_symm hNN
    · exact hNN

variable {Out : Type} (D : STower.Circuit Out) (f : D.Q → Fin N)

theorem mem_progOf {R : List (D.L × Op D.Q)} {hR : ∀ x ∈ R, x ∈ D.prog}
    {P : Type} [DecidableEq P] {σ : D.Q → P} {path : D.Q → D.Q → List P}
    {z : Lab D σ path × Op P} (hz : z ∈ progOf D σ path R hR) :
    ∃ x, ∃ hx : x ∈ D.prog, x ∈ R ∧ z ∈ blockD D σ path x hx := by
  induction R with
  | nil => simp [progOf] at hz
  | cons x R ih =>
    rw [progOf_cons, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ⟨x, _, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', h1, h2⟩ := ih hz
      exact ⟨x', hx', List.mem_cons_of_mem _ h1, h2⟩

/-- **Every two-qubit location of a circuit converted to two lines acts on nearest neighbours**
(Figure 15.3): the SWAP gates along the top line and the `CNOT` between the two lines. -/
theorem isNN_conv : ∀ z ∈ (conv D (stripσ f) (stripW f)).prog, ∀ u v h,
    z.2 = .cnot u v h → StripNN u v := by
  intro z hz u v huv hzu
  obtain ⟨x, hx, -, hzb⟩ := mem_progOf D hz
  have hm : (z.1.val.2.1, z.2) ∈ blockOps (stripσ f) (stripW f) x.2 := by
    rw [← map_flag_blockD D _ _ x hx]
    exact List.mem_map_of_mem (f := fun y : Lab D (stripσ f) (stripW f) × Op (Fin N × Bool) =>
      (y.1.val.2.1, y.2)) hzb
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => simp [blockOps, hzu] at hm
  | meas q => simp [blockOps, hzu] at hm
  | wait q => simp [blockOps, hzu] at hm
  | cnot a b hab =>
    simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, -, h⟩ | ⟨op, hop, -, h⟩ | ⟨-, h⟩ | ⟨op, hop, -, h⟩
    · rw [hzu] at h; cases h
    · exact stripNN_of_mem_walkOps f a b (fun e he => he) hop (h.trans hzu)
    · rw [hzu] at h
      have he : LocalFrame.walkEnd (stripσ f b) (stripW f a b) = (f a, true) := by
        rw [stripσ_eq]; exact walkEnd_stripPath _ (f a) (f b)
      rw [he] at h
      unfold cnotTo at h
      split_ifs at h with h'
      cases h
      exact Or.inl ⟨rfl, by simp [stripσ]⟩
    · exact stripNN_of_mem_walkOps f a b (fun e he => List.mem_reverse.mp he) hop (h.trans hzu)

end Strip

/-! ### The qubits of `FT(C)` on reused sites -/

section Gadgets

variable {Q L Lk : Type}

theorem supp_pOp {B : Type} {blk : Fin 3 → B} {hblk : Function.Injective blk} (p : PLoc)
    {z : B × Fin 7} (hz : z ∈ (pOp blk hblk p).supp) : ∃ c i, z = (blk c, i) := by
  rcases p with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · simp only [pOp, Op.supp, List.mem_singleton] at hz
    exact ⟨c, i, hz⟩
  · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨c, _, rfl⟩
    · exact ⟨c, _, rfl⟩
  · cases b
    · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, i, rfl⟩
      · exact ⟨j.succ, i, rfl⟩
    · simp only [pOp, Op.supp, List.mem_singleton] at hz
      exact ⟨j.succ, i, hz⟩

theorem supp_hOp {B : Type} {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} (g : HLoc) {z : B × Fin 7} (hz : z ∈ (hOp d blk hblk hd g).supp) :
    (∃ i, z = (d, i)) ∨ ∃ c i, z = (blk c, i) := by
  rcases g with p | ⟨b, i⟩
  · exact Or.inr (supp_pOp (hblk := hblk) p hz)
  · cases b
    · simp only [hOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨0, i, rfl⟩
    · simp only [hOp, Op.supp, List.mem_singleton] at hz
      exact Or.inr ⟨0, i, hz⟩

/-- The qubits of the gadget of a location: those of the data blocks of its qubits, and its
ancilla copies. -/
theorem supp_gadOp (l : L) (op : Op Q) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (gadOp l op g).supp) :
    (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := by
  have hidle : z ∈ (Op.wait (idle (Q := Q) (Lk := Lk) l)).supp →
      (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := fun h => by
    simp only [Op.supp, List.mem_singleton] at h
    exact Or.inr ⟨0, 0, h⟩
  cases op with
  | prep q =>
    rcases g with p | ⟨b, i⟩
    · obtain ⟨c, i, rfl⟩ := supp_pOp (hblk := prepBlk_injective q l) p hz
      fin_cases c
      · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
      · exact Or.inr ⟨1, i, rfl⟩
      · exact Or.inr ⟨2, i, rfl⟩
    · exact hidle hz
  | cnot a b h =>
    rcases g with p | ⟨bb, i⟩
    · exact hidle hz
    · cases bb
      · simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl ⟨a, by simp [Op.supp], i, rfl⟩
        · exact Or.inl ⟨b, by simp [Op.supp], i, rfl⟩
      · exact hidle hz
  | meas q =>
    rcases supp_hOp (hblk := gb_injective l) (hd := fun c h => by simp [gb] at h) g hz with
      ⟨i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
    · exact Or.inr ⟨c, i, rfl⟩
  | wait q =>
    rcases g with p | ⟨bb, i⟩
    · exact hidle hz
    · cases bb
      · simp only [gadOp, Op.supp, List.mem_singleton] at hz
        exact Or.inl ⟨q, by simp [Op.supp], i, hz⟩
      · exact hidle hz

theorem supp_ecOp (q : Q) (k : Lk) (h : Bool) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (ecOp q k h g).supp) : (∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (eb k h c, i) :=
  supp_hOp (hblk := eb_injective k h) (hd := fun c he => by simp [eb] at he) g hz

variable [DecidableEq Q] [DecidableEq L] (R : List (L × Op Q))

/-- The owner of a qubit of `FT(C)`: none for the data, the location for the ancillas of its
gadget, the link for the ancillas of its EC gadget. -/
def ownF : FQ R → Option (L ⊕ (L × Q))
  | (Sum.inl _, _) => none
  | (Sum.inr (Sum.inl (l, _)), _) => some (Sum.inl l)
  | (Sum.inr (Sum.inr (k, _, _)), _) => some (Sum.inr k.val)

/-- The tag of a location of `FT(C)`: its location for a gadget, its link for an EC gadget. -/
def tagS : Site R → L ⊕ (L × Q)
  | Sum.inl (k, _) => Sum.inr k.val
  | Sum.inr ⟨j, _⟩ => Sum.inl j

/-- The program of `FT(C)` (labels and qubits) as segments: the gadget of every location, then
the EC gadget of each of its qubits. -/
def segsOf : List ((L ⊕ (L × Q)) × List (Site R × List (FQ R))) :=
  R.flatMap fun x => (Sum.inl x.1, (gProg (gs R x.1) (gadOp x.1 x.2)).map
      fun y => (y.1, y.2.supp)) ::
    x.2.supp.map fun q => (Sum.inr (x.1, q),
      (if h : BitTower.IsLink (skel R) (x.1, q) then ecProg R ⟨(x.1, q), h⟩ else []).map
        fun y => (y.1, y.2.supp))

theorem flatMap_segsOf :
    (segsOf R).flatMap Prod.snd = (ftProg R).map fun y => (y.1, y.2.supp) := by
  simp only [segsOf, ftProg, blockProg, ecsOf, List.flatMap_assoc, List.map_flatMap,
    List.flatMap_cons, List.map_append, List.flatMap_map]

theorem nodup_segsOf (hR : (R.map Prod.fst).Nodup) : ((segsOf R).map Prod.fst).Nodup := by
  rw [segsOf, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · simp only [List.map_cons, List.map_map, List.nodup_cons, List.mem_map, Function.comp_apply,
      reduceCtorEq, and_false, exists_false, not_false_eq_true, true_and]
    exact x.2.supp_nodup.map fun q q' h => by simpa using h
  · refine (List.pairwise_map.mp hR).imp fun {x y} hne z hz hz' => hne ?_
    simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map,
      Function.comp_apply] at hz hz'
    rcases hz with rfl | ⟨q, -, rfl⟩ <;> rcases hz' with h | ⟨q', -, h⟩ <;>
      simp_all

theorem seg_segsOf : ∀ sg ∈ segsOf R, ∀ y ∈ sg.2,
    tagS R y.1 = sg.1 ∧ ∀ z ∈ y.2, ownF R z = none ∨ ownF R z = some sg.1 := by
  intro sg hsg y hy
  simp only [segsOf, List.mem_flatMap, List.mem_cons, List.mem_map] at hsg
  obtain ⟨x, -, rfl | ⟨q, hq, rfl⟩⟩ := hsg
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hw
    refine ⟨rfl, fun z hz => ?_⟩
    rcases supp_gadOp x.1 x.2 g hz with ⟨q, -, i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    split_ifs at hw with hl
    · rw [ecProg, List.mem_append] at hw
      rcases hw with hw | hw <;> obtain ⟨g, -, rfl⟩ := List.mem_map.mp hw <;>
        refine ⟨rfl, fun z hz => ?_⟩ <;>
        rcases supp_ecOp _ _ _ g hz with ⟨i, rfl⟩ | ⟨c, i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp at hw

/-- **The owned qubits of `FT(C)` act in runs.** -/
theorem ownOK_ftProg (hR : (R.map Prod.fst).Nodup) :
    OwnOK (ownF R) (tagS R) ∅ none ((ftProg R).map fun y => (y.1, y.2.supp)) := by
  rw [← flatMap_segsOf]
  exact ownOK_flatMap _ (nodup_segsOf R hR) (seg_segsOf R) ∅ none fun _ _ h => h

/-- The region of a qubit of `FT(C)`: the data qubit whose site block holds it (the host of a
gadget for its ancillas, the qubit of a link for the ancillas of its EC gadget). -/
def regionF (host : L → Q) : FQ R → Q
  | (Sum.inl q, _) => q
  | (Sum.inr (Sum.inl (l, _)), _) => host l
  | (Sum.inr (Sum.inr (k, _, _)), _) => k.val.2

/-- The offset of a qubit of `FT(C)` in the 70 sites of its region: 7 data sites, 21 sites for
the three ancilla copies of a gadget, 42 for the six ancilla copies of an EC gadget. -/
def offF : FQ R → ℕ
  | (Sum.inl _, i) => i
  | (Sum.inr (Sum.inl (_, c)), i) => 7 + 7 * c + i
  | (Sum.inr (Sum.inr (_, h, c)), i) => 28 + 21 * (if h then 1 else 0) + 7 * c + i

theorem offF_lt (z : FQ R) : offF R z < 70 := by
  obtain ⟨b, i⟩ := z
  have hi := i.isLt
  rcases b with q | ⟨l, c⟩ | ⟨k, h, c⟩
  · simp only [offF]; omega
  · have := c.isLt; simp only [offF]; omega
  · have := c.isLt; cases h <;> simp [offF] <;> omega

/-- The qubits of a location of `FT(C)` lie in the regions of the qubits of one location of `C`,
if the host of every location is one of its qubits. -/
theorem region_ftProg {host : L → Q} (hhost : ∀ x ∈ R, host x.1 ∈ x.2.supp)
    {x : Site R × Op (FQ R)} (hx : x ∈ ftProg R) :
    ∃ y ∈ R, ∀ w ∈ x.2.supp, regionF R host w ∈ y.2.supp := by
  obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [blockProg, List.mem_append] at hxy
  rcases hxy with hxy | hxy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hxy
    rcases supp_gadOp y.1 y.2 g hw with ⟨q, hq, i, rfl⟩ | ⟨c, i, rfl⟩
    · exact hq
    · exact hhost y hy
  · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hxy
    split_ifs at hxq with hl
    · rw [ecProg, List.mem_append] at hxq
      rcases hxq with hxq | hxq <;> obtain ⟨g, -, rfl⟩ := List.mem_map.mp hxq <;>
        rcases supp_ecOp _ _ _ g hw with ⟨i, rfl⟩ | ⟨c, i, rfl⟩ <;> exact hq
    · simp at hxq

/-- **Distinct qubits on one site have distinct owners**, for the slots `70 pos + offset` with
an injective `pos`. -/
theorem slot_ownOK {host : L → Q} {pos : Q → ℕ} (hpos : Function.Injective pos) {z z' : FQ R}
    (hne : z ≠ z')
    (h : 70 * pos (regionF R host z) + offF R z = 70 * pos (regionF R host z') + offF R z') :
    ∃ ω ω', ownF R z = some ω ∧ ownF R z' = some ω' ∧ ω ≠ ω' := by
  obtain ⟨b, i⟩ := z
  obtain ⟨b', i'⟩ := z'
  have hi := i.isLt
  have hi' := i'.isLt
  rcases b with q | ⟨l, c⟩ | ⟨k, hh, c⟩ <;> rcases b' with q' | ⟨l', c'⟩ | ⟨k', hh', c'⟩
  all_goals simp only [regionF, offF] at h
  · have h1 : pos q = pos q' := by omega
    have h2 : (i : ℕ) = i' := by omega
    exact absurd (by rw [hpos h1, Fin.ext h2]) hne
  all_goals try (have := c.isLt)
  all_goals try (have := c'.isLt)
  all_goals try (cases hh)
  all_goals try (cases hh')
  all_goals try (simp only [Bool.false_eq_true, ↓reduceIte] at h)
  all_goals try (exfalso; omega)
  · have h2 : (c : ℕ) = c' := by omega
    have h3 : (i : ℕ) = i' := by omega
    refine ⟨_, _, rfl, rfl, fun e => hne ?_⟩
    simp only [Sum.inl.injEq] at e
    rw [e, Fin.ext h2, Fin.ext h3]
  all_goals
    have h2 : (c : ℕ) = c' := by omega
    have h3 : (i : ℕ) = i' := by omega
    refine ⟨_, _, rfl, rfl, fun e => hne ?_⟩
    simp only [Sum.inr.injEq] at e
    rw [Subtype.ext e, Fin.ext h2, Fin.ext h3]

end Gadgets

/-! ### One level of the local tower -/

section Level

variable {Q L : Type} {N : ℕ}

/-- **Range at most `r`**: the qubits of every location are within `r` of each other. -/
def RangeOK (pos : Q → Fin N) (R : List (L × Op Q)) (r : ℕ) : Prop :=
  ∀ x ∈ R, ∀ u ∈ x.2.supp, ∀ v ∈ x.2.supp, (pos u : ℕ) - pos v + (pos v - pos u) ≤ r

theorem exists_mem_supp (op : Op Q) : ∃ q, q ∈ op.supp := by
  cases op <;> exact ⟨_, List.mem_cons_self⟩

theorem mem_fixP_supp [DecidableEq Q] {T : Finset Q} {R : List (L × Op Q)} {x : L × Op Q}
    (hx : x ∈ fixP T R) : ∃ x' ∈ R, x'.2.supp = x.2.supp := by
  have h : (x.1, x.2.supp) ∈ R.map fun y => (y.1, y.2.supp) := by
    rw [← map_supp_fixP T R]
    exact List.mem_map_of_mem hx
  obtain ⟨x', hx', he⟩ := List.mem_map.mp h
  exact ⟨x', hx', congrArg Prod.snd he⟩

variable {Out : Type}

theorem exists_host (D : STower.Circuit Out) (l : D.L) :
    ∃ q, ∃ x ∈ D.prog, x.1 = l ∧ q ∈ x.2.supp := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨q, hq⟩ := exists_mem_supp x.2
  exact ⟨q, x, hx, rfl, hq⟩

/-- **The host of a location**: one of its qubits, whose region of sites holds the ancillas of its
gadget. -/
noncomputable def host (D : STower.Circuit Out) (l : D.L) : D.Q :=
  Classical.choose (exists_host D l)

theorem host_mem (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    host D x.1 ∈ x.2.supp := by
  obtain ⟨x', hx', he, hq⟩ := Classical.choose_spec (exists_host D x.1)
  rwa [List.inj_on_of_nodup_map D.nodup hx' hx he] at hq

/-- `FT(C')` with its waits on unprepared qubits prepared: the circuit placed on reused sites. -/
noncomputable abbrev ftY (C : STower.Circuit Out) : STower.Circuit Out :=
  (sft C.fixC).fixC

/-- **The site of a qubit of `FT(C')`**: the offset `offF` in the block of 70 sites of its region
(`regionF`), the block of a qubit `q` of `C` starting at `70 * pos q`. -/
noncomputable def slot (C : STower.Circuit Out) (pos : C.Q → Fin N) (z : (ftY C).Q) :
    Fin (70 * N) :=
  ⟨70 * pos (regionF C.fixC.prog (host C.fixC) z) + offF C.fixC.prog z, by
    have h1 := (pos (regionF C.fixC.prog (host C.fixC) z)).isLt
    have h2 := offF_lt C.fixC.prog z
    omega⟩

/-- **The next level**: `FT(C')` on reused sites, converted to two lines (Figure 15.3). -/
noncomputable abbrev nextC (C : STower.Circuit Out) (pos : C.Q → Fin N) : STower.Circuit Out :=
  conv (ftY C) (stripσ (slot C pos)) (stripW (slot C pos))

variable (C : STower.Circuit Out) (pos : C.Q → Fin N)

theorem prepFirstS_ftY (hC : PrepFirstH C.gates ∅ C.prog) : PrepFirstS ∅ (ftY C).prog :=
  CSSTower.prepFirstS_fixC (sft C.fixC).toHCircuit.toCircuit
    (prepFirst_ftProg (CSSTower.prepFirstS_fixC C.toHCircuit.toCircuit hC.prepFirst))

/-- **Every location of `FT(C')` acts on the occupants of its sites**, from the empty occupancy. -/
theorem occOK_ftY (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) :
    OccOK (stripσ (slot C pos)) (fun _ => none) (ftY C).prog := by
  refine occOK_none (own := ownF C.fixC.prog) (tag := tagS C.fixC.prog) (fun z z' hne h => ?_)
    (prepFirstS_ftY C hC) ?_
  · have h' := congrArg (fun u : Fin (70 * N) × Bool => (u.1 : ℕ)) h
    exact slot_ownOK C.fixC.prog (pos := fun q => (pos q : ℕ))
      (fun _ _ e => hpos (Fin.ext e)) hne h'
  · change OwnOK _ _ ∅ none ((fixP ∅ (ftProg C.fixC.prog)).map fun y => (y.1, y.2.supp))
    rw [map_supp_fixP]
    exact ownOK_ftProg C.fixC.prog C.fixC.nodup

/-- **The range of `FT(C')` on reused sites**: at most `70 r + 69` if `C` has range `r`. -/
theorem rangeOK_ftY {r : ℕ} (hr : RangeOK pos C.prog r) :
    RangeOK (slot C pos) (ftY C).prog (70 * r + 69) := by
  intro x hx u hu v hv
  obtain ⟨x', hx', hs⟩ := mem_fixP_supp hx
  have hu' : u ∈ x'.2.supp := by rw [hs]; exact hu
  have hv' : v ∈ x'.2.supp := by rw [hs]; exact hv
  obtain ⟨y, hy, hreg⟩ := region_ftProg C.fixC.prog (fun x hx => host_mem C.fixC hx) hx'
  obtain ⟨y', hy', hs'⟩ := mem_fixP_supp hy
  have h := hr y' hy' _ (hs' ▸ hreg u hu') _ (hs' ▸ hreg v hv')
  have h1 := offF_lt C.fixC.prog u
  have h2 := offF_lt C.fixC.prog v
  have key : ∀ a b oa ob : ℕ, oa < 70 → ob < 70 → a - b + (b - a) ≤ r →
      (70 * a + oa) - (70 * b + ob) + ((70 * b + ob) - (70 * a + oa)) ≤ 70 * r + 69 := by
    intros; omega
  exact key _ _ _ _ h1 h2 h

/-- The size of the blocks of a converted level: `7 m + 1` with walks of length `m ≤ 70 r + 70`. -/
abbrev blockA (r : ℕ) : ℕ :=
  7 * (70 * r + 70) + 1

theorem length_blockOps_ftY {r : ℕ} (hr : RangeOK pos C.prog r) :
    ∀ x ∈ (ftY C).prog, (blockOps (stripσ (slot C pos)) (stripW (slot C pos)) x.2).length ≤
      blockA r := by
  intro x hx
  refine length_blockOps_le _ _ _ fun a b hab hxe => ?_
  rw [length_stripW]
  have := rangeOK_ftY C pos hr x hx a (by simp [hxe, Op.supp]) b (by simp [hxe, Op.supp])
  omega

/-- **Every converted level has range at most `2`** on the numbering `stripPos` of the sites. -/
theorem rangeOK_conv_strip {M : ℕ} (D : STower.Circuit Out) (f : D.Q → Fin M) :
    RangeOK (stripPos M) (conv D (stripσ f) (stripW f)).prog 2 := by
  intro x hx u hu v hv
  rcases e : x.2 with q | ⟨a, b, hab⟩ | q | q
  all_goals rw [e] at hu hv
  · simp only [Op.supp, List.mem_singleton] at hu hv
    subst hu hv; omega
  · have hNN := isNN_conv D f x hx a b hab e
    have h1 := hNN.dist_le
    have h2 := (stripNN_symm hNN).dist_le
    change stripIdx u - stripIdx v + (stripIdx v - stripIdx u) ≤ 2
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  · simp only [Op.supp, List.mem_singleton] at hu hv
    subst hu hv; omega
  · simp only [Op.supp, List.mem_singleton] at hu hv
    subst hu hv; omega

variable [Fintype Out] [DecidableEq Out]

/-- A location refinement into `D'` (`D` with its waits on unprepared qubits prepared) is one
into `D`: they have the same Born rule (`Circuit.bornLaw_fixC`). -/
noncomputable def refineFix {LocM : Type} [Fintype LocM] [DecidableEq LocM]
    {M : NoisyCircuit LocM Out} (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    (F : LocationRefinement M (snoisy D.fixC)) : LocationRefinement M (snoisy D) where
  parent := F.parent
  sim {Φ} r := by
    obtain ⟨r', hr'⟩ := F.sim r
    refine ⟨⟨r'.val, r'.property⟩, ?_⟩
    change D.bornLaw r'.val = M.out r
    rw [← Circuit.bornLaw_fixC D hD r'.val]
    exact hr'

/-- **The location refinement of the next level** by `FT(C')`: the conversion refinement
(`refinement`), moved from `FT(C')` with its waits prepared to `FT(C')`. -/
noncomputable def levelRef (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) :
    LocationRefinement (snoisy (nextC C pos)) (snoisy (sft C.fixC)) :=
  refineFix (sft C.fixC) (prepFirstH_sft_fixC C hC)
    (refinement (ftY C) _ _ (safeWalks_strip (slot C pos)) _ (wf_none _)
      (occOK_ftY C pos hpos hC))

theorem fiber_refineFix {LocM : Type} [Fintype LocM] [DecidableEq LocM]
    {M : NoisyCircuit LocM Out} (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    (F : LocationRefinement M (snoisy D.fixC)) (L : D.L) :
    (refineFix D hD F).fiber L = F.fiber L := rfl

theorem card_fiber_levelRef_le (hpos : Function.Injective pos)
    (hC : PrepFirstH C.gates ∅ C.prog) {r : ℕ} (hr : RangeOK pos C.prog r) (L : (sft C.fixC).L) :
    #((levelRef C pos hpos hC).fiber L) ≤ blockA r := by
  unfold levelRef
  rw [fiber_refineFix]
  exact card_fiber_refinement_le (ftY C) _ _ (safeWalks_strip (slot C pos)) _ (wf_none _)
    (occOK_ftY C pos hpos hC) (length_blockOps_ftY C pos hr) L

omit [Fintype Out] [DecidableEq Out] in
theorem prepFirstH_nextC (hC : PrepFirstH C.gates ∅ C.prog) :
    PrepFirstH (nextC C pos).gates ∅ (nextC C pos).prog :=
  prepFirstH_conv (ftY C) _ _ (safeWalks_strip (slot C pos))
    (prepFirstH_of_prepFirstS (prepFirstS_ftY C hC))

end Level

/-! ### The local tower -/

section Tower

variable {Out : Type}

/-- A Clifford circuit with its qubits on distinct sites `Fin N` of a line, acting on prepared
qubits (Hadamard and phase gates included). -/
structure QPlaced (Out : Type) where
  /-- The circuit. -/
  C : STower.Circuit Out
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a qubit. -/
  pos : C.Q → Fin N
  /-- Distinct qubits have distinct sites. -/
  inj : Function.Injective pos
  /-- The circuit acts on prepared qubits. -/
  prep : PrepFirstH C.gates ∅ C.prog

/-- **One level of the local tower**: `FT(C')` on reused sites (`slot`), converted to two lines
(`nextC`); its qubits are the sites of the two lines, numbered by `stripPos`. -/
noncomputable def QPlaced.step (X : QPlaced Out) : QPlaced Out where
  C := nextC X.C X.pos
  N := 2 * (70 * X.N)
  pos := stripPos (70 * X.N)
  inj := (stripPos (70 * X.N)).injective
  prep := prepFirstH_nextC X.C X.pos X.prep

/-- **The local quantum tower** (Gottesman, Sections 15.2.2 and 15.2.3): the placed logical
circuit at level `0`, and at level `k + 1` the conversion to two lines of `FT` of the level
`k`. -/
noncomputable def qtower (X : QPlaced Out) : ℕ → QPlaced Out
  | 0 => X
  | k + 1 => (qtower X k).step

theorem qtower_succ_C (X : QPlaced Out) (k : ℕ) :
    (qtower X (k + 1)).C = nextC (qtower X k).C (qtower X k).pos := rfl

/-- **Every level `k ≥ 1` has range at most `2`**, every level at most `max r₀ 2`. -/
theorem rangeOK_qtower (X : QPlaced Out) {r₀ : ℕ} (h0 : RangeOK X.pos X.C.prog r₀) (k : ℕ) :
    RangeOK (qtower X k).pos (qtower X k).C.prog (max r₀ 2) := by
  cases k with
  | zero => exact fun x hx u hu v hv => (h0 x hx u hu v hv).trans (le_max_left _ _)
  | succ k =>
    exact fun x hx u hu v hv => (rangeOK_conv_strip (ftY (qtower X k).C)
      (slot (qtower X k).C (qtower X k).pos) x hx u hu v hv).trans (le_max_right _ _)

/-- **Every two-qubit location of every level `k ≥ 1` acts on nearest neighbours of two lines**
(and of the square lattice, `StripNN.gridAdj`). -/
theorem isNN_qtower (X : QPlaced Out) (k : ℕ) :
    ∀ x ∈ (qtower X (k + 1)).C.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := 70 * (qtower X k).N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out]

/-- The location refinement of the level `k + 1` by `FT` of the level `k`. -/
noncomputable def qRef (X : QPlaced Out) (k : ℕ) :
    LocationRefinement (snoisy (qtower X (k + 1)).C) (snoisy (sft (qtower X k).C.fixC)) :=
  levelRef (qtower X k).C (qtower X k).pos (qtower X k).inj (qtower X k).prep

theorem card_fiber_qRef_le (X : QPlaced Out) {r₀ : ℕ} (h0 : RangeOK X.pos X.C.prog r₀) (k : ℕ)
    (L : (sft (qtower X k).C.fixC).L) : #((qRef X k).fiber L) ≤ blockA (max r₀ 2) :=
  card_fiber_levelRef_le _ _ _ _ (rangeOK_qtower X h0 k) L

/-- The threshold constant of the local tower: `C(810, 2) A²` with `A = blockA (max r₀ 2)`. -/
noncomputable abbrev localConst (r₀ : ℕ) : ℝ :=
  ((810 : ℕ).choose 2 : ℝ) * (blockA (max r₀ 2) : ℝ) ^ 2

theorem localConst_pos (r₀ : ℕ) : 0 < localConst r₀ := by
  unfold localConst
  have : 0 < (810 : ℕ).choose 2 := Nat.choose_pos (by norm_num)
  positivity

variable {I : Type} [Fintype I]

/-- **The local quantum threshold theorem, unconditionally** (Gottesman, Sections 15.2.2 and
15.2.3, for Clifford circuits, the Steane code and the Born rule). Let `X` be a Clifford circuit
(preparations, `CNOT`s, `H`, `S`, `S†`, waits, measurements) acting on prepared qubits, placed on
distinct sites of a line with range at most `r₀`, and `p ≤ p_loc = 1 / (C(810, 2) A²)`, with
`A = 7 (70 max r₀ 2 + 70) + 1`. Under every adversarial local stochastic Pauli noise of rate at
most `p` on the level `l` of the local tower — whose every level `k ≥ 1` has its `CNOT`s on
nearest neighbours of two lines (`isNN_qtower`) — the Born-rule outcome distribution is within
`T p_loc (p / p_loc)^(2^l)` of the ideal one of `X` (`T` locations). No level reduction is
assumed: they are `levelReductionS` refined by the conversion. -/
theorem qtower_statDist_le (X : QPlaced Out) {r₀ : ℕ} (h0 : RangeOK X.pos X.C.prog r₀) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    (ν : AdvNoise (snoisy (qtower X l).C) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (snoisy X.C).ideal ≤ Fintype.card X.C.L *
      (thresholdRate (localConst r₀) 1 * (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  have h := tvDist_le_thresholdRate_pow (Loc := fun k => (qtower X k).C.L)
    (fun k => snoisy (qtower X k).C) (localConst_pos r₀) one_ne_zero hp0 hp
    (fun k q hq _ => ((levelReductionS (qtower X k).C (qtower X k).prep).refine
      (qRef X k)).levelReduces fun L => ?_) l ν hν
  · simp only [Nat.reduceAdd] at h
    exact h
  · calc ((levelReductionS (qtower X k).C (qtower X k).prep).refine (qRef X k)).enumerator L q
        ≤ (levelReductionS (qtower X k).C (qtower X k).prep).enumerator L
          (blockA (max r₀ 2) * q) :=
          LocationRefinement.enumerator_refine_le _ (qRef X k) (card_fiber_qRef_le X h0 k) hq L
      _ ≤ (810 : ℕ).choose (1 + 1) * (blockA (max r₀ 2) * q) ^ (1 + 1) :=
          (levelReductionS (qtower X k).C (qtower X k).prep).enumerator_le_choose_mul
            (E := (wir (qtower X k).C.fixC.nodup).exRec (Le := Bool × HLoc)
              (Lg := fun _ => HLoc) L fun _ => false) subset_rfl
            (card_exRec_le (qtower X k).C.fixC.toHCircuit.toCircuit L _) (by positivity)
      _ = localConst r₀ * q ^ (1 + 1) := by unfold localConst; ring

/-- **The local threshold `p_loc`**: every rate `p < 1 / (C(810, 2) A²)` is tolerated by the local
tower. -/
theorem qtower_toleratesRate (X : QPlaced Out) {r₀ : ℕ} (h0 : RangeOK X.pos X.C.prog r₀) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < thresholdRate (localConst r₀) 1) :
    ToleratesRate (Loc := fun k => (qtower X k).C.L) I (fun k => snoisy (qtower X k).C) p := by
  have hθ := thresholdRate_pos (t := 1) (localConst_pos r₀)
  intro ε hε
  have hq : p / thresholdRate (localConst r₀) 1 < 1 := (div_lt_one hθ).mpr hp
  have hq0 : 0 ≤ p / thresholdRate (localConst r₀) 1 := div_nonneg hp0 hθ.le
  have hT : (0 : ℝ) ≤ Fintype.card X.C.L * thresholdRate (localConst r₀) 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity :
    (0 : ℝ) < Fintype.card X.C.L * thresholdRate (localConst r₀) 1 + 1)) hq
  refine ⟨n, fun l hl ν hν => (qtower_statDist_le X h0 hp0 hp.le l ν hν).trans ?_⟩
  have h1 : (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l) ≤
      (p / thresholdRate (localConst r₀) 1) ^ n :=
    pow_le_pow_of_le_one hq0 hq.le ((Nat.lt_two_pow_self).le.trans' hl |>.trans le_rfl)
  calc (Fintype.card X.C.L : ℝ) * (thresholdRate (localConst r₀) 1 *
        (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l))
      = (Fintype.card X.C.L * thresholdRate (localConst r₀) 1) *
        (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l) := by ring
    _ ≤ (Fintype.card X.C.L * thresholdRate (localConst r₀) 1 + 1) *
        (ε / (Fintype.card X.C.L * thresholdRate (localConst r₀) 1 + 1)) := by
      gcongr
      · linarith
      · exact h1.trans hn.le
    _ = ε := by field_simp

/-- `p_loc = 1 / 708971684445` for a logical circuit of range at most `2`
(`C(810, 2) = 327645`, `A = 1471`). -/
theorem thresholdRate_localConst_two :
    thresholdRate (localConst 2) 1 = 1 / 708971684445 := by
  rw [thresholdRate]
  norm_num [localConst, blockA, Nat.choose_two_right]

end Tower

/-! ### Any Clifford circuit: the logical level on two lines -/

section Localize

variable {Q P : Type}

/-- The occupancy of the sites of an injective placement: each site holds the qubit on it. -/
noncomputable def occInj (σ : Q → P) (p : P) : Option Q := by
  classical
  exact if h : ∃ q, σ q = p then some h.choose else none

theorem occInj_apply {σ : Q → P} (hσ : Function.Injective σ) (q : Q) :
    occInj σ (σ q) = some q := by
  have h : ∃ q', σ q' = σ q := ⟨q, rfl⟩
  simp only [occInj, dite_eq_left h, Option.some.injEq]
  exact hσ h.choose_spec

theorem wf_occInj (σ : Q → P) : WF σ (occInj σ) := by
  intro p q h
  simp only [occInj] at h
  split_ifs at h with hp
  cases h
  exact hp.choose_spec

/-- **An injective placement acts on occupants**: every site always holds the qubit on it. -/
theorem occOK_inj [DecidableEq P] {σ : Q → P} (hσ : Function.Injective σ) {L : Type} :
    ∀ (R : List (L × Op Q)) (o : P → Option Q), (∀ q, o (σ q) = some q) → OccOK σ o R
  | [], _, _ => trivial
  | ⟨l, op⟩ :: R, o, h => by
    have hnext : ∀ q, nextOcc σ o op (σ q) = some q := by
      intro q
      cases op with
      | prep q' =>
        simp only [nextOcc]
        by_cases e : q = q'
        · subst e; simp
        · rw [Function.update_of_ne (fun h' => e (hσ h'))]
          exact h q
      | _ => exact h q
    refine ⟨?_, occOK_inj hσ R _ hnext⟩
    cases op with
    | prep q => trivial
    | cnot a b _ => exact ⟨h a, h b⟩
    | meas q => exact h q
    | wait q => exact h q

variable {Out : Type} {N : ℕ}

theorem stripσ_injective {f : Q → Fin N} (hf : Function.Injective f) :
    Function.Injective (stripσ f) :=
  fun _ _ h => hf (congrArg Prod.fst h)

/-- **A Clifford circuit laid out on two lines** as the logical level of the local tower: the
qubit `q` on the site `pos q` of the bottom line, the walks of its `CNOT`s on the top line. -/
noncomputable def localized (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hC : PrepFirstH C.gates ∅ C.prog) : QPlaced Out where
  C := conv C (stripσ pos) (stripW pos)
  N := 2 * N
  pos := stripPos N
  inj := (stripPos N).injective
  prep := prepFirstH_conv C _ _ (safeWalks_strip pos) hC

variable [Fintype Out] [DecidableEq Out]

/-- **The layout on two lines keeps the ideal outcome distribution.** -/
theorem localized_ideal (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) :
    (snoisy (localized C pos hC).C).ideal = (snoisy C).ideal :=
  snoisy_conv_ideal C _ _ (safeWalks_strip pos) _ (wf_occInj _)
    (occOK_inj (stripσ_injective hpos) _ _ (occInj_apply (stripσ_injective hpos)))

variable {I : Type} [Fintype I]

/-- **The local threshold for every Clifford circuit** (Gottesman, Sections 15.2.2 and 15.2.3):
lay the circuit `C` (acting on prepared qubits, Hadamard and phase gates included) out on two
lines, its qubits anywhere on the line (`pos` injective), and build the local tower on it. Every
rate `p < p_loc = 1 / 708971684445 = 1 / (C(810, 2) · 1471²)` is tolerated: for every `ε > 0`,
all high enough levels, under every adversarial local stochastic Pauli noise of rate at most
`p`, have a Born-rule outcome distribution within `ε` of the ideal one of `C`. Every `CNOT` of
every level acts on nearest neighbours of two lines (`isNN_qtower`, and `isNN_conv` for the
logical level). -/
theorem localize_toleratesRate (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / 708971684445) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (snoisy (qtower (localized C pos hC) l).C) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (snoisy C).ideal ≤ ε := by
  have h := qtower_toleratesRate (I := I) (localized C pos hC)
    (rangeOK_conv_strip C pos) hp0 (by rwa [thresholdRate_localConst_two])
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl ν hν
  rwa [show (snoisy (qtower (localized C pos hC) 0).C).ideal = (snoisy C).ideal from
    localized_ideal C pos hpos hC] at this

/-- **The explicit bound**: on the level `l` of the local tower of `C`, under noise of rate
`p ≤ p_loc`, the Born-rule outcome distribution is within `T p_loc (p / p_loc)^(2^l)` of the ideal
one of `C`, where `T` is the number of locations of `C` laid out on two lines. -/
theorem localize_statDist_le (C : STower.Circuit Out) (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 708971684445) (l : ℕ)
    (ν : AdvNoise (snoisy (qtower (localized C pos hC) l).C) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (snoisy C).ideal ≤ Fintype.card (localized C pos hC).C.L *
      (1 / 708971684445 * (p / (1 / 708971684445)) ^ (2 ^ l)) := by
  have h := qtower_statDist_le (localized C pos hC) (rangeOK_conv_strip C pos) hp0
    (by rwa [thresholdRate_localConst_two]) l ν hν
  rw [thresholdRate_localConst_two] at h
  rwa [show (snoisy (localized C pos hC).C).ideal = (snoisy C).ideal from
    localized_ideal C pos hpos hC] at h

end Localize

/-! ### A concrete circuit (non-vacuity) -/

/-- **The phase circuit under the local tower** (non-vacuity): `S² H |0⟩ = |−⟩` measured in the
`X` basis, laid out on two lines, outputs `1` with probability tending to `1` at the rate
`10⁻¹²`, on circuits whose every `CNOT` acts on nearest neighbours of two lines. -/
theorem phaseMinus_localize :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (snoisy (qtower (localized phaseMinus id prepFirstH_phaseMinus) l).C) Unit,
        (∀ L, ν.rate L ≤ 1 / 10 ^ 12) →
        totalVariationDistance ν.out (fun b : Bool => if b then (1 : ℝ) else 0) ≤ ε := by
  have h := localize_toleratesRate (I := Unit) phaseMinus id Function.injective_id
    prepFirstH_phaseMinus (p := 1 / 10 ^ 12) (by norm_num) (by norm_num)
  rwa [phaseMinus_ideal] at h

end QLocal
