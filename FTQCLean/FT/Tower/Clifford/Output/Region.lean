/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.InjectTower
import FTQCLean.FT.Tower.Clifford.Output.Decoder

/-!
# Disjoint regions of the outputs of a circuit

The noise theorem `DecodingNoise.isNearLS_of_region` needs, for every output, a set of locations
that contains the faults which can disturb this output, such that the sets of different outputs are
disjoint. This file defines such regions and proves that one level of the Steane simulation with
decoded outputs keeps them.

## Main statements

* `STower.Closed`: a set of locations that is closed towards the future.
* `STower.OutRegions`: disjoint closed regions of the outputs, each with a wait as the last location
  of its output, and with no other location on that qubit in another region.
* `STower.OutRegions.dft`: the regions of `FT(C)` with decoded outputs.
* `STower.Closed.exRec_subset`: the extended rectangle of a location of a closed region is in the
  region of the next level.
* `STower.Circuit.outVal_fixC`: turning the waits on unprepared qubits into preparations does not
  change the output.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5. The source does not write out the regions.
-/

open Finset
namespace STower
open CSSTower HTower MInj

section Closed
variable {Q L : Type}

/-- Two operations act on a common qubit. -/
def Touch (a b : Op Q) : Prop := ∃ z, z ∈ a.supp ∧ z ∈ b.supp

/-- **A region of a program that is closed towards the future**: a location that comes after a
location of `S` and shares a qubit with it is in `S`. -/
def Closed (P : List (L × Op Q)) (S : Set L) : Prop :=
  P.Pairwise fun x y => x.1 ∈ S → Touch x.2 y.2 → y.1 ∈ S

variable [DecidableEq L]

theorem pairwise_lpos : ∀ {P : List (L × Op Q)}, (P.map Prod.fst).Nodup →
    P.Pairwise fun x y => BitTower.lpos (skel P) x.1 < BitTower.lpos (skel P) y.1
  | [], _ => List.Pairwise.nil
  | x :: P, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hne : ∀ y ∈ P, x.1 ≠ y.1 := fun y hy he => h.1 (he ▸ List.mem_map_of_mem hy)
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, (pairwise_lpos h.2).imp_of_mem ?_⟩
    · simp [skel_cons, BitTower.lpos, hne y hy]
    · intro a b ha hb hab
      simpa [skel_cons, BitTower.lpos, hne a ha, hne b hb] using hab

/-- A closed region, by the positions of the locations. -/
theorem Closed.of_lt {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {S : Set L}
    (h : Closed P S) {x y : L × Op Q} (hx : x ∈ P) (hy : y ∈ P)
    (hlt : BitTower.lpos (skel P) x.1 < BitTower.lpos (skel P) y.1) (hS : x.1 ∈ S)
    (ht : Touch x.2 y.2) : y.1 ∈ S := by
  have h1 := h.and (pairwise_lpos hP)
  have h2 : ∀ a ∈ P, ∀ b ∈ P,
      (BitTower.lpos (skel P) a.1 < BitTower.lpos (skel P) b.1 → a.1 ∈ S → Touch a.2 b.2 →
        b.1 ∈ S) ∧ (BitTower.lpos (skel P) b.1 < BitTower.lpos (skel P) a.1 → b.1 ∈ S →
          Touch b.2 a.2 → a.1 ∈ S) := by
    intro a ha b hb
    let R : L × Op Q → L × Op Q → Prop := fun a b =>
      (BitTower.lpos (skel P) a.1 < BitTower.lpos (skel P) b.1 → a.1 ∈ S → Touch a.2 b.2 →
        b.1 ∈ S) ∧ (BitTower.lpos (skel P) b.1 < BitTower.lpos (skel P) a.1 → b.1 ∈ S →
          Touch b.2 a.2 → a.1 ∈ S)
    have hs : Std.Symm R := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
    exact List.Pairwise.forall_of_forall (R := R)
      (fun a _ => ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩)
      (h1.imp fun h => ⟨fun _ => h.1, fun h' => absurd h' (lt_asymm h.2)⟩) ha hb
  exact (h2 x hx y hy).1 hlt hS ht

theorem mem_outs_skel {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {x : L × Op Q}
    (hx : x ∈ P) {q : Q} (hq : q ∈ x.2.supp) : q ∈ BitTower.outs (skel P) x.1 := by
  induction P with
  | nil => simp at hx
  | cons y P ih =>
    rw [List.map_cons, List.nodup_cons] at hP
    rcases List.mem_cons.1 hx with rfl | hx
    · simpa [skel_cons, BitTower.outs, Op.toBit_supp] using hq
    · have hne : y.1 ≠ x.1 := fun he => hP.1 (he ▸ List.mem_map_of_mem hx)
      simpa [skel_cons, BitTower.outs, hne] using ih hP.2 hx

theorem exists_of_mem_outs_skel {P : List (L × Op Q)} {l : L} {q : Q}
    (h : q ∈ BitTower.outs (skel P) l) : ∃ op, (l, op) ∈ P ∧ q ∈ op.supp := by
  obtain ⟨ins, h1, h2⟩ := BitTower.exists_of_mem_outs h
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h1
  cases he
  exact ⟨x.2, hx, by rw [← Op.toBit_supp]; exact h2⟩

variable [DecidableEq Q]

/-- The consumer of a link acts on the qubit of the link. -/
theorem cons_mem {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (k : Lnk P) :
    ∃ op, (k.cons, op) ∈ P ∧ k.val.2 ∈ op.supp :=
  exists_of_mem_outs_skel (BitTower.mem_outs_of_nextUse
    (by simpa [skel, List.map_map, Function.comp_def] using hP) k.nextUse_eq)

variable (P : List (L × Op Q)) in
/-- **The region of `FT(C)` of a region of `C`**: the gadgets of its locations, and the EC gadgets
in front of them. -/
def liftS (S : Set L) : Set (Site P) :=
  {s | match s with
    | Sum.inl (k, _) => k.cons ∈ S
    | Sum.inr ⟨l, _⟩ => l ∈ S}

theorem mem_ecsOf {P : List (L × Op Q)} {l : L} {qs : List Q} {y : Site P × Op (FQ P)}
    (hy : y ∈ ecsOf P l qs) : ∃ (k : Lnk P) (h : Bool) (g : HLoc), k.val.1 = l ∧ k.val.2 ∈ qs ∧
      y = (es P k h g, ecOp k.val.2 k h g) := by
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · rw [dite_eq_left hl] at hy
    rcases List.mem_append.mp hy with hy | hy <;>
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨⟨(l, q), hl⟩, _, g, rfl, hq, rfl⟩
  · rw [dite_eq_right hl] at hy
    exact absurd hy List.not_mem_nil

/-- The locations of the block of `x`: its gadget and the EC gadgets of its outgoing links. -/
theorem mem_blockProg {P : List (L × Op Q)} {x : L × Op Q} {y : Site P × Op (FQ P)}
    (hy : y ∈ blockProg P x) :
    (∃ g, y = (gs P x.1 g, gadOp x.1 x.2 g)) ∨
      ∃ (k : Lnk P) (h : Bool) (g : HLoc), k.val.1 = x.1 ∧ k.val.2 ∈ x.2.supp ∧
        y = (es P k h g, ecOp k.val.2 k h g) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    exact Or.inl ⟨g, rfl⟩
  · exact Or.inr (mem_ecsOf hy)

/-- **The region of `FT(C)` of a closed region is closed.** -/
theorem Closed.liftS {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {S : Set L}
    (h : Closed P S) : Closed (P.flatMap (blockProg P)) (liftS P S) := by
  have hP' : ((skel P).map Prod.fst).Nodup := by
    simpa [skel, List.map_map, Function.comp_def] using hP
  -- entering a link: from a location of `S` to the consumer of a link leaving it
  have h1 : ∀ (k : Lnk P) (x : L × Op Q), x ∈ P → k.val.1 = x.1 → k.val.2 ∈ x.2.supp →
      x.1 ∈ S → k.cons ∈ S := by
    intro k x hx hk hq hS
    obtain ⟨op, h1, h2⟩ := cons_mem hP k
    exact h.of_lt hP hx h1 (hk ▸ BitTower.lpos_lt_of_nextUse hP' k.nextUse_eq) hS ⟨_, hq, h2⟩
  -- after a link: from its consumer to the later locations on its qubit
  have h2 : ∀ (k : Lnk P) (y : L × Op Q), y ∈ P → k.val.2 ∈ y.2.supp →
      BitTower.lpos (skel P) k.val.1 < BitTower.lpos (skel P) y.1 → k.cons ∈ S → y.1 ∈ S := by
    intro k y hy hq hlt hS
    obtain ⟨op, h1, h2⟩ := cons_mem hP k
    have hle := BitTower.lpos_nextUse_le hP' k.nextUse_eq (mem_outs_skel hP hy hq) hlt
    rcases lt_or_eq_of_le hle with hlt' | he
    · exact h.of_lt hP h1 hy hlt' hS ⟨_, h2, hq⟩
    · have := BitTower.lpos_injOn (P := skel P) (l := k.cons) (l' := y.1)
        (by simpa [skel, List.map_map, Function.comp_def] using ⟨op, h1⟩)
        (by simpa [skel, List.map_map, Function.comp_def] using ⟨y.2, hy⟩) he
      exact this ▸ hS
  refine List.pairwise_flatMap.2 ⟨fun x hx => ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · refine List.pairwise_of_forall_mem_list fun s hs t ht hS _ => ?_
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hs
      obtain ⟨g', -, rfl⟩ := List.mem_map.mp ht
      exact hS
    · refine List.pairwise_of_forall_mem_list fun s hs t ht hS ⟨z, hz, hz'⟩ => ?_
      obtain ⟨k, b, g, h3, -, rfl⟩ := mem_ecsOf hs
      obtain ⟨k', b', g', h5, -, rfl⟩ := mem_ecsOf ht
      have hk : k = k' := by
        rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, rfl⟩ | ⟨c, i, rfl⟩ <;>
          rcases CSSTower.supp_ecOp _ _ _ _ hz' with ⟨i', h⟩ | ⟨c', i', h⟩ <;>
          simp only [eb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            false_and] at h
        · exact Subtype.ext (Prod.ext (h3.trans h5.symm) h.1)
        · exact h.1.1
      exact hk ▸ hS
    · intro s hs t ht hS _
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hs
      obtain ⟨k, b, g', h3, h4, rfl⟩ := mem_ecsOf ht
      exact h1 k x hx h3 h4 hS
  · refine (pairwise_lpos hP).imp_of_mem fun {a b} ha hb hlt s hs t ht hS ⟨z, hz, hz'⟩ => ?_
    -- the shared qubit is a data qubit
    have hd : ∃ q i, z = (Sum.inl q, i) := by
      rcases mem_blockProg hs with ⟨g, rfl⟩ | ⟨k, h', g, h3, -, rfl⟩ <;>
        rcases mem_blockProg ht with ⟨g', rfl⟩ | ⟨k', h'', g', h5, -, rfl⟩
      · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q, -, i, rfl⟩ | ⟨c, i, rfl⟩
        · exact ⟨q, i, rfl⟩
        · rcases CSSTower.supp_gadOp _ _ _ hz' with ⟨q, -, i', h⟩ | ⟨c', i', h⟩ <;>
            simp only [gb, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
              false_and] at h
          exact absurd (congrArg (BitTower.lpos (skel P)) h.1.1) hlt.ne
      · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q, -, i, rfl⟩ | ⟨c, i, rfl⟩
        · exact ⟨q, i, rfl⟩
        · rcases CSSTower.supp_ecOp _ _ _ _ hz' with ⟨i', h⟩ | ⟨c', i', h⟩ <;>
            simp [gb, eb] at h
      · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, rfl⟩ | ⟨c, i, rfl⟩
        · exact ⟨_, i, rfl⟩
        · rcases CSSTower.supp_gadOp _ _ _ hz' with ⟨q, -, i', h⟩ | ⟨c', i', h⟩ <;>
            simp [gb, eb] at h
      · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, rfl⟩ | ⟨c, i, rfl⟩
        · exact ⟨_, i, rfl⟩
        · rcases CSSTower.supp_ecOp _ _ _ _ hz' with ⟨i', h⟩ | ⟨c', i', h⟩ <;>
            simp only [eb, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
          have hab : a.1 = b.1 := by rw [← h3, ← h5, h.1.1]
          exact absurd (congrArg (BitTower.lpos (skel P)) hab) hlt.ne
    obtain ⟨q, i, rfl⟩ := hd
    have dat : ∀ {x : L × Op Q} {s : Site P × Op (FQ P)}, s ∈ blockProg P x →
        ((Sum.inl q, i) : FQ P) ∈ s.2.supp → q ∈ x.2.supp := by
      intro x s hs hz
      rcases supp_blockProg x hs hz with ⟨q', hq', i', h⟩ | ⟨b, i', h⟩
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact h.1 ▸ hq'
      · simp at h
    have hqa := dat hs hz
    have hqb := dat ht hz'
    have hbS : b.1 ∈ S := by
      rcases mem_blockProg hs with ⟨g, rfl⟩ | ⟨k, h', g, h3, -, rfl⟩
      · exact h.of_lt hP ha hb hlt hS ⟨q, hqa, hqb⟩
      · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i', h⟩ | ⟨c, i', h⟩ <;>
          simp only [eb, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at h
        exact h2 k b hb (h.1 ▸ hqb) (h3 ▸ hlt) hS
    rcases mem_blockProg ht with ⟨g', rfl⟩ | ⟨k', h'', g', h5, h6, rfl⟩
    · exact hbS
    · exact h1 k' b hb h5 h6 hbS

/-- **The region of `FT(C)` contains the extended rectangles of the locations of a closed
region.** -/
theorem Closed.exRec_subset [Fintype Q] [Fintype L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) {S : Set L} (h : Closed P S) {l : L} (hl : l ∈ S)
    (hlP : l ∈ P.map Prod.fst) (cut : Lnk P → Bool) :
    ∀ s ∈ (wir hP).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) l cut, s ∈ STower.liftS P S := by
  intro s hs
  rw [DagExRec.Wiring.mem_exRec] at hs
  rcases s with ⟨k, a⟩ | ⟨l', a⟩
  · rcases ((wir hP).inExRec_ec l cut k a).1 hs with h1 | ⟨h1, -⟩
    · have h2 : k.cons = l := h1
      change k.cons ∈ S
      exact h2.symm ▸ hl
    · obtain ⟨op, h2, h3⟩ := cons_mem hP k
      obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hlP
      obtain ⟨op', h4, h5⟩ := exists_of_mem_outs_skel k.property.1
      have hP' : ((skel P).map Prod.fst).Nodup := by
        simpa [skel, List.map_map, Function.comp_def] using hP
      exact h.of_lt hP h4 h2 (BitTower.lpos_lt_of_nextUse hP' k.nextUse_eq)
        ((show k.val.1 = l from h1) ▸ hl) ⟨_, h5, h3⟩
  · have h1 : l' = l := ((wir hP).inExRec_gad (Lg := fun _ => HLoc) l cut l' a).1 hs
    change l' ∈ S
    exact h1.symm ▸ hl

end Closed

/-! ### The regions of the outputs -/

section Regions

variable {Out I : Type}

/-- **Regions of the outputs** `o i` of a circuit: closed regions, disjoint for different outputs,
that act on no other output and contain the last location on their output, a plain wait. -/
structure OutRegions (C : STower.Circuit Out) (o : I → C.Q) where
  /-- The region of the output `i`. -/
  reg : I → Set C.L
  closed : ∀ i, Closed C.prog (reg i)
  disjoint : ∀ i j, i ≠ j → Disjoint (reg i) (reg j)
  only : ∀ i j, ∀ y ∈ C.prog, y.1 ∈ reg i → o j ∈ y.2.supp → j = i
  /-- The last location on the output `i`. -/
  last : I → C.L
  last_mem : ∀ i, last i ∈ reg i
  last_spec : ∀ i, ∃ A B, A ++ (last i, .wait (o i)) :: B = C.prog ∧ (∀ y ∈ B, o i ∉ y.2.supp) ∧
    o i ∈ prepSet A
  plain : ∀ i, C.had (last i) = false ∧ C.ph (last i) = false

/-- **Outputs that end with a wait**: if a circuit prepares the qubits `o i` in the part `P` and
ends with one wait on each of them, this wait is the region of the output `i`. -/
def OutRegions.ofWaits {Out I : Type} [Fintype I] {C : STower.Circuit Out} {o : I → C.Q}
    (ho : Function.Injective o) {f : I → C.L} (hf : Function.Injective f)
    {P : List (C.L × Op C.Q)}
    (hC : P ++ (univ : Finset I).toList.map (fun i => (f i, .wait (o i))) = C.prog)
    (h1 : ∀ x ∈ P, ∀ i, x.1 ≠ f i) (h2 : ∀ i, o i ∈ prepSet P)
    (h3 : ∀ i, C.had (f i) = false ∧ C.ph (f i) = false) : OutRegions C o where
  reg i := {f i}
  closed i := by
    rw [← hC]
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_of_forall_mem_list fun x hx y _ h => absurd h (h1 x hx i)
    · refine List.pairwise_of_forall_mem_list fun x hx y hy h ⟨z, h4, h5⟩ => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      have e : b = a := ho ((List.mem_singleton.1 h5).symm.trans (List.mem_singleton.1 h4))
      exact e ▸ h
    · exact fun x hx y _ h => absurd h (h1 x hx i)
  disjoint i j h := Set.disjoint_singleton.2 fun e => h (hf e)
  only i j y hy h h' := by
    rw [← hC] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact absurd h (h1 y hy i)
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact (ho (List.mem_singleton.1 h')).trans (hf h)
  last := f
  last_mem _ := rfl
  last_spec i := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_toList.2 (mem_univ i))
    have hnd := hl ▸ nodup_toList (univ : Finset I)
    have hi : i ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    refine ⟨P ++ l₁.map fun i => (f i, .wait (o i)), l₂.map fun i => (f i, .wait (o i)), ?_,
      fun y hy h => ?_, ?_⟩
    · rw [← hC, hl, List.map_append, List.map_cons, List.append_assoc]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact hi (ho (List.mem_singleton.1 h) ▸ ha)
    · obtain ⟨l, hl⟩ := h2 i
      exact ⟨l, List.mem_append_left _ hl⟩
  plain := h3

end Regions

section Fix

variable {Q L : Type} [DecidableEq Q]

theorem fixP_split {l : L} {q : Q} {B : List (L × Op Q)} (hB : ∀ y ∈ B, q ∉ y.2.supp) :
    ∀ (T : Finset Q) (A : List (L × Op Q)), q ∈ T ∨ q ∈ prepSet A →
      ∃ A' B', A' ++ (l, .wait q) :: B' = fixP T (A ++ (l, .wait q) :: B) ∧
        (∀ y ∈ B', q ∉ y.2.supp) ∧ (q ∈ T ∨ q ∈ prepSet A') := by
  have hB' : ∀ T, ∀ y ∈ fixP T B, q ∉ y.2.supp := fun T y hy h => by
    have h1 := QLocal.map_supp_fixP T B
    obtain ⟨x, hx, he⟩ := List.mem_map.1 (h1 ▸ List.mem_map_of_mem
      (f := fun x : L × Op Q => (x.1, x.2.supp)) hy)
    have h2 : x.2.supp = y.2.supp := (Prod.ext_iff.1 he).2
    exact hB x hx (h2 ▸ h)
  intro T A
  induction A generalizing T with
  | nil =>
    intro h
    have hq : q ∈ T := h.resolve_right fun ⟨_, h⟩ => List.not_mem_nil h
    exact ⟨[], fixP T B, by simp [fixP, hq], hB' T, Or.inl hq⟩
  | cons x A ih =>
    intro h
    obtain ⟨l', op⟩ := x
    have step : ∀ (T' : Finset Q) (op' : Op Q), (q ∈ T' → q ∈ T ∨ op' = .prep q) →
        (q ∈ T ∨ op = .prep q → q ∈ T') →
        fixP T ((l', op) :: (A ++ (l, .wait q) :: B)) =
          (l', op') :: fixP T' (A ++ (l, .wait q) :: B) →
        ∃ A' B', A' ++ (l, .wait q) :: B' = fixP T ((l', op) :: (A ++ (l, .wait q) :: B)) ∧
          (∀ y ∈ B', q ∉ y.2.supp) ∧ (q ∈ T ∨ q ∈ prepSet A') := by
      intro T' op' h1 h2 h3
      have h4 : q ∈ T' ∨ q ∈ prepSet A := by
        rcases h with h | ⟨l'', h⟩
        · exact Or.inl (h2 (Or.inl h))
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inl (h2 (Or.inr (Prod.ext_iff.1 h).2.symm))
          · exact Or.inr ⟨l'', h⟩
      obtain ⟨A', B', e1, e2, e3⟩ := ih T' h4
      refine ⟨(l', op') :: A', B', by rw [h3, ← e1]; rfl, e2, ?_⟩
      rcases e3 with e3 | ⟨l'', e3⟩
      · rcases h1 e3 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ⟨l', by rw [h5]; exact List.mem_cons_self⟩
      · exact Or.inr ⟨l'', List.mem_cons_of_mem _ e3⟩
    rw [List.cons_append]
    cases op with
    | prep q' =>
      refine step (insert q' T) (.prep q') (fun h => ?_) (fun h => ?_) rfl
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact Or.inr rfl
        · exact Or.inl h
      · rcases h with h | h
        · exact Finset.mem_insert_of_mem h
        · cases h; exact Finset.mem_insert_self _ _
    | cnot a b hab => exact step T _ Or.inl (fun h => h.resolve_right (by simp)) rfl
    | meas q' => exact step T _ Or.inl (fun h => h.resolve_right (by simp)) rfl
    | wait q' =>
      by_cases hq' : q' ∈ T
      · exact step T (.wait q') Or.inl (fun h => h.resolve_right (by simp)) (by simp [fixP, hq'])
      · refine step (insert q' T) (.prep q') (fun h => ?_) (fun h => ?_) (by simp [fixP, hq'])
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact Or.inr rfl
          · exact Or.inl h
        · exact Finset.mem_insert_of_mem (h.resolve_right (by simp))

/-- A property of the labels and the qubits of the locations of a program holds for `fixP`. -/
theorem exists_mem_of_mem_fixP {T : Finset Q} {P : List (L × Op Q)} {y : L × Op Q}
    (hy : y ∈ fixP T P) : ∃ x ∈ P, x.1 = y.1 ∧ x.2.supp = y.2.supp := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 (QLocal.map_supp_fixP T P ▸
    List.mem_map_of_mem (f := fun x : L × Op Q => (x.1, x.2.supp)) hy)
  exact ⟨x, hx, (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

theorem Closed.fixP {P : List (L × Op Q)} {S : Set L} (h : Closed P S) (T : Finset Q) :
    Closed (CSSTower.fixP T P) S := by
  let R : L × List Q → L × List Q → Prop := fun x y => x.1 ∈ S → (∃ z, z ∈ x.2 ∧ z ∈ y.2) → y.1 ∈ S
  have h1 : (P.map fun x => (x.1, x.2.supp)).Pairwise R := List.pairwise_map.2 h
  rw [← QLocal.map_supp_fixP T P] at h1
  exact List.pairwise_map.1 h1

end Fix

section DProg

variable {Q L I : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {o : I → Q} {S : Set L} {i : I}

theorem prepSet_flatMap_blockProg {A : List (L × Op Q)} {q : Q} (h : q ∈ prepSet A) (n : Fin 7) :
    ((Sum.inl q, n) : FQ P) ∈ prepSet (A.flatMap (blockProg P)) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨s, hs⟩ := blkS_subset_prepSet_gad (P := P) l q
    (show ((Sum.inl q, n) : FQ P) ∈ blkS (Sum.inl q) from rfl)
  exact ⟨s, List.mem_flatMap.2 ⟨_, hl, List.mem_append_left _ hs⟩⟩

variable (P o) in
/-- The program of `FT(C)` followed by the decoders of the blocks `o i`. -/
noncomputable def dprog [Fintype I] : List ((Site P ⊕ (I × Fin 12)) × Op (FQ P)) :=
  (P.flatMap (blockProg P)).map (fun x => (Sum.inl x.1, x.2)) ++
    ((univ : Finset I).toList.flatMap (dblock fun i => (Sum.inl (o i) : BN Q L (Lnk P)))).map
      fun x => (Sum.inr x.1, x.2)

variable (P S i) in
/-- The region of the output `i` in `dprog`: the region of the simulation, and the decoder. -/
def regN : Set (Site P ⊕ (I × Fin 12)) :=
  {s | Sum.elim (fun s => s ∈ liftS P S) (fun s => s.1 = i) s}

/-- The region of the simulation acts on the block of no other output. -/
theorem only_liftS (hP : (P.map Prod.fst).Nodup)
    (h : ∀ j, ∀ y ∈ P, y.1 ∈ S → o j ∈ y.2.supp → j = i) {s : Site P × Op (FQ P)}
    (hs : s ∈ P.flatMap (blockProg P)) (hS : s.1 ∈ liftS P S) {j : I} {n : Fin 7}
    (hz : ((Sum.inl (o j), n) : FQ P) ∈ s.2.supp) : j = i := by
  obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
  rcases mem_blockProg hs with ⟨g, rfl⟩ | ⟨k, h', g, -, -, rfl⟩
  · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q, hq, n', he⟩ | ⟨c, n', he⟩ <;>
      simp only [gb, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at he
    exact h j x hx hS (he.1 ▸ hq)
  · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨n', he⟩ | ⟨c, n', he⟩ <;>
      simp only [eb, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at he
    obtain ⟨op, h1, h2⟩ := cons_mem hP k
    exact h j _ h1 hS (he.1 ▸ h2)

theorem closed_dprog [Fintype I] (hP : (P.map Prod.fst).Nodup) (ho : Function.Injective o)
    (hc : Closed P S) (h : ∀ j, ∀ y ∈ P, y.1 ∈ S → o j ∈ y.2.supp → j = i) :
    Closed (dprog P o) (regN P S i) := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 (hc.liftS hP), List.pairwise_map.2 ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list fun s hs t ht hS ⟨z, hz, hz'⟩ => ?_
    obtain ⟨a, -, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨b, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨x, -, rfl⟩ := mem_dblock hs
    obtain ⟨y, -, rfl⟩ := mem_dblock ht
    have h1 := (supp_mapOp7 _ _ hz).symm.trans (supp_mapOp7 _ _ hz')
    exact (ho (Sum.inl_injective h1)).symm.trans hS
  · intro s hs t ht hS ⟨z, hz, hz'⟩
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
    obtain ⟨b, -, ht'⟩ := List.mem_flatMap.1 ht'
    obtain ⟨y, -, rfl⟩ := mem_dblock ht'
    obtain ⟨z, n⟩ := z
    have h1 : z = Sum.inl (o b) := supp_mapOp7 _ _ hz'
    subst h1
    exact only_liftS hP h hs' hS hz

theorem only_dprog [Fintype I] (hP : (P.map Prod.fst).Nodup) (ho : Function.Injective o)
    (h : ∀ j, ∀ y ∈ P, y.1 ∈ S → o j ∈ y.2.supp → j = i) {j : I}
    {y : (Site P ⊕ (I × Fin 12)) × Op (FQ P)} (hy : y ∈ dprog P o) (hS : y.1 ∈ regN P S i)
    {n : Fin 7} (hz : ((Sum.inl (o j), n) : FQ P) ∈ y.2.supp) : j = i := by
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact only_liftS hP h hs hS hz
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨b, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨y, -, rfl⟩ := mem_dblock ht
    exact (ho (Sum.inl_injective (supp_mapOp7 _ _ hz))).trans hS

/-- The last location on the qubit `2` of the block of `o i` is the wait of its decoder. -/
theorem last_dprog [Fintype I] (ho : Function.Injective o) (i : I) (hp : o i ∈ prepSet P) :
    ∃ A B, A ++ (Sum.inr (i, 11), .wait ((Sum.inl (o i), 2) : FQ P)) :: B = dprog P o ∧
      (∀ y ∈ B, ((Sum.inl (o i), 2) : FQ P) ∉ y.2.supp) ∧
        ((Sum.inl (o i), 2) : FQ P) ∈ prepSet A := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))
  have hnd := hl ▸ Finset.nodup_toList (univ : Finset I)
  have hi : i ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  let D : I → List ((I × Fin 12) × Op (FQ P)) := dblock fun i => (Sum.inl (o i) : BN Q L (Lnk P))
  obtain ⟨d, hD⟩ : ∃ d, D i = d ++ [((i, 11), .wait (Sum.inl (o i), 2))] := ⟨(D i).take 11, rfl⟩
  refine ⟨(P.flatMap (blockProg P)).map (fun x => (Sum.inl x.1, x.2)) ++
      (l₁.flatMap D ++ d).map (fun x => (Sum.inr x.1, x.2)),
    (l₂.flatMap D).map (fun x => (Sum.inr x.1, x.2)), ?_, ?_, ?_⟩
  · unfold dprog
    rw [hl, List.flatMap_append, List.flatMap_cons]
    change _ = _ ++ List.map _ (l₁.flatMap D ++ (D i ++ l₂.flatMap D))
    rw [hD]
    simp
  · intro y hy hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨b, hb, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨y, -, rfl⟩ := mem_dblock ht
    exact hi (ho (Sum.inl_injective (supp_mapOp7 _ _ hz)) ▸ hb)
  · obtain ⟨s, hs⟩ := prepSet_flatMap_blockProg (P := P) hp 2
    exact ⟨Sum.inl s, List.mem_append_left _ (List.mem_map.2 ⟨_, hs, rfl⟩)⟩

end DProg

section Steps

variable {Out I : Type} {C : STower.Circuit Out} {o : I → C.Q}

/-- **The regions are those of the circuit with its waits on unprepared qubits turned into
preparations.** -/
def OutRegions.fixC (R : OutRegions C o) : OutRegions C.fixC o where
  reg := R.reg
  closed i := (R.closed i).fixP ∅
  disjoint := R.disjoint
  only i j y hy hr ho := by
    obtain ⟨x, hx, h1, h2⟩ := exists_mem_of_mem_fixP hy
    exact R.only i j x hx (h1 ▸ hr) (h2 ▸ ho)
  last := R.last
  last_mem := R.last_mem
  last_spec i := by
    obtain ⟨A, B, h1, h2, h3⟩ := R.last_spec i
    obtain ⟨A', B', e1, e2, e3⟩ := fixP_split (l := R.last i) h2 ∅ A (Or.inr h3)
    exact ⟨A', B', e1.trans (congrArg _ h1), e2, e3.resolve_left (by simp)⟩
  plain := R.plain

/-- The output `i` of `FT(C)` with decoded outputs: the qubit `2` of the block of `o i`. -/
def outN (C : STower.Circuit Out) [Fintype I] [DecidableEq I] (o : I → C.Q) (i : I) : (dft C o).Q :=
  ((Sum.inl (o i), 2) : FQ C.prog)

/-- **The regions of the outputs of `FT(C)` with decoded outputs**: the regions of the simulation,
and the decoders. -/
noncomputable def OutRegions.dft [Fintype I] [DecidableEq I] (R : OutRegions C o)
    (ho : Function.Injective o) : OutRegions (STower.dft C o) (outN C o) where
  reg i := regN C.prog (R.reg i) i
  closed i := closed_dprog C.nodup ho (R.closed i) fun j => R.only i j
  disjoint i j hij := by
    refine Set.disjoint_left.2 fun s hs hs' => ?_
    rcases s with (⟨k, a⟩ | ⟨l, a⟩) | s
    · exact Set.disjoint_left.1 (R.disjoint i j hij) hs hs'
    · exact Set.disjoint_left.1 (R.disjoint i j hij) hs hs'
    · exact hij ((show s.1 = i from hs).symm.trans hs')
  only i _ _ hy hr hj := only_dprog C.nodup ho (fun j => R.only i j) hy hr hj
  last i := Sum.inr (i, (11 : Fin 12))
  last_mem i := show (i, (11 : Fin 12)).1 = i from rfl
  last_spec i := last_dprog ho i <| by
    obtain ⟨A, B, h1, -, h3⟩ := R.last_spec i
    exact h1 ▸ prepSet_append_left h3
  plain _ := ⟨rfl, rfl⟩

theorem prepFirst_dblock {R B : Type} (ι : R → B) (r : R) {S : Set (B × Fin 7)}
    (h : ∀ n, (ι r, n) ∈ S) : PrepFirst S (dblock ι r) := by
  simp only [dblock, decProg, List.map_cons, List.map_nil, mapOp7]
  simp [PrepFirst, h]

/-- **`FT(C)` with decoded outputs acts on prepared qubits.** -/
theorem prepFirstH_dft [Fintype I] [DecidableEq I] (R : OutRegions C o) {S : Set (sft C).Q}
    (hC : PrepFirstH (sft C).gates S (sft C).prog) :
    PrepFirstH (dft C o).gates S (dft C o).prog := by
  refine PrepFirstH.append (prepFirstH_map Sum.inl _ hC) (prepFirstH_map Sum.inr _ ?_)
  refine PrepFirstH.of_prepFirst (PrepFirst.flatMap fun i _ => ?_) fun x _ q _ hh => ?_
  · have h : ∀ n : Fin 7, ((Sum.inl (o i), n) : FQ C.prog) ∈ (S : Set (FQ C.prog)) ∪
        prepSet ((C.prog.flatMap (blockProg C.prog)).map fun x =>
          ((Sum.inl x.1 : Site C.prog ⊕ (I × Fin 12)), x.2)) := fun n => by
      obtain ⟨A, B, h1, -, h3⟩ := R.last_spec i
      exact Or.inr (prepSet_map _ (prepSet_flatMap_blockProg (h1 ▸ prepSet_append_left h3) n))
    exact prepFirst_dblock (outB C o) i h
  · simp [Circuit.gates, dft] at hh

end Steps

section FixOut

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- **Turning the waits on unprepared qubits into preparations does not change the output**, tested
by an operator on prepared qubits. -/
theorem _root_.STower.Circuit.outVal_fixC {Out : Type} (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (F : C.L → Fault) {w : PV C.Q}
    (hw : ∀ q ∉ prepSet C.prog, w.2.1 q = false ∧ w.2.2 q = false) :
    C.fixC.outVal F w = C.outVal F w := by
  refine eq_of_sum_chiR_eq fun a => ?_
  refine (C.fixC.fourier_outVal F w a).trans (Eq.trans ?_ (C.fourier_outVal F w a).symm)
  exact congrArg (fun W => pmatO W 0 0) (sback_fixP_apply C.basis C.had C.ph C.dg a F w C.prog ∅ ∅
    (by simp) hC fun q _ h => hw q h).1

end FixOut
end STower
