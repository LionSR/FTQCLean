/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Blocks
import FTQCLean.FT.NearestNeighbor.Routed.Real

/-!
# Lemma 15.7 for wait locations and for routed gates

Gottesman, Sections 10.1.1, 15.2 and 15.8.3. On a local architecture a level of concatenation adds
wait locations, and replaces every `CNOT` between distant qubits by the motion of its target along
a path of ancillas. For noise given by a Hamiltonian, each of the two changes is a step of
Lemma 15.7: a decoder maps the fault runs of the changed circuit to fault runs of the original one,
the bad locations being those with a fault among the locations added for them. The rate `p` becomes
`(1 + p) ^ m - 1`, `m` the largest number of locations of a block.

## Main statements

* `SteaneKit.cohClose_wfill`: the step for wait locations.
* `SteaneKit.cohClose_rconv`: the step for routed gates.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Sections 15.2.1, 15.2.2; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam

namespace MemEC

section Placed

variable {V Q' R : Type} [DecidableEq Q']

/-- **A location of a compiled circuit is the placed location.** -/
theorem isPlaced_conv (ι : V ↪ Q') (rd : (Q' → F2) → R) (a : QOp V R)
    (hl : MemTower.LensOK ι rd a) : a.IsPlaced ι rd (MemTower.conv ι rd a).op := by
  cases a with
  | cx _ _ => exact ⟨rfl, rfl⟩
  | meas x w => exact ⟨rfl, fun r o => hl x w (Or.inl rfl) r o⟩
  | measX x w => exact ⟨rfl, fun r o => hl x w (Or.inr rfl) r o⟩
  | pauli _ _ => exact ⟨rfl, fun _ => rfl⟩
  | phase _ _ => exact ⟨rfl, fun _ => rfl⟩
  | _ => exact rfl

end Placed

open MemTower

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A run of `CNOT`s** performs multiples of the product of the `CNOT`s. -/
theorem run_cx : ∀ {ks : List (QK Q)}, (∀ k ∈ ks, ∃ x y, k = .cx x y) →
    ∀ {l : List (QOp Q (Q → F2) × F2)}, l.map Prod.fst = ks.map QK.op →
      (∀ s ∈ l, s.1.CanShow s.2) → ∀ r,
        runMem (noFault l) r = r ∧ (l.map Prod.snd).sum = 0 ∧
          runOps (noFault l) r ≤ Submodule.span ℂ {DepthOne.permM (listComp cxF ks)}
  | [], _, l, hl, _, r => by
    obtain rfl := List.map_eq_nil_iff.1 hl
    refine ⟨rfl, rfl, ?_⟩
    rw [listComp_nil, DepthOne.permM_id]
    exact Submodule.one_eq_span.le
  | k :: ks, h, l, hl, hc, r => by
    obtain ⟨x, y, rfl⟩ := h k List.mem_cons_self
    obtain ⟨s, l, rfl, hs, hl'⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨a, b⟩ := s
    obtain rfl : a = .cx x y := hs
    obtain ⟨h1, h2, h3⟩ := run_cx (fun k hk => h k (List.mem_cons_of_mem _ hk)) hl'
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) r
    have hb : b = 0 := hc _ List.mem_cons_self trivial
    refine ⟨h1, by rw [List.map_cons, List.sum_cons, h2, add_zero]; exact hb, ?_⟩
    have hsp : (QOp.cx x y : QOp Q (Q → F2)).sp False r b ≤
        Submodule.span ℂ {DepthOne.permM (cxF (.cx x y))} := by
      refine Submodule.span_le.2 ?_
      rintro N (⟨h, -⟩ | ⟨o, -, rfl⟩)
      · exact h.elim
      · exact Submodule.mem_span_singleton_self _
    refine (mul_le_mul' h3 hsp).trans ?_
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, permM_mul, listComp_cons]

/-! ### The block of a routed location -/

variable {R K : ℕ}

/-- The data qubits among the qubits of the routed circuit. -/
def dataEmb (Q : Type) (R : ℕ) : Q ↪ LQ Q R :=
  ⟨fun q => (q, none), fun _ _ h => congrArg Prod.fst h⟩

/-- **The block of a routed location is a block of the location** (Section 15.2.2): the ancillas of
the path are prepared, the target is moved along the path, the `CNOT` is applied, and the target is
moved back. -/
theorem isBlock_rblock (rt : Routes Q R K) {a : QK Q} (ha : a.Valid) :
    IsBlock (dataEmb Q R) (fun m => m ∘ dataEmb Q R) ((rblock rt a).map QK.op) a.op := by
  by_cases hc : ∃ x y, a = .cx x y
  · obtain ⟨x, y, rfl⟩ := hc
    have hne : x ≠ y := ha.ne
    have hsupp : ∀ b ∈ routeKs rt x y, ∀ v, dataEmb Q R v ∈ b.op.supp →
        v ∈ (QOp.cx x y : QOp Q (Q → F2)).supp := fun b hb v hv =>
      fst_mem_supp_of_mem_rblock (rt := rt) (a := .cx x y) hb hv
    change IsBlock _ _ ((routeKs rt x y).map QK.op) _
    have hR := routeKs_eq_append rt x y
    rw [hR] at hsupp ⊢
    rw [List.map_append, ← List.append_nil ((walkU _ _ _).map QK.op)]
    have hwalk : IsBlock (dataEmb Q R) (fun m => m ∘ dataEmb Q R)
        ((walkU ((x, none) : LQ Q R) (routePath rt x y) (y, none)).map QK.op)
        (QOp.cx x y : QOp Q (Q → F2)) := by
      have hcx : ∀ k ∈ walkU ((x, none) : LQ Q R) (routePath rt x y) (y, none),
          ∃ z z', k = .cx z z' := by
        intro k hk
        simp only [walkU, swapKs, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_reverse] at hk
        rcases hk with (⟨e, -, rfl | rfl | rfl⟩ | rfl) | ⟨e, -, rfl | rfl | rfl⟩ <;>
          exact ⟨_, _, rfl⟩
      refine ⟨fun b hb v hv => ?_, fun _ b hb => ?_, fun l hl hcs r => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
        exact hsupp k (List.mem_append_right _ hk) v hv
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
        obtain ⟨z, z', rfl⟩ := hcx k hk
        trivial
      · obtain ⟨h1, h2, h3⟩ := run_cx hcx hl hcs r
        rw [h1, h2]
        refine ⟨rfl, h3.trans ?_⟩
        have hA : ((x, none) : LQ Q R) ∉ routePath rt x y := fun h => hne (fst_of_mem_routePath h)
        have hcomp : listComp cxF (walkU ((x, none) : LQ Q R) (routePath rt x y) (y, none)) =
            F2.cnotMap ((x, none) : LQ Q R) (y, none) :=
          listComp_walkU _ _ _ _ (nodup_routePath rt x y) hA
        rw [hcomp]
        have hp : (QOp.cx x y : QOp Q (Q → F2)).IsPlaced (dataEmb Q R)
            (fun m : LQ Q R → F2 => m ∘ dataEmb Q R) (.cx (x, none) (y, none)) := ⟨rfl, rfl⟩
        refine le_trans ?_ ((hp.sp False r 0).le.trans (map_liftA_le_slicesM _ _))
        refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
        exact QOp.gate_mem_sp (QOp.cx ((x, none) : LQ Q R) (y, none)) False r ()
    refine hwalk.append (fun b hb => ?_) (fun _ hb => absurd hb List.not_mem_nil)
      (fun b hb => ?_) fun _ hb => absurd hb List.not_mem_nil
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
      refine isIdle_of_notMem trivial fun v hv => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 (show z ∈ (rt.path x y).map fun l => (y, some l) from hz)
      have h := Finset.mem_singleton.1 (show dataEmb Q R v ∈ {((y, some e) : LQ Q R)} from hv)
      exact absurd (congrArg Prod.snd h) (Option.some_ne_none e).symm
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      exact hsupp k (List.mem_append_left _ hk)
  · rw [rblock_of_not_cx rt hc, List.map_singleton]
    exact (isPlaced_conv (dataEmb Q R) lres a.op (lensOK_op a)).isBlock

end MemEC

/-! ### The two steps -/

namespace SteaneKit

open MemEC MemTower Kit.ACircuit

universe w

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- A circuit without injections is a circuit over the alphabet without them. -/
theorem injOK_of_noInj {S : QSpec Q n Out} (h : S.NoInj) (j : Fin (n + 2)) :
    InjOK u (S.kind j).op := by
  have hj := h j
  cases hk : S.kind j with
  | inj q => exact absurd (hk ▸ trivial : (S.kind j).IsInj) hj
  | _ => trivial

/-- The filled circuit has no injections if the circuit has none. -/
theorem noInj_wfill {S : QSpec Q n Out} (h : S.NoInj) (τs : Fin (n + 2) → ℕ) :
    (S.wfill τs).NoInj := by
  intro y hy
  obtain ⟨⟨j, t⟩, rfl⟩ := (S.wEq τs).surjective y
  rw [S.wfill_kind] at hy
  unfold QSpec.wkind at hy
  cases hc : (S.wcells τs j)[t.val]? with
  | none =>
    rw [hc] at hy
    exact h j hy
  | some c =>
    rw [hc] at hy
    exact hy

/-- A function along a list of indices, the last index apart. -/
theorem map_finRange_succ_last {α : Type} {N : ℕ} (f : Fin (N + 1) → α) :
    (List.finRange (N + 1)).map f =
      ((List.finRange N).map fun t => f t.castSucc) ++ [f (Fin.last N)] := by
  rw [List.finRange_succ_last, List.map_append, List.map_map]
  rfl

variable [Fintype Out] [DecidableEq Out]

/-- **The step of Lemma 15.7 for wait locations** (Definition 10.1, item 3): if every location is
preceded by less than `m` wait locations, a bound for all coherent families of the circuit with the
rate `(1 + p) ^ m - 1` holds for those of the filled circuit with the rate `p`. -/
theorem cohClose_wfill {S : QSpec Q n Out} (h : S.NoInj) (τs : Fin (n + 2) → ℕ) {m : ℕ}
    (hm : ∀ j, S.wlen τs j ≤ m) {p ε : ℝ} {τ : Out → ℝ} (hp : 0 ≤ p)
    (hC : CohClose.{w} (circOf (u := u) S (injOK_of_noInj h)) ((1 + p) ^ m - 1) τ ε) :
    CohClose.{w} (circOf (u := u) (S.wfill τs) (injOK_of_noInj (noInj_wfill h τs))) p τ ε := by
  refine cohClose_of_isBlock (injOK_of_noInj (noInj_wfill h τs)) (injOK_of_noInj h)
    (Function.Embedding.refl Q) (l₀ := [])
    (blk := fun j => (List.finRange (S.wlen τs j)).map fun t => S.wEq τs ⟨j, t⟩)
    ((finRange_eq_flatMap (S.wEq τs) fun _ _ => S.wEq_lt_iff τs).trans (List.nil_append _).symm)
    (fun _ hy => absurd hy List.not_mem_nil) (fun j => ?_)
    ⟨fun _ => 1, fun x z => ?_⟩ (fun _ _ => rfl) ((Nat.succ_le_succ (Nat.zero_le _)).trans (hm 0))
    (fun j => ?_) hp hC
  · have hk : ((List.finRange (S.wlen τs j)).map fun t => S.wEq τs ⟨j, t⟩).map
        (fun y => ((S.wfill τs).kind y).op) =
        ((List.finRange (S.wcells τs j).length).map fun t =>
          ((S.wfill τs).kind (S.wEq τs ⟨j, t.castSucc⟩)).op) ++ ([(S.kind j).op] ++ []) := by
      rw [List.map_map, List.append_nil]
      refine (map_finRange_succ_last (N := (S.wcells τs j).length)
        fun t => ((S.wfill τs).kind (S.wEq τs ⟨j, t⟩)).op).trans ?_
      exact congrArg (fun k => _ ++ [QK.op k]) (S.wfill_kind_last τs j)
    rw [hk]
    have hw : ∀ b ∈ (List.finRange (S.wcells τs j).length).map (fun t =>
        ((S.wfill τs).kind (S.wEq τs ⟨j, t.castSucc⟩)).op),
        IsIdle (Function.Embedding.refl Q) b ∧
          ∀ v, Function.Embedding.refl Q v ∈ b.supp → v ∈ (S.kind j).op.supp := by
      intro b hb
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨?_, fun v hv => S.blk_wfill_subset τs j t.castSucc hv⟩
      rw [S.wfill_kind_wait τs j t.castSucc t.isLt]
      exact isIdle_idle _ _
    exact (isPlaced_refl (S.kind j).op).isBlock.append (fun b hb => (hw b hb).1)
      (fun _ hb => absurd hb List.not_mem_nil) (fun b hb => (hw b hb).2)
      fun _ hb => absurd hb List.not_mem_nil
  · rw [one_mul]
    exact congrArg S.input (splitEmb_symm_comp (Function.Embedding.refl Q) (x, z))
  · rw [List.length_map, List.length_finRange]
    exact hm j

variable {R K : ℕ}

omit [Fintype Out] [DecidableEq Out] in
/-- The routed circuit has no injections if the circuit has none. -/
theorem noInj_rconv {S : QSpec Q n Out} (h : S.NoInj) (rt : Routes Q R K) :
    (S.rconv rt).NoInj := by
  intro y hy
  obtain ⟨⟨i, t⟩, rfl⟩ := (S.rEq rt).surjective y
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, hz⟩ := S.rconv_kind_zero rt t
    rw [hz] at hy
    exact hy
  | succ j => exact h j ((isInj_iff_of_mem_rblock (S.rconv_kind_mem_succ rt j t)).1 hy)

/-- **The step of Lemma 15.7 for routed gates** (Section 15.2.2): for paths of at most `K`
ancillas, a bound for all coherent families of the circuit with the rate `(1 + p) ^ (7 K + 1) - 1`
holds for those of the routed circuit with the rate `p`. -/
theorem cohClose_rconv {S : QSpec Q n Out} (h : S.NoInj) (rt : Routes Q R K) {p ε : ℝ}
    {τ : Out → ℝ} (hp : 0 ≤ p)
    (hC : CohClose.{w} (circOf (u := u) S (injOK_of_noInj h)) ((1 + p) ^ (7 * K + 1) - 1) τ ε) :
    CohClose.{w} (circOf (u := u) (S.rconv rt) (injOK_of_noInj (noInj_rconv h rt))) p τ ε := by
  classical
  refine cohClose_of_isBlock (injOK_of_noInj (noInj_rconv h rt)) (injOK_of_noInj h) (dataEmb Q R)
    (l₀ := (List.finRange (S.rblockI rt 0).length).map fun t => S.rEq rt ⟨0, t⟩)
    (blk := fun j => (List.finRange (S.rblockI rt j.succ).length).map fun t =>
      S.rEq rt ⟨j.succ, t⟩) ?_ (fun y hy => ?_) (fun j => ?_)
    ⟨fun z => if ∀ b, z b = 0 then 1 else 0, fun x z => ?_⟩ (fun _ _ => rfl)
    (Nat.le_add_left 1 _) (fun j => ?_) hp hC
  · rw [finRange_eq_flatMap (S.rEq rt) fun _ _ => S.rEq_lt_iff rt]
    change (List.finRange (n + 2 + 1)).flatMap _ = _
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨q, l, hz⟩ := S.rconv_kind_zero rt t
    rw [hz]
    refine ⟨trivial, fun v hv => ?_⟩
    have h := Finset.mem_singleton.1 (show dataEmb Q R v ∈ {((q, some l) : LQ Q R)} from hv)
    exact absurd (congrArg Prod.snd h) (Option.some_ne_none l).symm
  · have hk : ((List.finRange (S.rblockI rt j.succ).length).map fun t =>
        S.rEq rt ⟨j.succ, t⟩).map (fun y => ((S.rconv rt).kind y).op) =
        (rblock rt (S.kind j)).map QK.op := by
      rw [List.map_map]
      refine Eq.trans ?_ (congrArg (List.map QK.op) (List.map_get_finRange (S.rblockI rt j.succ)))
      rw [List.map_map]
      exact List.map_congr_left fun t _ => congrArg QK.op (S.rconv_kind rt j.succ t)
    rw [hk]
    exact isBlock_rblock rt (S.valid j)
  · change lInput S.input _ = _
    have h1 : lres ((splitEmb (dataEmb Q R)).symm (x, z)) = x :=
      splitEmb_symm_comp (dataEmb Q R) (x, z)
    have h2 : (∀ q (l : Lane R), (splitEmb (dataEmb Q R)).symm (x, z) (q, some l) = 0) ↔
        ∀ b, z b = 0 := by
      have hn : ∀ q (l : Lane R), ((q, some l) : LQ Q R) ∉ univ.map (dataEmb Q R) := by
        intro q l hm
        obtain ⟨v, -, hv⟩ := mem_map.1 hm
        exact absurd (congrArg Prod.snd hv) (Option.some_ne_none l).symm
      constructor
      · rintro h ⟨⟨q, o⟩, hb⟩
        cases o with
        | none => exact absurd (mem_map_of_mem (dataEmb Q R) (mem_univ q)) hb
        | some l =>
          have h3 := h q l
          rwa [splitEmb_symm_of_notMem (dataEmb Q R) (x, z) (hn q l)] at h3
      · intro h q l
        rw [splitEmb_symm_of_notMem (dataEmb Q R) (x, z) (hn q l)]
        exact h _
    rw [lInput, h1, if_congr h2 rfl rfl]
    split_ifs with h3
    · exact ((congrArg (· * S.input x) (ite_eq_left h3)).trans (one_mul _)).symm
    · exact ((congrArg (· * S.input x) (ite_eq_right h3)).trans (zero_mul _)).symm
  · rw [List.length_map, List.length_finRange]
    exact length_rblock_le rt (S.kind j)

end SteaneKit

end HilbertMB
