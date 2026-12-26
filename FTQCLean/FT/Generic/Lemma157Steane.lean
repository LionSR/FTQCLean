/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157SteaneSeg
import FTQCLean.FT.Generic.Lemma157TailFill

/-!
# Lemma 15.7 for the compilation of the circuits of the qubit family

Gottesman, Definition 10.6 and Section 15.8.3. The compilation of a circuit of the qubit family is
the compilation, with the Steane kit, of the circuit with one more idle location after the last
location on each qubit: every location of the first belongs to one location of the second, the
operators of the runs agree, and so do the memories. Hence the step of Lemma 15.7 for one level of
a fault-tolerant protocol, proved for every kit, holds for the circuits of the qubit family.

## Main definitions

* `SteaneKit.cor`: the location of the compilation of the qubit family at a location of the
  compilation with the kit, if there is one.

## Main statements

* `SteaneKit.cohClose_compile`: the step of Lemma 15.7 for the compilation of the qubit family.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.6; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip BlockCode SteaneCh Kit

/-- The numbers below `N + r * w`: those below `N`, then `r` blocks of length `w`. -/
theorem range_add_mul (N w : ℕ) : ∀ r : ℕ, List.range (N + r * w) = List.range N ++
    (List.finRange r).flatMap fun c => (List.range w).map fun i => N + (c.val * w + i)
  | 0 => by simp
  | r + 1 => by
    have h1 : N + (r + 1) * w = N + r * w + w := by ring
    rw [h1, List.range_add, range_add_mul N w r, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.append_assoc]
    simp [add_assoc]

/-- A list over the numbers below `N`, indexed by them. -/
theorem map_finRange_val {α : Type*} (N : ℕ) (g : ℕ → α) :
    (List.finRange N).map (fun i => g i.val) = (List.range N).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

namespace SteaneKit

open MemEC MemTower PauliFrame.TInjection Kit.ACircuit CoherentTower NonMarkovianLevel
  NonMarkovianModel

universe w

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
  (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op)

/-- The circuit over the alphabet with the idle locations after the last location on each qubit. -/
noncomputable abbrev tC : ACircuit (alphabet u) S.tn Q (Q → F2) Out :=
  circOf S.tfill (injOK_tfill h)

/-- The location `j` in the circuit with idle locations. -/
abbrev y0 (j : Fin (n + 2)) : Fin (S.tn + 2) := S.tEq ⟨j, 0, Nat.succ_pos _⟩

/-- The number of locations of the gadget of the location `j`. -/
abbrev gl (j : Fin (n + 2)) : ℕ := glen (S.tfill.kind (y0 S j)) (injOK_tfill h (y0 S j))

/-- **The location of the compilation of the qubit family** at a location of the compilation with
the Steane kit of the circuit with idle locations: none for the gadgets of the idle locations. -/
noncomputable def cor : (steaneKit u).CLoc (tC S h) → List (Fin (S.nc + 2))
  | .inl ⟨y, i⟩ => if (S.tEq.symm y).2.val = 0 then
      [S.segLoc (S.tEq.symm y).1 (gord (S.tfill.kind y) i.val)] else []
  | .inr (k, i) => if (S.tEq.symm k.val.1).2.val = 0 then
      [S.segLoc (S.tEq.symm k.val.1).1 (glen (S.tfill.kind k.val.1) (injOK_tfill h k.val.1) +
        (bidx (tC S h) k.val.1 k.val.2 * 226 + i.val))] else []

/-- The position of a location in its group. -/
theorem snd_symm_tEq (p : Σ j : Fin (n + 2), Fin (S.tlen j)) :
    (S.tEq.symm (S.tEq p)).2.val = p.2.val := by
  rw [Equiv.symm_apply_apply]

theorem cor_gad_zero (j : Fin (n + 2))
    (i : Fin ((steaneKit u).ng ((tC S h).prog.sh (y0 S j)) + 2)) :
    cor S h (.inl ⟨y0 S j, i⟩) = [S.segLoc j (gord (S.tfill.kind (y0 S j)) i.val)] :=
  (ite_eq_left (snd_symm_tEq S _)).trans (by rw [Equiv.symm_apply_apply])

theorem cor_gad_succ (j : Fin (n + 2)) (t : Fin (S.tcells j).length)
    (i : Fin ((steaneKit u).ng ((tC S h).prog.sh (S.tEq ⟨j, t.succ⟩)) + 2)) :
    cor S h (.inl ⟨S.tEq ⟨j, t.succ⟩, i⟩) = [] :=
  ite_eq_right fun e => Nat.succ_ne_zero _ ((snd_symm_tEq S ⟨j, t.succ⟩).symm.trans e)

theorem cor_ec_zero (j : Fin (n + 2)) (c : Fin ((alphabet u).ar ((tC S h).prog.sh (y0 S j))))
    (hn : Layout.HasNext (tC S h).blk (y0 S j).val ((tC S h).prog.pos (y0 S j) c))
    (i : Fin ((steaneKit u).ne + 2)) :
    cor S h (.inr (lk (tC S h) (y0 S j) c hn, i)) =
      [S.segLoc j (gl S h j + (c.val * 226 + i.val))] :=
  (ite_eq_left (snd_symm_tEq S _)).trans (by
    have e1 : (S.tEq.symm (y0 S j)).1 = j := by rw [Equiv.symm_apply_apply]
    change [S.segLoc (S.tEq.symm (y0 S j)).1 (gl S h j +
      (bidx (tC S h) (y0 S j) ((tC S h).prog.pos (y0 S j) c) * 226 + i.val))] = _
    rw [bidx_pos, e1])

/-- A location with idle locations acts on the qubits of the location. -/
theorem blk_tC : (tC S h).blk = S.tfill.blk :=
  funext fun y => progOf_blk _ _ _ y

/-- The gadget of a location is in its segment. -/
theorem len_eq_gl (j : Fin (n + 2)) :
    (S.kind j).len = gl S h j + (alphabet u).ar ((tC S h).prog.sh (y0 S j)) * 226 := by
  rw [← S.tfill_kind_zero j]
  exact len_eq_glen _ (injOK_tfill h (y0 S j))

/-- The locations of the gadget of `j` in the compilation of the qubit family. -/
theorem kind_gad (j : Fin (n + 2)) {t : ℕ} (ht : t < gl S h j) :
    S.compile.kind (S.segLoc j t) = segOp (S.tfill.kind (y0 S j)) t := by
  rw [S.kind_segLoc (by rw [len_eq_gl S h j]; omega), S.tfill_kind_zero j]

/-- The locations of the EC gadgets after `j` in the compilation of the qubit family. -/
theorem kind_ec (j : Fin (n + 2)) (c : Fin ((alphabet u).ar ((tC S h).prog.sh (y0 S j)))) {i : ℕ}
    (hi : i < 226) :
    S.compile.kind (S.segLoc j (gl S h j + (c.val * 226 + i))) =
      ecK ((tC S h).prog.pos (y0 S j) c) i := by
  have h1 : gl S h j + (c.val * 226 + i) < (S.kind j).len := by
    rw [len_eq_gl S h j]
    have := c.isLt
    nlinarith
  rw [S.kind_segLoc h1, ← S.tfill_kind_zero j]
  exact segOp_ec _ (injOK_tfill h (y0 S j)) (cxNe_op (S.tfill.valid _)) c hi

omit [Fintype Q] in
theorem gord_lt (a : QK Q) (ha : InjOK u a.op) {i : ℕ} (hi : i < glen a ha) :
    gord a i < glen a ha :=
  List.mem_range.1 ((perm_gord a ha).mem_iff.1 (List.mem_map_of_mem (List.mem_range.2 hi)))

/-! ### The comparison of the runs -/

section Compare

variable (Φ : Finset (Fin (S.nc + 2))) (b : Fin (S.nc + 2) → F2)
  (v : ∀ z, (alphabet u).Ov (((steaneKit u).cdata (tC S h)).sh z))

/-- The step of a location of the compilation of the qubit family. -/
noncomputable def st (y : Fin (S.nc + 2)) : Step (Q × MQ) (Q × MQ → F2) :=
  ((S.compile.kind y).op, y ∈ Φ, b y)

/-- **A list of locations of the compilation of the qubit family runs as a list of locations of
the compilation with the kit**: the lists correspond, the memories agree, and so do the
operators. -/
def Rel (l : List (Fin (S.nc + 2))) (l' : List ((steaneKit u).CLoc (tC S h))) : Prop :=
  (l'.flatMap (cor S h)).Perm l ∧ ∀ m,
    ((steaneKit u).cdata (tC S h)).memL v l' (piM m) = piM (runMem (l.map (st S Φ b)) m) ∧
      runOps (l.map (st S Φ b)) m ≤
        ((steaneKit u).cdata (tC S h)).ops (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v l' (piM m)

variable {S h Φ b v}

theorem Rel.append {l₁ l₂ : List (Fin (S.nc + 2))} {l₁' l₂' : List ((steaneKit u).CLoc (tC S h))}
    (h₁ : Rel S h Φ b v l₁ l₁') (h₂ : Rel S h Φ b v l₂ l₂') :
    Rel S h Φ b v (l₁ ++ l₂) (l₁' ++ l₂') := by
  refine ⟨?_, fun m => ?_⟩
  · rw [List.flatMap_append]
    exact h₁.1.append h₂.1
  · obtain ⟨a₁, b₁⟩ := h₁.2 m
    obtain ⟨a₂, b₂⟩ := h₂.2 (runMem (l₁.map (st S Φ b)) m)
    rw [List.map_append, runMem_append, runOps_append, LocData.memL_append, LocData.ops_append, a₁]
    exact ⟨a₂, mul_le_mul' b₂ b₁⟩

theorem Rel.flatMap {κ : Type} {f : κ → List (Fin (S.nc + 2))}
    {g : κ → List ((steaneKit u).CLoc (tC S h))} : ∀ {ks : List κ},
    (∀ k ∈ ks, Rel S h Φ b v (f k) (g k)) → Rel S h Φ b v (ks.flatMap f) (ks.flatMap g)
  | [], _ => ⟨List.Perm.nil, fun _ => ⟨rfl, le_rfl⟩⟩
  | _ :: _, hk => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hk _ List.mem_cons_self).append
      (Rel.flatMap fun k hk' => hk k (List.mem_cons_of_mem _ hk'))

variable (hu : ¬ u) (hv : ∀ z, ovb _ (v z) = ((cor S h z).map b).sum)

include hu hv in
/-- The gadget of a location. -/
theorem rel_gad (j : Fin (n + 2)) :
    Rel S h Φ b v ((List.range (gl S h j)).map (S.segLoc j))
      ((steaneKit u).gadL (tC S h) (y0 S j)) := by
  have hg : gst (S.tfill.kind (y0 S j)) (injOK_tfill h (y0 S j))
      (fun i => ∃ y ∈ cor S h (.inl ⟨y0 S j, i⟩), y ∈ Φ) (fun i => v (.inl ⟨y0 S j, i⟩)) =
      (List.range (gl S h j)).map fun i =>
        ((segOp (S.tfill.kind (y0 S j)) (gord (S.tfill.kind (y0 S j)) i)).op,
          S.segLoc j (gord (S.tfill.kind (y0 S j)) i) ∈ Φ,
          b (S.segLoc j (gord (S.tfill.kind (y0 S j)) i))) := by
    rw [← map_finRange_val]
    refine List.map_congr_left fun i _ => ?_
    refine Prod.ext rfl (Prod.ext (propext ?_) ?_)
    · refine (iff_of_eq (congrArg (fun l => ∃ y ∈ l, y ∈ Φ) (cor_gad_zero S h j i))).trans ?_
      simp only [List.mem_singleton, exists_eq_left]
    · refine (hv (.inl ⟨y0 S j, i⟩)).trans
        ((congrArg (fun l => (l.map b).sum) (cor_gad_zero S h j i)).trans ?_)
      exact List.sum_singleton
  have hl : ((List.range (gl S h j)).map (S.segLoc j)).map (st S Φ b) =
      (List.range (gl S h j)).map fun t =>
        ((segOp (S.tfill.kind (y0 S j)) t).op, S.segLoc j t ∈ Φ, b (S.segLoc j t)) := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    change ((S.compile.kind (S.segLoc j t)).op, _, _) = _
    rw [kind_gad S h j (List.mem_range.1 ht)]
  refine ⟨?_, fun m => ⟨?_, ?_⟩⟩
  · have h1 : ((steaneKit u).gadL (tC S h) (y0 S j)).flatMap (cor S h) =
        ((List.range (gl S h j)).map (gord (S.tfill.kind (y0 S j)))).map (S.segLoc j) := by
      rw [List.map_map, ← map_finRange_val]
      unfold gadL
      rw [List.flatMap_map]
      refine (List.flatMap_congr fun i _ => cor_gad_zero S h j i).trans ?_
      exact (List.map_eq_flatMap ..).symm
    rw [h1]
    exact (perm_gord _ _).map _
  · refine (memL_gadL_eq S.tfill (injOK_tfill h) (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v hu
      (y0 S j) m).trans (congrArg piM ?_)
    rw [hg, hl]
    exact runMem_gord _ _ (fun t => S.segLoc j t ∈ Φ) (fun t => b (S.segLoc j t)) m
  · refine le_of_eq (Eq.symm ((ops_gadL_eq S.tfill (injOK_tfill h) (fun z => ∃ y ∈ cor S h z, y ∈ Φ)
      v hu (y0 S j) m).trans ?_))
    rw [hg, hl]
    exact runOps_gord _ _ (fun t => S.segLoc j t ∈ Φ) (fun t => b (S.segLoc j t)) m

include hv in
/-- The EC gadget after a location, on one of its blocks. -/
theorem rel_ec (j : Fin (n + 2)) (c : Fin ((alphabet u).ar ((tC S h).prog.sh (y0 S j))))
    (hn : Layout.HasNext (tC S h).blk (y0 S j).val ((tC S h).prog.pos (y0 S j) c)) :
    Rel S h Φ b v ((List.range 226).map fun i => S.segLoc j (gl S h j + (c.val * 226 + i)))
      ((steaneKit u).ecL (tC S h) (lk (tC S h) (y0 S j) c hn)) := by
  have hg : lst S.tfill (injOK_tfill h) (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v
      (lk (tC S h) (y0 S j) c hn) =
        ((List.range 226).map fun i => S.segLoc j (gl S h j + (c.val * 226 + i))).map
          (st S Φ b) := by
    rw [List.map_map]
    refine Eq.trans ?_ (map_finRange_val ((steaneKit u).ne + 2) _)
    refine List.map_congr_left fun i _ => ?_
    refine Prod.ext ?_ (Prod.ext (propext ?_) ?_)
    · exact congrArg QK.op (kind_ec S h j c i.isLt).symm
    · refine (iff_of_eq (congrArg (fun l => ∃ y ∈ l, y ∈ Φ) (cor_ec_zero S h j c hn i))).trans ?_
      simp only [List.mem_singleton, exists_eq_left]
      exact Iff.rfl
    · refine (hv (.inr (lk (tC S h) (y0 S j) c hn, i))).trans
        ((congrArg (fun l => (l.map b).sum) (cor_ec_zero S h j c hn i)).trans ?_)
      exact List.sum_singleton
  refine ⟨?_, fun m => ⟨?_, ?_⟩⟩
  · refine List.Perm.of_eq ?_
    refine Eq.trans ?_ (map_finRange_val ((steaneKit u).ne + 2) _)
    unfold ecL
    rw [List.flatMap_map]
    refine (List.flatMap_congr fun i _ => cor_ec_zero S h j c hn i).trans ?_
    exact (List.map_eq_flatMap ..).symm
  · refine (memL_ecL_eq S.tfill (injOK_tfill h) (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v
      (lk (tC S h) (y0 S j) c hn) m).trans ?_
    rw [hg]
  · refine le_of_eq (Eq.symm ((ops_ecL_eq S.tfill (injOK_tfill h)
      (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v (lk (tC S h) (y0 S j) c hn) m).trans ?_))
    rw [hg]

omit [Fintype Q] in
/-- The locations of the gadget of an idle location may act trivially. -/
theorem idle_gst {a : QK Q} {q : Q} (hk : a = QK.idle q) (ha : InjOK u a.op)
    (F : Fin (glen a ha) → Prop) (v : ∀ i : Fin (glen a ha), (gshS (shOf a.op ha) i.val).Ov)
    [Fintype Q] (hv : ∀ i, ovb _ (v i) = 0) :
    ∀ s ∈ gst a ha F v, s.1.NoMeas ∧ ∀ r, 1 ≤ s.1.sp s.2.1 r s.2.2 := by
  subst hk
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  have h1 : segOp (QK.idle q) i.val = QK.idle (q, dq (fin7 i.val)) :=
    (ite_eq_left i.isLt).trans (congrArg (QK.phase _) (funext fun _ => neg_zero))
  change (segOp (QK.idle q) i.val).op.NoMeas ∧ ∀ r, 1 ≤ (segOp (QK.idle q) i.val).op.sp (F i) r
    (ovb _ (v i))
  rw [h1, hv i]
  refine ⟨trivial, fun r => Submodule.one_le.2 ?_⟩
  have h2 := QOp.gate_mem_sp (QK.idle (q, dq (fin7 i.val))).op (F i) r ()
  exact Eq.mp (congrArg (fun N => N ∈ (QK.idle (q, dq (fin7 i.val))).op.sp (F i) r 0)
    (QK.gate_idle (q, dq (fin7 i.val)) r ())) h2

include hu hv in
/-- The gadget of an idle location. -/
theorem rel_idle (j : Fin (n + 2)) (t : Fin (S.tcells j).length) :
    Rel S h Φ b v [] ((steaneKit u).segL (tC S h) (S.tEq ⟨j, t.succ⟩)) := by
  have he : ∀ c, (steaneKit u).ecAtL (tC S h) (S.tEq ⟨j, t.succ⟩) c = [] := fun c =>
    dite_eq_right (by
      rw [blk_tC]
      refine S.not_hasNext_tfill j t ?_
      rw [← blk_tC S h]
      exact mem_map_of_mem _ (mem_univ c))
  have hs : (steaneKit u).segL (tC S h) (S.tEq ⟨j, t.succ⟩) =
      (steaneKit u).gadL (tC S h) (S.tEq ⟨j, t.succ⟩) := by
    unfold segL
    rw [List.flatMap_eq_nil_iff.2 fun c _ => he c, List.append_nil]
  rw [hs]
  have hg := idle_gst (S.tfill_kind_succ j t) (injOK_tfill h (S.tEq ⟨j, t.succ⟩))
    (fun i => ∃ y ∈ cor S h (.inl ⟨S.tEq ⟨j, t.succ⟩, i⟩), y ∈ Φ)
    (fun i => v (.inl ⟨S.tEq ⟨j, t.succ⟩, i⟩)) fun i =>
      (hv (.inl ⟨S.tEq ⟨j, t.succ⟩, i⟩)).trans
        (congrArg (fun l => (l.map b).sum) (cor_gad_succ S h j t i))
  refine ⟨List.Perm.of_eq (List.flatMap_eq_nil_iff.2 fun z hz => ?_), fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := mem_gadL.1 hz
    exact cor_gad_succ S h j t i
  · refine (memL_gadL_eq S.tfill (injOK_tfill h) (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v hu
      (S.tEq ⟨j, t.succ⟩) m).trans (congrArg piM ?_)
    exact runMem_of_noMeas (fun s hs => (hg s hs).1) m
  · refine le_of_le_of_eq ?_ (ops_gadL_eq S.tfill (injOK_tfill h)
      (fun z => ∃ y ∈ cor S h z, y ∈ Φ) v hu (S.tEq ⟨j, t.succ⟩) m).symm
    exact one_le_runOps (fun s hs => (hg s hs).2) m

/-- The segments of the locations of the circuit. -/
theorem finRange_eq_segs : List.finRange (S.nc + 2) =
    (List.finRange (n + 2)).flatMap fun j => (List.range (S.kind j).len).map (S.segLoc j) := by
  refine (finRange_eq_flatMap S.locEq fun p p' => finSigmaFinEquiv_lt_iff).trans ?_
  refine List.flatMap_congr fun j _ => ?_
  rw [← map_finRange_val]
  refine List.map_congr_left fun t _ => congrArg (fun t => S.locEq ⟨j, t⟩) (Fin.ext ?_)
  have := t.isLt
  simp only
  omega

include hu hv in
/-- **The compilation of the qubit family runs as the compilation with the kit.** -/
theorem rel_all : Rel S h Φ b v (List.finRange (S.nc + 2)) ((steaneKit u).allL (tC S h)) := by
  have h1 : (steaneKit u).allL (tC S h) = (List.finRange (n + 2)).flatMap fun j =>
      (steaneKit u).segL (tC S h) (y0 S j) ++ (List.finRange (S.tcells j).length).flatMap fun t =>
        (steaneKit u).segL (tC S h) (S.tEq ⟨j, t.succ⟩) := by
    unfold allL
    rw [finRange_eq_flatMap S.tEq S.tEq_lt_iff, List.flatMap_assoc]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.flatMap_map]
    refine (congrArg (List.flatMap _) (List.finRange_succ (n := (S.tcells j).length))).trans ?_
    refine (List.flatMap_cons ..).trans (congrArg₂ (· ++ ·) rfl ?_)
    exact List.flatMap_map ..
  rw [h1, finRange_eq_segs]
  refine Rel.flatMap fun j _ => ?_
  rw [← List.append_nil ((List.range (S.kind j).len).map (S.segLoc j)), len_eq_gl S h j,
    range_add_mul, List.map_append, List.map_flatMap]
  have h2 : ([] : List (Fin (S.nc + 2))) =
      (List.finRange (S.tcells j).length).flatMap fun _ => [] :=
    (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm
  refine Rel.append (Rel.append (rel_gad hu hv j) (Rel.flatMap fun c _ => ?_)) ?_
  · have hn : Layout.HasNext (tC S h).blk (y0 S j).val ((tC S h).prog.pos (y0 S j) c) := by
      rw [blk_tC]
      refine S.hasNext_tfill j ?_
      have h3 : (tC S h).prog.pos (y0 S j) c ∈ (tC S h).blk (y0 S j) :=
        mem_map_of_mem _ (mem_univ c)
      rw [blk_tC] at h3
      exact S.blk_tfill_subset j _ h3
    have he : (steaneKit u).ecAtL (tC S h) (y0 S j) c =
        (steaneKit u).ecL (tC S h) (lk (tC S h) (y0 S j) c hn) := dite_eq_left hn
    rw [he, List.map_map]
    exact rel_ec hv j c hn
  · rw [h2]
    exact Rel.flatMap fun t _ => rel_idle hu hv j t

end Compare

/-! ### The decoder -/

/-- **The outcomes of the compilation with the kit** at every location, for outcomes of the
compilation of the qubit family. -/
theorem exists_outcome (hu : ¬ u) {b : Fin (S.nc + 2) → F2}
    (hb : ∀ y, (S.compile.kind y).op.CanShow (b y)) (z : (steaneKit u).CLoc (tC S h)) :
    ∃ o : (alphabet u).O (((steaneKit u).cdata (tC S h)).sh z),
      ovb _ ((alphabet u).vis _ o) = ((cor S h z).map b).sum := by
  rcases z with ⟨y, i⟩ | ⟨⟨⟨y, q⟩, hq, hn⟩, i⟩
  · refine exists_ovb_eq (gq (shOf (S.tfill.kind y).op (injOK_tfill h y)) i.val)
      (injOK_gq _ _) fun hm => ?_
    obtain ⟨⟨j, t⟩, rfl⟩ := S.tEq.surjective y
    obtain rfl | ⟨t, rfl⟩ := t.eq_zero_or_eq_succ
    · refine (congrArg (fun l => (l.map b).sum) (cor_gad_zero S h j i)).trans
        (List.sum_singleton.trans (hb _ ?_))
      rw [kind_gad S h j (gord_lt _ _ i.isLt)]
      exact (isPlaced_gq hu (injOK_tfill h _) (cxNe_op (S.tfill.valid _)) i.isLt).noMeas hm
    · exact congrArg (fun l => (l.map b).sum) (cor_gad_succ S h j t i)
  · refine exists_ovb_eq (ecQ i.val) (injOK_ecQ _) fun hm => ?_
    simp only at hq hn
    obtain ⟨c, -, rfl⟩ := mem_map.1 hq
    obtain ⟨⟨j, t⟩, rfl⟩ := S.tEq.surjective y
    obtain rfl | ⟨t, rfl⟩ := t.eq_zero_or_eq_succ
    · refine (congrArg (fun l => (l.map b).sum) (cor_ec_zero S h j c hn i)).trans
        (List.sum_singleton.trans (hb _ ?_))
      rw [kind_ec S h j c i.isLt]
      exact (isPlaced_ecQ _ i.val).noMeas hm
    · refine absurd hn ?_
      rw [blk_tC]
      refine S.not_hasNext_tfill j t ?_
      rw [← blk_tC S h]
      exact mem_map_of_mem _ (mem_univ c)

variable (hc : ∀ y, InjOK u (S.compile.kind y).op)

/-- **The decoder of Lemma 15.7** from the compilation of the qubit family to the compilation with
the kit. -/
theorem exists_isSpanDecoder_compile (hu : ¬ u) :
    ∃ Dec, QHam.IsSpanDecoder (circOf S.compile hc).runSpan
      ((steaneKit u).compile (tC S h)).runSpan
      (blkBad fun x => cor S h ((steaneKit u).locE (tC S h) x)) (circOf S.compile hc).readR
      ((steaneKit u).compile (tC S h)).readR ((circOf S.compile hc).Rec × Unit) Dec := by
  classical
  have hbit : ∀ (o : (circOf S.compile hc).Rec) y, (S.compile.kind y).op.CanShow
      (ovb _ ((circOf S.compile hc).visR o y)) := fun o y => canShow_ovb _ (hc y) _
  choose O hO using fun o => exists_outcome S h hu (hbit o)
  have key := fun (Φ : Finset (Fin (S.nc + 2))) o => (rel_all (Φ := Φ) hu (hO o)).2 0
  refine (circOf S.compile hc).exists_isSpanDecoder_of_ops_le ((steaneKit u).compile (tC S h))
    (Equiv.prodPUnit _).symm piM (fun o x => O o ((steaneKit u).locE (tC S h) x)) _
    (fun o => ?_) (fun Φ o => ?_) ⟨fun _ => 1, fun x _ => ?_⟩ fun m σ => rfl
  · refine (congrArg piM (memL_circOf S.compile hc (· ∈ (∅ : Finset (Fin (S.nc + 2))))
      ((circOf S.compile hc).visR o) _ 0)).trans ((key ∅ o).1.symm.trans ?_)
    rw [← (steaneKit u).map_locE]
    exact (LocData.memL_comap (D := (steaneKit u).cdata (tC S h))
      ((steaneKit u).locE (tC S h)) (fun z => (alphabet u).vis _ (O o z)) _ _).symm
  · have h1 := (ops_circOf S.compile hc (· ∈ Φ) ((circOf S.compile hc).visR o)
      (List.finRange (S.nc + 2)) 0).trans_le (key Φ o).2
    rw [← (steaneKit u).map_locE] at h1
    have h2 := h1.trans_eq (LocData.ops_comap (D := (steaneKit u).cdata (tC S h))
      ((steaneKit u).locE (tC S h))
      (F' := (· ∈ blkBad (fun x => cor S h ((steaneKit u).locE (tC S h) x)) Φ))
      (fun x => mem_blkBad) (fun z => (alphabet u).vis _ (O o z)) _ _).symm
    exact fun N hN _ _ => h2 hN
  · refine Eq.trans ?_ (one_mul _).symm
    exact (congrFun (encIn_eq_encInput S.input) x).symm

/-- Different locations of the compilation with the kit are at different locations of the
compilation of the qubit family. -/
theorem cor_disjoint (hu : ¬ u) {x x' : Fin ((steaneKit u).nc (tC S h) + 2)} {y : Fin (S.nc + 2)}
    (hy : y ∈ cor S h ((steaneKit u).locE (tC S h) x))
    (hy' : y ∈ cor S h ((steaneKit u).locE (tC S h) x')) : x = x' := by
  by_contra hne
  choose O hO using exists_outcome S h hu (b := fun _ => 0) fun _ _ => rfl
  have h1 := (rel_all (Φ := ∅) hu hO).1
  rw [← (steaneKit u).map_locE, List.flatMap_map] at h1
  have hpw := (List.nodup_flatMap.1 (h1.nodup_iff.2 (List.nodup_finRange _))).2
  have hsymm : Std.Symm (Function.onFun List.Disjoint fun x =>
      cor S h ((steaneKit u).locE (tC S h) x)) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hpw.forall (List.mem_finRange x) (List.mem_finRange x') hne hy hy'

theorem length_cor_le (z : (steaneKit u).CLoc (tC S h)) : (cor S h z).length ≤ 1 := by
  have h1 : ∀ (P : Prop) [Decidable P] (y : Fin (S.nc + 2)),
      (if P then [y] else []).length ≤ 1 := fun P _ y => by split_ifs <;> simp
  rcases z with ⟨y, i⟩ | ⟨k, i⟩
  · exact h1 _ _
  · exact h1 _ _

/-- The size of the extended rectangles of the Steane kit. -/
theorem recSize_steaneKit : (steaneKit u).recSize 1 = 1010 := by
  rw [recSize, steane_exRec_bound]
  norm_num

/-- **The step of Lemma 15.7 for the compilation of the qubit family** (Gottesman, Lemma 15.7 and
Definition 10.6). Let every coherent family of the circuit `S` with the rate
`(1 + p') ^ 3 - 1` be within `ε` of `τ`, where `p'` is the rate of the extended rectangles with
two faults for the rate `p`. Then every coherent family of the compilation of `S` with the rate `p`
is within `ε` of `τ`. -/
theorem cohClose_compile [Fintype Out] [DecidableEq Out] (hu : ¬ u) {p ε : ℝ} {τ : Out → ℝ}
    (hp : 0 ≤ p) (hsmall : (1 + 4 * p) ^ 1010 ≤ 2)
    (hC : CohClose.{w} (circOf S h) ((1 + truncRate 1010 1 p) ^ 3 - 1) τ ε) :
    CohClose.{w} (circOf S.compile hc) p τ ε := by
  classical
  have h1 := cohClose_tfill h (truncRate_nonneg _ _ hp) hC
  rw [← recSize_steaneKit (u := u)] at h1 hsmall
  have h2 := CohClose.compile (steane_isFT hu) hp hsmall h1
  obtain ⟨Dec, hDec⟩ := exists_isSpanDecoder_compile S h hc hu
  refine CohClose.of_blkBad hDec (fun x x' y hy hy' => cor_disjoint S h hu hy hy') le_rfl
    (fun x => length_cor_le S h _) hp ?_
  rwa [pow_one, add_sub_cancel_left]

end SteaneKit

end HilbertMB
