/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.SafeSwap.Runs
import FTQCLean.FT.NearestNeighbor.SafeSwap.Frames
import FTQCLean.FT.Universal.Program.InputRegister
import FTQCLean.FT.Universal.Program.SharpWord

/-!
# A circuit on fewer wires, a wire used by one qubit after another

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1: qubits are
prepared at any step, so the ancillas of a finished gadget can be used again. Let `S` be a circuit
that resets every qubit before using it, and put its qubits on wires, a wire holding one qubit after
another (`QSpec.Tenants`): the qubit `cur t w` on the wire `w` before the location `t`, a new qubit
moving in at its reset. The circuit on the wires (`QSpec.onWires`) has the locations of `S`, a
control reading the slots of the wires written so far.

Under faults on any path the vectors on the wires are combinations of the parts, with the qubits
that are not on the wires in a fixed configuration (`QSpec.slice`), of the vectors of `S` under
faults on the same path: a location on a wire is that location on the qubit it holds
(`QSpec.mulVec_slice`), and a reset of the wire, faulty or not, is a reset of the new qubit, the old
one left behind in either configuration (`QSpec.place1_mulVec_slice`). So if the good fault paths of
`S` leave the output register in a state `φ`, in a product with anything, they do so on the wires
(`QSpec.RunsIn.onWires`).

## Main definitions

* `HilbertMB.MemTower.QK.wire`: a location on the wires.
* `HilbertMB.MemTower.QSpec.Tenants`: the qubits of a circuit on wires, one after another.
* `HilbertMB.MemTower.QSpec.onWires`: the circuit on the wires.

## Main statements

* `HilbertMB.MemTower.QSpec.RunsIn.onWires`: **the state of the output register is the same on the
  wires**, for every fault path.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode Kit DistillTower

namespace MemTower

/-! ### A location on the wires -/

section Wire

variable {Q W : Type}

/-- **A location on the wires**: the qubit `q` is on the wire `π q`, and the controls read the
memory `g m` of the qubits, `m` the memory of the wires. -/
def QK.wire (π : Q → W) (g : (W → F2) → Q → F2) : QK Q → QK W
  | .prep q => .prep (π q)
  | .had q => .had (π q)
  | .cx q q' => .cx (π q) (π q')
  | .measZ q => .measZ (π q)
  | .measX q => .measX (π q)
  | .pauli q f => .pauli (π q) fun m => f (g m)
  | .phase q f => .phase (π q) fun m => f (g m)
  | .inj q => .inj (π q)

variable [DecidableEq Q] [DecidableEq W] {π : Q → W} {g : (W → F2) → Q → F2}

theorem QK.supp_wire (a : QK Q) : (a.wire π g).supp = a.supp.image π := by
  cases a <;> simp [QK.wire, QK.supp, QK.op, QOp.supp, image_insert]

omit [DecidableEq Q] in
theorem QK.wr_wire (a : QK Q) : (a.wire π g).wr = a.wr.image π := by
  cases a <;> simp [QK.wire, QK.wr]

omit [DecidableEq Q] [DecidableEq W] in
theorem QK.isInj_wire {a : QK Q} : (a.wire π g).IsInj ↔ a.IsInj := by
  cases a <;> rfl

theorem QK.canShow_wire {a : QK Q} {x : F2} (h : (a.wire π g).op.CanShow x) : a.op.CanShow x := by
  cases a <;> exact h

/-- The memory after a location, slot by slot. -/
theorem QK.next_apply (a : QK Q) (m : Q → F2) (x : F2) (q : Q) :
    a.op.next m x q = if q ∈ a.wr then x else m q := by
  cases a with
  | measZ q' =>
    simp only [QK.wr, mem_singleton]
    exact Function.update_apply m q' x q
  | measX q' =>
    simp only [QK.wr, mem_singleton]
    exact Function.update_apply m q' x q
  | _ =>
    rw [ite_eq_right (by simp [QK.wr])]
    rfl

variable [Fintype Q] [Fintype W]

/-- **The operators of a location on the wires** are those of the location on the qubits that the
wires hold, `ι w` on the wire `w`. -/
theorem QK.lift_mem_sp (ι : W ↪ Q) {a : QK Q} (ha : ∀ q ∈ a.supp, ι (π q) = q) {F : Prop}
    {m : Q → F2} {m' : W → F2} (hm : a.op.gate m = a.op.gate (g m')) {x : F2}
    {N : Matrix (W → F2) (W → F2) ℂ} (hN : N ∈ (a.wire π g).op.sp F m' x) :
    lift ι N ∈ a.op.sp F m x := by
  have hp : ∀ q u, ι (π q) = q → lift ι (place1 (π q) u) = place1 q u := fun q u h =>
    ((SteaneKit.lift_eq_liftI ι _).trans (liftI_place1 ι.injective (π q) u)).trans (by rw [h])
  have hc : ∀ q q', ι (π q) = q → ι (π q') = q' → lift ι (cxQ (π q) (π q')) = cxQ q q' :=
    fun q q' h h' => ((SteaneKit.lift_eq_liftI ι _).trans
      (liftI_cxQ ι.injective (π q) (π q'))).trans (by rw [h, h'])
  have hgate : ∀ o, ∃ o', a.op.bit o' = (a.wire π g).op.bit o ∧
      lift ι ((a.wire π g).op.gate m' o) = a.op.gate m o' := by
    intro o
    rw [hm]
    cases a with
    | cx q q' => exact ⟨o, rfl, hc q q' (ha q (by simp [QK.supp, QK.op, QOp.supp]))
        (ha q' (by simp [QK.supp, QK.op, QOp.supp]))⟩
    | _ q => exact ⟨o, rfl, hp q _ (ha q (by simp [QK.supp, QK.op, QOp.supp]))⟩
  have hS : (a.wire π g).supp.map ι = a.supp := by
    rw [QK.supp_wire, map_eq_image, image_image]
    exact (image_congr fun q hq => ha q hq).trans image_id
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨hF, hN⟩ | ⟨o, ho, rfl⟩
    · refine QOp.mem_sp_of_fault hF ?_
      change Matrix.IsSupportedOn (X := fun _ : Q => F2) (lift ι N) a.supp
      rw [← hS]
      rw [SteaneKit.lift_eq_liftI]
      exact SteaneCh.isSupportedOn_liftI ι.injective hN
    · obtain ⟨o', h1, h2⟩ := hgate o
      rw [h2, ← ho, ← h1]
      exact QOp.gate_mem_sp _ _ _ _
  | zero =>
    rw [lift_zero]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    have e : lift ι (N + N') = lift ι N + lift ι N' := map_add (liftA ι) N N'
    rw [e]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    have e : lift ι (c • N) = c • lift ι N := map_smul (liftA ι) c N
    rw [e]
    exact Submodule.smul_mem _ c h

end Wire

/-! ### The parts of a vector on the wires -/

namespace QSpec

section Slice

variable {Q W : Type} [DecidableEq Q] {π : Q → W} {c : W → Q}

/-- **The configuration of the qubits** when the wires hold `x` and the qubits that are not on them
are in the configuration `y`, the qubit `c w` on the wire `w`. -/
def fillQ (π : Q → W) (c : W → Q) (y : Q → F2) (x : W → F2) (q : Q) : F2 :=
  if c (π q) = q then x (π q) else y q

/-- **The part of a vector on the wires**, the qubits that are not on them in the configuration
`y`. -/
def slice (π : Q → W) (c : W → Q) (y : Q → F2) (v : (Q → F2) → ℂ) (x : W → F2) : ℂ :=
  v (fillQ π c y x)

variable [Fintype Q] [Fintype W] [DecidableEq W]

/-- **An operator on the wires acts on the qubits they hold.** -/
theorem mulVec_slice (ι : W ↪ Q) (hι : ∀ w, π (ι w) = w) (N : Matrix (W → F2) (W → F2) ℂ)
    (y : Q → F2) (v : (Q → F2) → ℂ) : N *ᵥ slice π ι y v = slice π ι y (lift ι N *ᵥ v) := by
  funext x
  rw [slice, lift_mulVec]
  refine sum_congr rfl fun x' _ => congrArg₂ (fun a b => N a x' * v b) ?_ ?_
  · funext w
    simp [fillQ, hι]
  · funext q
    by_cases hq : ι (π q) = q
    · conv_rhs => rw [← hq]
      rw [ι.injective.extend_apply, fillQ, ite_eq_left hq]
    · rw [Function.extend_apply', fillQ, fillQ, ite_eq_right hq, ite_eq_right hq]
      rintro ⟨w, rfl⟩
      exact hq (by rw [hι])

/-- **A new qubit on a wire**: an operator on the wire `w` that holds `c w` is, on the vectors with
the new qubit `q` in `|0⟩`, an operator on `q`, the qubit `c w` left behind in either
configuration. -/
theorem place1_mulVec_slice (hc : ∀ w, π (c w) = w) {q : Q} (hq : c (π q) ≠ q) (k : Matrix F2 F2 ℂ)
    {v : (Q → F2) → ℂ} (hv : ZeroAt v q) {y : Q → F2} (hy : y q = 0) :
    place1 (π q) k *ᵥ slice π c y v = ∑ b : F2,
      slice π (Function.update c (π q) q) (Function.update y (c (π q)) b)
        (place1 q (Matrix.of fun a a' => if a' = 0 then k a b else 0) *ᵥ v) := by
  funext x
  rw [place1_mulVec_apply, Finset.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [slice, slice, place1_mulVec_apply, sum_eq_single (0 : F2) (fun a _ ha => by simp [ha])
    fun h => absurd (mem_univ _) h]
  simp only [Matrix.of_apply, ite_true]
  congr 2
  · simp [fillQ]
  · funext q'
    by_cases h1 : q' = q
    · subst h1
      simp [fillQ, hq, hy]
    rw [Function.update_of_ne h1]
    unfold fillQ
    by_cases h2 : π q' = π q
    · rw [h2, Function.update_self, Function.update_self, ite_eq_right (Ne.symm h1)]
      by_cases h3 : c (π q) = q'
      · rw [ite_eq_left h3, ← h3, Function.update_self]
      · rw [ite_eq_right h3, Function.update_of_ne (Ne.symm h3)]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne]
      rintro rfl
      exact h2 (hc _)

end Slice

/-! ### The circuit on the wires -/

variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type}
  (S : QSpec Q n Out) (π : Q → W) (cur : ℕ → W → Q)

/-- The slots written before the location `t`. -/
def written (t : ℕ) : Set Q :=
  {q | ∃ i : Fin (n + 2), i.val < t ∧ q ∈ (S.kind i).wr}

open Classical in
/-- **The memory of the qubits read from that of the wires** before the location `t`: a slot written
so far is that of its wire, any other one is `0`. -/
noncomputable def oldMem (t : ℕ) (m : W → F2) (q : Q) : F2 :=
  if q ∈ S.written t then m (π q) else 0

/-- **The qubits of a circuit on wires, one after another**: before the location `t` the wire `w`
holds the qubit `cur t w`; a location acts on qubits that are on their wires and reads the slots of
such qubits, or slots not written yet; and a wire changes its qubit at the first location of the new
one, a reset. -/
structure Tenants : Prop where
  /-- The wire of the qubit it holds. -/
  sec : ∀ t w, π (cur t w) = w
  /-- A location acts on qubits that are on their wires. -/
  use : ∀ (j : Fin (n + 2)), ∀ q ∈ S.blk j, cur (j.val + 1) (π q) = q
  /-- A location reads the slots of qubits that are on their wires. -/
  reads : ∀ j : Fin (n + 2),
    (S.kind j).ReadsOn {q | q ∈ S.written j.val → cur (j.val + 1) (π q) = q}
  /-- A new qubit comes with its reset. -/
  start : ∀ (j : Fin (n + 2)) w, cur (j.val + 1) w ≠ cur j.val w →
    (S.kind j = .prep (cur (j.val + 1) w) ∨ S.kind j = .inj (cur (j.val + 1) w)) ∧
      ∀ i < j, cur (j.val + 1) w ∉ S.blk i

variable {S π cur}

omit [Fintype W] [DecidableEq W] in
theorem Tenants.valid (h : S.Tenants π cur) (j : Fin (n + 2)) :
    ((S.kind j).wire π (S.oldMem π j.val)).Valid := by
  intro w w' he
  have hv := S.valid j
  have hu := h.use j
  unfold blk at hu
  cases hj : S.kind j with
  | cx q q' =>
    rw [hj] at he hv hu
    obtain ⟨rfl, rfl⟩ := QK.cx.inj he
    intro e
    have h1 := hu q (by simp [QK.supp, QK.op, QOp.supp])
    rw [e, hu q' (by simp [QK.supp, QK.op, QOp.supp])] at h1
    exact hv.ne h1.symm
  | _ =>
    rw [hj] at he
    cases he

variable (S π) in
/-- **The circuit on the wires**, its wires starting in `|0…0⟩`. -/
noncomputable def onWires (hv : ∀ j : Fin (n + 2), ((S.kind j).wire π (S.oldMem π j.val)).Valid) :
    QSpec W n Out where
  kind j := (S.kind j).wire π (S.oldMem π j.val)
  valid := hv
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read m x := S.read (S.oldMem π (n + 2) m) (x ∘ π)

/-! ### The runs -/

/-- **The memory of the wires is that of the qubits**: the slot of a qubit written so far, if the
qubit is on its wire, is the slot of the wire; a slot not written yet is `0`. -/
def SameMem (S : QSpec Q n Out) (π : Q → W) (cur : ℕ → W → Q) (t : ℕ) (m : Q → F2) (m' : W → F2) :
    Prop :=
  ∀ q, (q ∈ S.written t → cur t (π q) = q → m' (π q) = m q) ∧ (q ∉ S.written t → m q = 0)

omit [Fintype W] in
theorem SameMem.next (h : S.Tenants π cur) {j : Fin (n + 2)} {m : Q → F2} {m' : W → F2}
    (hm : S.SameMem π cur j.val m m') (g : (W → F2) → Q → F2) (x : F2) :
    S.SameMem π cur (j.val + 1) ((S.kind j).op.next m x)
      (((S.kind j).wire π g).op.next m' x) := by
  have hsub := QK.wr_subset_supp (S.kind j)
  intro q
  rw [QK.next_apply, QK.next_apply, QK.wr_wire]
  constructor
  · intro hq hc
    by_cases h1 : q ∈ (S.kind j).wr
    · rw [ite_eq_left h1, ite_eq_left (mem_image_of_mem π h1)]
    · have h2 : π q ∉ (S.kind j).wr.image π := by
        rw [mem_image]
        rintro ⟨q', hq', e⟩
        have h3 := h.use j q' (hsub hq')
        rw [e, hc] at h3
        exact h1 (h3 ▸ hq')
      rw [ite_eq_right h1, ite_eq_right h2]
      obtain ⟨i, hi, hiq⟩ := hq
      have hi' : i.val < j.val := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun e =>
        h1 (Fin.ext e ▸ hiq)
      refine (hm q).1 ⟨i, hi', hiq⟩ ?_
      by_contra hne
      have h4 := (h.start j (π q) (by rw [hc]; exact fun e => hne e.symm)).2 i hi'
      rw [hc] at h4
      exact h4 (QK.wr_subset_supp _ hiq)
  · intro hq
    have h1 : q ∉ (S.kind j).wr := fun h1 => hq ⟨j, Nat.lt_succ_self _, h1⟩
    rw [ite_eq_right h1]
    exact (hm q).2 fun ⟨i, hi, hiq⟩ => hq ⟨i, Nat.lt_succ_of_lt hi, hiq⟩

/-- **A reset of a wire for a new qubit** `q`, faulty or not: if the resets of `q` take the vector
`v` to vectors whose parts lie in `P`, the reset of the wire takes the parts of `v` into `P`. -/
theorem mulVec_slice_of_reset {c : W → Q} (hc : ∀ w, π (c w) = w) {q : Q} (hq : c (π q) ≠ q)
    {a : QK Q} (ha : a = .prep q ∨ a = .inj q) {g : (W → F2) → Q → F2} {F : Prop} {m : Q → F2}
    {m' : W → F2} {x : F2} {v : (Q → F2) → ℂ} (hv : ZeroAt v q)
    {P : Submodule ℂ ((W → F2) → ℂ)}
    (hP : ∀ N ∈ a.op.sp F m x, ∀ y, slice π (Function.update c (π q) q) y (N *ᵥ v) ∈ P)
    {N : Matrix (W → F2) (W → F2) ℂ} (hN : N ∈ (a.wire π g).op.sp F m' x) (y : Q → F2) :
    N *ᵥ slice π c y v ∈ P := by
  by_cases hy : y q = 0
  swap
  · have h0 : slice π c y v = 0 := funext fun x => hv _ (by rwa [fillQ, ite_eq_right hq])
    rw [h0, mulVec_zero]
    exact P.zero_mem
  have key : ∀ k : Matrix F2 F2 ℂ, (∀ b, place1 q (Matrix.of fun a a' : F2 =>
      if a' = 0 then k a b else 0) ∈ a.op.sp F m x) → place1 (π q) k *ᵥ slice π c y v ∈ P := by
    intro k hk
    rw [place1_mulVec_slice hc hq k hv hy]
    exact Submodule.sum_mem _ fun b _ => hP _ (hk b) _
  have hzero : ∀ b : Matrix F2 F2 ℂ, b = 0 → place1 q b ∈ a.op.sp F m x := by
    rintro _ rfl
    have h0 : place1 q (0 : Matrix F2 F2 ℂ) = 0 := by
      ext σ τ
      simp [CompiledEC.place1_apply]
    rw [h0]
    exact Submodule.zero_mem _
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨hF, hN⟩ | ⟨o, ho, rfl⟩
    · have hN' : Matrix.IsSupportedOn (X := fun _ : W => F2) N {π q} := by
        rcases ha with rfl | rfl <;> exact hN
      rw [CompiledEC.eq_place1_res hN' 0]
      refine key _ fun b => QOp.mem_sp_of_fault hF ?_
      rcases ha with rfl | rfl <;> exact isSupportedOn_place1 q _
    · rcases ha with rfl | rfl
      · refine key _ fun b => ?_
        by_cases hb : b = o
        · subst hb
          refine Submodule.subset_span (Or.inr ⟨(0 : F2), ho, ?_⟩)
          change _ = place1 q (Matrix.single (0 : F2) (0 : F2) (1 : ℂ))
          have hk := Matrix.single_zero_one_apply
          congr 1
          ext a a'
          rw [hk]
          simp only [Matrix.of_apply]
          split_ifs <;> simp_all
        · refine hzero _ ?_
          ext a a'
          have h0 : Matrix.single (0 : F2) (o : F2) (1 : ℂ) a b = 0 :=
            Matrix.single_apply_of_col_ne _ _ (Ne.symm hb) _
          simp only [of_apply, Matrix.zero_apply, ite_eq_right_iff]
          exact fun _ => h0
      · refine key _ fun b => ?_
        by_cases hb : b = o
        · subst hb
          refine Submodule.subset_span (Or.inr ⟨(0 : F2), ho, ?_⟩)
          change _ = place1 q (ketAbra 0)
          congr 1
          ext a a'
          simp [ketAbra]
        · refine hzero _ ?_
          ext a a'
          simp [ketAbra, hb]
  | zero =>
    rw [zero_mulVec]
    exact P.zero_mem
  | add N N' _ _ h h' =>
    rw [add_mulVec]
    exact P.add_mem h h'
  | smul c N _ h =>
    rw [smul_mulVec]
    exact P.smul_mem c h

variable {Φ : Finset (Fin (n + 2))}

/-- **The runs on the wires from the location `t` on**: if all runs of `S` from the vector `v` end
in `E`, those on the wires from a part of `v` end in `E'`, when the parts of the vectors of `E` lie
in `E'`. -/
theorem slice_mem_futureIn (h : S.Tenants π cur)
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} {E' : (W → F2) → Submodule ℂ ((W → F2) → ℂ)}
    (hE : ∀ m m' v, S.SameMem π cur (n + 2) m m' → v ∈ E m → ∀ y,
      slice π (cur (n + 2)) y v ∈ E' m') :
    ∀ d t, t + d = n + 2 → ∀ m m' v, S.SameMem π cur t m m' →
      (∀ q, (∀ i : Fin (n + 2), i.val < t → q ∉ S.blk i) → ZeroAt v q) →
        v ∈ S.futureIn Φ E t m → ∀ y, slice π (cur t) y v ∈ (S.onWires π h.valid).futureIn Φ E'
          t m' := by
  intro d
  induction d with
  | zero =>
    rintro t rfl m m' v hm - hv y oo N hN
    have hlen : ∀ oo, (S.steps Φ oo).drop (n + 2) = [] := fun oo =>
      List.drop_of_length_le (by simp [steps])
    have hlen' : ∀ oo, ((S.onWires π h.valid).steps Φ oo).drop (n + 2) = [] := fun oo =>
      List.drop_of_length_le (by simp [steps])
    have h1 := hv (fun j => (S.kind j).op.someO) 1 (by
      rw [hlen]
      exact Submodule.one_le.1 le_rfl)
    rw [hlen, runMem_nil, one_mulVec] at h1
    rw [Nat.add_zero, hlen'] at hN ⊢
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, runMem_nil]
    exact Submodule.smul_mem _ c (hE m m' v hm h1 y)
  | succ d ih =>
    intro t ht m m' v hm hz hv y oo N hN
    have ht' : t < n + 2 := by omega
    rw [steps_drop_eq_cons _ Φ oo ht', runOps_cons] at hN
    rw [steps_drop_eq_cons _ Φ oo ht', runMem_cons]
    set j : Fin (n + 2) := ⟨t, ht'⟩ with hj
    set b := ((S.onWires π h.valid).kind j).op.bit (oo j) with hb
    set P := (S.onWires π h.valid).futureIn Φ E' (t + 1)
      (((S.onWires π h.valid).kind j).op.next m' b) with hP
    obtain ⟨o, ho⟩ := QOp.exists_bit_of_canShow
      (QK.canShow_wire (a := S.kind j) (QOp.canShow_bit _ (oo j)))
    have hstep : ∀ K ∈ (S.kind j).op.sp (j ∈ Φ) m b, ∀ y, slice π (cur (t + 1)) y (K *ᵥ v) ∈ P := by
      intro K hK
      rw [show b = (S.kind j).op.bit o from ho.symm] at hK
      have h1 := mulVec_mem_futureIn ht' hv o hK
      rw [ho] at h1
      refine ih (t + 1) (by omega) _ _ _ (SameMem.next h (j := j) hm _ b) (fun q hq => ?_) h1
      exact zeroAt_mulVec (QOp.isSupportedOn_of_mem_sp hK) (hq j (Nat.lt_succ_self t))
        (hz q fun i hi => hq i (Nat.lt_succ_of_lt hi))
    suffices hone : ∀ K ∈ ((S.onWires π h.valid).kind j).op.sp (j ∈ Φ) m' b,
        K *ᵥ slice π (cur t) y v ∈ P by
      refine Submodule.mul_induction_on hN (fun N₂ hN₂ N₁ hN₁ => ?_) fun A B hA hB => ?_
      · rw [← mulVec_mulVec]
        exact hone N₁ hN₁ oo N₂ hN₂
      · rw [add_mulVec]
        exact Submodule.add_mem _ hA hB
    intro K hK
    by_cases hcur : cur (t + 1) = cur t
    · let ι : W ↪ Q := ⟨cur t, fun w w' e => by rw [← h.sec t w, e, h.sec t w']⟩
      rw [show slice π (cur t) y v = slice π ι y v from rfl, mulVec_slice ι (h.sec t)]
      have h1 := hstep (lift ι K) (QK.lift_mem_sp ι (fun q hq => ?_) ?_ hK) y
      · rwa [hcur] at h1
      · have := h.use j q hq
        change cur (t + 1) (π q) = q at this
        rwa [hcur] at this
      · refine h.reads j _ _ fun q hq => ?_
        change q ∈ S.written t → cur (t + 1) (π q) = q at hq
        rw [hcur] at hq
        change m q = S.oldMem π t m' q
        unfold oldMem
        split_ifs with hw
        · exact ((hm q).1 hw (hq hw)).symm
        · exact (hm q).2 hw
    · obtain ⟨w, hw⟩ := Function.ne_iff.1 hcur
      obtain ⟨hr, hu⟩ := h.start j w hw
      change S.kind j = .prep (cur (t + 1) w) ∨ S.kind j = .inj (cur (t + 1) w) at hr
      set q := cur (t + 1) w with hq
      have hπ : π q = w := h.sec _ w
      have hq' : cur t (π q) ≠ q := by
        rw [hπ]
        exact hw.symm
      have hupd : cur (t + 1) = Function.update (cur t) (π q) q := by
        funext w'
        by_cases hw' : w' = π q
        · subst hw'
          rw [Function.update_self, hπ]
        · rw [Function.update_of_ne hw']
          by_contra hne
          have h2 := (h.start j w' hne).1
          change S.kind j = .prep (cur (t + 1) w') ∨ S.kind j = .inj (cur (t + 1) w') at h2
          have h3 : cur (t + 1) w' = q := by
            rcases hr with hr | hr <;> rw [hr] at h2 <;> rcases h2 with h2 | h2
            · exact (QK.prep.inj h2).symm
            · exact absurd h2 (by simp)
            · exact absurd h2 (by simp)
            · exact (QK.inj.inj h2).symm
          exact hw' (by rw [← h3, h.sec])
      rw [hupd] at hstep
      exact mulVec_slice_of_reset (h.sec t) hq' hr (hz q fun i hi => hu i hi) hstep hK y

/-- **The output register on the wires** (Definition 10.1): if every fault run of `S` on `Φ` ends
with the output register `reg` in the state `φ`, in a product with any vector of the other qubits,
then so does every fault run on the wires, the output qubits being on their wires at the end. -/
theorem RunsIn.onWires {ι : Type} {reg : ι → Q} {φ : (ι → F2) → ℂ}
    (hS : S.RunsIn Φ fun _ => prodSub reg φ) (h : S.Tenants π cur) (hin : S.input = Pi.single 0 1)
    (hreg : ∀ i, cur (n + 2) (π (reg i)) = reg i) :
    (S.onWires π h.valid).RunsIn Φ fun _ => prodSub (π ∘ reg) φ := by
  intro oo N hN
  have h0 : S.SameMem π cur 0 0 0 := fun q => ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hs : slice π (cur 0) 0 S.input = (S.onWires π h.valid).input := by
    funext x
    rw [slice, hin]
    change (Pi.single 0 1 : (Q → F2) → ℂ) _ = (Pi.single 0 1 : (W → F2) → ℂ) x
    simp only [Pi.single_apply]
    refine if_congr ⟨fun hx => funext fun w => ?_, fun hx => ?_⟩ rfl rfl
    · have := congrFun hx (cur 0 w)
      simpa [fillQ, h.sec] using this
    · subst hx
      funext q
      simp [fillQ]
  have key := slice_mem_futureIn (Φ := Φ) h (E := fun _ => prodSub reg φ)
    (E' := fun _ => prodSub (π ∘ reg) φ) (fun _ _ v _ hv y => ?_) (n + 2) 0 (Nat.zero_add _) 0 0
    S.input h0 (fun q _ τ hτ => ?_) (fun oo N hN => ?_) 0
  · rw [hs] at key
    have := key oo N (by rwa [List.drop_zero])
    rwa [List.drop_zero] at this
  · obtain ⟨w, rfl⟩ := hv
    refine (congrArg (· ∈ prodSub (π ∘ reg) φ) (funext fun x => ?_)).mp (mem_prodSub
      (reg := π ∘ reg) (φ := φ) (w := fun x => w fun q => fillQ π (cur (n + 2)) y x q.val)
      fun x x' hx => congrArg w (funext fun q => ?_))
    · rw [slice]
      refine congrArg₂ (· * ·) (congrArg φ (funext fun i => ?_)) rfl
      simp [fillQ, hreg]
    · unfold fillQ
      split_ifs with hq
      · refine hx _ fun i hi => q.property ⟨i, ?_⟩
        rw [← hreg i, ← hq]
        exact congrArg _ hi
      · rfl
  · rw [hin, Pi.single_eq_of_ne]
    rintro rfl
    exact hτ rfl
  · rw [List.drop_zero] at hN ⊢
    exact hS oo N hN

end QSpec

end MemTower

end HilbertMB
