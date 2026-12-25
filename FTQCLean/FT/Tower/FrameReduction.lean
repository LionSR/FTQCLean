/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BlockFrames
import FTQCLean.FT.Tower.TruncExRec
import FTQCLean.FT.Tower.GadgetTower
import FTQCLean.FT.Tower.Post.Prep

/-!
# Frame covariance of one level of encoding from fault-tolerant gadgets

This file proves the frame covariance `hframe` of `Gadgets.levelReduces_compile_of_frame` from
the fault-tolerance properties of the gadgets (`Gadgets.IsFT`), their logical action
(`Gadgets.IsFrameLogical`), the classical rules (`Gadgets.IsTracked`) and the circuit-level
condition on the ideal records (`Gadgets.RecordsIdeal`). This is the truncated-exRec argument of
Aliferis, Gottesman and Preskill, in the Pauli-frame model:

* by `Gadgets.decode_add_flip` the faults change the decoded outcome of a measurement by the
  outcome of the measurement gadget on the effective frame of its block, and the effective
  frames evolve by the frame gadgets (`Gadgets.effAfter`);
* along the locations of `C` in time order, a Pauli error `Λ` on the qubits of `C` is built
  (`Gadgets.lam`) whose value on a qubit is the logical frame of its block whenever the next
  location on the qubit has a good truncated exRec; the fault `F₀` at a location of `C` is the
  correction that makes `Λ` follow the propagation through `C` and the flip of a measurement
  equal the change of its decoded outcome (`Gadgets.corr`);
* at a location with a good truncated exRec the correction vanishes (`Gadgets.corrU_eq_zero`):
  its leading error corrections, gate gadget and counted trailing error corrections contain at
  most `t` faults (`Gadgets.count_le`), so ECRP, ECCP, GPP, GCP, PPP, PCP and MCP carry the
  logical frames of its input blocks to those of its output blocks, as `C` carries `Λ`; the
  logical frame of a block is well defined within `t` errors since the code has distance at
  least `2 t + 1` (`Gadgets.IsFrameLogical.lfr_spec`);
* the preparations contribute a `Z`-type input error `v` (a good preparation of `|0⟩` or `|+⟩`
  may leave the logical frame `Z` or `X`, which acts trivially on the prepared state).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §§3–5 (exRecs, truncation, and the
level-reduction lemma, `t = 1`) and §9 (Lemma 5 and the level reduction for general `t`);
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.1, Corollary 10.2,
Section 10.1.3, Procedure 14.1, Theorems 14.1 and 14.6.

**Scope restriction:** the statements are in the Pauli-frame model of
`FTQCLean.FT.Tower.FrameGadget`, with the scope restrictions of `FTQCLean.FT.Tower.Compile`.

## Main definitions

* `FTQCLean.Tower.Gadgets.IsFrameLogical`: the logical action of the gadgets on logical frames.

## Main statements

* `FTQCLean.Tower.Gadgets.hframe_of_isFTPost`: frame covariance when PPP and PCP of the
  preparations hold only on the branches accepted by a verification rule
  (`Gadgets.IsFTPost`; Gottesman, Section 13.1), for a fault whose preparation branches at the
  good truncated exRecs are accepted. The argument is proved once, in this form.
* `FTQCLean.Tower.Gadgets.hframe_of_isFT`: frame covariance of one level of encoding, for a
  code of distance at least `2 t + 1` and gadgets fault tolerant for `t` errors: the case in
  which every branch is accepted (`Gadgets.IsFT.isFTPost`).
* `FTQCLean.Tower.Gadgets.IsWellFormed.toleratesRate_iterate_of_isFT`: the threshold theorem
  with frame covariance discharged.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets)

/-- **The logical action of the gadgets** on logical frames, for logical coordinates `lx` and
`lz` of one block vanishing on the stabilizer space `V` (Gottesman, Theorem 3.4 and
Definition 10.8). The distance of the code is not part of it: the frame covariance takes
`DistGE V (2 * t + 1)` as a separate hypothesis. the gate kinds act on the logical frames of their
blocks by `w k` as the operation of their kind acts on Pauli errors; the target stabilizer
space `T k` of a preparation lies between the stabilizer space and its dual, and its logical
frames are, up to a `Z`-type error before the operation, the image of the preparation; the
ideal outcome of a measurement on the ideal record `0` is the bit of the logical frame. -/
structure IsFrameLogical (V : Submodule F2 (Symp G.B F2))
    (w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2)
    (lx lz : Symp G.B F2 →ₗ[F2] F2) : Prop where
  /-- The stabilizer space is isotropic. -/
  iso : V ≤ Symp.dual V
  /-- The logical `X` coordinate vanishes on the stabilizer space. -/
  lx_eq_zero : ∀ v ∈ V, lx v = 0
  /-- The logical `Z` coordinate vanishes on the stabilizer space. -/
  lz_eq_zero : ∀ v ∈ V, lz v = 0
  /-- The frame action of a gate keeps the normalizer. -/
  w_dual : ∀ k, ¬k.IsMeas → ¬k.IsPrep → ∀ m : Symp (Fin k.arity × G.B) F2,
    m ∈ Symp.dual (blockHat k.arity V) →
    w k m ∈ Symp.dual (blockHat k.arity V)
  /-- The frame action of a gate is the action of its kind on logical frames. -/
  w_logical : ∀ k, ¬k.IsMeas → ¬k.IsPrep → ∀ m : Symp (Fin k.arity × G.B) F2,
    m ∈ Symp.dual (blockHat k.arity V) →
    logFrame lx lz (w k m) = (Op.loc k).act (logFrame lx lz m)
  /-- The target of a preparation contains the stabilizer space. -/
  T_ge : ∀ k, k.IsPrep → blockHat k.arity V ≤ T k
  /-- The target of a preparation lies in the normalizer. -/
  T_le : ∀ k, k.IsPrep → T k ≤ Symp.dual (blockHat k.arity V)
  /-- The logical frames of the target of a preparation are images of `Z`-type errors. -/
  T_logical : ∀ k, k.IsPrep → ∀ m ∈ T k, ∃ u, Symp.x u = 0 ∧
    (Op.loc k).act u = logFrame lx lz m
  /-- The ideal outcome of a measurement is the bit of the logical frame. -/
  ideal_logical : ∀ k, k.IsMeas → ∀ m : Symp (Fin k.arity × G.B) F2,
    m ∈ Symp.dual (blockHat k.arity V) →
    ideal k 0 m = (Op.loc k).bit (logFrame lx lz m)

/-! ### Auxiliary facts -/

theorem f2_eq_of_add_eq_zero {a b : F2} (h : a + b = 0) : a = b := by
  rw [← sub_eq_zero, f2_sub]; exact h

theorem support_comap_subset {A Q : Type} [Fintype A] [Fintype Q] [DecidableEq A]
    [DecidableEq Q] (o : Op A) (ι : A ↪ Q) {v : Symp Q F2}
    (hv : Symp.support v ⊆ (o.map ι).support) : Symp.support (Symp.comap ι v) ⊆ o.support := by
  intro a ha
  have : ι a ∈ Symp.support v := by simpa [Symp.mem_support] using ha
  have := hv this
  rw [Op.support_map, mem_map] at this
  obtain ⟨a', ha', he⟩ := this
  exact ι.injective he ▸ ha'

theorem Op.loc_bit_smul_of_isMeas {k : Kind} (hk : k.IsMeas) (c : F2) :
    (Op.loc k).bit (c • Symp.mk 1 1) = c := by
  cases k <;> first | exact absurd hk id | (simp [Op.loc, Op.bit, Symp.mk])

theorem Op.push_zero {Q : Type} (o : Op Q) : o.push 0 = 0 := by
  have := o.push_add 0 0
  rw [add_zero] at this
  exact (add_eq_left.mp this.symm)

variable {G}

/-! ### The logical frame of a block -/

section Logical

variable (V : Submodule F2 (Symp G.B F2))

open Classical in
/-- A logical frame within `t` errors of the frame `e`, if there is one. -/
noncomputable def lfr (t : ℕ) (e : Symp G.B F2) : Symp G.B F2 :=
  if h : ∃ l ∈ Symp.dual V, Decodes V t e l then h.choose else 0

variable {V} {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2}

/-- **The logical frame of a block is well defined** within the correction radius: for a code of
distance at least `2 t + 1`, every logical frame within `r ≤ t` errors of `e` has the logical
coordinates of `lfr V t e` (Gottesman, Theorem 3.4 and Definition 10.8). -/
theorem IsFrameLogical.lfr_spec (hlog : G.IsFrameLogical V w T ideal lx lz) {t : ℕ}
    (hd : DistGE V (2 * t + 1)) {r : ℕ} {e l : Symp G.B F2}
    (hl : l ∈ Symp.dual V) (h : Decodes V r e l) (hr : r ≤ t) :
    lx (lfr V t e) = lx l ∧ lz (lfr V t e) = lz l := by
  have hex : ∃ l ∈ Symp.dual V, Decodes V t e l := ⟨l, hl, h.mono hr⟩
  have hspec := hex.choose_spec
  have hsum : hex.choose + l ∈ V :=
    Decodes.add_mem_of_decodes hlog.iso hd hspec.2 h hspec.1 hl (by omega)
  simp only [lfr, hex, ↓reduceDIte]
  refine ⟨f2_eq_of_add_eq_zero ?_, f2_eq_of_add_eq_zero ?_⟩
  · rw [← map_add]; exact hlog.lx_eq_zero _ hsum
  · rw [← map_add]; exact hlog.lz_eq_zero _ hsum

end Logical

/-! ### The Pauli error on the qubits of `C` -/

section Construction

variable (V : Submodule F2 (Symp G.B F2)) (t : ℕ) (lx lz : Symp G.B F2 →ₗ[F2] F2)
  (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
  {Out : Type} {C : Circ Out} (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (Bad : Finset C.Loc)

/-- The change of the decoded outcome of the location `L` (`Gadgets.decode_add_flip`). -/
noncomputable def outcome (L : C.Loc) : F2 :=
  G.readout _ 0 ((G.gate _).flipIn (extendInl (effIn F₁ L)) (gateFaults F₁ L))

/-- The effective frame of the `i`-th block of `L` after its rectangle. -/
noncomputable def effOut (L : C.Loc) (i : Fin (C.frag.op L).kind.arity) : Symp G.B F2 :=
  G.rectEff _ (effIn F₁ L) (gateFaults F₁ L) (ecFaults F₁ L) i

open Classical in
/-- The correction at `L`, on its own qubits, for the error `Λ` before it: for a measurement,
the flip that makes the recorded bit the change of the decoded outcome; otherwise, on every
output block whose next location is good, the difference between the logical frame of the
block and the propagated error. -/
noncomputable def corrU (L : C.Loc) (Λ : Symp C.Q F2) : Symp (Fin (C.frag.op L).kind.arity) F2 :=
  if (C.frag.op L).kind.IsMeas then (outcome F₁ L + (C.frag.op L).bit Λ) • Symp.mk 1 1
  else Symp.mk
    (fun i => if h : i.val < (C.frag.op L).kind.outArity then
      if NextGood Bad L ⟨i, h⟩ then lx (lfr V t (effOut F₁ L i)) +
        Symp.x ((C.frag.op L).act Λ) ((C.frag.op L).qubit i) else 0 else 0)
    (fun i => if h : i.val < (C.frag.op L).kind.outArity then
      if NextGood Bad L ⟨i, h⟩ then lz (lfr V t (effOut F₁ L i)) +
        Symp.z ((C.frag.op L).act Λ) ((C.frag.op L).qubit i) else 0 else 0)

/-- The correction at `L` as a Pauli error on the qubits of `C`. -/
noncomputable def corr (L : C.Loc) (Λ : Symp C.Q F2) : Symp C.Q F2 :=
  (C.frag.op L).push (corrU V t lx lz F₁ Bad L Λ)

/-- **The Pauli error on the qubits of `C`** after the locations `pre`, from the input error
`v`: propagation through every location followed by its correction. -/
noncomputable def lam (v : Symp C.Q F2) (pre : List C.Loc) : Symp C.Q F2 :=
  pre.foldl (fun Λ L => (C.frag.op L).act Λ + corr V t lx lz F₁ Bad L Λ) v

/-- The faults of `C`: the correction at every location. -/
noncomputable def faults₀ (v : Symp C.Q F2) (L : C.Loc) : Symp C.Q F2 :=
  corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))

open Classical in
/-- The logical frame left by the preparation `L`: an element of its target within the number
of its faults of the output of its gadget. -/
noncomputable def mPrep (L : C.Loc) : Symp (Fin (C.frag.op L).kind.arity × G.B) F2 :=
  if h : ∃ m ∈ T _, Decodes (blockHat _ V) ((G.gate _).nFaults (gateFaults F₁ L))
    (G.gateEff _ 0 (gateFaults F₁ L)) m then h.choose else 0

open Classical in
/-- The `Z`-type error before the preparation `L` whose image is the logical frame it leaves. -/
noncomputable def uPrep (L : C.Loc) : Symp (Fin (C.frag.op L).kind.arity) F2 :=
  if h : ∃ u, Symp.x u = 0 ∧ (Op.loc _).act u = logFrame lx lz (mPrep V T F₁ L) then h.choose
  else 0

open Classical in
/-- **The input error of `C`**: the `Z`-type errors before the good preparations. -/
noncomputable def vIn : Symp C.Q F2 :=
  ∑ L, if (C.frag.op L).kind.IsPrep ∧ L ∉ Bad then (C.frag.op L).push (uPrep V lx lz T F₁ L)
    else 0

theorem lam_append (v : Symp C.Q F2) (pre : List C.Loc) (L : C.Loc) :
    lam V t lx lz F₁ Bad v (pre ++ [L]) =
      (C.frag.op L).act (lam V t lx lz F₁ Bad v pre) + corr V t lx lz F₁ Bad L
        (lam V t lx lz F₁ Bad v pre) := by
  simp [lam]

/-- The error of `C` before `L`, with the input `v` and the faults `faults₀`, is `lam`. -/
theorem errBefore_faults₀ (v : Symp C.Q F2) (L : C.Loc) :
    C.frag.errBefore v (faults₀ V t lx lz F₁ Bad v) L = lam V t lx lz F₁ Bad v (preLoc L) := by
  have key : ∀ n, (C.frag.order.take n).foldl (errStep C.frag.op (faults₀ V t lx lz F₁ Bad v)) v =
      lam V t lx lz F₁ Bad v (C.frag.order.take n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n < C.frag.order.length
      · have htw := List.takeWhile_ne_getElem C.frag.nodup hn
        rw [take_succ_order hn, List.foldl_append, ih, lam_append, List.foldl_cons,
          List.foldl_nil, errStep, faults₀]
        exact congrArg (fun p => _ + corr V t lx lz F₁ Bad _ (lam V t lx lz F₁ Bad v p)) htw
      · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := C.frag.order)
          (by omega : C.frag.order.length ≤ n)]
  have := key (C.frag.order.idxOf L)
  rwa [← List.takeWhile_ne_eq_take_idxOf (C.frag.mem_order L)] at this

theorem x_vIn : Symp.x (vIn V lx lz T F₁ Bad) = 0 := by
  rw [vIn, map_sum]
  refine Finset.sum_eq_zero fun L _ => ?_
  split_ifs
  · refine Op.x_push_eq_zero _ ?_
    rw [uPrep]
    split_ifs with h
    · exact h.choose_spec.1
    · exact map_zero _
  · exact map_zero _

theorem support_corr (L : C.Loc) (Λ : Symp C.Q F2) :
    Symp.support (corr V t lx lz F₁ Bad L Λ) ⊆ (C.frag.op L).support :=
  Op.support_push _ _

end Construction

/-! ### Faults of the fragments of a rectangle -/

section Faults

variable {Out : Type} {C : Circ Out} {F₁ : G.EncLoc C → Symp (G.EncQ C) F2}

theorem adm_gateFaults (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (L : C.Loc) :
    (G.gate _).Adm univ (gateFaults F₁ L) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun _ => support_comap_subset _ _ (hF _)⟩

theorem adm_ecFaults (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) : G.ec.Adm univ (ecFaults F₁ L j) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun _ => support_comap_subset _ _ (hF _)⟩

theorem nFaults_gateFaults_le (L : C.Loc) :
    (G.gate _).nFaults (gateFaults F₁ L) ≤ cnt F₁ (gateSet (G := G) L) := by
  refine card_le_card_of_injOn (fun g => (⟨L, .inl g⟩ : G.EncLoc C)) (fun g hg => ?_) ?_
  · refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), fun h => ?_⟩
    exact (mem_filter.1 hg).2 (by rw [gateFaults, h, map_zero])
  · intro g _ g' _ h
    simpa using h

theorem nFaults_ecFaults_le (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    G.ec.nFaults (ecFaults F₁ L j) ≤ cnt F₁ (G.ecOn C L (ecQ L j)) := by
  refine card_le_card_of_injOn (fun e => (⟨L, .inr (j, e)⟩ : G.EncLoc C)) (fun e he => ?_) ?_
  · refine mem_filter.2 ⟨mem_ecOn.2 ⟨(j, e), rfl, rfl⟩, fun h => ?_⟩
    exact (mem_filter.1 he).2 (by rw [ecFaults, h, map_zero])
  · intro e _ e' _ h
    simpa using h

theorem lead_eq_of_prev {L L₀ : C.Loc} {q : C.Q} (h : C.frag.prev L q = some L₀) :
    G.lead C L q = G.ecOn C L₀ q := by
  unfold lead; rw [h]

/-- The trailing error correction of a block whose next location is good has at most `t`
faults (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9). -/
theorem cnt_ecOn_le {t : ℕ} {Φ : Finset (G.EncLoc C)} (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L : C.Loc}
    {j : Fin (C.frag.op L).kind.outArity}
    (hj : NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j) :
    cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t := by
  obtain ⟨L', hL', hq, hp⟩ := hj
  obtain ⟨i, -, hi⟩ := mem_map.1 hq
  have := count_le F₁ hΦ hL'
  have hle : cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)) ≤
      ∑ i, cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)) :=
    single_le_sum (f := fun i => cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [show (C.frag.op L').qubit i = ecQ L j from hi, lead_eq_of_prev hp] at hle
  omega

/-- `Gadgets.cnt_ecOn_le` for `t = 1`. -/
theorem cnt_ecOn_le_one {Φ : Finset (G.EncLoc C)} (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L : C.Loc}
    {j : Fin (C.frag.op L).kind.outArity}
    (hj : NextGood (_root_.FT.truncBad (G.exRec C) 1 C.frag.order Φ) L j) :
    cnt F₁ (G.ecOn C L (ecQ L j)) ≤ 1 :=
  cnt_ecOn_le hΦ hj

end Faults

/-! ### Fault tolerance with postselected preparations -/

variable (G) in
/-- **Fault tolerance for `t` errors with postselected preparations** (Gottesman,
Definitions 10.10–10.18 with Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7
and §9): the fields of `Gadgets.IsFT`, with PPP and PCP of the preparation fragments on the
branches accepted by `acc` only. -/
structure IsFTPost (t : ℕ) (V : Submodule F2 (Symp G.B F2))
    (w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2)
    (acc : (k : Kind) → (G.gate k).Branch → Prop) : Prop where
  /-- Error correction: ECRP and ECCP (Definitions 10.16–10.18). -/
  ec : G.ecGadget.IsFTEC V t
  /-- Gates: GPP and GCP block by block (Definitions 10.10 and 10.11). -/
  gate : ∀ k, ¬ k.IsMeas → ¬ k.IsPrep →
    IsBlockGPP (G.gateGadget k) V t ∧ IsBlockGCP (G.gateGadget k) V t (w k)
  /-- Preparations: PPP and PCP on the accepted branches (Definitions 10.13 and 10.14 with
  Section 13.1). -/
  prepPost : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPPPost (acc k) (blockHat k.arity V) t ∧
      (G.prepGadget k).IsPCPPost (acc k) (T k) t
  /-- Measurements: MCP on the record `0` (Definition 10.15). -/
  meas : ∀ k, k.IsMeas → ∀ (r : ℕ) (e l : Symp (Fin k.arity × G.B) F2) (φ : (G.gate k).Branch),
    l ∈ Symp.dual (blockHat k.arity V) → Decodes (blockHat k.arity V) r e l →
      r + (G.measGadget k).faults φ ≤ t → (G.measGadget k).outcome 0 e φ = ideal k 0 l

/-- Fault tolerance gives fault tolerance with postselected preparations for every acceptance
rule (Gottesman, Section 13.1 with an empty verification). -/
theorem IsFT.isFTPost {t : ℕ} {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    (h : G.IsFT t V w T ideal) (acc : (k : Kind) → (G.gate k).Branch → Prop) :
    G.IsFTPost t V w T ideal acc where
  ec := h.ec
  gate := h.gate
  prepPost k hk := ⟨(h.prep k hk).1.isPPPPost _, (h.prep k hk).2.isPCPPost _⟩
  meas := h.meas

section Invariant

variable {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {F₁ : G.EncLoc C → Symp (G.EncQ C) F2} {Φ : Finset (G.EncLoc C)}
  {acc : (k : Kind) → (G.gate k).Branch → Prop}

/-- The last location of `pre` on the qubit `q`. -/
def lastOn (pre : List C.Loc) (q : C.Q) : Option C.Loc :=
  (pre.filter fun L' => decide (q ∈ (C.frag.op L').support)).getLast?

theorem lastOn_append (pre : List C.Loc) (L : C.Loc) (q : C.Q) :
    lastOn (pre ++ [L]) q = if q ∈ (C.frag.op L).support then some L else lastOn pre q := by
  unfold lastOn
  rw [List.filter_append, List.getLast?_append]
  split_ifs with h <;> simp [h]

theorem prev_eq_lastOn (L : C.Loc) (q : C.Q) : C.frag.prev L q = lastOn (preLoc L) q := rfl

theorem comap_corr (L : C.Loc) (Λ : Symp C.Q F2) (Bad : Finset C.Loc) :
    Symp.comap (C.frag.op L).qubit (corr V t lx lz F₁ Bad L Λ) = corrU V t lx lz F₁ Bad L Λ :=
  Op.comap_push _ _

theorem corrU_inl_of_nextGood {Bad : Finset C.Loc} {L : C.Loc} {Λ : Symp C.Q F2}
    {j : Fin (C.frag.op L).kind.outArity} (hj : NextGood Bad L j) :
    corrU V t lx lz F₁ Bad L Λ (.inl (Fin.castLE (Kind.outArity_le_arity _) j)) =
      lx (lfr V t (effOut F₁ L (Fin.castLE (Kind.outArity_le_arity _) j))) +
        Symp.x ((C.frag.op L).act Λ) (ecQ L j) := by
  simp [corrU, not_isMeas_of_outArity j, Symp.mk, hj]

theorem corrU_inr_of_nextGood {Bad : Finset C.Loc} {L : C.Loc} {Λ : Symp C.Q F2}
    {j : Fin (C.frag.op L).kind.outArity} (hj : NextGood Bad L j) :
    corrU V t lx lz F₁ Bad L Λ (.inr (Fin.castLE (Kind.outArity_le_arity _) j)) =
      lz (lfr V t (effOut F₁ L (Fin.castLE (Kind.outArity_le_arity _) j))) +
        Symp.z ((C.frag.op L).act Λ) (ecQ L j) := by
  simp [corrU, not_isMeas_of_outArity j, Symp.mk, hj]

theorem effOut_eq_ecGadget (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) {L : C.Loc}
    (j : Fin (C.frag.op L).kind.outArity) :
    effOut F₁ L (Fin.castLE (Kind.outArity_le_arity _) j) =
      G.ecGadget.out (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L))
        (Fin.castLE (Kind.outArity_le_arity _) j)) ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩ := by
  rw [effOut, rectEff]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

theorem _root_.FTQCLean.Tower.Kind.not_isMeas_of_isPrep {k : Kind} (h : k.IsPrep) : ¬k.IsMeas := by
  cases k <;> simp_all [Kind.IsPrep, Kind.IsMeas]

theorem preLoc_eq_take (L : C.Loc) : preLoc L = C.frag.order.take (C.frag.order.idxOf L) :=
  List.takeWhile_ne_eq_take_idxOf (C.frag.mem_order L)

theorem comap_vIn (hC : ∀ q, C.frag.QubitWF q) {Bad : Finset C.Loc} {L : C.Loc}
    (hp : (C.frag.op L).kind.IsPrep) (hL : L ∉ Bad) :
    Symp.comap (C.frag.op L).qubit (vIn V lx lz T F₁ Bad) = uPrep V lx lz T F₁ L := by
  rw [vIn, map_sum, Finset.sum_eq_single L]
  · rw [ite_eq_left ⟨hp, hL⟩]; exact Op.comap_push _ _
  · intro L' _ hne
    split_ifs with h
    · funext s
      rcases s with j | j <;>
      · have hn : (C.frag.op L).qubit j ∉ (C.frag.op L').support := fun hm =>
          hne ((hC _).eq_of_isPrep h.1 hp hm (mem_map_of_mem _ (mem_univ j)))
        first
        | exact (Op.push_apply_of_notMem _ _ hn).1
        | exact (Op.push_apply_of_notMem _ _ hn).2
    · exact map_zero _
  · intro h; exact absurd (mem_univ L) h

/-- **The invariant, with postselected preparations**: after the locations `pre` (a prefix of the
time order), on every qubit not yet touched the error is the input error and the effective frame
vanishes; on a qubit whose next location is good, the effective frame of its block passes the
filter of the faults of its last error correction and the error is the logical frame of the
block. -/
theorem invariantP (hFT : G.IsFTPost t V w T ideal acc) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0) (v : Symp C.Q F2) (n : ℕ) (q : C.Q) :
    let Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ
    let pre := C.frag.order.take n
    (lastOn pre q = none → lam V t lx lz F₁ Bad v pre (.inl q) = v (.inl q) ∧
      lam V t lx lz F₁ Bad v pre (.inr q) = v (.inr q) ∧ effAfter F₁ pre q = 0) ∧
    ∀ (L₀ : C.Loc) (j : Fin (C.frag.op L₀).kind.outArity), lastOn pre q = some L₀ →
      ecQ L₀ j = q → NextGood Bad L₀ j →
        PassesFilter V (cnt F₁ (G.ecOn C L₀ q)) (effAfter F₁ pre q) ∧
        lam V t lx lz F₁ Bad v pre (.inl q) = lx (lfr V t (effAfter F₁ pre q)) ∧
        lam V t lx lz F₁ Bad v pre (.inr q) = lz (lfr V t (effAfter F₁ pre q)) := by
  intro Bad pre
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun L₀ j h => ?_⟩
    simp [pre, lastOn] at h
  | succ n ih =>
    by_cases hn : n < C.frag.order.length
    swap
    · have e : C.frag.order.take (n + 1) = C.frag.order.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp only [pre, e]
      exact ih q
    obtain ⟨L, hLn⟩ : ∃ L, C.frag.order[n] = L := ⟨_, rfl⟩
    have htw : preLoc L = C.frag.order.take n := hLn ▸ List.takeWhile_ne_getElem C.frag.nodup hn
    simp only [pre]
    rw [take_succ_order hn, hLn, lastOn_append, lam_append, effAfter_append, ← htw]
    have ih' := ih q
    simp only at ih'
    rw [← htw] at ih'
    by_cases hq : q ∈ (C.frag.op L).support
    · -- `q` is a qubit of `L`
      obtain ⟨i, -, rfl⟩ := mem_map.1 hq
      rw [ite_eq_left hq]
      refine ⟨fun h => absurd h (Option.some_ne_none _), fun L₀ j hL₀ hj hgood => ?_⟩
      have hLL : L = L₀ := Option.some_inj.1 hL₀
      subst hLL
      have hij : Fin.castLE (Kind.outArity_le_arity _) j = i := (C.frag.op L).qubit.injective hj
      subst hij
      have hE : effStep F₁ (effAfter F₁ (preLoc L)) L (ecQ L j) = effOut F₁ L
          (Fin.castLE (Kind.outArity_le_arity _) j) :=
        (C.frag.op L).qubit.injective.extend_apply _ _ _
      rw [hE]
      have hout := effOut_eq_ecGadget hF j
      have hc := cnt_ecOn_le hΦ hgood
      have hfa := (nFaults_ecFaults_le (F₁ := F₁) L j)
      have hrp : PassesFilter V (G.ec.nFaults (ecFaults F₁ L j)) (G.ecGadget.out
          (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L))
            (Fin.castLE (Kind.outArity_le_arity _) j)) ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩) :=
        hFT.ec.ecrp _ ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩ (hfa.trans hc)
      refine ⟨hout ▸ hrp.mono hfa, ?_, ?_⟩
      · have h1 : corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
            (.inl ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j))) =
            corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
              (.inl (Fin.castLE (Kind.outArity_le_arity _) j)) :=
          congrFun (comap_corr L _ Bad) (.inl _)
        rw [Pi.add_apply, h1, corrU_inl_of_nextGood hgood]
        exact (add_left_comm _ _ _).trans ((congrArg _ (f2_add_self _)).trans (add_zero _))
      · have h1 : corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
            (.inr ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j))) =
            corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
              (.inr (Fin.castLE (Kind.outArity_le_arity _) j)) :=
          congrFun (comap_corr L _ Bad) (.inr _)
        rw [Pi.add_apply, h1, corrU_inr_of_nextGood hgood]
        exact (add_left_comm _ _ _).trans ((congrArg _ (f2_add_self _)).trans (add_zero _))
    · -- `q` is not a qubit of `L`
      rw [ite_eq_right hq]
      have hact := Op.act_apply_of_notMem (C.frag.op L) hq (lam V t lx lz F₁ Bad v (preLoc L))
      have hpush := Op.push_apply_of_notMem (C.frag.op L)
        (corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))) hq
      have hE : effStep F₁ (effAfter F₁ (preLoc L)) L q = effAfter F₁ (preLoc L) q :=
        Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hq (hi ▸ mem_map_of_mem _ (mem_univ i))
      have hl : ∀ c : C.Q ⊕ C.Q, (c = .inl q ∨ c = .inr q) →
          ((C.frag.op L).act (lam V t lx lz F₁ Bad v (preLoc L)) +
            corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))) c =
          lam V t lx lz F₁ Bad v (preLoc L) c := by
        rintro c (rfl | rfl)
        · rw [Pi.add_apply, hact.1]; exact (congrArg _ hpush.1).trans (add_zero _)
        · rw [Pi.add_apply, hact.2]; exact (congrArg _ hpush.2).trans (add_zero _)
      rw [hl _ (Or.inl rfl), hl _ (Or.inr rfl), hE]
      exact ih'

/-! ### A good truncated exRec needs no correction -/

/-- **The output blocks of a good rectangle**: if the gate gadget leaves a frame within `r`
errors of a logical frame `m` whose logical frame is the image of the error of `C` before `L`,
and the counted trailing error corrections keep the count at most `t`, no correction is
needed at `L`. -/
theorem corrU_eq_zero_of_midP (hFT : G.IsFTPost t V w T ideal acc) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) {Bad : Finset C.Loc} {L : C.Loc}
    (hm : ¬(C.frag.op L).kind.IsMeas) {Λ : Symp C.Q F2} {r : ℕ}
    {m : Symp (Fin (C.frag.op L).kind.arity × G.B) F2}
    (hmd : m ∈ Symp.dual (blockHat _ V))
    (hmid : ∀ i, Decodes V r (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L)) i)
      (blockFrame m i))
    (hlogm : logFrame lx lz m = (Op.loc _).act (Symp.comap (C.frag.op L).qubit Λ))
    (hcount : ∀ j, NextGood Bad L j → r + cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t) :
    corrU V t lx lz F₁ Bad L Λ = 0 := by
  have hj : ∀ j, NextGood Bad L j →
      lx (lfr V t (effOut F₁ L (Fin.castLE (Kind.outArity_le_arity _) j))) =
        Symp.x ((C.frag.op L).act Λ) (ecQ L j) ∧
      lz (lfr V t (effOut F₁ L (Fin.castLE (Kind.outArity_le_arity _) j))) =
        Symp.z ((C.frag.op L).act Λ) (ecQ L j) := by
    intro j hg
    set i := Fin.castLE (Kind.outArity_le_arity (C.frag.op L).kind) j
    have hfa := nFaults_ecFaults_le (F₁ := F₁) L j
    have hc := hcount j hg
    have hdec := hFT.ec.decodes hlog.iso hd (mem_dual_blockHat.1 hmd i)
      (hmid i) (r := r) (φ := ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
      ((Nat.add_le_add_left hfa r).trans hc)
    rw [← effOut_eq_ecGadget hF j] at hdec
    obtain ⟨h1, h2⟩ := hlog.lfr_spec hd (mem_dual_blockHat.1 hmd i) hdec (hfa.trans (by omega))
    have hcomap := Op.comap_act_map (Op.loc (C.frag.op L).kind) (C.frag.op L).qubit Λ
    rw [← hcomap] at hlogm
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · exact congrFun (congrArg Symp.x hlogm) i
    · exact congrFun (congrArg Symp.z hlogm) i
  funext s
  rcases s with i | i
  · simp only [corrU, ite_eq_right hm, Symp.mk, Sum.elim_inl, Pi.zero_apply]
    split_ifs with h hg
    · have := (hj ⟨i, h⟩ hg).1
      exact (congrArg (· + _) this).trans (f2_add_self _)
    · rfl
    · rfl
  · simp only [corrU, ite_eq_right hm, Symp.mk, Sum.elim_inr, Pi.zero_apply]
    split_ifs with h hg
    · have := (hj ⟨i, h⟩ hg).2
      exact (congrArg (· + _) this).trans (f2_add_self _)
    · rfl
    · rfl

/-- **An input block of a good rectangle** that is not prepared by it: its effective frame
decodes, with the faults of its leading error correction, to a logical frame whose logical
coordinates are the error on its qubit. -/
theorem input_decodesP (hFT : G.IsFTPost t V w T ideal acc) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hp : ¬(C.frag.op L).kind.IsPrep) (i : Fin (C.frag.op L).kind.arity) :
    ∃ l ∈ Symp.dual V, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i)))
      (effAfter F₁ (preLoc L) ((C.frag.op L).qubit i)) l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)
        (.inl ((C.frag.op L).qubit i)) = lx l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)
        (.inr ((C.frag.op L).qubit i)) = lz l := by
  have hqL : (C.frag.op L).qubit i ∈ (C.frag.op L).support := mem_map_of_mem _ (mem_univ i)
  obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.1 ((hC _).prev_ne_none hp hqL)
  have hm₀ := (hC _).not_isMeas_of_prev hqL hL₀
  obtain ⟨i₀, -, hi₀⟩ := mem_map.1 (C.frag.prev_eq_some hL₀).2
  have hlt : i₀.val < (C.frag.op L₀).kind.outArity := by
    simp only [Kind.outArity, hm₀, ↓reduceIte]; exact i₀.isLt
  have hj : ecQ L₀ ⟨i₀, hlt⟩ = (C.frag.op L).qubit i := (congrArg _ (Fin.ext rfl)).trans hi₀
  have hgood : NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L₀ ⟨i₀, hlt⟩ :=
    ⟨L, hL, by rw [hj]; exact hqL, by rw [hj]; exact hL₀⟩
  have hinv := (invariantP (lx := lx) (lz := lz) hFT hF hΦ v (C.frag.order.idxOf L)
    ((C.frag.op L).qubit i)).2 L₀ ⟨i₀, hlt⟩
  rw [← preLoc_eq_take] at hinv
  obtain ⟨hpf, hx, hz⟩ := hinv (by rw [← prev_eq_lastOn]; exact hL₀) hj hgood
  obtain ⟨l, hl, hdec⟩ := hpf.exists_decodes
  have hc := cnt_ecOn_le hΦ hgood
  rw [hj] at hc
  obtain ⟨h1, h2⟩ := hlog.lfr_spec hd hl hdec hc
  refine ⟨l, hl, ?_, hx.trans h1, hz.trans h2⟩
  rw [lead_eq_of_prev hL₀]
  exact hdec

/-- **The input blocks of a good rectangle** that is not a preparation decode together, with the
faults of the leading error corrections, to a logical frame whose logical frame is the error
before the rectangle on its qubits. -/
theorem input_gatherP (hFT : G.IsFTPost t V w T ideal acc) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hp : ¬(C.frag.op L).kind.IsPrep) :
    ∃ m ∈ Symp.dual (blockHat _ V), Decodes (blockHat _ V)
      (∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (effIn F₁ L) m ∧
      (∀ i, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (blockFrame (effIn F₁ L) i)
        (blockFrame m i)) ∧
      logFrame lx lz m = Symp.comap (C.frag.op L).qubit
        (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)) := by
  choose l hl hdec hx hz using input_decodesP hFT hd hlog hF hΦ hC v hL hp
  refine ⟨gatherFrame l, mem_dual_blockHat.2 fun j => by rw [blockFrame_gatherFrame]; exact hl j,
    decodes_gatherFrame hdec, fun i => ?_, ?_⟩
  · rw [blockFrame_gatherFrame]
    exact (blockFrame_gatherFrame (fun j => effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)) i).symm
      ▸ hdec i
  funext s
  rcases s with j | j
  · change lx (blockFrame (gatherFrame l) j) = _
    rw [blockFrame_gatherFrame, ← hx j]; rfl
  · change lz (blockFrame (gatherFrame l) j) = _
    rw [blockFrame_gatherFrame, ← hz j]; rfl


open Classical in
/-- **A good truncated exRec needs no correction** (Aliferis–Gottesman–Preskill,
quant-ph/0504218, Lemma 2 and §5; Gottesman, Theorem 14.6): at a location whose truncated exRec
is good, the error built along `C` from the input error `vIn` is carried by the operation of the
location as the frame gadgets carry the logical frames of its blocks, and a measurement records
the change of its decoded outcome. -/
theorem corrU_eq_zeroP (hFT : G.IsFTPost t V w T ideal acc) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hacc : (C.frag.op L).kind.IsPrep → acc _ ⟨gateFaults F₁ L,
      adm_gateFaults hF L⟩) :
    corrU V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L
      (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
        (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) (preLoc L)) =
          0 := by
  set Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ with hBad
  set v := vIn V lx lz T F₁ Bad
  have hcnt := count_le F₁ hΦ hL
  rw [← hBad] at hcnt
  have hgate := nFaults_gateFaults_le (F₁ := F₁) L
  have hec : ∀ j, NextGood Bad L j → cnt F₁ (G.ecOn C L (ecQ L j)) ≤
      ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j)) := fun j hj =>
    single_le_sum (f := fun j => cnt F₁ (G.ecOn C L (ecQ L j))) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨mem_univ j, hj⟩)
  by_cases hp : (C.frag.op L).kind.IsPrep
  · -- a preparation
    have hm := Kind.not_isMeas_of_isPrep hp
    have hzero : ∀ i, lam V t lx lz F₁ Bad v (preLoc L) (.inl ((C.frag.op L).qubit i)) =
          v (.inl ((C.frag.op L).qubit i)) ∧
        lam V t lx lz F₁ Bad v (preLoc L) (.inr ((C.frag.op L).qubit i)) =
          v (.inr ((C.frag.op L).qubit i)) ∧
        effAfter F₁ (preLoc L) ((C.frag.op L).qubit i) = 0 := by
      intro i
      have hinv := (invariantP (lx := lx) (lz := lz) hFT hF hΦ v (C.frag.order.idxOf L)
        ((C.frag.op L).qubit i)).1
      rw [← preLoc_eq_take] at hinv
      have hn : C.frag.prev L ((C.frag.op L).qubit i) = none :=
        (hC _).prev_eq_none_of_isPrep hp (mem_map_of_mem _ (mem_univ i))
      exact hinv hn
    have heff : effIn F₁ L = 0 := by
      funext s
      rcases s with ⟨j, b⟩ | ⟨j, b⟩
      · change Symp.x (effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)) b = 0
        rw [(hzero j).2.2]; rfl
      · change Symp.z (effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)) b = 0
        rw [(hzero j).2.2]; rfl
    have hcomap : Symp.comap (C.frag.op L).qubit (lam V t lx lz F₁ Bad v (preLoc L)) =
        uPrep V lx lz T F₁ L := by
      rw [← comap_vIn hC hp hL]
      funext s
      rcases s with j | j
      · exact (hzero j).1
      · exact (hzero j).2.1
    have hfa : (G.gate _).nFaults (gateFaults F₁ L) ≤ t := by omega
    obtain ⟨f, hf, hmf⟩ := PrepGadget.decodes_of_isPPP_of_isPCP (blockHat_le_dual hlog.iso)
      (hlog.T_ge _ hp) (hlog.T_le _ hp) (distGE_blockHat hd)
      ((PrepGadget.isPPPPost_iff_restrict _ _ _).1 (hFT.prepPost _ hp).1)
      ((PrepGadget.isPCPPost_iff_restrict _ _ _ _).1 (hFT.prepPost _ hp).2)
      ⟨⟨gateFaults F₁ L, adm_gateFaults hF L⟩, hacc hp⟩ hfa
    rw [add_zero] at hmf
    have hex : ∃ m ∈ T _, Decodes (blockHat _ V) ((G.gate _).nFaults (gateFaults F₁ L))
        (G.gateEff _ 0 (gateFaults F₁ L)) m :=
      ⟨_, hmf, f, hf, by convert Submodule.zero_mem _; exact f2_add_self _⟩
    have hmP : mPrep V T F₁ L ∈ T _ ∧ Decodes (blockHat _ V)
        ((G.gate _).nFaults (gateFaults F₁ L)) (G.gateEff _ 0 (gateFaults F₁ L))
        (mPrep V T F₁ L) := by
      unfold mPrep
      split_ifs
      exact hex.choose_spec
    have hu : (Op.loc _).act (uPrep V lx lz T F₁ L) = logFrame lx lz (mPrep V T F₁ L) := by
      have hex' := hlog.T_logical _ hp _ hmP.1
      unfold uPrep
      split_ifs
      exact hex'.choose_spec.2
    refine corrU_eq_zero_of_midP hFT hd hlog hF hm (hlog.T_le _ hp hmP.1)
      (fun i => decodes_blockFrame (heff ▸ hmP.2) i) ?_
      fun j hj => ?_
    · rw [hcomap, hu]
    · have := hec j hj
      omega
  · obtain ⟨m₀, hm₀d, hm₀, hm₀b, hlog₀⟩ := input_gatherP hFT hd hlog hF hΦ hC v hL hp
    have hrs : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) +
        (G.gate _).nFaults (gateFaults F₁ L) ≤ t := by omega
    by_cases hm : (C.frag.op L).kind.IsMeas
    · -- a measurement
      have hmcp := hFT.meas _ hm _ (effIn F₁ L) m₀ ⟨gateFaults F₁ L, adm_gateFaults hF L⟩
        hm₀d hm₀ hrs
      have hout : outcome F₁ L = (C.frag.op L).bit (lam V t lx lz F₁ Bad v (preLoc L)) := by
        have h1 : outcome F₁ L = (G.measGadget _).outcome 0 (effIn F₁ L)
            ⟨gateFaults F₁ L, adm_gateFaults hF L⟩ := by
          change _ = G.readout _ 0 (0 + _)
          rw [zero_add]; rfl
        rw [h1, hmcp, hlog.ideal_logical _ hm _ hm₀d, hlog₀]
        exact (Op.bit_map (Op.loc _) (C.frag.op L).qubit _).symm
      simp only [corrU, ite_eq_left hm]
      rw [hout, f2_add_self, zero_smul]
    · -- a gate
      have hmid := (hFT.gate _ hm hp).2.decodes (hFT.gate _ hm hp).1 hlog.iso hd
        (fun l hl j => mem_dual_blockHat.1 (hlog.w_dual _ hm hp l (mem_dual_blockHat.2 hl)) j)
        (fun j => mem_dual_blockHat.1 hm₀d j) hm₀b
        (φ := ⟨gateFaults F₁ L, adm_gateFaults hF L⟩) hrs
      refine corrU_eq_zero_of_midP hFT hd hlog hF hm (hlog.w_dual _ hm hp _ hm₀d) hmid ?_
        fun j hj => ?_
      · rw [hlog.w_logical _ hm hp _ hm₀d, hlog₀]
      · have := hec j hj
        change _ + (G.gate _).nFaults (gateFaults F₁ L) + _ ≤ t
        omega

/-- **The invariant**: after the locations `pre` (a prefix of the time order), on every qubit
not yet touched the error is the input error and the effective frame vanishes; on a qubit whose
next location is good, the effective frame of its block passes the filter of the faults of its
last error correction and the error is the logical frame of the block. -/
theorem invariant (hFT : G.IsFT t V w T ideal) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0) (v : Symp C.Q F2) (n : ℕ) (q : C.Q) :
    let Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ
    let pre := C.frag.order.take n
    (lastOn pre q = none → lam V t lx lz F₁ Bad v pre (.inl q) = v (.inl q) ∧
      lam V t lx lz F₁ Bad v pre (.inr q) = v (.inr q) ∧ effAfter F₁ pre q = 0) ∧
    ∀ (L₀ : C.Loc) (j : Fin (C.frag.op L₀).kind.outArity), lastOn pre q = some L₀ →
      ecQ L₀ j = q → NextGood Bad L₀ j →
        PassesFilter V (cnt F₁ (G.ecOn C L₀ q)) (effAfter F₁ pre q) ∧
        lam V t lx lz F₁ Bad v pre (.inl q) = lx (lfr V t (effAfter F₁ pre q)) ∧
        lam V t lx lz F₁ Bad v pre (.inr q) = lz (lfr V t (effAfter F₁ pre q)) :=
  invariantP (hFT.isFTPost fun _ _ => True) hF hΦ v n q

/-- **The output blocks of a good rectangle**: if the gate gadget leaves a frame within `r`
errors of a logical frame `m` whose logical frame is the image of the error of `C` before `L`,
and the counted trailing error corrections keep the count at most `t`, no correction is
needed at `L`. -/
theorem corrU_eq_zero_of_mid (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) {Bad : Finset C.Loc} {L : C.Loc}
    (hm : ¬(C.frag.op L).kind.IsMeas) {Λ : Symp C.Q F2} {r : ℕ}
    {m : Symp (Fin (C.frag.op L).kind.arity × G.B) F2}
    (hmd : m ∈ Symp.dual (blockHat _ V))
    (hmid : ∀ i, Decodes V r (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L)) i)
      (blockFrame m i))
    (hlogm : logFrame lx lz m = (Op.loc _).act (Symp.comap (C.frag.op L).qubit Λ))
    (hcount : ∀ j, NextGood Bad L j → r + cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t) :
    corrU V t lx lz F₁ Bad L Λ = 0 :=
  corrU_eq_zero_of_midP (hFT.isFTPost fun _ _ => True) hd hlog hF hm hmd hmid hlogm hcount

/-- **An input block of a good rectangle** that is not prepared by it: its effective frame
decodes, with the faults of its leading error correction, to a logical frame whose logical
coordinates are the error on its qubit. -/
theorem input_decodes (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hp : ¬(C.frag.op L).kind.IsPrep) (i : Fin (C.frag.op L).kind.arity) :
    ∃ l ∈ Symp.dual V, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i)))
      (effAfter F₁ (preLoc L) ((C.frag.op L).qubit i)) l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)
        (.inl ((C.frag.op L).qubit i)) = lx l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)
        (.inr ((C.frag.op L).qubit i)) = lz l :=
  input_decodesP (hFT.isFTPost fun _ _ => True) hd hlog hF hΦ hC v hL hp i

/-- **The input blocks of a good rectangle** that is not a preparation decode together, with the
faults of the leading error corrections, to a logical frame whose logical frame is the error
before the rectangle on its qubits. -/
theorem input_gather (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hp : ¬(C.frag.op L).kind.IsPrep) :
    ∃ m ∈ Symp.dual (blockHat _ V), Decodes (blockHat _ V)
      (∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (effIn F₁ L) m ∧
      (∀ i, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (blockFrame (effIn F₁ L) i)
        (blockFrame m i)) ∧
      logFrame lx lz m = Symp.comap (C.frag.op L).qubit
        (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)) :=
  input_gatherP (hFT.isFTPost fun _ _ => True) hd hlog hF hΦ hC v hL hp

open Classical in
/-- **A good truncated exRec needs no correction** (Aliferis–Gottesman–Preskill,
quant-ph/0504218, Lemma 2 and §5; Gottesman, Theorem 14.6): at a location whose truncated exRec
is good, the error built along `C` from the input error `vIn` is carried by the operation of the
location as the frame gadgets carry the logical frames of its blocks, and a measurement records
the change of its decoded outcome. -/
theorem corrU_eq_zero (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ) :
    corrU V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L
      (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
        (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) (preLoc L)) =
          0 :=
  corrU_eq_zeroP (hFT.isFTPost fun _ _ => True) hd hlog hF hΦ hC hL fun _ => trivial

end Invariant


/-! ### Frame covariance -/

section Frame

variable {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {acc : (k : Kind) → (G.gate k).Branch → Prop}

/-- The bit recorded at `L` on the error before it plus its correction is the change of the
decoded outcome of `L`. -/
theorem bit_add_corr (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (Bad : Finset C.Loc) (L : C.Loc)
    (Λ : Symp C.Q F2) :
    (C.frag.op L).bit (Λ + corr V t lx lz F₁ Bad L Λ) =
      if (C.frag.op L).kind.IsMeas then outcome F₁ L else 0 := by
  split_ifs with hm
  · have hb : (C.frag.op L).bit (corr V t lx lz F₁ Bad L Λ) =
        (Op.loc _).bit (corrU V t lx lz F₁ Bad L Λ) := by
      rw [← comap_corr L Λ Bad]
      exact Op.bit_map (Op.loc _) (C.frag.op L).qubit _
    rw [Op.bit_add, hb]
    simp only [corrU, ite_eq_left hm]
    rw [Op.loc_bit_smul_of_isMeas hm, add_comm (outcome F₁ L), ← add_assoc, f2_add_self,
      zero_add]
  · exact Op.bit_of_not_isMeas hm _

/-- **Frame covariance of one level of encoding with postselected preparations** (the
`hframe` hypothesis of `Gadgets.levelReduces_compile_of_frame`; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5, §7 and §9; Gottesman, Theorems 14.1 and 14.6 with Section 14.5.2). As
`Gadgets.hframe_of_isFT`, with PPP and PCP of the preparations only on the branches accepted by
`acc` (`Gadgets.IsFTPost`), for a fault whose preparation branches at the good truncated exRecs
are accepted (`hacc`). -/
theorem hframe_of_isFTPost {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
    (hFT : G.IsFTPost t V w T ideal acc) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (hC : C.frag.WellFormed)
    (hR : ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 → G.RecordsIdeal R Rec C s₁)
    (Φ : Finset (G.EncLoc C)) (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₁ : (G.compile C).frag.Adm Φ F₁)
    (hacc : ∀ L, L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ →
      (C.frag.op L).kind.IsPrep → acc _ ⟨gateFaults F₁ L,
        adm_gateFaults hF₁.2 L⟩) :
    ∃ F₀ v, C.frag.Adm (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
      ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        G.decode C (s₁ + encFlip F₁) = G.decode C s₁ + C.frag.flipIn v F₀ := by
  have hCq := (Frag.wellFormed_iff _).1 hC
  refine ⟨faults₀ V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
      (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)),
    vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ),
    ⟨fun L hL => ?_, fun L => support_corr V t lx lz F₁ _ L _⟩, x_vIn V lx lz T F₁ _,
    fun s₁ hs₁ => ?_⟩
  · change (C.frag.op L).push (corrU V t lx lz F₁ _ L _) = 0
    rw [corrU_eq_zeroP hFT hd hlog hF₁.2 hF₁.1 hCq hL (hacc L hL), Op.push_zero]
  · funext L
    change G.decode C (s₁ + encFlip F₁) L = G.decode C s₁ L + C.frag.flipIn _ _ L
    rw [decode_add_flip hT hF₁.2 (hR s₁ hs₁) L, Frag.flipIn_eq, errBefore_faults₀, faults₀,
      bit_add_corr]
    rfl

/-- **Frame covariance of one level of encoding from fault-tolerant gadgets** (the `hframe`
hypothesis of `Gadgets.levelReduces_compile_of_frame`; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5 and §9; Gottesman, Theorems 14.1 and 14.6). If the code has distance at
least `2 t + 1`, the gadgets are fault tolerant for `t` errors (`Gadgets.IsFT t`) with logical
action `Gadgets.IsFrameLogical`, the classical rules
are frame-aware and additive on the ideal records (`Gadgets.IsTracked`), `C` is well formed and its
ideal encoded records are code-space records (`Gadgets.RecordsIdeal`), then every admissible
fault of `compile C` on `Φ` has an admissible fault of `C` on the truncated exRecs with more
than `t` faults and a
`Z`-type input error whose flip it decodes to on the ideal records. -/
theorem hframe_of_isFT {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (hC : C.frag.WellFormed)
    (hR : ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 → G.RecordsIdeal R Rec C s₁)
    (Φ : Finset (G.EncLoc C)) (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₁ : (G.compile C).frag.Adm Φ F₁) :
    ∃ F₀ v, C.frag.Adm (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
      ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        G.decode C (s₁ + encFlip F₁) = G.decode C s₁ + C.frag.flipIn v F₀ :=
  hframe_of_isFTPost (hFT.isFTPost fun _ _ => True) hd hlog hT hC hR Φ F₁ hF₁
    fun _ _ _ => trivial

end Frame

end Gadgets

/-! ### The threshold theorem -/

namespace Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for iterated encoding by fault-tolerant gadgets** (Gottesman,
Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, Theorem 1 for `t = 1` and §9 for
general `t`). If the gadgets are well formed, fault tolerant for `t` errors (`Gadgets.IsFT t`)
for a code of distance at least `2 t + 1`, with logical action `Gadgets.IsFrameLogical`, with
frame-aware classical rules additive on the ideal records (`Gadgets.IsTracked`), and one level of
encoding of every well-formed circuit has noiseless simulation (`hlaw`) with code-space ideal
records (`Gadgets.RecordsIdeal`), then for every well-formed circuit `C₀` the tower
`k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`exRecBound.choose (t + 1) * p ^ t < 1`. -/
theorem IsWellFormed.toleratesRate_iterate_of_isFT {G : Gadgets} (hG : G.IsWellFormed) {t : ℕ}
    {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hR : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
      G.RecordsIdeal R Rec C s₁)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  hG.toleratesRate_iterate_of_frame t hlaw
    (fun C hC Φ F₁ hF₁ => hframe_of_isFT hFT hd hlog hT hC (hR C hC) Φ F₁ hF₁) C₀ hC₀ hp hθ

end Gadgets

end FTQCLean.Tower
