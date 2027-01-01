/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.FrameReduction

/-!
# Frame covariance with postselected error correction

An error-correction gadget built from verified ancillas (Steane error correction with
ancillas checked and rejected on a nontrivial syndrome; Gottesman, Section 13.1 and
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7) satisfies ECRP and ECCP
only on the branches whose ancillas are accepted. This file restates the truncated-exRec
argument of `FTQCLean.FT.Tower.Gadgets.FrameReduction` for such gadgets:

* `PauliFrame.ECGadget.restrict`: an error-correction gadget on its accepted branches;
* `Gadgets.IsFTPostE`: the fields of `Gadgets.IsFTPost`, with ECRP and ECCP of error correction
  on the branches accepted by a rule `accE` only;
* `Gadgets.hframe_of_isFTPostE`: frame covariance for a fault whose preparation branches at the
  good truncated exRecs, and whose error-correction branches followed by a good truncated
  exRec, are accepted. The proofs are those of `Gadgets.invariantP`, `Gadgets.corrU_eq_zeroP`
  and `Gadgets.hframe_of_isFTPost`, with the acceptance of the error corrections carried along:
  every error correction to which ECRP or ECCP is applied there is followed by a good location.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §§3–5, §7 and §9; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 13.1, Section 14.5.2,
Procedure 14.1, Theorems 14.1 and 14.6.

**Scope restriction:** the statements are in the Pauli-frame model of
`FTQCLean.FT.Tower.Gadgets.FrameGadget`, with the scope restrictions of
`FTQCLean.FT.Tower.Gadgets.Compile`.
-/

open Finset PauliFrame

namespace PauliFrame

variable {ι Φ : Type*} [Fintype ι]

/-- **An error-correction gadget on its accepted branches** (Gottesman, Definitions 10.16–10.18
with Section 13.1): the branches are those accepted by `A`. -/
def ECGadget.restrict (G : ECGadget ι Φ) (A : Φ → Prop) : ECGadget ι {φ // A φ} where
  out e φ := G.out e φ.val
  faults φ := G.faults φ.val

/-- A fault-tolerant error-correction gadget is fault tolerant on every set of accepted
branches. -/
theorem ECGadget.IsFTEC.restrict {G : ECGadget ι Φ} {V : Submodule F2 (Symp ι F2)} {t : ℕ}
    (h : G.IsFTEC V t) (A : Φ → Prop) : (G.restrict A).IsFTEC V t where
  ecrp e φ hφ := h.ecrp e φ.val hφ
  eccp r e l φ hl hd hr := h.eccp r e l φ.val hl hd hr

end PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets)

/-- **Fault tolerance for `t` errors with postselected preparations and postselected error
correction** (Gottesman, Definitions 10.10–10.18 with Section 13.1; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9): the fields of `Gadgets.IsFTPost`, with ECRP and ECCP of the
error-correction fragment on the branches accepted by `accE` only. -/
structure IsFTPostE (t : ℕ) (V : Submodule F2 (Symp G.B F2))
    (w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2)
    (acc : (k : Kind) → (G.gate k).Branch → Prop) (accE : G.ec.Branch → Prop) : Prop where
  /-- Error correction: ECRP and ECCP on the accepted branches (Definitions 10.16–10.18 with
  Section 13.1). -/
  ec : (G.ecGadget.restrict accE).IsFTEC V t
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

section Invariant

variable {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {F₁ : G.EncLoc C → Symp (G.EncQ C) F2} {Φ : Finset (G.EncLoc C)}
  {acc : (k : Kind) → (G.gate k).Branch → Prop} {accE : G.ec.Branch → Prop}

variable {G}

/-- **The invariant, with postselected preparations**: after the locations `pre` (a prefix of the
time order), on every qubit not yet touched the error is the input error and the effective frame
vanishes; on a qubit whose next location is good, the effective frame of its block passes the
filter of the faults of its last error correction and the error is the logical frame of the
block. -/
theorem invariantPE (hFT : G.IsFTPostE t V w T ideal acc accE) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hEC : ∀ L j, NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩) (v : Symp C.Q F2) (n : ℕ) (q : C.Q) :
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
        hFT.ec.ecrp _ ⟨⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩, hEC L j hgood⟩ (hfa.trans hc)
      refine ⟨hout ▸ hrp.mono hfa, ?_, ?_⟩
      · have h1 : corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
            (.inl ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j))) =
            corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
              (.inl (Fin.castLE (Kind.outArity_le_arity _) j)) :=
          congrFun (comap_corr L _ Bad) (.inl _)
        rw [Pi.add_apply, h1, corrU_inl_of_nextGood hgood]
        exact (add_left_comm _ _ _).trans ((congrArg _ (ZModModule.add_self _)).trans (add_zero _))
      · have h1 : corr V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
            (.inr ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j))) =
            corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v (preLoc L))
              (.inr (Fin.castLE (Kind.outArity_le_arity _) j)) :=
          congrFun (comap_corr L _ Bad) (.inr _)
        rw [Pi.add_apply, h1, corrU_inr_of_nextGood hgood]
        exact (add_left_comm _ _ _).trans ((congrArg _ (ZModModule.add_self _)).trans (add_zero _))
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
theorem corrU_eq_zero_of_midPE (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) {Bad : Finset C.Loc} {L : C.Loc}
    (hm : ¬(C.frag.op L).kind.IsMeas) {Λ : Symp C.Q F2} {r : ℕ}
    {m : Symp (Fin (C.frag.op L).kind.arity × G.B) F2}
    (hmd : m ∈ Symp.dual (blockHat _ V))
    (hmid : ∀ i, Decodes V r (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L)) i)
      (blockFrame m i))
    (hlogm : logFrame lx lz m = (Op.loc _).act (Symp.comap (C.frag.op L).qubit Λ))
    (hcount : ∀ j, NextGood Bad L j → r + cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t)
    (hEC : ∀ j, NextGood Bad L j → accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩) :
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
      (hmid i) (r := r) (φ := ⟨⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩, hEC j hg⟩)
      ((Nat.add_le_add_left hfa r).trans hc)
    change Decodes V _ (G.ecGadget.out _ ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩) _ at hdec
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
      exact (congrArg (· + _) this).trans (ZModModule.add_self _)
    · rfl
    · rfl
  · simp only [corrU, ite_eq_right hm, Symp.mk, Sum.elim_inr, Pi.zero_apply]
    split_ifs with h hg
    · have := (hj ⟨i, h⟩ hg).2
      exact (congrArg (· + _) this).trans (ZModModule.add_self _)
    · rfl
    · rfl

/-- **An input block of a good rectangle** that is not prepared by it: its effective frame
decodes, with the faults of its leading error correction, to a logical frame whose logical
coordinates are the error on its qubit. -/
theorem input_decodesPE (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hEC : ∀ L j, NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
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
  have hinv := (invariantPE (lx := lx) (lz := lz) hFT hF hΦ hEC v (C.frag.order.idxOf L)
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
theorem input_gatherPE (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hEC : ∀ L j, NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hp : ¬(C.frag.op L).kind.IsPrep) :
    ∃ m ∈ Symp.dual (blockHat _ V), Decodes (blockHat _ V)
      (∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (effIn F₁ L) m ∧
      (∀ i, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (blockFrame (effIn F₁ L) i)
        (blockFrame m i)) ∧
      logFrame lx lz m = Symp.comap (C.frag.op L).qubit
        (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v (preLoc L)) := by
  choose l hl hdec hx hz using input_decodesPE hFT hd hlog hF hΦ hEC hC v hL hp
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
theorem corrU_eq_zeroPE (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hEC : ∀ L j, NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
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
    have hm := Kind.IsPrep.not_isMeas hp
    have hzero : ∀ i, lam V t lx lz F₁ Bad v (preLoc L) (.inl ((C.frag.op L).qubit i)) =
          v (.inl ((C.frag.op L).qubit i)) ∧
        lam V t lx lz F₁ Bad v (preLoc L) (.inr ((C.frag.op L).qubit i)) =
          v (.inr ((C.frag.op L).qubit i)) ∧
        effAfter F₁ (preLoc L) ((C.frag.op L).qubit i) = 0 := by
      intro i
      have hinv := (invariantPE (lx := lx) (lz := lz) hFT hF hΦ hEC v (C.frag.order.idxOf L)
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
      ⟨_, hmf, f, hf, by convert Submodule.zero_mem _; exact ZModModule.add_self _⟩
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
    refine corrU_eq_zero_of_midPE hFT hd hlog hF hm (hlog.T_le _ hp hmP.1)
      (fun i => decodes_blockFrame (heff ▸ hmP.2) i) ?_
      (fun j hj => ?_) (fun j hj => hEC L j hj)
    · rw [hcomap, hu]
    · have := hec j hj
      omega
  · obtain ⟨m₀, hm₀d, hm₀, hm₀b, hlog₀⟩ := input_gatherPE hFT hd hlog hF hΦ hEC hC v hL hp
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
      rw [hout, ZModModule.add_self, zero_smul]
    · -- a gate
      have hmid := (hFT.gate _ hm hp).2.decodes (hFT.gate _ hm hp).1 hlog.iso hd
        (fun l hl j => mem_dual_blockHat.1 (hlog.w_dual _ hm hp l (mem_dual_blockHat.2 hl)) j)
        (fun j => mem_dual_blockHat.1 hm₀d j) hm₀b
        (φ := ⟨gateFaults F₁ L, adm_gateFaults hF L⟩) hrs
      refine corrU_eq_zero_of_midPE hFT hd hlog hF hm (hlog.w_dual _ hm hp _ hm₀d) hmid ?_
        (fun j hj => ?_) (fun j hj => hEC L j hj)
      · rw [hlog.w_logical _ hm hp _ hm₀d, hlog₀]
      · have := hec j hj
        change _ + (G.gate _).nFaults (gateFaults F₁ L) + _ ≤ t
        omega

end Invariant

section Frame

variable {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {acc : (k : Kind) → (G.gate k).Branch → Prop} {accE : G.ec.Branch → Prop}

variable {G}

/-- **Frame covariance of one level of encoding with postselected preparations and postselected
error correction** (the `hframe` hypothesis of `Gadgets.levelReduces_compile_of_frame`;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, Theorems 14.1 and
14.6 with Section 14.5.2). As `Gadgets.hframe_of_isFTPost`, with ECRP and ECCP of error
correction only on the branches accepted by `accE` (`Gadgets.IsFTPostE`), for a fault whose
error-correction branches followed by a good truncated exRec are accepted (`hEC`). -/
theorem hframe_of_isFTPostE {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
    (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (hC : C.frag.WellFormed)
    (hR : ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 → G.RecordsIdeal R Rec C s₁)
    (Φ : Finset (G.EncLoc C)) (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₁ : (G.compile C).frag.Adm Φ F₁)
    (hacc : ∀ L, L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ →
      (C.frag.op L).kind.IsPrep → acc _ ⟨gateFaults F₁ L,
        adm_gateFaults hF₁.2 L⟩)
    (hEC : ∀ L j, NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF₁.2 L j⟩) :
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
    rw [corrU_eq_zeroPE hFT hd hlog hF₁.2 hF₁.1 hEC hCq hL (hacc L hL), Op.push_zero]
  · funext L
    change G.decode C (s₁ + encFlip F₁) L = G.decode C s₁ L + C.frag.flipIn _ _ L
    rw [decode_add_flip hT hF₁.2 (hR s₁ hs₁) L, Frag.flipIn_eq, errBefore_faults₀, faults₀,
      bit_add_corr]
    rfl


end Frame

end Gadgets

end FTQCLean.Tower
