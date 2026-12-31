/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.FrameEC

/-!
# Frame covariance with an arbitrary bad set

The frame simulation of one level of encoding with postselected preparations and postselected
error correction (`Gadgets.hframe_of_isFTPostE`) confines the simulated fault to the bad
truncated exRecs of a fault path. Its proof uses the truncation only through one property of the
good locations: the faults counted in a good truncated exRec, those of the leading error
corrections, of the gate fragment and of the trailing error corrections followed by a good
location, number at most `t` (`Gadgets.count_le`). This file restates the argument for any set
`Bad` of locations with that property (`Gadgets.CountGood`), so that the bad set may be computed
on another circuit than the encoded one, for example on a circuit with several copies of some
locations, where the truncation is not monotone in the faults of one copy.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §§3–5, §7 and §9; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 14.5.2, Procedure 14.1,
Lemma 14.5 and Theorem 14.6.

## Main definitions

* `FTQCLean.Tower.Gadgets.CountGood`: the count of a good truncated exRec outside a set `Bad`.

## Main statements

* `FTQCLean.Tower.Gadgets.countGood_truncBad`: the bad truncated exRecs have the property.
* `FTQCLean.Tower.Gadgets.hframe_of_isFTPostE_bad`: frame covariance with the simulated fault
  confined to `Bad`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

section Count

variable {G : Gadgets} {Out : Type} {C : Circ Out}

open Classical in
/-- **The count of a good truncated exRec outside `Bad`** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9; Gottesman, Procedure 14.1): at every location outside `Bad`, the faults of
`F₁` in its leading error corrections, its gate fragment and its trailing error corrections whose
next location is outside `Bad` number at most `t`. -/
def CountGood (t : ℕ) (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (Bad : Finset C.Loc) : Prop :=
  ∀ L ∉ Bad, ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
    ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t

/-- The bad truncated exRecs of a fault path satisfy the count (`Gadgets.count_le`). -/
theorem countGood_truncBad {t : ℕ} {F₁ : G.EncLoc C → Symp (G.EncQ C) F2}
    {Φ : Finset (G.EncLoc C)} (hΦ : ∀ x ∉ Φ, F₁ x = 0) :
    CountGood t F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) :=
  fun _ hL => count_le F₁ hΦ hL

/-- The trailing error correction of a block whose next location is outside `Bad` has at most
`t` faults. -/
theorem cnt_ecOn_le_of_countGood {t : ℕ} {F₁ : G.EncLoc C → Symp (G.EncQ C) F2}
    {Bad : Finset C.Loc} (hcount : CountGood t F₁ Bad) {L : C.Loc}
    {j : Fin (C.frag.op L).kind.outArity} (hj : NextGood Bad L j) :
    cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t := by
  obtain ⟨L', hL', hq, hp⟩ := hj
  obtain ⟨i, -, hi⟩ := mem_map.1 hq
  have := hcount L' hL'
  have hle : cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)) ≤
      ∑ i, cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)) :=
    single_le_sum (f := fun i => cnt F₁ (G.lead C L' ((C.frag.op L').qubit i)))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [show (C.frag.op L').qubit i = ecQ L j from hi, lead_eq_of_prev hp] at hle
  omega

end Count

variable (G : Gadgets)

section Invariant

variable {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {F₁ : G.EncLoc C → Symp (G.EncQ C) F2} {Bad : Finset C.Loc}
  {acc : (k : Kind) → (G.gate k).Branch → Prop} {accE : G.ec.Branch → Prop}

variable {G}

/-- **The invariant, with postselected preparations**: after the locations `pre` (a prefix of the
time order), on every qubit not yet touched the error is the input error and the effective frame
vanishes; on a qubit whose next location is good, the effective frame of its block passes the
filter of the faults of its last error correction and the error is the logical frame of the
block. -/
theorem invariantPEB (hFT : G.IsFTPostE t V w T ideal acc accE) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) (hcount : CountGood t F₁ Bad)
    (hEC : ∀ L j, NextGood Bad L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩) (v : Symp C.Q F2) (n : ℕ) (q : C.Q) :
    let pre := C.frag.order.take n
    (lastOn pre q = none → lam V t lx lz F₁ Bad v pre (.inl q) = v (.inl q) ∧
      lam V t lx lz F₁ Bad v pre (.inr q) = v (.inr q) ∧ effAfter F₁ pre q = 0) ∧
    ∀ (L₀ : C.Loc) (j : Fin (C.frag.op L₀).kind.outArity), lastOn pre q = some L₀ →
      ecQ L₀ j = q → NextGood Bad L₀ j →
        PassesFilter V (cnt F₁ (G.ecOn C L₀ q)) (effAfter F₁ pre q) ∧
        lam V t lx lz F₁ Bad v pre (.inl q) = lx (lfr V t (effAfter F₁ pre q)) ∧
        lam V t lx lz F₁ Bad v pre (.inr q) = lz (lfr V t (effAfter F₁ pre q)) := by
  intro pre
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
      have hc := cnt_ecOn_le_of_countGood hcount hgood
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

/-- **An input block of a good rectangle** that is not prepared by it: its effective frame
decodes, with the faults of its leading error correction, to a logical frame whose logical
coordinates are the error on its qubit. -/
theorem input_decodesPEB (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hcount : CountGood t F₁ Bad)
    (hEC : ∀ L j, NextGood Bad L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ Bad)
    (hp : ¬(C.frag.op L).kind.IsPrep) (i : Fin (C.frag.op L).kind.arity) :
    ∃ l ∈ Symp.dual V, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i)))
      (effAfter F₁ (preLoc L) ((C.frag.op L).qubit i)) l ∧
      lam V t lx lz F₁ Bad v (preLoc L)
        (.inl ((C.frag.op L).qubit i)) = lx l ∧
      lam V t lx lz F₁ Bad v (preLoc L)
        (.inr ((C.frag.op L).qubit i)) = lz l := by
  have hqL : (C.frag.op L).qubit i ∈ (C.frag.op L).support := mem_map_of_mem _ (mem_univ i)
  obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.1 ((hC _).prev_ne_none hp hqL)
  have hm₀ := (hC _).not_isMeas_of_prev hqL hL₀
  obtain ⟨i₀, -, hi₀⟩ := mem_map.1 (C.frag.prev_eq_some hL₀).2
  have hlt : i₀.val < (C.frag.op L₀).kind.outArity := by
    simp only [Kind.outArity, hm₀, ↓reduceIte]; exact i₀.isLt
  have hj : ecQ L₀ ⟨i₀, hlt⟩ = (C.frag.op L).qubit i := (congrArg _ (Fin.ext rfl)).trans hi₀
  have hgood : NextGood Bad L₀ ⟨i₀, hlt⟩ :=
    ⟨L, hL, by rw [hj]; exact hqL, by rw [hj]; exact hL₀⟩
  have hinv := (invariantPEB (lx := lx) (lz := lz) hFT hF hcount hEC v (C.frag.order.idxOf L)
    ((C.frag.op L).qubit i)).2 L₀ ⟨i₀, hlt⟩
  rw [← preLoc_eq_take] at hinv
  obtain ⟨hpf, hx, hz⟩ := hinv (by rw [← prev_eq_lastOn]; exact hL₀) hj hgood
  obtain ⟨l, hl, hdec⟩ := hpf.exists_decodes
  have hc := cnt_ecOn_le_of_countGood hcount hgood
  rw [hj] at hc
  obtain ⟨h1, h2⟩ := hlog.lfr_spec hd hl hdec hc
  refine ⟨l, hl, ?_, hx.trans h1, hz.trans h2⟩
  rw [lead_eq_of_prev hL₀]
  exact hdec

/-- **The input blocks of a good rectangle** that is not a preparation decode together, with the
faults of the leading error corrections, to a logical frame whose logical frame is the error
before the rectangle on its qubits. -/
theorem input_gatherPEB (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hcount : CountGood t F₁ Bad)
    (hEC : ∀ L j, NextGood Bad L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
    (hC : ∀ q, C.frag.QubitWF q) (v : Symp C.Q F2) {L : C.Loc}
    (hL : L ∉ Bad)
    (hp : ¬(C.frag.op L).kind.IsPrep) :
    ∃ m ∈ Symp.dual (blockHat _ V), Decodes (blockHat _ V)
      (∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (effIn F₁ L) m ∧
      (∀ i, Decodes V (cnt F₁ (G.lead C L ((C.frag.op L).qubit i))) (blockFrame (effIn F₁ L) i)
        (blockFrame m i)) ∧
      logFrame lx lz m = Symp.comap (C.frag.op L).qubit
        (lam V t lx lz F₁ Bad v (preLoc L)) := by
  choose l hl hdec hx hz using input_decodesPEB hFT hd hlog hF hcount hEC hC v hL hp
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
theorem corrU_eq_zeroPEB (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hcount : CountGood t F₁ Bad)
    (hEC : ∀ L j, NextGood Bad L j →
      accE ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
    (hC : ∀ q, C.frag.QubitWF q) {L : C.Loc}
    (hL : L ∉ Bad)
    (hacc : (C.frag.op L).kind.IsPrep → acc _ ⟨gateFaults F₁ L,
      adm_gateFaults hF L⟩) :
    corrU V t lx lz F₁ Bad L
      (lam V t lx lz F₁ Bad
        (vIn V lx lz T F₁ Bad) (preLoc L)) =
          0 := by
  set v := vIn V lx lz T F₁ Bad
  have hcnt := hcount L hL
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
      have hinv := (invariantPEB (lx := lx) (lz := lz) hFT hF hcount hEC v (C.frag.order.idxOf L)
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
  · obtain ⟨m₀, hm₀d, hm₀, hm₀b, hlog₀⟩ := input_gatherPEB hFT hd hlog hF hcount hEC hC v hL hp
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
  {Bad : Finset C.Loc}

variable {G}

/-- **Frame covariance with an arbitrary bad set** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5, §7 and §9; Gottesman, Lemma 14.5 and Theorem 14.6 with Section 14.5.2).
`Gadgets.hframe_of_isFTPostE` with the bad truncated exRecs replaced by any set `Bad` of locations
of `C` whose complement satisfies the count of a good truncated exRec (`Gadgets.CountGood`): at
every location outside `Bad`, the faults of the leading error corrections, of the gate fragment and
of the trailing error corrections followed by a location outside `Bad` number at most `t`. The
simulated fault vanishes outside `Bad`. -/
theorem hframe_of_isFTPostE_bad {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)}
    (hFT : G.IsFTPostE t V w T ideal acc accE)
    (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (hC : C.frag.WellFormed)
    (hR : ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 → G.RecordsIdeal R Rec C s₁)
    (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₁ : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hcount : CountGood t F₁ Bad)
    (hacc : ∀ L, L ∉ Bad → (C.frag.op L).kind.IsPrep →
      acc _ ⟨gateFaults F₁ L, adm_gateFaults hF₁ L⟩)
    (hEC : ∀ L j, NextGood Bad L j → accE ⟨ecFaults F₁ L j, adm_ecFaults hF₁ L j⟩) :
    ∃ F₀ v, C.frag.Adm Bad F₀ ∧ Symp.x v = 0 ∧
      ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        G.decode C (s₁ + encFlip F₁) = G.decode C s₁ + C.frag.flipIn v F₀ := by
  have hCq := (Frag.wellFormed_iff _).1 hC
  refine ⟨faults₀ V t lx lz F₁ Bad (vIn V lx lz T F₁ Bad), vIn V lx lz T F₁ Bad,
    ⟨fun L hL => ?_, fun L => support_corr V t lx lz F₁ _ L _⟩, x_vIn V lx lz T F₁ _,
    fun s₁ hs₁ => ?_⟩
  · change (C.frag.op L).push (corrU V t lx lz F₁ _ L _) = 0
    rw [corrU_eq_zeroPEB hFT hd hlog hF₁ hcount hEC hCq hL (hacc L hL), Op.push_zero]
  · funext L
    change G.decode C (s₁ + encFlip F₁) L = G.decode C s₁ L + C.frag.flipIn _ _ L
    rw [decode_add_flip hT hF₁ (hR s₁ hs₁) L, Frag.flipIn_eq, errBefore_faults₀, faults₀,
      bit_add_corr]
    rfl

end Frame

end Gadgets

end FTQCLean.Tower
