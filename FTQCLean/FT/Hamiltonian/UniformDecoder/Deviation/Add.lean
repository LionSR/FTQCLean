/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftX
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Read
/-!
# Lemma 15.7: the \*-decoder is additive on the configurations of the ideal run

A frame `W` of one level of the Steane simulation moves a configuration `p` of the ideal run
to `W.sh p`. The decoded configuration of `W.sh p` is that of `p` plus that of `W.sh 0`, up to
the cells of the first preparations of qubits in the basis `X`, and the frame estimates of
the blocks at `W.sh p` are those at `W.sh 0`. The records of the ideal run have trivial
syndromes and comparisons, so the tracking decoder estimates nothing from them and decodes
their sum with any record additively; the data blocks of the ideal run and the preparation
blocks of the preparations other than first preparations in the basis `X` are codewords.

**Local fix (first preparations in the basis `X`):** the data block of a first preparation in
the basis `X` holds `|0000000⟩`, whose cells in the basis `X` form no codeword, so the
decoding of the sum is not additive there (`QHam.IsFreshX`). The deviation is carried by the
flips `δ`; see the module docstring of `FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Fact`.

## Main statements

* `QHam.recS_sh`: the record read from `W.sh p` is the sum of the records.
* `QHam.trk_sh`: the trackers at `W.sh p` estimate what they estimate at `W.sh 0`, and the
  decoded record is additive.
* `QHam.syn_prepWord_of_not_isFreshX`: the preparation block of a preparation of `E` other
  than a first preparation in the basis `X` is a codeword in the ideal run.
* `QHam.dCfg_sh_add`: the decoded configuration is additive up to such flips.
* `QHam.starFam_e_sh`: the frame estimates at `W.sh p` are those at `W.sh 0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The record read from a shifted configuration is the sum of the records.** -/
theorem recS_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    recS E σ (W.sh p) = recS E σ p + recS E σ (W.sh 0) := by
  have e : (W.sh p).1 = p.1 + (W.sh 0).1 := by
    simp only [BFr.sh, Prod.fst_zero, zero_add]
  funext s
  exact congrFun ((congrArg _ e).trans (regRec_add (ftW E σ).prog p.1 (W.sh 0).1)) (Sum.inl s)

/-- **The trackers on a record of the ideal run plus any record**: the frame estimates are
those of the other record, and the decoded record is the sum of the decoded records. -/
theorem trk_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    (∀ l, (trkBefore E σ l (W.sh p)).1.est = (trkBefore E σ l (W.sh 0)).1.est ∧
      (trkBefore E σ l (W.sh p)).2.est = (trkBefore E σ l (W.sh 0)).2.est) ∧
    (trkEnd E σ (W.sh p)).1.est = (trkEnd E σ (W.sh 0)).1.est ∧
    (trkEnd E σ (W.sh p)).2.est = (trkEnd E σ (W.sh 0)).2.est ∧
    ∀ l, decP E σ (W.sh p) l = decP E σ p l + decP E σ (W.sh 0) l := by
  have hg := goodRec_recS E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ p hp
  have hr : recS E σ (W.sh p) = recS E σ (W.sh 0) + recS E σ p := by
    rw [recS_sh, add_comm]
  have h0 : TrRel (⟨0, 0⟩ : TrSt E.Q E.L) ⟨0, 0⟩ ⟨0, 0⟩ := ⟨rfl, rfl, by funext l; rfl⟩
  have key := fun xs => trackS_rel (φ := recS E σ (W.sh 0)) E.fixC.had E.fixC.ph E.fixC.basis hg xs
    (A := (⟨0, 0⟩, ⟨0, 0⟩)) (B := (⟨0, 0⟩, ⟨0, 0⟩)) (C := (⟨0, 0⟩, ⟨0, 0⟩)) h0 h0
  simp only [trkBefore, trkEnd, hr]
  refine ⟨fun l => ⟨(key _).1.1, (key _).2.1⟩, (key _).1.1, (key _).2.1, fun l => ?_⟩
  have hd := decRecS_add E.fixC.had E.fixC.ph E.fixC.basis (recS E σ (W.sh 0)) _ hg
  rw [← hr] at hd
  exact (congrFun hd l).trans (add_comm _ _)

/-- **The signs of the cells of the encoder of a preparation fix the ideal run of the
simulation**: at a preparation of `q` that is no first preparation in the basis `X`, a word `w`
of the simplex code read on the seven cells of the preparations of the data block of its gadget,
after the change of basis of the decoder, is a frame of the simulation before it: the cells of
the positions `0`, `1`, `3` are flipped by `w` and the others give the sign of `w`. It is the
stabilizer of the code of the type other than the basis of the preparation on the block that the
gadget replaces, pushed through the seven preparations; the block is in the code, or holds
`|0000000⟩` and the stabilizer is of type `Z`. -/
theorem act_prepSign_sft_of_not_isFreshX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) {l : E.L} {q : E.Q} (hl : opOf E.fixC l = .prep q)
    (hf : ¬ IsFreshX E l) (w : W7) (hw : Exact w false) :
    (⟨fun s => cellWord (prepCell E σ l) (fun i => srcs i && w i) (Sum.inl s),
      fun s b => F2.sign ℂ (F2.ofBool (cellWord (prepCell E σ l) (fun i => !srcs i && w i) (Sum.inl
        s) && b)),
      ⟨0, 0, 0⟩⟩ : PFrame (sft E.fixC).L (sft E.fixC).Q).act
        (runC (sft E.fixC).prog (idealM (sft E.fixC))) =
      runC (sft E.fixC).prog (idealM (sft E.fixC)) := by
  have hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog :=
    hl ▸ mem_prog_opOf E.fixC l
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hm
  set P := E.fixC.prog with hPdef
  set t := E.basis l with ht
  set D := sft E.fixC with hD
  set v : D.Q → F2 := qubWord (dataQub E σ q) w with hv
  set lab : Fin 7 → D.L := fun i => gs P l (Sum.inl (Sum.inl (0, Sum.inl i))) with hlab
  set G7 : List (D.L × Op D.Q) :=
    (List.finRange 7).map fun i => (lab i, Op.prep (Sum.inl q, i)) with hG7
  obtain ⟨Gr, hG⟩ := blockProg_prep P l q
  set Rest : List (D.L × Op D.Q) := Gr ++ P₂.flatMap (blockProg P) with hRest
  set R₁ : List (D.L × Op D.Q) := P₁.flatMap (blockProg P) with hR₁
  have hprog : D.prog = R₁ ++ (G7 ++ Rest) := by
    change P.flatMap (blockProg P) = _
    rw [show P.flatMap (blockProg P) =
        (P₁ ++ ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) :: P₂).flatMap (blockProg P)
      from congrArg (fun R => R.flatMap (blockProg P)) hP, List.flatMap_append, List.flatMap_cons,
      hG, List.append_assoc]
    rfl
  have hnd : ((R₁ ++ (G7 ++ Rest)).map Prod.fst).Nodup := hprog ▸ D.nodup
  rw [List.map_append, List.map_append] at hnd
  have hnd7 : (G7.map Prod.fst).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hdisj : ∀ s ∈ G7.map Prod.fst, s ∉ Rest.map Prod.fst := fun s hs hs' =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 s hs s hs' rfl
  have hM : ∀ y ∈ D.prog, idealM D y.1 =
      fun b => skraus (D.basis y.1) (D.had y.1) (D.ph y.1) (D.dg y.1) y.2 0 b :=
    fun y hy => idealM_eq D hy
  have hmem7 : ∀ y ∈ G7, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_left _ hy)
  have hmemR : ∀ y ∈ Rest, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_right _ hy)
  -- the words on the cells
  set F' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => srcs i && w i) with hF'
  set A' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => !srcs i && w i) with hA'
  have hlab7 : ∀ s, s ∉ G7.map Prod.fst → ∀ i, prepCell E σ l i ≠ Sum.inl s := fun s hs i he =>
    hs (by
      rw [← Sum.inl.inj he]
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩)
  have hF0 : ∀ s, s ∉ G7.map Prod.fst → F' (Sum.inl s) = false := fun s hs =>
    cellWord_apply_of_ne _ (hlab7 s hs)
  have hA0 : ∀ s, s ∉ G7.map Prod.fst → A' (Sum.inl s) = false := fun s hs =>
    cellWord_apply_of_ne _ (hlab7 s hs)
  have hv' : ∀ i, v (Sum.inl q, i) = F2.ofBool (w i) := fun i =>
    qubWord_apply (c := dataQub E σ q) (fun i j h => congrArg Prod.snd h) w i
  have hv0 : ∀ x : BN E.Q E.L (Lnk P) × Fin 7, x.1 ≠ Sum.inl q → v x = 0 := fun x hx =>
    qubWord_apply_of_ne w fun i he => hx (congrArg Prod.fst he).symm
  set F : D.L → Bool := fun s => F' (Sum.inl s) with hF
  set A : D.L → Bool := fun s => A' (Sum.inl s) with hA
  have hFl : ∀ i, F (lab i) = (srcs i && w i) := fun i =>
    cellWord_apply (prepCell_injective E σ l) _ i
  have hAl : ∀ i, A (lab i) = (!srcs i && w i) := fun i =>
    cellWord_apply (prepCell_injective E σ l) _ i
  have hpr := pRun_tprep (!t) D.basis 0 F A (Sum.inl q : BN E.Q E.L (Lnk P)) lab
    (fun _ _ => rfl) v (fun i => by
      change F (lab i) = if t + srcs i = !t then F2.toBool (v (Sum.inl q, i)) else false
      rw [hv', hFl]
      cases t <;> cases srcs i <;> cases w i <;> rfl) (fun i => by
      change A (lab i) = if t + srcs i = !t then false else F2.toBool (v (Sum.inl q, i))
      rw [hv', hAl]
      cases t <;> cases srcs i <;> cases w i <;> rfl)
  have hv'' : (fun x : BN E.Q E.L (Lnk P) × Fin 7 => if x.1 = Sum.inl q then
      (if D.basis (lab x.2) = !t then 0 else F2.ofBool ((0 : D.L →
        Bool) (lab x.2))) else v x) = 0 := by
    funext x
    by_cases hx : x.1 = Sum.inl q
    · simp only [hx, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [hx, ↓reduceIte]
      exact hv0 x hx
  have hU := toP_xRun_of_pRun (!t) D.basis D.had D.ph D.dg 0 F A G7 v _ hpr hnd7
  rw [hv''] at hU
  set U : PFrame D.L D.Q :=
    (xRun D.basis D.had D.ph D.dg 0 G7 ⟨0, 0, 0, pz (!t) v⟩).toP with hUdef
  have hx := foldl_slotC_xRun D.basis D.had D.ph D.dg 0 (idealM D) G7 hnd7
    (fun y hy => hM y (hmem7 y hy)) ⟨0, 0, 0, pz (!t) v⟩
    (runC R₁ (idealM D)) (fun _ _ => ⟨rfl, rfl⟩)
  have h1 : (⟨0, 0, 0, pz (!t) v⟩ : XFr D.L D.Q).toP.act (runC R₁ (idealM D)) =
      runC R₁ (idealM D) := by
    refine act_pz_prefix_of E σ hW q P₁ _ hP w hw (!t) ?_
    by_cases hq : ∃ x ∈ P₁, x.2 = Op.prep q
    · exact Or.inl hq
    · refine Or.inr ?_
      cases hb : t
      · rfl
      · exfalso
        push Not at hq
        exact hf ⟨q, P₁, P₂, (fixC_prog_of_prepFirstS E hW).symm.trans hP,
          notMem_supp_prefix E hW hP hq, hb⟩
  rw [h1] at hx
  have hpass := foldl_slotC_act_of_ptriv U (idealM D) Rest
    (fun y hy b => by rw [hM y (hmemR y hy)]; exact isLocalMat_skraus _ _ _ _ _ _)
    (fun y hy => by
      have hy7 : y.1 ∉ G7.map Prod.fst := fun h => hdisj y.1 h (List.mem_map_of_mem hy)
      refine ⟨⟨by simp only [hU, hy7, ↓reduceIte],
        funext fun b => by simp only [hU, hy7, false_and, ↓reduceIte]⟩, fun x _ => ?_⟩
      simp only [hU]
      unfold pz
      split_ifs <;> exact ⟨rfl, rfl⟩)
    (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ) (runC R₁ (idealM D)) G7)
  have hfix : U.act (runC D.prog (idealM D)) = runC D.prog (idealM D) := by
    have hrun : runC D.prog (idealM D) = List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
        (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
          (runC R₁ (idealM D)) G7) Rest :=
      runC_append3 _ _ _ _ hprog _
    rw [← hUdef] at hx
    rw [hrun, ← hpass, ← hx]
  have hfr : (⟨fun s => F' (Sum.inl s), fun s b => F2.sign ℂ (F2.ofBool (A' (Sum.inl s) && b)), ⟨0,
    0, 0⟩⟩ :
      PFrame D.L D.Q) = U := by
    rw [hU]
    refine PFrame.mk_eq (funext fun s => ?_) (funext fun s => funext fun b => ?_) ?_
    · by_cases hs : s ∈ G7.map Prod.fst
      · simp only [hs, ↓reduceIte, hF]
      · simp only [hs, ↓reduceIte, hF0 s hs]
    · by_cases hs : s ∈ G7.map Prod.fst
      · simp only [hs, true_and, hA]
        cases A' (Sum.inl s) <;> cases b <;> simp
      · simp only [hs, false_and, ↓reduceIte, hA0 s hs, Bool.false_and, F2.ofBool_false,
          F2.sign_zero]
    · cases t <;> rfl
  rw [hfr]
  exact hfix

/-- **The preparation block of a preparation is a codeword in the ideal run**, unless the
preparation is a first preparation in the basis `X`. -/
theorem syn_prepWord_of_not_isFreshX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runB0 E σ p ≠ 0) {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.prog)
    (hf : ¬ IsFreshX E l) : syn (prepWord E σ l p) = 0 := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  have hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog := by
    rw [fixC_prog_of_prepFirstS E hW]
    exact hl
  refine syn_eq_zero_of_rows _ fun k => ?_
  set w := rowW k with hw
  set F' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => srcs i && w i) with hF'
  set A' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => !srcs i && w i) with hA'
  have hU := act_runC_ftW E σ hE hσ _
    (act_prepSign_sft_of_not_isFreshX E σ hW (opOf_eq' E.fixC hm) hf w
      ⟨syn_rowW k, par_rowW k⟩)
  have hr : ∀ (u : W7) (c : WCell (sft E.fixC).prog (sftTime E.fixC σ)),
      cellWord (prepCell E σ l) u (Sum.inr c) = false := fun u c =>
    cellWord_apply_of_ne u fun i h => Sum.inl_ne_inr h
  have hfr : (⟨Sum.elim (fun s => F' (Sum.inl s)) fun _ => false,
      Sum.elim (fun s b => F2.sign ℂ (F2.ofBool (A' (Sum.inl s) && b))) fun _ _ => 1, ⟨0, 0, 0⟩⟩ :
        PFrame (ftW E σ).L (ftW E σ).Q) = ⟨F', fun c b => F2.sign ℂ (F2.ofBool (A' c && b)), ⟨0, 0,
          0⟩⟩ :=
    PFrame.mk_eq (funext fun c => by rcases c with s | c <;> [rfl; exact (hr _ c).symm])
      (funext fun c => funext fun b => by rcases c with s | c <;> [rfl; simp [hA', hr]]) rfl
  have hF : ∀ c, F' c = true → c ∈ prepCells E σ := fun c hc => by
    obtain ⟨i, rfl, hi⟩ := cellWord_eq_true hc
    exact (prepCell_mem_prepCells E σ hm i).mpr ((Bool.and_eq_true _ _).mp hi).1
  have hA : ∀ c, A' c = true → c ∉ prepCells E σ := fun c hc hmem => by
    obtain ⟨i, rfl, hi⟩ := cellWord_eq_true hc
    have h1 := (prepCell_mem_prepCells E σ hm i).mp hmem
    simp [h1] at hi
  have e := runB0_eq_of_signFrame E σ F' A' hF hA (hfr ▸ hU) p
  have hsum : F' + A' = cellWord (prepCell E σ l) w := by
    rw [hF', hA', ← cellWord_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    cases srcs i <;> cases w i <;> rfl
  have hpr : (∏ c, F2.sign ℂ (F2.ofBool (p.1 c && (F' c + A' c)))) = pairing w (prepWord E σ l p) :=
    by
    rw [show prepWord E σ l p = fun j => p.1 (prepCell E σ l j) from rfl,
      ← prod_sg_cellWord p.1 (prepCell_injective E σ l) w]
    exact prod_congr rfl fun c _ => by rw [← Pi.add_apply F' A', hsum]
  rw [hpr] at e
  have h1 : ((pairing w (prepWord E σ l p) : ℤ) : ℂ) = 1 :=
    mul_right_cancel₀ hp (e.symm.trans (one_mul _).symm)
  rw [pairing] at h1
  split_ifs at h1 with hk
  · norm_num at h1
  · simpa using hk

/-- The word of the preparations of a data block at a shifted configuration is the sum of the
words. -/
theorem prepWord_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (l : E.L) :
    prepWord E σ l (W.sh p) = prepWord E σ l p + prepWord E σ l (W.sh 0) := by
  funext i
  simp only [prepWord, BFr.sh, Pi.add_apply, Prod.fst_zero, zero_add]

/-- The word of a data block at a shifted configuration is the sum of the words. -/
theorem dataWord_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (q : E.Q) :
    dataWord E σ q (W.sh p) = dataWord E σ q p + dataWord E σ q (W.sh 0) := by
  have key : ∀ a b : F2, decide (a + b = 1) = decide (a = 1) + decide (0 + b = 1) := by decide
  funext i
  exact key _ _

/-- **The decoding of a codeword plus a word in a frame** is the sum of the decoding of the
codeword in the trivial frame and of the decoding of the word in the frame. -/
theorem dec_add_add_of_syn {u : W7} (hu : syn u = 0) (v a : W7) {z : W7} (hz : z = 0) :
    dec (u + v + a) = dec (u + z) + dec (v + a) := by
  rw [hz, add_zero, add_assoc, dec_add_of_syn hu, dec_of_syn hu]

/-- **The decoded bit of the block of a location is additive on the ideal run**, unless the
location is a first preparation in the basis `X`. -/
theorem liveDec_sh_of_not_isFreshX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runB0 E σ p ≠ 0) (W : BFr (ftW E σ).L (ftW E σ).Q) {l : E.L} (hf : ¬ IsFreshX E l) :
    liveDec E σ l (W.sh p) = liveDec E σ l p + liveDec E σ l (W.sh 0) := by
  obtain ⟨hb, -, -, hd⟩ := trk_sh E σ hW hσ hp W
  have hm := mem_prog_opOf E.fixC l
  rw [fixC_prog_of_prepFirstS E hW] at hm
  unfold liveDec
  cases hop : opOf E.fixC l with
  | prep q =>
    rw [hop] at hm
    have hs := syn_prepWord_of_not_isFreshX E σ hW hσ hp hm hf
    obtain ⟨z1, z2⟩ := trkBefore_est_zero E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ p hp l
    dsimp only
    rw [prepWord_sh]
    split_ifs
    · exact (congrArg (fun a => dec (_ + a)) (congrFun (hb l).2 q)).trans
        (dec_add_add_of_syn hs _ _ (congrFun z2 q))
    · exact (congrArg (fun a => dec (_ + a)) (congrFun (hb l).1 q)).trans
        (dec_add_add_of_syn hs _ _ (congrFun z1 q))
  | meas q => exact hd l
  | cnot a b hab => rfl
  | wait q => rfl

/-- **The decoded configuration is additive on the ideal run**, up to flips of the cells of
first preparations in the basis `X`. -/
theorem dCfg_sh_add (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    ∃ δ : E.L → Bool, (∀ l, δ l = true → IsFreshX E l) ∧
      (starFam E σ).dCfg (IsLive E) (W.sh p) =
        (starFam E σ).dCfg (IsLive E) p + (starFam E σ).dCfg (IsLive E) (W.sh 0) + (δ, 0) := by
  have hb : ∀ a b c : Bool, a = b + c + (a + b + c) := by decide
  refine ⟨((starFam E σ).dCfg (IsLive E) (W.sh p)).1 + ((starFam E σ).dCfg (IsLive E) p).1 +
    ((starFam E σ).dCfg (IsLive E) (W.sh 0)).1, fun l hl => ?_, Prod.ext ?_ ?_⟩
  · by_contra hf
    have h0 : ∀ a b : Bool, a + b + a + b = false := by decide
    have hF : ¬ (false : Bool) = true := Bool.false_ne_true
    by_cases h : IsLive E l
    · have e := liveDec_sh_of_not_isFreshX E σ hW hσ hp W hf
      simp only [Pi.add_apply, BlockFam.dCfg, starFam, h, ↓reduceDIte, Sum.elim_inl, e] at hl
      rw [h0] at hl
      exact hF hl
    · simp only [Pi.add_apply, BlockFam.dCfg, h, ↓reduceDIte] at hl
      exact hF hl
  · exact funext fun l => hb _ _ _
  · funext q
    obtain ⟨-, he, -, -⟩ := trk_sh E σ hW hσ hp W
    have hs := syn_dataWord E σ hW hσ p hp q
    have h1 := (trkEnd_est_zero E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ p hp).1
    have e : (starFam E σ).d (.inr q) (W.sh p) =
        (starFam E σ).d (.inr q) p + (starFam E σ).d (.inr q) (W.sh 0) := by
      change dec (dataWord E σ q (W.sh p) + (trkEnd E σ (W.sh p)).1.est q) =
        dec (dataWord E σ q p + (trkEnd E σ p).1.est q) +
          dec (dataWord E σ q (W.sh 0) + (trkEnd E σ (W.sh 0)).1.est q)
      rw [dataWord_sh, he]
      exact dec_add_add_of_syn hs _ _ (congrFun h1 q)
    have key : ∀ a b : Bool, (if (a + b) = true then (1 : F2) else 0) =
        (if a = true then 1 else 0) + (if b = true then 1 else 0) + 0 := by decide
    change (if (starFam E σ).d (.inr q) (W.sh p) = true then (1 : F2) else 0) = _
    rw [e]
    exact key _ _

/-- **The frame estimates of the blocks are those of the frame alone.** -/
theorem starFam_e_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (i : {l : E.L // IsLive E l} ⊕ E.Q) :
    (starFam E σ).e i (W.sh p) = (starFam E σ).e i (W.sh 0) := by
  obtain ⟨hb, -, he, -⟩ := trk_sh E σ hW hσ hp W
  rcases i with ⟨l, -⟩ | q
  · change liveEst E σ l (W.sh p) = liveEst E σ l (W.sh 0)
    unfold liveEst
    split
    · split_ifs
      · exact congrFun (hb l).1 _
      · exact congrFun (hb l).2 _
    · rfl
  · exact congrFun he q

end QHam
