/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Refine
import FTQCLean.FT.Generic.Locality.TwoLines

/-!
# Circuits on two lines with operators at several cuts

Gottesman, Section 15.2.2, Figure 15.3, with Section 15.8.3. The two steps of the construction of a
local simulation, the arrangement of a circuit on two lines (`Kit.Strip`) and the compilation by a
gadget table, simulate the circuit with operators at several cuts, one operator between two time
steps for each cut. Hence a circuit of any level on two lines of registers is simulated by a circuit
of qubits on two lines, with operators at several cuts, for the rates of the simulation with one
operator (`StabKit.exists_twoLines`).

## Main definitions

* `Kit.KSpec.InStepsCuts`: a circuit runs in time steps, and every cut is between two of them.

## Main statements

* `Kit.Strip.cutsSim`: **the circuit on two lines simulates the circuit.**
* `Kit.cutsSim_ftSpec`: the compilation by a gadget table.
* `StabKit.exists_twoLines_cuts`: **a circuit of any level on two lines of registers is simulated by
  a circuit of qubits on two lines.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Section 15.2.2, Figure 15.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam QCoh CoherentTower Geometry

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}

/-! ### Cuts between time steps -/

/-- **A circuit runs in time steps** (Gottesman, Definition 10.1), at most `D` of them, with a
location on every system in every time step between two locations on it, and every position of the
list `ks` is between two time steps, in the order of the list. -/
def KSpec.InStepsCuts (s : KSpec A Out) (ks : List ℕ) (D : ℕ) : Prop :=
  ∃ (τ : Fin (s.n + 2) → ℕ) (cs : List ℕ), s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
    cs.Pairwise (· ≤ ·) ∧
    List.Forall₂ (fun k c => k ≤ s.n + 2 ∧ ∀ i : Fin (s.n + 2), i.val < k ↔ τ i < c) ks cs ∧
    ∀ i, τ i < D

theorem KSpec.InStepsCuts.mono {s : KSpec A Out} {ks : List ℕ} {D D' : ℕ}
    (h : s.InStepsCuts ks D) (hD : D ≤ D') : s.InStepsCuts ks D' :=
  h.imp fun _ => Exists.imp fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h3, h4, fun i => (h5 i).trans_le hD⟩

/-- One cut among several ones. -/
theorem KSpec.InStepsCuts.inStepsCut {s : KSpec A Out} {ks : List ℕ} {D : ℕ}
    (h : s.InStepsCuts ks D) : s.InStepsCut 0 D := by
  obtain ⟨τ, cs, h1, h2, -, -, h5⟩ := h
  exact ⟨τ, 0, h1, h2, fun _ => by simp, h5⟩

theorem exists_mem_of_forall₂ {R : ℕ → ℕ → Prop} {ks cs : List ℕ} (h : List.Forall₂ R ks cs)
    {k : ℕ} (hk : k ∈ ks) : ∃ c ∈ cs, R k c := by
  induction h with
  | nil => cases hk
  | cons h _ ih =>
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨c, hc, h'⟩ := ih hk
      exact ⟨c, List.mem_cons_of_mem _ hc, h'⟩

theorem pairwise_of_forall₂ {R : ℕ → ℕ → Prop}
    (hR : ∀ k c k' c', R k c → R k' c' → c ≤ c' → k ≤ k') {ks cs : List ℕ}
    (h : List.Forall₂ R ks cs) (hcs : cs.Pairwise (· ≤ ·)) : ks.Pairwise (· ≤ ·) := by
  induction h with
  | nil => exact .nil
  | @cons k c ks cs h h' ih =>
    rw [List.pairwise_cons] at hcs ⊢
    refine ⟨fun k' hk' => ?_, ih hcs.2⟩
    obtain ⟨c', hc', h1⟩ := exists_mem_of_forall₂ h' hk'
    exact hR _ _ _ _ h h1 (hcs.1 c' hc')

/-- The positions are at most the number of locations. -/
theorem KSpec.InStepsCuts.le {s : KSpec A Out} {ks : List ℕ} {D : ℕ} (h : s.InStepsCuts ks D) :
    ∀ k ∈ ks, k ≤ s.n + 2 := fun k hk => by
  obtain ⟨τ, cs, -, -, -, h4, -⟩ := h
  obtain ⟨c, -, h, -⟩ := exists_mem_of_forall₂ h4 hk
  exact h

/-- The positions are in their order. -/
theorem KSpec.InStepsCuts.pairwise {s : KSpec A Out} {ks : List ℕ} {D : ℕ}
    (h : s.InStepsCuts ks D) : ks.Pairwise (· ≤ ·) := by
  obtain ⟨τ, cs, -, -, h3, h4, -⟩ := h
  refine pairwise_of_forall₂ (fun k c k' c' h h' hc => ?_) h4 h3
  by_contra hlt
  rw [not_le] at hlt
  have h1 := (h.2 ⟨k', hlt.trans_le h.1⟩).1 hlt
  exact lt_irrefl _ ((h'.2 ⟨k', hlt.trans_le h.1⟩).2 (h1.trans_le hc))

/-! ### The circuit on two lines -/

namespace Strip

variable [Inhabited Lb] {s : KSpec A Out} {N R D : ℕ} (S : Strip s N R D)

/-- **The circuit on two lines runs in time steps with a wait location on every idle system**
(Gottesman, Definition 10.1), with positions between time steps of the circuit. -/
theorem inStepsCuts {cs : List ℕ} (hcs : cs.Pairwise (· ≤ ·)) :
    S.spec.InStepsCuts (cs.map S.cut) S.len := by
  have := S.nonempty_lines
  refine ⟨S.time ∘ timeEnum S.time S.two_le_card, cs.map (· * per R D), fun i j hij hle => ?_,
    fun i j b hi hj hij => ?_, List.pairwise_map.2 (hcs.imp fun h => Nat.mul_le_mul_right _ h),
    ?_, fun _ => S.time_lt_len _⟩
  · rw [image_id, image_id]
    exact S.refines.indep _ _ (fun h => absurd ((timeEnum S.time S.two_le_card).injective h) hij.ne)
      (monotone_timeEnum S.time S.two_le_card hij.le) (.inl hle)
  · obtain ⟨z, h1, h3⟩ := S.exists_time_succ hi hj hij
    obtain ⟨k, rfl⟩ := (timeEnum S.time S.two_le_card).surjective z
    exact ⟨k, h1, h3⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun c _ => ⟨S.cut_le c, fun i => lt_timeCut_iff S.time S.two_le_card⟩

/-- **The circuit on two lines simulates the circuit** (Gottesman, Section 15.2.2, Figure 15.3, and
Lemma 15.7), with operators between several time steps, for the rates of `Kit.Strip.cutSim`. -/
theorem cutsSim (har : ∀ σ, 0 < A.ar σ) {fr : A.Sh → Bool} (hw : ∀ z, fr (S.wait z).1 = false)
    (hfr : ∀ i r, fr ((S.core i).sh r) = true → fr (s.circ.prog.sh i) = true ∧ S.L i ≤ 1)
    {r : Bool → ℝ} (hr : 0 ≤ r) {ks cs : List ℕ}
    (hc : List.Forall₂ (fun k c => ∀ i : Fin (s.n + 2), i.val < k ↔ S.τ i < c) ks cs) :
    S.spec.CutsSim.{w} (cs.map S.cut) (fun x => r (fr (S.spec.circ.prog.sh x))) s ks
      fun j => laneRate (per R D * ((R + 1) * 2)) r (fr (s.circ.prog.sh j)) := by
  classical
  have := S.nonempty_lines
  obtain ⟨J, hJ, Dec, hDec⟩ := S.refines.exists_isSpanDecoder_cuts (fun i j h h' =>
    S.indep_of_start h h') (ks := ks) (cs := cs.map (· * per R D)) (by
      rw [List.forall₂_map_right_iff]
      refine hc.imp fun k c h x j hx => ?_
      rw [h, ← own_time hx, Nat.div_lt_iff_lt_mul per_pos])
  refine ⟨ownBad S.time S.two_le_card S.own, (liftA S.ι).toLinearMap, J, hJ, Dec,
    by rw [List.length_map, hc.length_eq], map_one (liftA (Lb := Lb) S.ι),
    fun U hU => ?_, fun Us _ => ?_, fun E _ _ Wt hW => ?_⟩
  · change (lift S.ι U)ᴴ * lift S.ι U = 1
    rw [lift_conjTranspose, ← lift_mul, hU, lift_one]
  · have h := hDec Us
    rw [List.map_map] at h
    exact h
  · refine AmplitudeRep.isLocallyBounded_attr (fun x => S.own (timeEnum S.time S.two_le_card x))
      (fun Φ j => mem_filter.trans (and_iff_right (mem_univ _))) (fun x => hr _) (fun j => ?_) hW
    refine Eq.trans_le ?_ ((S.prod_own_le har hw hfr hr j).trans_eq (add_sub_cancel _ _).symm)
    exact prod_equiv (timeEnum S.time S.two_le_card) (fun x => by simp) fun _ _ => rfl

end Strip

/-! ### The compilation by a gadget table -/

section Compile

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W] [Fintype Sc]
  [DecidableEq Sc] {K : Kit A' A W Sc Rb} {s : KSpec A' Out} {ks : List ℕ}

/-- **The compiled circuit of a circuit in time steps runs in time steps**, with positions between
time steps. -/
theorem InTimeSteps.ftSpecCuts {D : ℕ} (hK : K.InTimeSteps id) (h : s.InStepsCuts ks D) :
    (K.ftSpec s).InStepsCuts (ks.map (K.cutPos s.circ)) (D * (2 * (K.ne + 2))) := by
  obtain ⟨τ, cs, h1, h2, h3, h7, h8⟩ := h
  obtain ⟨τ', T, h4, h5, ⟨hT, hT'⟩, h6⟩ := hK.compile h1 h2
  refine ⟨τ', cs.map (· * T), h4, h5,
    List.pairwise_map.2 (h3.imp fun h => Nat.mul_le_mul_right _ h), ?_, fun x =>
    ((Nat.div_lt_iff_lt_mul hT).1 (h6 x ▸ h8 _)).trans_le (Nat.mul_le_mul_left _ (hT' ‹_›))⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h7.imp fun k c h => ⟨K.cutPos_le s.circ k, fun x => (lt_cutPos_iff s.circ x).trans ?_⟩
  exact (h.2 _).trans ((iff_of_eq (congrArg (· < c) (h6 x).symm)).trans
    (Nat.div_lt_iff_lt_mul hT))

/-- **The compiled circuit simulates the circuit**, with operators before the locations `ks`
(Gottesman, Lemma 15.7, eqs. (15.62)-(15.69)), for the rates `Kit.fragTrunc`. -/
theorem cutsSim_ftSpec [Inhabited Lb] {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} {t : ℕ}
    (hF : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) (hl : K.FragLocal fr' fr) (ht : 1 ≤ t)
    {Q : A.Sh → Prop} {Q' : A'.Sh → Prop} (hQ : ∀ σ, Q' σ → K.Idle Q σ)
    (hks : ks.Pairwise (· ≤ ·)) (h0 : s.circ.FirstIn Q' 0)
    (h1 : ∀ k ∈ ks, k ≤ s.n + 2 ∧ s.circ.FirstIn Q' k) {r : Bool → ℝ} (hr : 0 ≤ r)
    (hq : 32 * K.recSize t * r false ≤ 1) (hx : 8 * r true ≤ 1) :
    (K.ftSpec s).CutsSim.{w} (ks.map (K.cutPos s.circ))
      (fun x => r (fr ((K.ftSpec s).circ.prog.sh x))) s ks
        fun j => fragTrunc (K.recSize t) t r (fr' (s.circ.prog.sh j)) := by
  refine ⟨K.badF s.circ fr' t, ⟨⟨K.logOp, logOp_add K⟩, logOp_smul K⟩, _, inferInstance,
    K.runDec s.circ, List.length_map _, logOp_one K, fun _ hU => logOp_isometry K hU,
    fun Us hUs => ?_, fun _ _ _ _ hW => isLocallyBounded_badF hl ht hr hq hx hW⟩
  have h2 : (ks.zip Us).map Prod.fst = ks := List.map_fst_zip hUs.ge
  have h := isSpanDecoder_runDec_cuts hF hsz (Q := Q) (C := s.circ)
    (fun b j hj => hQ _ (h0 b j hj)) (cs := ks.zip Us) (by rwa [h2]) fun c hc => by
      have h3 := h1 c.1 (List.of_mem_zip hc).1
      exact ⟨h3.1, fun b j hj => hQ _ (h3.2 b j hj)⟩
  have h4 : K.cutsPos s.circ (ks.zip Us) = (ks.map (K.cutPos s.circ)).zip (Us.map K.logOp) :=
    List.zip_map.symm
  rw [h4] at h
  exact h

end Compile

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
open CoherentTower DistillTower Geometry

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **A circuit of a level on two lines** (Gottesman, Section 15.2.2, Figure 15.3), with positions
between several time steps: as `StabKit.exists_ladder`. The circuit does not depend on the rates. -/
theorem exists_ladder_cuts {k : ℕ} (hk : 0 < k) {u : Prop} {m : ℕ} {Out : Type}
    (s : KSpec (towA k u m) Out) {N R : ℕ} (x : s.B ↪ Fin N)
    (hR : ∀ i c c', (x (s.circ.prog.pos i c)).val ≤ x (s.circ.prog.pos i c') + R) {ks : List ℕ}
    {D : ℕ} (hT : s.InStepsCuts ks D) :
    ∃ (s' : KSpec (towA k u m) Out) (x' : s'.B ↪ Fin N × Bool) (ks' : List ℕ),
      (∀ i c c', c ≠ c' →
        GridAdj (ladder (x' (s'.circ.prog.pos i c))) (ladder (x' (s'.circ.prog.pos i c')))) ∧
      s'.InStepsCuts ks' (D * Strip.per R (4 * (R + 1) + 2)) ∧
      s'.circ.FirstIn (towPauli k u m) 0 ∧
      (∀ k' ∈ ks', s'.circ.FirstIn (towPauli k u m) k') ∧
      ∀ {r : Bool → ℝ}, 0 ≤ r → s'.CutsSim.{w} ks' (fun j => r (towInj k u m (s'.circ.prog.sh j)))
        s ks fun j => laneRate (stripSize R) r (towInj k u m (s.circ.prog.sh j)) := by
  obtain ⟨τ, cs, h1, h2, hcs, h3, h4⟩ := hT
  obtain ⟨S', -, rfl, hw, hfr, hadj⟩ := exists_strip (routable_towA k u m) (towA_ar_pos k u m)
    (waits_towA hk u m) s x (fun i b hb b' hb' => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      obtain ⟨a', -, rfl⟩ := mem_map.1 hb'
      exact hR i a a') h1 h2
  refine ⟨S'.spec, Function.Embedding.refl _, cs.map S'.cut, S'.gridAdj hadj,
    (S'.inStepsCuts hcs).mono (Nat.mul_le_mul_right _ ?_), ?_, fun k' hk' => ?_,
    fun hr => S'.cutsSim (towA_ar_pos k u m) (fun z => towInj_of_towPauli (hw z)) hfr hr
      (h3.imp fun _ _ h => h.2)⟩
  · exact Nat.succ_le_of_lt ((Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (h4 0))).2 fun i _ =>
      h4 i)
  · exact (congrArg (ACircuit.FirstIn _ _) S'.cut_zero).mp (S'.firstIn hw 0)
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hk'
    exact S'.firstIn hw c

/-- **A circuit of the level `m` on two lines of registers is simulated by a circuit of qubits on
two lines** (Gottesman, Section 15.2.2, Figure 15.3, with Lemma 15.7), with operators between
several time steps, for the rates and with the number of locations of `StabKit.exists_twoLines`.
The circuit of qubits does not depend on the rate `p`. -/
theorem exists_twoLines_cuts (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    (u : Prop) {Out : Type} :
    ∀ m (s : KSpec (towA S.numLogical u m) Out) {N : ℕ} (x : s.B ↪ Fin N × Bool),
      (∀ i c c', c ≠ c' →
        GridAdj (ladder (x (s.circ.prog.pos i c))) (ladder (x (s.circ.prog.pos i c')))) →
      ∀ {ks : List ℕ} {D : ℕ}, s.InStepsCuts ks D →
        s.circ.FirstIn (towPauli S.numLogical u m) 0 →
        (∀ k ∈ ks, s.circ.FirstIn (towPauli S.numLogical u m) k) →
        ∃ (s' : KSpec (alph u fun _ => ()) Out) (ks' : List ℕ) (D' : ℕ), s'.OnTwoLines ∧
          s'.InStepsCuts ks' D' ∧
          s'.n + 2 ≤ 2 * N * (D * ∏ j ∈ range m, laneSize ι * levSize hk t u j) ∧
          ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → s'.CutsSim.{w} ks' (fun _ => p) s ks
            fun j => laneSeq (levSize hk t u) t (laneSize ι) p m
              (towInj S.numLogical u m (s.circ.prog.sh j))
  | 0, s, N, x, hx, ks, D, hT, _, _ => by
    refine ⟨s, ks, D, ⟨fun b => ladder (x b), ladder_injective.comp x.injective,
      fun b => ladder_snd_lt _, hx⟩, hT, (hT.inStepsCut.card_le ar_pos).trans ?_,
      fun _ _ => .refl s ks _⟩
    have h := Fintype.card_le_of_embedding x
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] at h
    rw [range_zero, prod_empty, Nat.mul_one]
    exact Nat.mul_le_mul_right D h
  | m + 1, s, N, x, hx, ks, D, hT, h0, h1 => by
    obtain ⟨s₁, x₁, ks₁, hadj, hT₁, hf, hf', hs⟩ := exists_ladder_cuts.{w} hk
      ((towK hk t u m).ftSpec s) (R := 3 * Fintype.card (LA ι)) (blockPos (LA ι) x)
      (fun i c c' => blockPos_le x
        (ftSpec_blocks (P := fun b b' => b = b' ∨ GridAdj (ladder (x b)) (ladder (x b')))
          (fun _ => .inl rfl) (fun i c c' h => .inr (hx i c c' h)) i c c') _ _)
      (InTimeSteps.ftSpecCuts (towK_inTimeSteps hk t u m) hT)
    obtain ⟨s', ks', D', hs', hT', hn, hsim⟩ := exists_twoLines_cuts hk hd ht u m s₁ x₁ hadj
      hT₁ hf hf'
    refine ⟨s', ks', D', hs', hT', hn.trans ?_, fun {p} hp0 hp => ?_⟩
    swap
    · have hr := laneSeq_nonneg (N := levSize hk t u) (t := t) (E := laneSize ι) hp0 m
      obtain ⟨hq, hq'⟩ := laneSeq_small ht (one_le_laneSize (ι := ι)) (one_le_size S t)
        (one_le_growth hk) (recSize_towK_le_real hk t u) hp0 hp m
      exact ((hsim hp0 hp).trans (hs hr)).trans (cutsSim_ftSpec
        (towK_isFTF hk hd u m) (fun σ _ => succ_le_ng_towK hk t u m σ) (towK_fragLocal hk t u m)
          ht (towK_idle hk t u m) hT.pairwise h0 (fun k hk => ⟨hT.le k hk, h1 k hk⟩)
            (laneRate_nonneg _ hr) hq hq')
    rw [prod_range_succ]
    exact volume_level_le (two_mul_ne_le_levSize hk t u m (s.circ.prog.sh 0)) _ N D _

end StabKit

end HilbertMB
