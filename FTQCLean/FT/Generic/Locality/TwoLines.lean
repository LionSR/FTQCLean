/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.Plane
import FTQCLean.FT.Generic.Stabilizer.PrepHam
import FTQCLean.FT.Generic.Stabilizer.Routable
import FTQCLean.FT.Generic.Locality.StripSpec

/-!
# The threshold theorem on two parallel lines

Gottesman, Section 15.2.2: a concatenated code runs on two parallel lines of qubits with gates
between neighbours (Figure 15.3), and the threshold is that of the gadgets with the additional
locations. The circuit of every level is arranged on two lines of registers, and is then compiled by
the gadgets of the next lower level (`FTQCLean.FT.Generic.Stabilizer.Tower`). The block of a
register fills an interval of the line that is formed by the pairs of neighbouring registers of the
two lines, so the qubits of a location of the compiled circuit are at a distance at most three times
the size of a block. The compiled circuit is arranged on two lines again, with a number of
additional locations that depends on the code only (`Kit.Strip`). So the levels are those of the
threshold theorem without locality, for gadgets that are larger by a constant factor.

The code is any stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, all
logical qubits of a block being in use. The book gives the argument for concatenated codes in
general and carries it out for the 7-qubit code.

The circuit begins with the preparation of its qubits, and the noise is that of
`StabKit.threshold_hamiltonian_prep_gateSet`: all coherent families of fault-path operators, or a
Hamiltonian that couples the qubits to a bath, from every mixed initial state of the qubits and the
bath. The classical control is without noise, as in Definition 15.2.

## Main definitions

* `StabKit.laneThreshold`: the threshold on two lines, a positive number that depends on the code
  only (`StabKit.laneThreshold_pos`).

## Main statements

* `StabKit.exists_twoLines`: **a circuit of any level on two lines of registers is simulated by a
  circuit of qubits on two lines.**
* `StabKit.threshold_twoLines_cliffordT`, `StabKit.threshold_twoLines_gateSet`: **the threshold
  theorem on two lines**, for Clifford + `T` words and for circuits over a finite gate set.
* `StabKit.threshold_hamiltonian_twoLines_gateSet`: **the same for Hamiltonian noise.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2, Figure 15.3, Theorems 15.1 and 15.5, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open Geometry

/-! ### The blocks on a line -/

section Blocks

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] {Out : Type} {K : Kit A' A W Sc Rb} {s : KSpec A' Out}

/-- **The blocks of a location of the compiled circuit** are one block or belong to different
systems of one location of the circuit. -/
theorem ftSpec_blocks [Nonempty W] [Fintype Sc] [DecidableEq Sc] {P : s.B → s.B → Prop}
    (h0 : ∀ b, P b b)
    (hP : ∀ i c c', c ≠ c' → P (s.circ.prog.pos i c) (s.circ.prog.pos i c')) (x) (c c') :
    P ((K.ftSpec s).circ.prog.pos x c).1 ((K.ftSpec s).circ.prog.pos x c').1 := by
  suffices h : ∀ y (c c' : Fin (A.ar (K.csh s.circ y))),
      P (K.cpos s.circ y c).1 (K.cpos s.circ y c').1 from h (K.locE s.circ x) c c'
  rintro (⟨j, i⟩ | ⟨k, i⟩) c c'
  · change P (s.circ.prog.pos j (K.gpos _ i c).1) (s.circ.prog.pos j (K.gpos _ i c').1)
    by_cases h : (K.gpos (s.circ.prog.sh j) i c).1 = (K.gpos (s.circ.prog.sh j) i c').1
    · rw [h]
      exact h0 _
    · exact hP j _ _ h
  · exact h0 _

variable {B : Type} {N : ℕ}

/-- **The qubits of the blocks on one line**: the blocks of the registers of the two lines at the
position `p` fill the intervals `2 p` and `2 p + 1` of the line. -/
noncomputable def blockPos (W : Type) [Fintype W] (x : B ↪ Fin N × Bool) :
    B × W ↪ Fin (N * 2 * Fintype.card W) :=
  (x.prodMap (Fintype.equivFin W).toEmbedding).trans
    ((((Equiv.refl (Fin N)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin (Fintype.card W)))|>.trans finProdFinEquiv).toEmbedding

omit [DecidableEq W] in
theorem blockPos_val (x : B ↪ Fin N × Bool) (b : B) (v : W) : (blockPos W x (b, v)).val =
    (Fintype.equivFin W v).val +
      Fintype.card W * ((finTwoEquiv.symm (x b).2).val + 2 * (x b).1.val) := rfl

omit [DecidableEq W] in
/-- The qubits of the blocks of one register or of two neighbours are near each other. -/
theorem blockPos_le (x : B ↪ Fin N × Bool) {b b' : B}
    (h : b = b' ∨ GridAdj (ladder (x b)) (ladder (x b')))
    (v v' : W) : (blockPos W x (b, v)).val ≤ blockPos W x (b', v') + 3 * Fintype.card W := by
  have key : (finTwoEquiv.symm (x b).2).val + 2 * (x b).1.val ≤
      (finTwoEquiv.symm (x b').2).val + 2 * (x b').1.val + 2 := by
    have h1 : ∀ a : Bool, (finTwoEquiv.symm a).val = a.toNat := by decide
    rw [h1, h1]
    rcases h with rfl | h
    · omega
    · have h2 := Bool.toNat_lt (x b).2
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      all_goals simp only [ladder] at h3 h4; omega
  have h1 := (Nat.mul_le_mul_left (Fintype.card W) key).trans_eq (Nat.mul_add _ _ _)
  have h2 := (Fintype.equivFin W v).isLt
  rw [blockPos_val, blockPos_val]
  omega

end Blocks

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
open CoherentTower DistillTower Geometry

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-! ### One level -/

/-- The locations of the shapes that idle are ordinary ones. -/
theorem towInj_of_towPauli {k : ℕ} {u : Prop} : ∀ {m} {σ : (towA k u m).Sh}, towPauli k u m σ →
    towInj k u m σ = false
  | 0, _, h => congrArg isInj h
  | _ + 1, _, h => congrArg isInj h

/-- **A circuit of a level on two lines** (Gottesman, Section 15.2.2, Figure 15.3): a circuit in
time steps, with registers on a line and locations on registers at a distance at most `R`, is
simulated by a circuit in time steps on two lines, with locations on one register or on two
neighbours. A time step of the circuit takes `Kit.Strip.per` steps on two lines, a number of the
order of `R ^ 2`. The rates are mapped by `Kit.laneRate`. -/
theorem exists_ladder {k : ℕ} (hk : 0 < k) {u : Prop} {m : ℕ} {Out : Type}
    (s : KSpec (towA k u m) Out) {N R : ℕ} (x : s.B ↪ Fin N)
    (hR : ∀ i c c', (x (s.circ.prog.pos i c)).val ≤ x (s.circ.prog.pos i c') + R) {k₀ D : ℕ}
    (hT : s.InStepsCut k₀ D) {r : Bool → ℝ} (hr : 0 ≤ r) :
    ∃ (s' : KSpec (towA k u m) Out) (x' : s'.B ↪ Fin N × Bool) (k' : ℕ), k' ≤ s'.n + 2 ∧
      (∀ i c c', c ≠ c' →
        GridAdj (ladder (x' (s'.circ.prog.pos i c))) (ladder (x' (s'.circ.prog.pos i c')))) ∧
      s'.InStepsCut k' (D * Strip.per R (4 * (R + 1) + 2)) ∧
      s'.circ.FirstIn (towPauli k u m) 0 ∧
      s'.circ.FirstIn (towPauli k u m) k' ∧
      s'.CutSim.{w} k' (fun j => r (towInj k u m (s'.circ.prog.sh j))) s k₀
        fun j => laneRate (stripSize R) r (towInj k u m (s.circ.prog.sh j)) := by
  obtain ⟨τ, c, h1, h2, h3, h4⟩ := hT
  obtain ⟨S', -, rfl, hw, hfr, hadj⟩ := exists_strip (routable_towA k u m) (towA_ar_pos k u m)
    (waits_towA hk u m) s x (fun i b hb b' hb' => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      obtain ⟨a', -, rfl⟩ := mem_map.1 hb'
      exact hR i a a') h1 h2
  refine ⟨S'.spec, Function.Embedding.refl _, S'.cut c, S'.cut_le c, S'.gridAdj hadj,
    (S'.inStepsCut c).mono (Nat.mul_le_mul_right _ ?_), ?_, S'.firstIn hw c,
    S'.cutSim (towA_ar_pos k u m) (fun z => towInj_of_towPauli (hw z)) hfr hr h3⟩
  · exact Nat.succ_le_of_lt ((Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (h4 0))).2 fun i _ =>
      h4 i)
  · exact (congrArg (ACircuit.FirstIn _ _) S'.cut_zero).mp (S'.firstIn hw 0)

/-! ### The levels -/

/-- The factor of the size of the gadgets on two lines. -/
def laneSize (ι : Type) [Fintype ι] : ℕ := stripSize (3 * Fintype.card (LA ι))

/-- The sizes of the extended rectangles of the levels. -/
noncomputable def levSize (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) (m : ℕ) : ℕ :=
  (towK hk t u m).recSize t

/-- **The threshold on two lines** for a stabilizer code `S`: that of the concatenation without
locality for gadgets that are `2 * laneSize ι` times as large. -/
noncomputable def laneThreshold (S : StabCode ι) (t : ℕ) : ℝ :=
  seqThreshold (2 * laneSize ι * (6 * wL S t)) (S.numLogical ^ 2) t

omit [DecidableEq ι] in
theorem one_le_laneSize : 1 ≤ laneSize ι :=
  Nat.mul_pos Strip.per_pos (Nat.mul_pos (Nat.succ_pos _) two_pos)

omit [DecidableEq ι] in
/-- **The threshold on two lines is positive.** -/
theorem laneThreshold_pos (hk : 0 < S.numLogical) (t : ℕ) : 0 < laneThreshold S t :=
  seqThreshold_pos (one_le_two.trans (two_le_laneSize one_le_laneSize (one_le_size S t)))
    (one_le_growth hk) t

/-- **The number of time steps of the gadgets of a level** is at most the size of an extended
rectangle. -/
theorem two_mul_ne_le_levSize (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) (m : ℕ)
    (σ : (towA S.numLogical u (m + 1)).Sh) :
    2 * ((towK hk t u m).ne + 2) ≤ levSize hk t u m := by
  have h1 : 1 ≤ (towK hk t u m).amax :=
    (towA_ar_pos _ u (m + 1) σ).trans_le ((towK hk t u m).ar_le σ)
  refine le_trans ?_ (le_max_left _ _)
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 h1)).trans (Nat.le_add_right _ _)

/-- The positions and the time steps of one level. -/
theorem volume_level_le {T L : ℕ} (hT : T ≤ L) (c N D P : ℕ) :
    2 * (N * 2 * c) * (D * T * Strip.per (3 * c) (4 * (3 * c + 1) + 2) * P) ≤
      2 * N * (D * (P * (stripSize (3 * c) * L))) := by
  have h : 2 * c * T ≤ (3 * c + 1) * 2 * L := Nat.mul_le_mul (by omega) hT
  calc _ = 2 * N * D * P * Strip.per (3 * c) (4 * (3 * c + 1) + 2) * (2 * c * T) := by ring
    _ ≤ 2 * N * D * P * Strip.per (3 * c) (4 * (3 * c + 1) + 2) * ((3 * c + 1) * 2 * L) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by
      rw [stripSize]
      ring

/-- **A circuit of the level `m` on two lines of registers is simulated by a circuit of qubits on
two lines** (Gottesman, Section 15.2.2, Figure 15.3, with Lemma 15.7), with an operator between two
time steps, for the rates `Kit.laneSeq`. Every circuit runs in time steps with a wait location on
every idle system. For a circuit with `N` positions and `D` time steps the number of locations is at
most `2 N D`, times a factor for every level that depends on the code and the level only. -/
theorem exists_twoLines (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) (u : Prop)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ laneThreshold S t) {Out : Type} :
    ∀ m (s : KSpec (towA S.numLogical u m) Out) {N : ℕ} (x : s.B ↪ Fin N × Bool),
      (∀ i c c', c ≠ c' →
        GridAdj (ladder (x (s.circ.prog.pos i c))) (ladder (x (s.circ.prog.pos i c')))) →
      ∀ {k₀ D : ℕ}, k₀ ≤ s.n + 2 → s.InStepsCut k₀ D →
        s.circ.FirstIn (towPauli S.numLogical u m) 0 →
        s.circ.FirstIn (towPauli S.numLogical u m) k₀ →
        ∃ (s' : KSpec (alph u fun _ => ()) Out) (k' : ℕ), k' ≤ s'.n + 2 ∧ s'.OnTwoLines ∧
          s'.InTimeStepsCut k' ∧
          s'.n + 2 ≤ 2 * N * (D * ∏ j ∈ range m, laneSize ι * levSize hk t u j) ∧
          s'.CutSim.{w} k' (fun _ => p) s k₀ fun j => laneSeq (levSize hk t u) t (laneSize ι) p m
              (towInj S.numLogical u m (s.circ.prog.sh j))
  | 0, s, N, x, hx, k₀, D, hk₀, hT, _, _ => by
    refine ⟨s, k₀, hk₀, ⟨fun b => ladder (x b), ladder_injective.comp x.injective,
      fun b => ladder_snd_lt _, hx⟩, hT.inTimeStepsCut, (hT.card_le ar_pos).trans ?_, .refl s k₀ _⟩
    have h := Fintype.card_le_of_embedding x
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] at h
    rw [range_zero, prod_empty, Nat.mul_one]
    exact Nat.mul_le_mul_right D h
  | m + 1, s, N, x, hx, k₀, D, hk₀, hT, h0, h1 => by
    have hr := laneSeq_nonneg (N := levSize hk t u) (t := t) (E := laneSize ι) hp0 m
    obtain ⟨hq, hq'⟩ := laneSeq_small ht (one_le_laneSize (ι := ι)) (one_le_size S t)
      (one_le_growth hk) (recSize_towK_le_real hk t u) hp0 hp m
    obtain ⟨s₁, x₁, k₁, hk₁, hadj, hT₁, hf, hf', hs⟩ := exists_ladder.{w} hk
      ((towK hk t u m).ftSpec s) (R := 3 * Fintype.card (LA ι)) (blockPos (LA ι) x)
      (fun i c c' => blockPos_le x
        (ftSpec_blocks (P := fun b b' => b = b' ∨ GridAdj (ladder (x b)) (ladder (x b')))
          (fun _ => .inl rfl) (fun i c c' h => .inr (hx i c c' h)) i c c') _ _)
      (InTimeSteps.ftSpecCut (towK_inTimeSteps hk t u m) hT) hr
    obtain ⟨s', k', hk', hs', hT', hn, hsim⟩ := exists_twoLines hk hd ht u hp0 hp m s₁ x₁ hadj hk₁
      hT₁ hf hf'
    refine ⟨s', k', hk', hs', hT', hn.trans ?_, (hsim.trans hs).trans (cutSim_ftSpec
      (towK_isFTF hk hd u m) (fun σ _ => succ_le_ng_towK hk t u m σ) (towK_fragLocal hk t u m) ht
        (towK_idle hk t u m) hk₀ h0 h1 (laneRate_nonneg _ hr) hq hq')⟩
    rw [prod_range_succ]
    exact volume_level_le (two_mul_ne_le_levSize hk t u m (s.circ.prog.sh 0)) _ N D _

/-! ### The threshold theorem -/

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- **Below the threshold on two lines the rate of the preparations of the magic state is one that
distillation tolerates.** -/
theorem magicRate_lane_le (hk : 0 < S.numLogical) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ laneThreshold S t) :
    210 * (14 * (2 * laneSize ι * (6 * wL S t) * p)) ≤ 1 / 2 := by
  have h3 : (35 : ℝ) ≤ wL S t := by exact_mod_cast thirtyfive_le_wL S ht
  have hE : (1 : ℝ) ≤ laneSize ι := by exact_mod_cast one_le_laneSize (ι := ι)
  have hg := one_le_growth hk
  have h2 : (420 : ℝ) ≤ 2 * laneSize ι * (6 * wL S t) := by nlinarith
  rw [laneThreshold] at hp
  set a : ℝ := 2 * laneSize ι * (6 * wL S t) with ha
  have h4 : (4 * a) ^ 2 ≤ (4 * a * (S.numLogical : ℝ) ^ 2) ^ (t + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hg) 2).trans
      (pow_le_pow_right₀ (by nlinarith) (by omega))
  have h5 : seqThreshold a (S.numLogical ^ 2) t ≤ 1 / (4 * (4 * a) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h6 := hp.trans h5
  rw [le_div_iff₀ (by positivity)] at h6
  have h7 : 0 ≤ a * p := by positivity
  have h8 : 64 * a * (a * p) ≤ 1 := by linarith
  have h9 := mul_le_mul_of_nonneg_right h2 h7
  linarith

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines, Clifford + `T` words** (Gottesman,
Section 15.2.2, Figure 15.3, Theorem 15.5 with Lemma 15.7 and Sections 13.3-13.5 and 15.8.2). Let
`S` be a stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let
`0 ≤ p ≤ StabKit.laneThreshold S t`. For every Clifford + `T` word and every `ε > 0` there is a
circuit on two parallel lines of qubits, with locations on one qubit or on two neighbours, that runs
in time steps with a wait location on every idle qubit and begins with the preparation of its
qubits, such that every coherent family of the circuit with the rate `p` gives an outcome
distribution within `ε` of the measurement distribution of the word applied to `|0…0⟩`, from every
initial state. -/
theorem threshold_twoLines_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hle : p ≤ laneThreshold S t) (gl : List (RGate κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : KSpec (alph True fun _ => ()) (κ → F2)) (k : ℕ), k ≤ s.n + 2 ∧ s.OnTwoLines ∧
      s.InTimeStepsCut k ∧ s.circ.CutClose.{w} k p (wordLaw gl) ε := by
  classical
  have hE := one_le_laneSize (ι := ι)
  have ha := one_le_size S t
  have hg := one_le_growth hk
  have hN := recSize_towK_le_real hk t True
  have hω := magicRate_lane_le hk ht hp0 hle
  set x : ℝ := 2 * laneSize ι * (6 * wL S t) * p with hx
  have hpx : p ≤ x := le_mul_of_one_le_left hp0 (one_le_two.trans (two_le_laneSize hE ha))
  have hx0 : 0 ≤ x := hp0.trans hpx
  obtain ⟨r, L₀, h⟩ := exists_rounds_levels hp0 (ω := 14 * x) (by positivity) hω gl.length
    (fun r => ((prepSpec gl r).n + 2) * Fintype.card (prepSpec gl r).B +
      (2 * Fintype.card (WQ gl r) + ((magicSpec gl r).n + 2))) hε
  obtain ⟨e, he, hxe⟩ := h L₀ le_rfl
  -- the program on registers, one qubit of the program in each
  set E₀ := stripSize (Fintype.card (magicSpec gl r).B) with hE₀
  set L := L₀ + 2 * E₀ with hL
  have hl : Nonempty (Lam S.numLogical L) := nonempty_lam hk L
  let pl : (magicSpec gl r).B ↪ (magicSpec gl r).B × Lam S.numLogical L :=
    ⟨fun b => (b, Classical.arbitrary _), fun b b' h => congrArg Prod.fst h⟩
  have hpl : (magicSpec gl r).Apart pl isInj 1 :=
    KSpec.Alone.apart (fun i _ a b h => (show b = _ from h) ▸ mem_map_of_mem _ (mem_univ a))
      fun i hi => ⟨_, blk_magicSpec gl r (lt_card_of_isInj gl r hi)⟩
  -- the rates of the level of the program
  have hr := laneSeq_nonneg (N := levSize hk t True) (t := t) (E := laneSize ι) hp0 (L + 1)
  have h1 : laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) false ≤ p / 2 ^ (L + 1) :=
    (laneSeq_false_le ht hE ha hg hN hp0 hle (L + 1)).trans (seq_le_div_two_pow hg hp0 (L + 1))
  have h2 : laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) true ≤
      13 * x - 12 * (x / 2 ^ (L + 1)) := laneSeq_true_le ht hE ha hg hN hp0 hle (L + 1)
  have h3 : 2 * E₀ * laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) false ≤
      p / 2 ^ (L₀ + 1) := by
    have h4 : (2 * E₀ : ℝ) ≤ 2 ^ (2 * E₀) := by exact_mod_cast Nat.lt_two_pow_self.le
    have h5 : p / 2 ^ (L + 1) * 2 ^ (2 * E₀) = p / 2 ^ (L₀ + 1) := by
      rw [hL, show L₀ + 2 * E₀ + 1 = L₀ + 1 + 2 * E₀ by omega, pow_add, ← div_div,
        div_mul_cancel₀ _ (by positivity)]
    rw [← h5, mul_comm]
    exact mul_le_mul h1 h4 (by positivity) (by positivity)
  have h4 : p / 2 ^ (L₀ + 1) ≤ p / 2 := by
    refine div_le_div_of_nonneg_left hp0 two_pos ?_
    exact le_self_pow₀ one_le_two (Nat.succ_ne_zero _)
  have h5 : 0 ≤ x / 2 ^ (L + 1) := by positivity
  have hx1 : 14 * x ≤ 1 := by linarith
  have h6 : E₀ * laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) false ≤ 1 / 2 := by linarith
  obtain ⟨s₁, x₁, k₁, hk₁, hadj, hT₁, hf, hf', hs⟩ := exists_ladder.{w} hk
    (waitPlace (prepSpec gl r) pl) (R := Fintype.card (magicSpec gl r).B)
    (Fintype.equivFin (magicSpec gl r).B).toEmbedding (fun i c c' =>
      (Fin.isLt _).le.trans (Nat.le_add_left _ _))
    (inStepsCut_waitPlace (prepSpec gl r) pl (2 * Fintype.card (WQ gl r))) hr
  obtain ⟨s, k, hk', hs', hT, -, hsim⟩ := exists_twoLines.{w} hk hd ht True hp0 hle (L + 1) s₁ x₁
    hadj hk₁ hT₁ hf hf'
  refine ⟨s, k, hk', hs', hT, cutClose_of_cutSim_prep gl r hpl ((hsim.trans hs).mono
    (fun j => laneRate_nonneg _ hr _) fun j => ?_) (q := p / 2 ^ (L₀ + 1)) (ω := 14 * x)
      (ω' := 14 * x) (by positivity) (by positivity) (by positivity) hx1 (by rw [pow_one, pow_one])
        hxe he⟩
  cases towInj S.numLogical True (L + 1) ((waitPlace (prepSpec gl r) pl).circ.prog.sh j) with
  | false => exact (laneRate_false_le hr h6).trans (h3.trans_eq (ite_eq_right
      Bool.false_ne_true).symm)
  | true =>
    refine (laneRate_true_le hr h6 (by linarith)).trans (le_trans ?_ (ite_eq_left rfl).ge)
    linarith

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines, circuits over a finite gate set** (Gottesman,
Section 15.2.2, Figure 15.3, Theorem 15.5 with Sections 13.3-13.5, 15.1.1, 15.8.2 and
Theorem 15.1): under the hypotheses of `StabKit.threshold_twoLines_cliffordT`, for every finite
family of unitary gates, every circuit `c` of gates of the family and every `ε > 0` there is such a
circuit on two parallel lines whose outcome distribution is within `ε` of the measurement
distribution of `c` on `|0…0⟩`. -/
theorem threshold_twoLines_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hle : p ≤ laneThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : KSpec (alph True fun _ => ()) (κ → F2)) (k : ℕ), k ≤ s.n + 2 ∧ s.OnTwoLines ∧
      s.InTimeStepsCut k ∧ s.circ.CutClose.{w} k p (gateSetLaw U c) ε := by
  classical
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨s, k, hk', hs, hT, h⟩ := threshold_twoLines_cliffordT.{w} hk hd ht hp0 hle gl
    (half_pos hε)
  exact ⟨s, k, hk', hs, hT, h.of_statDist_le hgl⟩

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines for Hamiltonian noise** (Gottesman,
Section 15.2.2, Figure 15.3, Definition 15.2 and Theorem 15.5). Let `S` be a stabilizer code with a
logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let `m η ≤ StabKit.laneThreshold S t`.
For every finite family of unitary gates, every circuit `c` of gates of the family and every `ε > 0`
there is a circuit on two parallel lines of qubits, with locations on one qubit or on two
neighbours, that runs in time steps with a wait location on every idle qubit and begins with the
preparation of its qubits, whose outcome distribution is within `ε` of the measurement distribution
of `c` on `|0…0⟩`, for every Hamiltonian model and every mixed initial state of the qubits and the
bath as in `Kit.KSpec.HamClose`. -/
theorem threshold_hamiltonian_twoLines_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ laneThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : KSpec (alph True fun _ => ()) (κ → F2)) (k : ℕ), k ≤ s.n + 2 ∧ s.OnTwoLines ∧
      s.InTimeStepsCut k ∧ s.HamClose.{w} k η m (gateSetLaw U c) ε := by
  obtain ⟨s, k, hk', hs, hT, h⟩ := threshold_twoLines_gateSet.{w} hk hd ht (by positivity) hle U c
    hε
  exact ⟨s, k, hk', hs, hT, h.hamClose hk'⟩

end StabKit

end HilbertMB
