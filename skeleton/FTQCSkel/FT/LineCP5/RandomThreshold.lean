/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomGram
import FTQCSkel.FT.LineCP5.RandomWalk

/-!
# The statistical-distance threshold on a single line, for random outcomes

Gottesman, Section 15.2.2 (p. 284) with Theorem 15.5 (Section 15.8.3) and Section 15.8.2: the
single line of qubits with nearest-neighbour gates, the distance-5 Bacon–Shor code, and
independent completely positive noise, or coherent non-Markovian noise with a shared bath. The
first stage (`FTQCLean.FT.LineCP5.Threshold`) bounds the probability of an outcome that the
ideal circuit never produces; this file bounds the statistical distance to the ideal outcome
distribution, for circuits whose outcome is random.

The proof is the Gram form of Lemma 14.5 (`QCoh.SimData`): the Gram matrix of two fault runs on
good fault paths, read through the decoder, is a multiple of the ideal distribution. Its two
inputs are Lemma 14.5 on the decoded records (`BS5Line.push_recDist_line`) and the lift of
spacetime stabilizers through one level of the line tower (`BS5Line.liftStab_line`): through the
compact `FT(C)` by bare logical operators (`BS5Line.spath_ftC`) and through the SWAP conversion
(`CSSLine.spath_conv`).

## Main statements

* `BS5Line.noAtt_subset_ancZ`: an occupant of a walk without charged location is an ancilla
  site, and the walk is that of a `CNOT` of a transversal gadget.
* `BS5Line.liftStab_line` (**Lemma 15.7 in Gram form, one level of the line tower**).
* `BS5Line.simData_lineTower`: the line tower simulates its logical circuit on good paths.
* `BS5Line.statDist_line_le`, `BS5Line.exists_level_statDist_line` (**Theorem 15.5 on a single
  line as a statistical distance**, coherent noise with a bath).
* `BS5Line.exists_level_statDist_chan_line` (**the single line under independent completely
  positive noise, random outcomes**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2, Section 15.8.3 (Theorem 15.5, Lemma 15.7),
Section 14.1 (Lemma 14.5, Theorem 14.6).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower (Op Lnk Circuit wir Fault)

namespace BS5Line

section Occupant

variable {Out : Type} {N : ℕ}

/-- **No charged location means no adjacent location of the cell**: if no location is charged
with the occupant `w` of the walk of `l`, no location related to `l` by `ok` acts on `w` next
after or last before `l`. -/
theorem not_exists_of_att_eq_empty {Q L : Type} {P : List (L × Op Q)}
    {ok : L → L → Prop} {l : L} {w : Q} (h : att P ok l w = ∅) :
    ¬ ∃ y ∈ P, ok l y.1 ∧ (AdjA P l y w ∨ AdjB P l y w) := by
  intro hex
  unfold att at h
  rw [dite_eq_left hex] at h
  exact (singleton_nonempty _).ne_empty h

set_option synthInstance.maxSize 1024 in -- the instances on the sites of `FT(C)` are large
/-- **An occupant without charged location is an ancilla site of a transversal gadget**: on
the line of the compact `FT(C)`, an occupant of the walk of a `CNOT` with no location of the
same cell acting on it next or before is an ancilla site, and the `CNOT` lies in a transversal
gadget. -/
theorem noAtt_subset_ancZ (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (y : (ftC false C).L × Op (C.Q × Fin 26)) (hy : y ∈ (ftC false C).prog) :
    noAtt (LineBitTower.linePath (e26 e)) (ftC false C).prog SameCell y ⊆ ancZ C y := by
  intro w hw
  unfold noAtt at hw
  split at hw
  next a b h hc =>
    rw [mem_filter, List.mem_toFinset] at hw
    obtain ⟨hw, hatt⟩ := hw
    have hno := not_exists_of_att_eq_empty hatt
    have hy' : y ∈ (ftProg C.prog).map (gC C.prog) := hy
    have hm := LineBitTower.mem_linePath (e := e26 e) h hw
    rw [val_e26, val_e26, val_e26] at hm
    have hw26 := w.2.isLt
    rcases cnot_cases hy' hc with ⟨x₀, hx₀, a₀, b₀, hab, p, hop, rfl, rfl, rfl⟩ |
      ⟨x₀, hx₀, k, hk1, hk2, y₁, hy₁, pp, rfl, rfl, rfl⟩
    · by_cases hw0 : w.2 = 0
      · exact mem_image.mpr ⟨w.1, mem_univ _, Prod.ext rfl hw0.symm⟩
      exfalso
      refine hno ?_
      have hadj := hNN x₀ hx₀ a₀ b₀ hab hop
      unfold Geometry.LineAdj at hadj
      simp only [Fin.val_succ] at hm
      have hp := (idx p).isLt
      obtain ⟨A, B, hD, -⟩ := seg_gad hx₀
      have hxS : gC C.prog (gs C.prog x₀.1 p, gadOp C.prog x₀.2 p) ∈
          (gadProg C.prog x₀.1 x₀.2).map (gC C.prog) :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)
      have hw1 : w.1 = a₀ ∨ w.1 = b₀ := by
        have : (e w.1 : ℕ) = e a₀ ∨ (e w.1 : ℕ) = e b₀ := by omega
        rcases this with h' | h'
        · exact Or.inl (e.injective (Fin.ext h'))
        · exact Or.inr (e.injective (Fin.ext h'))
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hw0
      have hj' : idx (idx.symm j) = j := idx.apply_symm_apply j
      have hyS : gC C.prog (gs C.prog x₀.1 (idx.symm j), gadOp C.prog x₀.2 (idx.symm j)) ∈
          (gadProg C.prog x₀.1 x₀.2).map (gC C.prog) :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩)
      have hwy : w ∈
          (gC C.prog (gs C.prog x₀.1 (idx.symm j), gadOp C.prog x₀.2 (idx.symm j))).2.supp := by
        obtain ⟨w1, w2⟩ := w
        simp only at hj hw1
        subst hj
        rcases hw1 with rfl | rfl <;> simp [hop, gadOp, cmap, σB, Op.supp, hj', hab]
      have hne : gC C.prog (gs C.prog x₀.1 (idx.symm j), gadOp C.prog x₀.2 (idx.symm j)) ≠
          gC C.prog (gs C.prog x₀.1 p, gadOp C.prog x₀.2 p) := by
        intro he
        have h1 := gs_injective C.prog x₀.1 (congrArg Prod.fst he)
        rw [← h1, hj'] at hm
        rw [← hj] at hm
        simp only [Fin.val_succ] at hm
        rcases hw1 with h' | h' <;> rw [h'] at hm <;> omega
      obtain ⟨y', hy'S, hadj'⟩ := exists_adj_of_seg hD hxS hyS hne hwy
      refine ⟨y', show y' ∈ (ftProg C.prog).map (gC C.prog) by rw [hD]; simp [hy'S], ?_,
        hadj'⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'S
      obtain ⟨p'', -, rfl⟩ := List.mem_map.mp hz
      exact (rfl : x₀.1 = x₀.1)
    · exfalso
      refine hno ?_
      obtain ⟨A, B, hD⟩ := seg_ec hx₀ k hk1 hk2
      have hpp := (idx pp).isLt
      simp only [Fin.val_succ, Fin.val_zero] at hm
      have hw1 : w.1 = k.val.2 := fst_eq_of_between e (i := (idx pp) + 1) (j := 0)
        (by simpa using hm.1) (by simpa using hm.2) (by omega) (by omega)
      have hw0 : w.2 ≠ 0 := by
        intro h0
        rw [h0, hw1] at hm
        simp at hm
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hw0
      have hxS : gC C.prog (es C.prog k y₁.1,
          y₁.2.map (ιE C.prog k.val.2 k) (ιE_injective C.prog k.val.2 k)) ∈
          (ecProg C.prog k).map (gC C.prog) := List.mem_map_of_mem (List.mem_map_of_mem hy₁)
      let r' : Fin 9 := if y₁.1.1.1 = 0 then 8 else 0
      have hr' : r' ≠ y₁.1.1.1 := by
        simp only [r']
        split_ifs with h0
        · rw [h0]; decide
        · exact Ne.symm h0
      obtain ⟨z, hz, hzw⟩ := touch_roundOps r' (idx.symm j)
      have hzE := mem_ecOpsL_of_mem_roundOps hz
      have hyS : gC C.prog (es C.prog k z.1,
          z.2.map (ιE C.prog k.val.2 k) (ιE_injective C.prog k.val.2 k)) ∈
          (ecProg C.prog k).map (gC C.prog) := List.mem_map_of_mem (List.mem_map_of_mem hzE)
      have hwy : w ∈ (gC C.prog (es C.prog k z.1,
          z.2.map (ιE C.prog k.val.2 k) (ιE_injective C.prog k.val.2 k))).2.supp := by
        have := mem_supp_cmap (σB C.prog) (mem_supp_map (ι := ιE C.prog k.val.2 k)
          (hι := ιE_injective C.prog k.val.2 k) hzw)
        have hw' : σB C.prog (ιE C.prog k.val.2 k (.inl (idx.symm j))) = w := by
          simp only [ιE, σB, Equiv.apply_symm_apply]
          exact Prod.ext hw1.symm hj
        rw [hw'] at this
        exact this
      have hne : gC C.prog (es C.prog k z.1,
          z.2.map (ιE C.prog k.val.2 k) (ιE_injective C.prog k.val.2 k)) ≠
          gC C.prog (es C.prog k y₁.1,
            y₁.2.map (ιE C.prog k.val.2 k) (ιE_injective C.prog k.val.2 k)) := by
        intro he
        have h1 := es_injective C.prog k (congrArg Prod.fst he)
        exact hr' (by rw [← mem_roundOps hz, h1])
      obtain ⟨y', hy'S, hadj'⟩ := exists_adj_of_seg hD hxS hyS hne hwy
      refine ⟨y', show y' ∈ (ftProg C.prog).map (gC C.prog) by rw [hD]; simp [hy'S], ?_,
        hadj'⟩
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hy'S
      obtain ⟨z'', -, rfl⟩ := List.mem_map.mp hz'
      exact (rfl : k = k)
  next => simp at hw

end Occupant

section Lift

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}

-- SKEL unit=g15.lr_thm size=M route=spath_of_achain, spath_ftC, spath_conv, exists_achain_of_spath
/-- **Lemma 15.7 in Gram form, one level of the line tower.** Let `C` be a CSS circuit whose
qubits are prepared first and whose `CNOT`s act on neighbours of the line. Every spacetime
stabilizer of `C` avoiding a set `Ψ` of locations lifts, for any two fault paths of the line
circuit of `FT(C)` whose bad locations lie in `Ψ`, to a spacetime stabilizer of that circuit
avoiding both paths, whose record flip the decoder turns into the record flip of the
stabilizer of `C`. -/
theorem liftStab_line (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L) (V : PFrame C.L C.Q)
    (hV : Stab (toS C) Ψ V) (Φ Φ' : Finset (lineConv (ftC false C) (e26 e)).L)
    (h : (lineLevelReduction C e hNN).bad Φ ∪ (lineLevelReduction C e hNN).bad Φ' ⊆ Ψ) :
    ∃ V' : PFrame (lineConv (ftC false C) (e26 e)).L (lineConv (ftC false C) (e26 e)).Q,
      Stab (toS (lineConv (ftC false C) (e26 e))) (Φ ∪ Φ') V' ∧
        ∀ r : (lineConv (ftC false C) (e26 e)).L → Bool,
          decStep C e (r + regRec (lineConv (ftC false C) (e26 e)).prog V'.flip) =
            decStep C e r + regRec C.prog V.flip := by
  sorry

/-- **Spacetime stabilizers of the line tower**: for two fault paths of the level `m` whose
level-`0` fault paths are empty and every period `t` of the ideal record distribution of the
logical circuit, a spacetime stabilizer of the level `m` avoiding both paths shifts the decoded
record by `t`. -/
theorem exists_stab_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (Φ Φ' : Finset (lineTower X m).C.L), cbadLine X h0 m Φ = ∅ →
      cbadLine X h0 m Φ' = ∅ → ∀ t : X.C.L → Bool, IsPeriod ((toS X.C).recDist 0) t →
        ∃ V : PFrame (lineTower X m).C.L (lineTower X m).C.Q,
          Stab (toS (lineTower X m).C) (Φ ∪ Φ') V ∧
            ∀ r, decLine X m (r + regRec (lineTower X m).C.prog V.flip) = decLine X m r + t
  | 0, Φ, Φ', hΦ, hΦ', t, ht => by
    change Φ = ∅ at hΦ
    change Φ' = ∅ at hΦ'
    subst hΦ hΦ'
    obtain ⟨V, hV, hflip⟩ := baseStab (toS X.C) t ht
    refine ⟨V, ?_, fun r => congrArg (fun x => r + x) hflip⟩
    change Stab (toS X.C) (∅ ∪ ∅) V
    rwa [union_self]
  | m + 1, Φ, Φ', hΦ, hΦ', t, ht => by
    obtain ⟨V, hV, hdec⟩ := exists_stab_lineTower X h0 hP m _ _ hΦ hΦ' t ht
    obtain ⟨V', hV', hdec'⟩ := liftStab_line (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m) (firstPrep_lineTower X h0 hP m) _ V hV Φ Φ' subset_rfl
    refine ⟨V', hV', fun r => ?_⟩
    exact (congrArg (decLine X m) (hdec' r)).trans (hdec _)

/-- **The line tower simulates its logical circuit on good fault paths**: the readout factors
through the decoder, Pauli faults on a fault path whose level-`0` fault path is empty give the
ideal decoded records, and spacetime stabilizers avoiding two such paths realize every period
of the ideal record distribution. -/
theorem simData_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) (m : ℕ) :
    SimData (toS X.C) (toS (lineTower X m).C) (decLine X m)
      fun Φ => cbadLine X h0 m Φ = ∅ where
  readout_eq := readout_lineTower X m
  push Φ hΦ F hF r := push_recDist_line X h0 hP m Φ F hF hΦ r
  stab Φ hΦ Φ' hΦ' t ht := exists_stab_lineTower X h0 hP m Φ Φ' hΦ hΦ' t ht

end Lift

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 on a single line as a statistical distance, the bound** (Gottesman,
Section 15.2.2 with Theorem 15.5). Let `X` be a CSS circuit with `T` locations whose `CNOT`s act
on neighbours of a line and whose qubits are prepared first, and let the level `m` of its
`[[25, 1, 5]]` line tower undergo isometric coherent noise with a shared bath of amplitude
`q ≤ 10⁻⁶⁰` per location, with outcome-independent ideal bath dynamics. From
`|0⟩ ⊗ |0…0⟩ ⊗ h₀` with `‖h₀‖ = 1`, the outcome distribution is within `ε (2 + 3 ε)` of the
ideal outcome distribution of `X`, where `ε = (1 + q_m) ^ T - 1`, `q_m = cohRate q m`. -/
theorem statDist_line_le (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60)
    (N : QNoise (toS (lineTower X m).C) H q) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
        (X.C.bornLaw 0) ≤
      ((1 + cohRate q m) ^ Fintype.card X.C.L - 1) *
        (2 + 3 * ((1 + cohRate q m) ^ Fintype.card X.C.L - 1)) := by
  let : DecidablePred fun Φ : Finset (toS (lineTower X m).C).L => cbadLine X h0 m Φ = ∅ :=
    fun Φ => decEq (cbadLine X h0 m Φ) ∅
  obtain ⟨-, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  rw [← bornLaw_toS X.C 0]
  exact (simData_lineTower X h0 hP m).statDist_le N hN hB h₀ hn₀
    (norm_sum_cbadLine_ne_le X h0 hq hq' m N.pathOp hW)

/-- **Theorem 15.5 on a single line as a statistical distance, the threshold**: for every
amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on, the outcome distribution of the
line tower under every isometric coherent noise of amplitude `q` with outcome-independent ideal
bath dynamics is within `ε` of the ideal outcome distribution of the logical circuit. -/
theorem exists_level_statDist_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : QNoise (toS (lineTower X m).C) H q, N.IsIsometric →
      N.BathIndep → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
          (X.C.bornLaw 0) ≤ ε := by
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 5 := min_le_right _ _
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card X.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + δ) (by linarith))
  refine ⟨m₀, fun m hm N hN hB h₀ hn₀ =>
    (statDist_line_le X h0 hP m hq hq' N hN hB h₀ hn₀).trans ?_⟩
  have hr := cohRate_nonneg hq m
  have h1 : (1 + cohRate q m) ^ Fintype.card X.C.L ≤ (1 + q / 2 ^ m) ^ Fintype.card X.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRate_le hq hq' m]) _
  have h2 : (1 : ℝ) ≤ (1 + cohRate q m) ^ Fintype.card X.C.L := one_le_pow₀ (by linarith)
  have h3 := hm₀ m hm
  set a := (1 + cohRate q m) ^ Fintype.card X.C.L - 1
  have ha0 : 0 ≤ a := by linarith
  have haδ : a ≤ δ := by linarith
  nlinarith

end Threshold

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

/-- **The single line under independent completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2 and Theorem 15.5). Let `X` be a CSS circuit whose `CNOT`s act on neighbours
of a line and whose qubits are prepared first. For every amplitude `q ≤ 10⁻⁶⁰` and every
`ε > 0`, from some level of the `[[25, 1, 5]]` line tower on, every independent noise whose
locations are within `q` of the ideal ones (eq. (15.33) in Kraus form; a faulty SWAP location
is any operation on its two qubits) gives an outcome distribution within statistical distance
`ε` of the ideal one. -/
theorem exists_level_statDist_chan_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_line (H := Bath K) X h0 hP hq hq' hε
  refine ⟨m₀, fun m hm N => ?_⟩
  have h := hm₀ m hm (N.toQNoise hq) (N.toQNoise_isIsometric hq) (N.toQNoise_bathIndep hq)
    (bathVac K) (norm_bathVac K)
  rwa [N.outDistQ_toQNoise hq (norm_bathVac K)] at h

end Channel

end BS5Line
