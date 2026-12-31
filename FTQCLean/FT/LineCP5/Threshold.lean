/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.Prepared
import FTQCLean.FT.Tower.CoherentChannelNoise
import FTQCLean.FT.Tower.PhaseCodeCausal

/-!
# Fault tolerance on a single line with a distance-5 code under completely positive noise

Gottesman, Section 15.2.2 (p. 284): with nearest-neighbour gates on a single line of qubits, a
faulty SWAP gate creates two errors in a block, and a code correcting two errors is
concatenated. This file proves the threshold of the `[[25, 1, 5]]` line tower
(`BS5Line.lineTower`) for the noise of Theorem 15.5: coherent non-Markovian noise with a shared
bath (`QCoh.QNoise`) and, as a special case, independent completely positive noise at every
location (`QCoh.ChanNoise`, eq. (15.33) in Kraus form), on the quantum circuit started in
`|0…0⟩`. Nothing is assumed of the levels: a fault of a SWAP location is any operator on its two
qubits.

## Main statements

* `BS5Line.toS`, `BS5Line.bornLaw_toS`: a CSS circuit as a Clifford circuit, with the same Born
  law.
* `BS5Line.wrongProbQ_le_of_good_bad`: the bound on impossible outcomes from a split of the fault
  paths into good ones (ideal Born law) and bad ones (small total operator).
* `BS5Line.wrongProbQ_line_le`, `BS5Line.exists_level_wrongProbQ_line` (**Theorem 15.5 on a
  single line**): for amplitudes `q ≤ 10⁻⁶⁰` the outcomes that the ideal logical circuit never
  produces have probability at most `((1 + q / 2 ^ m) ^ T - 1)²` at the level `m`.
* `BS5Line.exists_level_statDist_line_det`: a statistical distance for a logical circuit with a
  deterministic outcome.
* `BS5Line.exists_level_wrongProb_chan_line`, `BS5Line.exists_level_statDist_chan_line_det`:
  the same for independent completely positive noise.
* `BS5Line.memC`, `BS5Line.memLine`, `BS5Line.exists_level_statDist_chan_memLine` (**the memory
  on a single line**): a qubit prepared, stored for `T` time steps and measured gives the outcome
  `0` up to `ε` at all high levels, under every independent completely positive noise of
  amplitude at most `10⁻⁶⁰`.

## Restrictions

* CSS logical circuits (preparations, `CNOT`s on neighbours of the line, measurements) whose
  qubits are prepared first; the statistical distance is proved for deterministic outcomes, the
  general statement is on impossible outcomes.
* The closeness of a location to the ideal one is the amplitude form of `QCoh.ChanNoise`, not
  the diamond norm of eq. (15.31).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3, Section 15.8.2 (eqs. (15.31)-(15.38)), Section 15.8.3
(Theorem 15.5, Lemma 15.7).
-/

open Finset QCoh BS5Inj CSSLine
open CSSTower (Circuit Op Fault)

namespace BS5Line

section Embed

variable {Out : Type}

/-- **A CSS circuit as a Clifford circuit**: no location is a Hadamard or a phase gate. It is
reducible, so that its slice of a controlled circuit unfolds. -/
abbrev toS (C : Circuit Out) : STower.Circuit Out :=
  { toHCircuit := { toCircuit := C, had := fun _ => false }, ph := fun _ => false,
    dg := fun _ => false }

theorem isCSS_toS (C : Circuit Out) : PhaseInput.IsCSS (toS C) := fun _ => ⟨rfl, rfl⟩

/-- **The Born law of a CSS circuit as a Clifford circuit** is its Born law. -/
theorem bornLaw_toS [DecidableEq Out] (C : Circuit Out) (F : C.L → Fault) :
    (toS C).bornLaw F = C.bornLaw F := by
  have hK : ∀ m, (toS C).krausOf F m = C.krausOf F m := fun m =>
    CSSTower.foldl_congr_mem (fun x _ M =>
      congrArg (· * M) (PhaseCausal.skraus_css (C.basis x.1) false x.2 (F x.1) (m x.1))) 1
  have hB : ∀ m, (toS C).branchProb F m = C.branchProb F m := fun m => by
    unfold STower.Circuit.branchProb
    rw [hK]
    rfl
  have hQ : ∀ m, (toS C).qrecord F m = C.qrecord F m := fun _ => rfl
  funext x
  unfold STower.Circuit.bornLaw STower.Circuit.recDist
  simp only [hB, hQ, CSSTower.Circuit.bornLaw, Finset.sum_filter]
  have h : ∀ m : C.L → Bool, (if C.readout (C.qrecord F m) = x then C.branchProb F m else 0) =
      ∑ r, if C.qrecord F m = r then (if C.readout r = x then C.branchProb F m else 0) else 0 :=
    fun m => by rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rfl
  · simp

end Embed

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

/-- **The good and the bad fault paths**: if the fault paths `Φ` of `D` with `cb Φ = ∅` give,
for every Pauli fault confined to them, the ideal Born law of `C`, and the other fault-path
operators sum to an operator of norm at most `B`, then from `|0⟩ ⊗ |0…0⟩ ⊗ h₀` the final state
gives an outcome that `C` never produces with probability at most `(B ‖h₀‖) ^ 2`. -/
theorem wrongProbQ_le_of_good_bad {C D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (h₀ : H)
    {Y : Type} [DecidableEq Y] (cb : Finset D.L → Finset Y) {B : ℝ}
    (hgood : ∀ (Φ : Finset D.L) (F : D.L → Fault), (∀ l, l ∉ Φ → F l = 0) → cb Φ = ∅ →
      D.bornLaw F = C.bornLaw 0)
    (hbad : ‖∑ Φ with cb Φ ≠ ∅, N.pathOp Φ‖ ≤ B) :
    wrongProbQ C D (N.evolution (initVec _ _ h₀)) ≤ (B * ‖h₀‖) ^ 2 := by
  obtain ⟨hsum, -⟩ := N.sum_pathOp_and_isLocallyBounded
  set ψ₀ := initVec D.L D.Q h₀
  set good := ∑ Φ with cb Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with cb Φ ≠ ∅, N.pathOp Φ
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hgood' : ∀ p, C.bornLaw 0 (D.readout (regRec D.prog p.1)) = 0 → good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := N.bornLaw_pos_of_pathOp_ne_zero Φ h₀ p hne
    rw [hgood Φ F hF (mem_filter.mp hΦ).2, hp] at hpos
    exact lt_irrefl _ hpos
  rw [hev]
  have h1 : wrongProbQ C D ((good + bad) ψ₀) =
      ∑ p with C.bornLaw 0 (D.readout (regRec D.prog p.1)) = 0, ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hgood' p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with C.bornLaw 0 (D.readout (regRec D.prog p.1)) = 0, ‖bad ψ₀ p‖ ^ 2
        ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀
    _ ≤ _ := by
        rw [norm_initVec]
        gcongr

/-- **Theorem 15.5 on a single line, the bound** (Gottesman, Section 15.2.2 with Theorem 15.5).
Let `X` be a CSS circuit with `T` locations whose `CNOT`s act on neighbours of a line and whose
qubits are prepared first, and let the level `m` of its `[[25, 1, 5]]` line tower undergo
coherent non-Markovian noise with a shared bath of amplitude `q ≤ 10⁻⁶⁰` per location. From
`|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an outcome that the ideal circuit never produces with
probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`, `q_m = cohRate q m ≤ q / 2 ^ m`. -/
theorem wrongProbQ_line_le [Finite Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60)
    (N : QNoise (toS (lineTower X m).C) H q) (h₀ : H) :
    wrongProbQ (toS X.C) (toS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + cohRate q m) ^ Fintype.card X.C.L - 1) * ‖h₀‖) ^ 2 := by
  have := Fintype.ofFinite Out
  obtain ⟨-, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  refine wrongProbQ_le_of_good_bad N h₀ (cbadLine X h0 m) (fun Φ F hF h => ?_)
    (norm_sum_cbadLine_ne_le X h0 hq hq' m N.pathOp hW)
  exact (bornLaw_toS _ F).trans ((bornLaw_eq_of_cbadLine_eq_empty X h0 hP m Φ F hF h).trans
    (bornLaw_toS X.C 0).symm)

/-- **Theorem 15.5 on a single line, the threshold**: for every amplitude `q ≤ 10⁻⁶⁰` and every
`ε > 0`, from some level on, the line tower under every coherent non-Markovian noise of
amplitude `q` gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_line [Finite Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : QNoise (toS (lineTower X m).C) H q) (h₀ : H),
      wrongProbQ (toS X.C) (toS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card X.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + ε) (by linarith))
  refine ⟨m₀, fun m hm N h₀ => (wrongProbQ_line_le X h0 hP m hq hq' N h₀).trans ?_⟩
  have hr := cohRate_nonneg hq m
  have h1 : (1 + cohRate q m) ^ Fintype.card X.C.L ≤ (1 + q / 2 ^ m) ^ Fintype.card X.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRate_le hq hq' m]) _
  have h2 : (1 : ℝ) ≤ (1 + cohRate q m) ^ Fintype.card X.C.L := one_le_pow₀ (by linarith)
  rw [← mul_pow]
  gcongr
  linarith [hm₀ m hm]

/-- **Theorem 15.5 on a single line as a statistical distance, for a deterministic outcome**:
if the ideal logical circuit has one outcome, the outcome distribution of every high level of
the line tower, under isometric coherent noise of amplitude `q ≤ 10⁻⁶⁰`, is within `ε` of it. -/
theorem exists_level_statDist_line_det [Fintype Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : QNoise (toS (lineTower X m).C) H q, N.IsIsometric →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
          (X.C.bornLaw 0) ≤ ε := by
  have hdet' : ∀ o', o' ≠ o → (toS X.C).bornLaw 0 o' = 0 := fun o' ho' =>
    (congrFun (bornLaw_toS X.C 0) o').trans (hdet o' ho')
  have hpt : X.C.bornLaw 0 = PauliFrame.pointDistOn o :=
    (bornLaw_toS X.C 0).symm.trans (bornLaw_eq_point (toS X.C) hdet')
  obtain ⟨m₀, hm₀⟩ :=
    exists_level_wrongProbQ_line (H := H) X h0 hP hq hq' (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N hN h₀ hn₀ => ?_⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [hpt, statDist_outDistQ_point _ hn]
  have h := hm₀ m hm N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det (toS X.C) _ _ hdet').symm) h

end Threshold

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

/-- **The probability of a set of outcomes of a readout** is the weight of the configurations
read out in that set. -/
theorem sum_outDistQ_filter {X O : Type} [Fintype X] [Fintype O] [DecidableEq O] {H : Type*}
    [NormedAddCommGroup H] (f : X → O) (Ψ : CoherentTower.StateSp X H) (P : O → Prop)
    [DecidablePred P] :
    ∑ o with P o, outDistQ f Ψ o = ∑ p with P (f p), ‖Ψ p‖ ^ 2 := by
  unfold outDistQ
  rw [← sum_fiberwise_of_maps_to (s := {p | P (f p)}) (t := {o | P o}) (g := f)
    fun p hp => by simpa using hp]
  refine sum_congr rfl fun o ho => sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and] at ho ⊢
  exact ⟨fun h => ⟨by rw [h]; exact ho, h⟩, And.right⟩

omit [Fintype K] in
/-- **The probability of the impossible outcomes of the line tower**, summed over the outcomes that
the ideal logical circuit never produces, is the weight of the wrong registers. -/
theorem sum_law_eq_wrongProbQ (C : Circuit Out) {D : STower.Circuit Out} {q : ℝ}
    (N : QNoise D (Bath K) q) : ∑ o with C.bornLaw 0 o = 0, N.law o =
      wrongProbQ (toS C) D (N.evolution (initVec _ _ (bathVac K))) := by
  unfold QNoise.law wrongProbQ
  have e : (toS C).bornLaw 0 = C.bornLaw 0 := bornLaw_toS C 0
  rw [sum_outDistQ_filter (readQ D) _ fun o => C.bornLaw 0 o = 0, e]
  rfl

/-- **The single line under independent completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on,
every independent noise whose locations are within `q` of the ideal ones (eq. (15.33) in Kraus
form; a faulty SWAP location is any operation on its two qubits) gives an outcome that the ideal
logical circuit never produces with probability at most `ε`. -/
theorem exists_level_wrongProb_chan_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  obtain ⟨m₀, hm₀⟩ :=
    exists_level_wrongProbQ_line (H := Bath K) X h0 hP hq hq' (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => (sum_law_eq_wrongProbQ X.C N.val).trans_le ?_⟩
  have h := hm₀ m hm N.val (bathVac K)
  rwa [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h

/-- **The single line under independent completely positive noise, deterministic outcome**:
the outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_chan_line_det (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_line_det (H := Bath K) X h0 hP hq hq' hdet hε
  exact ⟨m₀, fun m hm N => hm₀ m hm N.val N.isIsometric (bathVac K) (norm_bathVac K)⟩

end Channel

/-! ### The memory on a single line -/

section Memory

/-- The locations of the memory: a preparation, `T` waits, a measurement. -/
def memOp (T : ℕ) (i : Fin (T + 2)) : Op Unit :=
  if i = 0 then .prep () else if i = Fin.last (T + 1) then .meas () else .wait ()

/-- **The memory circuit**: one qubit prepared in `|0⟩`, stored for `T` time steps and measured
in the `Z` basis; the outcome is the measured bit. -/
def memC (T : ℕ) : Circuit Bool where
  Q := Unit
  L := Fin (T + 2)
  prog := List.ofFn fun i : Fin (T + 2) => (i, memOp T i)
  nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun _ _ h => h
  complete l := by
    rw [List.map_ofFn]
    exact (List.mem_ofFn' _ _).mpr ⟨l, rfl⟩
  basis := fun _ => false
  readout := fun r => r (Fin.last (T + 1))

/-- The memory circuit on a line of one site. -/
def memLine (T : ℕ) : LinePlaced Bool where
  C := memC T
  N := 1
  e := Equiv.ofUnique Unit (Fin 1)

theorem lineNN_memLine (T : ℕ) : LineNN (memLine T).e (memLine T).C.prog :=
  fun _ _ a b h => absurd (Subsingleton.elim (α := Unit) a b) h

theorem firstPrep_memLine (T : ℕ) (a : (memLine T).C.Q) : FirstPrep (memLine T).C.prog a := by
  change FirstPrep (List.ofFn fun i : Fin (T + 2) => (i, memOp T i)) a
  cases a
  rw [List.ofFn_succ]
  simp [FirstPrep, memOp, Op.supp]

/-- **A location of basis `0` does not read the tape**: in the X picture its action does not
depend on its fresh bit. -/
theorem step_false_tape {Q L : Type} [DecidableEq Q] [DecidableEq L] (l : L) (op : Op Q)
    (f : CSSTower.PF) (w : Bool) (s : CSSTower.PSt Q L) :
    CSSTower.step false l op f w s = CSSTower.step false l op f 0 s := by
  cases op <;> rfl

/-- **A program of basis `0` without faults** runs, in the X picture, from the zero state to the
zero state, whatever the tape. -/
theorem run_false_zero {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (ω : L → Bool) : CSSTower.run (fun _ => false) P 0 ω (0 : CSSTower.PSt Q L) = 0 := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [CSSTower.run_cons, Pi.zero_apply]
    rw [step_false_tape, CSSTower.step_zero, ih]

/-- The ideal memory always gives the outcome `0`. -/
theorem outcome_memC (T : ℕ) (ω : (memC T).L → Bool) : (memC T).outcome 0 ω = false := by
  have h : (memC T).xRun 0 ω = 0 := run_false_zero (memC T).prog ω
  change ((memC T).xRun 0 ω).r (Fin.last (T + 1)) = false
  rw [h]
  rfl

variable {K : Type} [Fintype K]

/-- **The memory on a single line under completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2). A qubit is prepared, stored for `T` time steps and measured. For every
amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level `m₀` on, the level `m` of its
`[[25, 1, 5]]` tower on a single line (all gates on neighbours, `lineNN_lineTower`), under every
independent noise whose locations are within `q` of the ideal ones, gives the outcome `0` up to
statistical distance `ε`. -/
theorem exists_level_statDist_chan_memLine (T : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower (memLine T) m).C) K q,
      statDist N.law (PauliFrame.pointDistOn false) ≤ ε := by
  have hlaw : (memLine T).C.bornLaw 0 = PauliFrame.pointDistOn false := by
    rw [Circuit.bornLaw_zero _ (prepFirst_of_firstPrep (firstPrep_memLine T)),
      CSSTower.noisy_ideal]
    have hg : (memC T).outcome 0 = fun _ => false := funext (outcome_memC T)
    funext x
    change CSSTower.lawOf ((memC T).outcome 0) x = _
    rw [hg]
    unfold CSSTower.lawOf PauliFrame.pointDistOn
    cases x <;> simp
  have hdet : ∀ o', o' ≠ false → (memLine T).C.bornLaw 0 o' = 0 := fun o' ho' => by
    rw [hlaw]
    simp [PauliFrame.pointDistOn, ho']
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_chan_line_det (K := K) (memLine T)
    (lineNN_memLine T) (firstPrep_memLine T) hq hq' hdet hε
  exact ⟨m₀, fun m hm N => hlaw ▸ hm₀ m hm N⟩

end Memory

end BS5Line
