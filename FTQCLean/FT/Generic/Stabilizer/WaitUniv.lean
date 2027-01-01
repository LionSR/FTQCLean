/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.IdleAbsorption
import FTQCLean.FT.Generic.Stabilizer.Adaptive
import FTQCLean.FT.Generic.Stabilizer.Waits

/-!
# Universal computation with several qubits of the program in one block

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorems 10.4 and 14.7 with
Definitions 10.1 and 14.1, for the concatenation of a stabilizer code with all its logical qubits at
every level. The qubits of a program with distillation are placed at arbitrary logical qubits of
blocks of the highest level, `e`, with one condition on the blocks that hold raw magic states. The
locations of the program are run one after another, and during every location every block that is in
use and not in the location has a wait location (`StabKit.waitPlace`). So the simulation is a
circuit in time steps with a wait location on every idle physical qubit.

The noise is adversarial. The theorems hold for faults that act on the blocks of their locations and
an environment for every block, and for faults with one environment shared by all the locations that
lie in no gadget of error correction of any level (`Kit.ESpec`,
`FTQCLean.FT.Generic.NoiseThresholds.SharedUniv`).

The wait locations do not change what the program tolerates (`Kit.KSpec.SharedTol.withWaits`):
faults at the locations other than the preparations of raw magic states are removed by a union
bound, and a wait location without a fault applies the identity and acts on the environment only, so
it is a part of the location of its time step. Hence the thresholds are those of the programs
without wait locations.

## Main statements

* `Kit.KSpec.SharedTol.mix`, `Kit.KSpec.SharedTol.withWaits`: **a circuit with additional identity
  locations tolerates the faults of the fragile locations that the circuit tolerates.**
* `StabKit.statDist_tower_waitPlace_le`: the error of the simulation of a program with wait
  locations.
* `StabKit.threshold_tower_shared_cliffordT`, `StabKit.threshold_tower_shared_gateSet`: **Theorem
  14.7 with several raw magic states in one block** and several other qubits of the program in one
  block.
* `StabKit.threshold_tower_place_cliffordT`, `StabKit.threshold_tower_place_gateSet`: the case of
  raw magic states that are alone in their blocks.
* `StabKit.threshold_tower_place_instrument`: **Theorem 10.4 with several qubits of the program in
  one block**, for circuits of instruments chosen by the records.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 14.1, Theorems 10.4, 13.3, 14.7 and 15.1, eqs. (14.59) and
(14.61), Sections 13.3–13.5 and 14.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg SteaneKit MagicRealize CDist CRec DistillTower

/-! ### Circuits with additional identity locations -/

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-- **A location of the circuit in a longer list of locations** has the same operators and the same
memory update, up to the identification of the outcomes. -/
theorem LocData.exists_outcome_equiv {V Mm I J : Type} [Fintype V] [DecidableEq V]
    (D : LocData A V Mm I) (q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ) {x : J ⊕ I} {i : I}
    (h : x = .inr i) : ∃ φ : A.O ((D.before q).sh x) ≃ A.O (D.sh i), ∀ m o,
      lift (D.pos i) (A.gate (D.sh i) (D.sel i m) (φ o)) =
        lift ((D.before q).pos x) (A.gate ((D.before q).sh x) ((D.before q).sel x m) o) ∧
      D.upd i m (A.vis (D.sh i) (φ o)) =
        (D.before q).upd x m (A.vis ((D.before q).sh x) o) := by
  subst h
  exact ⟨Equiv.refl _, fun _ _ => ⟨rfl, rfl⟩⟩

variable {Out : Type} [Fintype Out] [DecidableEq Out] {s : KSpec A Out}
  {fr : A.Sh → Bool} {τ : Out → ℝ} {x η : ℝ}

/-- **A circuit with additional identity locations tolerates the faults of the fragile locations
that the circuit tolerates**, with one environment shared by all locations (Gottesman,
Definition 14.1 and eq. (14.59)): the additional locations `q` are not fragile and their gate is the
identity, and `a` attributes every location of the new circuit to a location of `s`, monotonically
and every location of `s` to itself. -/
theorem KSpec.SharedTol.mix (h : s.SharedTol fr x η τ) {J : Type}
    {q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ} {n' : ℕ}
    {E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)} {a : Fin (n' + 2) → Fin (s.n + 2)} (ha : Monotone a)
    (haE : ∀ i, a (E.symm (.inr i)) = i) (hq : ∀ j o, A.gate (q j).1 (q j).2.2 o = 1)
    (hfr : ∀ j, fr (q j).1 = false) : (s.mix q E).SharedTol fr x η τ := by
  let c : Fin (s.n + 2) ↪ Fin (n' + 2) :=
    ⟨fun i => E.symm (.inr i), fun i j h => Sum.inr_injective (E.symm.injective h)⟩
  have hsh : ∀ i, (s.mix q E).circ.prog.sh (c i) = s.circ.prog.sh i := fun i =>
    congrArg (s.circ.prog.data.before q).sh (E.apply_symm_apply (.inr i))
  -- the additional locations
  have hidle : ∀ y, y ≠ c (a y) → ∃ j, E y = .inl j := fun y hy => by
    cases hE : E y with
    | inl j => exact ⟨j, rfl⟩
    | inr i =>
      have h1 : y = E.symm (.inr i) := (Equiv.eq_symm_apply _).2 hE
      refine absurd ?_ hy
      have h2 : a y = i := (congrArg a h1).trans (haE i)
      rw [h2]
      exact h1
  have hkind : ∀ y, fr ((s.mix q E).circ.prog.sh y) = true → y = c (a y) := fun y hy => by
    by_contra hne
    obtain ⟨j, hj⟩ := hidle y hne
    have h1 : (s.mix q E).circ.prog.sh y = (q j).1 :=
      congrArg (s.circ.prog.data.before q).sh hj
    rw [h1, hfr] at hy
    exact Bool.false_ne_true hy
  have h' : s.noisyShared.KindTol (fun j => fr ((s.mix q E).circ.prog.sh (c j))) x η τ := by
    rw [show (fun j => fr ((s.mix q E).circ.prog.sh (c j))) = fun j => fr (s.circ.prog.sh j) from
      funext fun j => congrArg fr (hsh j)]
    exact h
  let r₁ : (s.mix q E).noisy.Real ∅ := ⟨Unit,
    CMCircuit.trivialViewLocalRealization (gateLocal (s.mix q E).circ) Unit fun _ => ()⟩
  obtain ⟨r₀, -⟩ := (s.mix q E).noisy_realizedIn_noisyShared r₁
  refine .of_confined_embedding c h' r₀ fun F hF r => ⟨F.image a, ?_⟩
  obtain ⟨r', hr'⟩ := CMCircuit.exists_real_noisySharedAny_of_idle (C := s.circ.cm)
    (C' := (s.mix q E).circ.cm) (c := c) (blk := s.circ.layout.blk) ha haE rfl rfl rfl
    (fun i => s.circ.prog.data.exists_outcome_equiv q (E.apply_symm_apply _))
    (fun y hy m => by
      obtain ⟨j, hj⟩ := hidle y hy
      have key : ∀ z, z = .inl j → ∀ o : A.O ((s.circ.prog.data.before q).sh z),
          lift ((s.circ.prog.data.before q).pos z) (A.gate _
            ((s.circ.prog.data.before q).sel z m) o) = 1 ∧
          (s.circ.prog.data.before q).upd z m (A.vis _ o) = m := by
        rintro _ rfl o
        exact ⟨(congrArg (lift (q j).2.1) (hq j o)).trans (lift_one _), rfl⟩
      exact key _ hj)
    (fun y => by
      by_cases hy : y = c (a y)
      · refine .inl fun b hb => ?_
        rw [hy] at hb
        exact mem_blk_mix_inr.1 hb
      · exact .inr ⟨fun hyF => hy (hkind y (hF y hyF)), hy⟩) r
  refine ⟨r', fun j hj => ?_, hr'⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
  exact hkind y (hF y hy) ▸ hy

/-- **A circuit with a wait location on every idle system tolerates the faults of the fragile
locations that the circuit tolerates**, with one environment shared by all locations (Gottesman,
Definitions 10.1 and 14.1). -/
theorem KSpec.SharedTol.withWaits (h : s.SharedTol fr x η τ)
    {w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}
    (hw : ∀ b o, A.gate (w b).1 (w b).2.2 o = 1) (hfr : ∀ b, fr (w b).1 = false) :
    (s.withWaits w).SharedTol fr x η τ :=
  h.mix (a := fun y => ⟨s.wstep (s.word y), wstep_lt _⟩)
    (fun _ _ hij => Fin.le_def.2 <| wstep_le <| not_lt.1 fun hlt =>
      absurd hij (not_le.2 (s.word_lt_iff.2 hlt)))
    (fun i => Fin.ext (congrArg s.wstep (s.word.apply_symm_apply (.inr i))))
    (fun _ => hw _) fun _ => hfr _

end Kit

namespace StabKit

open Kit MInj

/-! ### Programs on registers with wait locations -/

section Place

variable {k L : ℕ} {u : Prop} {V Out : Type} [Fintype V] [DecidableEq V]

/-- **A program on registers with a wait location on every idle register tolerates the faults of the
preparations of the magic state that the program on registers tolerates**, with one environment
shared by all locations (Gottesman, Definitions 10.1 and 14.1). -/
theorem sharedTol_waitPlace [Fintype Out] [DecidableEq Out] {s : KSpec (alph u fun _ => ()) Out}
    {e : s.B ↪ V × Lam k L} {x η : ℝ} {τ : Out → ℝ}
    (h : (towPlace s L e).SharedTol (towInj k u (L + 1)) x η τ) :
    (waitPlace s e).SharedTol (towInj k u (L + 1)) x η τ :=
  h.withWaits (fun v o => gate_regWait _ v o) fun _ => rfl

/-- **The number of locations of a program on registers with the wait locations**, whatever the
number of registers: every location of the program acts on at most two registers. -/
theorem waitPlace_n_le (s : KSpec (alph u fun _ => ()) Out) (e : s.B ↪ V × Lam k L) :
    (waitPlace s e).n + 2 ≤ (s.n + 2) * (2 * (s.n + 2) + 1) := by
  classical
  have h1 : ∀ i, #((towPlace s L e).circ.blk i) ≤ 2 := fun i => by
    refine (card_map _).trans_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Alphabet.reg_ar_le (A := alph u fun _ => ()) (fun σ => ar_le_two σ) _
  have h2 := KSpec.card_waits_le (s := towPlace s L e)
    (T := univ.biUnion (towPlace s L e).circ.blk) fun i => subset_biUnion_of_mem _ (mem_univ i)
  have h3 : #(univ.biUnion (towPlace s L e).circ.blk) ≤ 2 * (s.n + 2) := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => h1 i).trans_eq ?_)
    rw [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rfl
  have h4 : (waitPlace s e).n = Fintype.card (towPlace s L e).Waits + s.n := by
    change KSpec.wnum _ = _
    unfold KSpec.wnum
    congr!
  have h5 : Fintype.card (towPlace s L e).Waits ≤ (s.n + 2) * (2 * (s.n + 2)) :=
    h2.trans (Nat.mul_le_mul_left _ h3)
  rw [h4, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  exact Nat.add_le_add_right h5 _

end Place

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : StabCode ι} {t : ℕ}

/-- **Theorem 14.7 for a program with several qubits in one block and a wait location on every idle
block** (Gottesman, Theorem 14.7 with Definitions 10.1 and 14.1 and Section 13.5). Let `S` have a
logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let `s` be a program with `N` locations
whose qubits are placed at logical qubits `e` of blocks of the level `L + 1`. If the program on the
blocks tolerates faults of the rate `4 G p` of the preparations of the magic state up to the error
`η`, `G` the number of locations of a gadget and `p ≤ StabKit.towThreshold S t`, then its simulation
is a circuit in time steps with a wait location on every idle physical qubit, and for noise of rate
at most `p` its outcome distribution is within `N (2 N + 1) p / 2 ^ (L + 1) + η` of `τ`, both for
block-local noise and for noise with one environment shared by all the locations that lie in no
gadget of error correction. -/
theorem statDist_tower_waitPlace_le (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {u : Prop} {Out : Type} [Fintype Out] [DecidableEq Out]
    {s : KSpec (alph u fun _ => ()) Out} {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {e : s.B ↪ V × Lam S.numLogical L} {p η ε : ℝ} {τ : Out → ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towThreshold S t)
    (hs : (towPlace s L e).SharedTol (towInj S.numLogical u (L + 1)) (4 * (6 * wL S t) * p) η τ)
    (hε : (((s.n + 2) * (2 * (s.n + 2) + 1) : ℕ) : ℝ) * (p / 2 ^ (L + 1)) + η ≤ ε) :
    (levSeq (towK hk t u) (L + 1) (waitPlace s e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t u) (L + 1) (waitPlace s e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out τ ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical u (L + 1)) Out, e'.spec = waitPlace s e →
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (elevSeq (towK hk t u) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out τ ≤ ε := by
  have h1 := sharedTol_waitPlace hs
  have key : (((waitPlace s e).n + 2 : ℕ) : ℝ) * (p / 2 ^ (L + 1)) + η ≤ ε :=
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (waitPlace_n_le s e))
      (by positivity)) le_rfl).trans hε
  refine ⟨inTimeSteps_levSeq (towK_inTimeSteps hk t u) (L + 1)
    (inStepsCut_waitPlace s e 0).inTimeStepsCut.inTimeSteps, fun I _ ν hν =>
      (statDist_tower_regs_le_of_fragTol hk hd ht h1.fragTol hp0 hp le_rfl ν hν).trans key,
    fun e' he I _ ν hν => ?_⟩
  rw [← he] at h1 key
  exact (statDist_tower_regs_shared_le_of_sharedTol hk hd ht h1 hp0 hp le_rfl ν hν).trans key

/-! ### Words -/

/-- **Theorem 14.7 with raw magic states that share blocks, for a given rate `y`** (Gottesman,
Theorems 10.4, 13.3 and 14.7 with Definitions 10.1 and 14.1 and Sections 13.3–13.5 and 14.3): the
statement of `StabKit.threshold_tower_shared_cliffordT` for every rate `y < 1 / 105` with
`(1 + x) ^ a ≤ 1 + y ^ a`, `x` the rate at the preparations of the raw magic states and `a` the
number of raw magic states in one block. -/
theorem exists_level_tower_of_apart (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {a : ℕ} {y : ℝ} (h0 : 0 ≤ y)
    (h1 : 105 * y < 1) (ha : (1 + 4 * (6 * wL S t) * p) ^ a ≤ 1 + y ^ a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ → F2),
        e'.spec = waitPlace (wordSpec gl r) e → ∀ (I : Type) [Fintype I]
          (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, hr⟩ := ((tendsto_distErr gl.length h0 h1).eventually_le_const (half_pos hε)).exists
  obtain ⟨L₀, h⟩ := exists_level_mul_le
    (((wordSpec gl r).n + 2) * (2 * ((wordSpec gl r).n + 2) + 1)) p (half_pos hε)
  exact ⟨r, L₀, fun L hL V _ _ e he => statDist_tower_waitPlace_le hk hd ht hp0 hp
    (sharedTol_place_wordSpec gl r he (by positivity) h0 (by linarith) ha)
    ((add_le_add (h L hL) hr).trans (add_halves ε).le)⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several raw magic
states in one block, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Definitions 10.1 and 14.1 and Sections 13.3–13.5 and 14.3). Let `S` have `k ≥ 1` logical qubits and
distance at least `2 t + 1`, `t ≥ 1`, and let `p` be at most `StabKit.shareThreshold S t a`. For
every word over `H`, `T`, `T†` and `CNOT` and every `ε > 0` there are a number `r` of rounds of
distillation and a number of levels from which on the following holds for every placement of the
qubits of the program at logical qubits of blocks of the highest level in which the blocks of the
raw magic states hold no other qubit and at most `a` raw magic states each, of the same factory or
of different ones. The simulation, by the concatenation of `S` with itself, of the program with a
wait location on every idle block is a circuit in time steps with a wait location on every idle
physical qubit. It has an outcome distribution within `ε` of the measurement distribution of the
word on `|0…0⟩`, for noise of rate at most `p` that acts on the blocks of the faulty locations and
their environments, and for noise with one environment shared by all the locations that lie in no
gadget of error correction of any level. -/
theorem threshold_tower_shared_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hp : p ≤ shareThreshold S t a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ → F2),
        e'.spec = waitPlace (wordSpec gl r) e → ∀ (I : Type) [Fintype I]
          (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  refine exists_level_tower_of_apart hk hd ht hp0 (hp.trans (min_le_left _ _))
    (y := 1 / 420) (by norm_num) (by norm_num) ?_ gl hε
  refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) a) (shareRate_le hp0 hp)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hp0

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several raw magic
states in one block, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7
with Definitions 10.1 and 14.1, Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): the
statement of `StabKit.threshold_tower_place_gateSet` for the placements and the threshold of
`StabKit.threshold_tower_shared_cliffordT`. -/
theorem threshold_tower_shared_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hp : p ≤ shareThreshold S t a)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ → F2),
        e'.spec = waitPlace (wordSpec gl r) e → ∀ (I : Type) [Fintype I]
          (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_shared_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  refine ⟨gl, r, L₀, fun L hL V _ _ e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h L hL V e he
  exact ⟨h1, fun I _ ν hν => hgl _ (h2 I ν hν), fun e' he' I _ ν hν => hgl _ (h3 e' he' I ν hν)⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Definitions 10.1 and 14.1 and Sections 13.3–13.5 and 14.3): the statement of
`StabKit.threshold_tower_shared_cliffordT` for every `p` at most `StabKit.towThreshold S t` and
every placement in which the raw magic states are alone in their blocks, while the other qubits of
the program share blocks in any way. -/
theorem threshold_tower_place_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) (gl : List (RGate κ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ → F2),
        e'.spec = waitPlace (wordSpec gl r) e → ∀ (I : Type) [Fintype I]
          (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, L₀, h⟩ := exists_level_tower_of_apart hk hd ht hp0 hp (a := 1) (by positivity)
    (injRate_tower_lt hk ht hp) (by rw [pow_one, pow_one]) gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => h L hL V e
    (he.apart fun i hi => ⟨_, blk_wordSpec_of_isInj gl r hi⟩)⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7
with Definitions 10.1 and 14.1, Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): under
the hypotheses of `StabKit.threshold_tower_place_cliffordT`, for every finite family of unitary
gates, every circuit `c` of gates of the family and every `ε > 0` there are a word over `H`, `T`,
`T†` and `CNOT`, a number of rounds and a number of levels from which on the simulation of the
program of the word is a circuit in time steps with a wait location on every idle physical qubit and
has an outcome distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_tower_place_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).InTimeSteps ∧
      (∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (waitPlace (wordSpec gl r) e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
      ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ → F2),
        e'.spec = waitPlace (wordSpec gl r) e → ∀ (I : Type) [Fintype I]
          (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_place_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  refine ⟨gl, r, L₀, fun L hL V _ _ e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h L hL V e he
  exact ⟨h1, fun I _ ν hν => hgl _ (h2 I ν hν), fun e' he' I _ ν hν => hgl _ (h3 e' he' I ν hν)⟩

/-! ### Circuits whose operations are chosen by the records -/

/-- **The wait locations of a program on registers are negligible for large levels** (Gottesman,
Theorem 10.4 with Section 14.3): for a rate `p ≤ 1`, every `T` and `ε > 0` there is an `L₀` such
that for every `L ≥ L₀` and all `W ≤ D (L + 1) ^ 4 T` the error `2 N ^ 2 p / 2 ^ (L + 1)` is at most
`ε`, for `N = 10⁴ 15 ^ r W` and `r = log₂ (L + 1)`. -/
theorem exists_family_level_waits {p D : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) (T : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ {W : ℕ}, (W : ℝ) ≤ D * ((L : ℝ) + 1) ^ 4 * T →
      2 * (linN (Nat.log 2 (L + 1)) W : ℝ) ^ 2 * (p / 2 ^ (L + 1)) ≤ ε := by
  have hu : Filter.Tendsto (fun L : ℕ => 2 * (10000 * D * T) ^ 2 *
      (((L + 1 : ℕ) : ℝ) ^ 16 * (1 / 2) ^ (L + 1))) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 16 (r := (1 / 2 : ℝ))
      (by norm_num [abs_of_pos])).comp (Filter.tendsto_add_atTop_nat 1)).const_mul
        (2 * (10000 * D * T) ^ 2)
    rw [mul_zero] at h
    exact h
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (hu.eventually_le_const hε)
  refine ⟨L₀, fun L hL W hW => le_trans ?_ (hL₀ L hL)⟩
  have h15 : (15 : ℝ) ^ Nat.log 2 (L + 1) ≤ ((L : ℝ) + 1) ^ 4 := by
    have h1 : ((2 : ℝ) ^ Nat.log 2 (L + 1)) ≤ (L : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero L)
    calc (15 : ℝ) ^ Nat.log 2 (L + 1) ≤ (2 ^ 4) ^ Nat.log 2 (L + 1) := by
          gcongr
          norm_num
      _ = (2 ^ Nat.log 2 (L + 1)) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := by gcongr
  have h2 : p / 2 ^ (L + 1) ≤ (1 / 2) ^ (L + 1) := by
    rw [div_pow, one_pow]
    gcongr
  have h3 : (linN (Nat.log 2 (L + 1)) W : ℝ) ≤ 10000 * D * T * ((L : ℝ) + 1) ^ 8 := by
    unfold linN
    push_cast
    calc 10000 * (15 : ℝ) ^ Nat.log 2 (L + 1) * W
        ≤ 10000 * ((L : ℝ) + 1) ^ 4 * (D * ((L : ℝ) + 1) ^ 4 * T) := by gcongr
      _ = _ := by ring
  calc 2 * (linN (Nat.log 2 (L + 1)) W : ℝ) ^ 2 * (p / 2 ^ (L + 1))
      ≤ 2 * (10000 * D * T * ((L : ℝ) + 1) ^ 8) ^ 2 * (1 / 2) ^ (L + 1) := by gcongr
    _ = _ := by
      push_cast
      ring

variable {K : Type} [Fintype K] [DecidableEq K] {η O A : K → Type} [∀ k, Fintype (η k)]
  [∀ k, DecidableEq (η k)] [∀ k, Nonempty (η k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

/-- **Theorem 10.4 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block** (Gottesman, Theorem 10.4 in the basic model of Definition 10.1, with
Theorem 14.7, Definition 14.1 and Sections 13.3–13.5 and 14.3): the statement of
`StabKit.threshold_tower_regs_instrument` for every placement `e` of the qubits of the program at
logical qubits of blocks of the highest level in which the raw magic states are alone in their
blocks, while the other qubits of the program share blocks in any way. The operation of every
location of the ideal circuit is chosen by the outcomes of the earlier steps. Two locations of the
program on one block cannot be in the same time step, so the locations of the program are run one
after another, with a wait location on every other block that is in use. The rates are those of
`StabKit.threshold_tower_regs_instrument`, `p ≤ StabKit.towThreshold S t`. -/
theorem threshold_tower_place_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))),
      ∀ {p : ℝ}, 0 ≤ p → p ≤ towThreshold S t → ∀ {κ R : Type} [Fintype κ] [DecidableEq κ]
        [Nonempty κ] [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R)))
        (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V]
        [DecidableEq V] (e : (instrMem c hc (w L) (Nat.log 2 (L + 1))).B ↪ V × Lam S.numLogical L),
          (instrMem c hc (w L) (Nat.log 2 (L + 1))).Alone e isInj →
          (levSeq (towK hk t True) (L + 1)
            (waitPlace (instrMem c hc (w L) (Nat.log 2 (L + 1))) e)).InTimeSteps ∧
          (∀ (I : Type) [Fintype I] (ν : AdvNoise (levSeq (towK hk t True) (L + 1)
              (waitPlace (instrMem c hc (w L) (Nat.log 2 (L + 1))) e)).noisy I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
          ∀ e' : ESpec (towA S.numLogical True (L + 1)) (κ ⊕ R → F2),
            e'.spec = waitPlace (instrMem c hc (w L) (Nat.log 2 (L + 1))) e →
              ∀ (I : Type) [Fintype I]
                (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e').noisy I),
                (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  obtain ⟨m, D, w, hD, hw⟩ := exists_word_instrument_family J hJ out
  refine ⟨m, w, fun {p} hp0 hp κ R _ _ _ _ _ c hc ε hε => ?_⟩
  have hx := injRate_tower_lt hk ht hp
  have hs := one_le_size S t
  have hx0 : 0 ≤ 4 * (6 * wL S t) * p := by positivity
  have hp1 : p ≤ 1 := by nlinarith
  obtain ⟨L₀, h⟩ := exists_family_level_tower hx0 hx hp0 hp1 hD (sizeT ILoc.foot c) (half_pos hε)
  obtain ⟨L₁, h'⟩ := exists_family_level_waits (D := D) hp0 hp1 (sizeT ILoc.foot c) (half_pos hε)
  refine ⟨max L₀ L₁, fun L hL V _ _ e he => ?_⟩
  have h1 := h L ((le_max_left _ _).trans hL) (length_le_awsize
    (cword (dilT m c hc) (w L)).get (csched (dilT m c hc) (w L))) (hw c hc L).1
  have h2 := h' L ((le_max_right _ _).trans hL) (hw c hc L).1
  have h6 : ∀ {a b : ℕ}, a ≤ b → ((a * (2 * a + 1) : ℕ) : ℝ) ≤ 2 * (b : ℝ) ^ 2 + b :=
    fun {a b} hab => by
      have h7 : a * (2 * a + 1) ≤ 2 * b ^ 2 + b := by nlinarith
      exact_mod_cast h7
  have h8 := mul_le_mul_of_nonneg_right (h6 (instrMem_n_le c hc (w L) (Nat.log 2 (L + 1))))
    (by positivity : 0 ≤ p / 2 ^ (L + 1))
  replace h8 := h8.trans_eq (add_mul _ _ _)
  have key : ∀ P : (κ ⊕ R → F2) → ℝ,
      statDist P (awLaw (cword (dilT m c hc) (w L)).get fun x ρ => dRd (cRd x ρ)) ≤
        ε - D * sizeT ILoc.foot c * (1 / 2) ^ L →
      statDist P (iLaw J out c.flatten) ≤ ε := fun P hP =>
    ((statDist_triangle P _ (iLaw J out c.flatten)).trans (add_le_add hP (hw c hc L).2)).trans
      (sub_add_cancel _ _).le
  obtain ⟨h3, h4, h5⟩ := statDist_tower_waitPlace_le hk hd ht hp0 hp
    ((sharedTol_instrMem c hc (w L) (Nat.log 2 (L + 1)) hx0).place he)
    (ε := ε - D * sizeT ILoc.foot c * (1 / 2) ^ L) (by linarith)
  exact ⟨h3, fun I _ ν hν => key _ (h4 I ν hν), fun e' he' I _ ν hν => key _ (h5 e' he' I ν hν)⟩

end StabKit

end HilbertMB
