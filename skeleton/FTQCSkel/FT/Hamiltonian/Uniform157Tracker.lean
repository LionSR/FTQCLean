/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Basis
import FTQCLean.FT.Hamiltonian.Uniform157Shifts

/-!
# Lemma 15.7: the blocks of the \*-decoder of one level

The \*-decoder of one level of the Steane simulation (Gottesman, Section 14.4.2; Lemma 15.7,
eq. (15.67)) decodes one bit from each of the following blocks of seven bits of a configuration
of the simulation `QHam.ftW E σ`, read after the Hadamard transform of the cells of
`QHam.prepCells`:

* for a measurement `l` of `E`, the seven cells of the measurement of its gadget; the decoded
  bit is the record of the tracking decoder (`QHam.decP`) and the frame estimate is `0`;
* for a preparation `l` of the qubit `q`, the seven cells of the preparations of the data block
  of its gadget, which hold the block that the gadget replaces in the basis of the
  preparation; the decoded bit is the Steane decoding of these cells in the frame of `q`
  tracked before `l` in the picture of that basis, and the frame estimate is the frame of `q`
  tracked before `l` in the other picture;
* for a qubit `q`, the seven qubits of its data block at the end; the decoded bit is their
  Steane decoding in the frame of `q` tracked at the end in the first picture, and the frame
  estimate is the frame tracked at the end in the second picture.

The file defines this family (`QHam.starFam`) and states that it is compatible
(`QHam.BlockFam.IsOk`), that its decoded configuration carries the decoded record and that the
shifts of the spacetime stabilizers of `E` flip cells of measurements and preparations only.

The estimate `0` at a measurement is the frame of the other kind of its ancilla, which a good
gadget leaves within one error of a codeword; a codeword of odd parity there is also the frame
of the data block after the gadget, so that it changes the signs of the logical shifts of two
blocks of every logical operator through the measurement.

## Main definitions

* `QHam.IsLive`: the measurements and the preparations.
* `QHam.trkBefore`, `QHam.trkEnd`: the two tracked frames before a location and at the end.
* `QHam.starFam`: the family of blocks of the \*-decoder.

## Main statements

* `QHam.starFam_isOk`: the family is compatible.
* `QHam.regRec_dCfg_starFam`: its decoded configuration carries the decoded record.
* `QHam.stab_flip_mem_cfgT`: the shifts of the spacetime stabilizers flip live cells only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### Flips of seven cells and of seven qubits -/

section Flips

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- The register with the word `u` on the seven cells `c` and `0` elsewhere. -/
def cellWord (c : Fin 7 → L) (u : W7) : L → Bool :=
  fun l => ∑ i, if c i = l then u i else false

/-- The qubit word with the word `u` on the seven qubits `c` and `0` elsewhere. -/
def qubWord (c : Fin 7 → Q) (u : W7) : Q → F2 :=
  fun x => ∑ i, if c i = x then (if u i then 1 else 0) else 0

omit [DecidableEq Q] in
/-- The register of the word `0` is `0`. -/
theorem cellWord_zero (c : Fin 7 → L) : cellWord c 0 = 0 := by
  funext l
  refine sum_eq_zero fun i _ => ?_
  split_ifs <;> rfl

omit [DecidableEq Q] in
/-- The register of a sum of words is the sum of the registers. -/
theorem cellWord_add (c : Fin 7 → L) (u v : W7) :
    cellWord c (u + v) = cellWord c u + cellWord c v := by
  funext l
  simp only [cellWord, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

omit [DecidableEq L] in
/-- The qubit word of the word `0` is `0`. -/
theorem qubWord_zero (c : Fin 7 → Q) : qubWord c 0 = 0 := by
  funext x
  refine sum_eq_zero fun i _ => ?_
  split_ifs <;> first | rfl | contradiction

omit [DecidableEq L] in
/-- The qubit word of a sum of words is the sum of the qubit words. -/
theorem qubWord_add (c : Fin 7 → Q) (u v : W7) :
    qubWord c (u + v) = qubWord c u + qubWord c v := by
  funext x
  simp only [qubWord, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c i = x
  · simp only [h, ite_true]
    have key : ∀ a b : Bool, (if a + b = true then (1 : F2) else 0) =
        (if a = true then 1 else 0) + if b = true then 1 else 0 := by decide
    exact key (u i) (v i)
  · simp only [h, ite_false, add_zero]

/-- The flip of the seven cells `c` of a configuration by the word `u`. -/
def flCells (c : Fin 7 → L) (u : W7) (p : Cfg L Q) : Cfg L Q :=
  (p.1 + cellWord c u, p.2)

/-- The flip of the seven qubits `c` of a configuration by the word `u`. -/
def flQubs (c : Fin 7 → Q) (u : W7) (p : Cfg L Q) : Cfg L Q :=
  (p.1, p.2 + qubWord c u)

end Flips

/-! ### The blocks -/

/-- **A live location**: a measurement or a preparation of `E` (after its waits on unprepared
qubits are turned into preparations). -/
def IsLive (E : STower.Circuit Out) (l : E.L) : Prop :=
  ∃ x ∈ E.fixC.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)

noncomputable instance (E : STower.Circuit Out) : DecidablePred (IsLive E) :=
  Classical.decPred _

/-- The cells of the measurement of the gadget of the location `l`. -/
noncomputable def measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) :
    (ftW E σ).L :=
  Sum.inl (gs E.fixC.prog l (Sum.inr (true, i)))

/-- The cells of the preparations of the data block of the gadget of the location `l`. -/
noncomputable def prepCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) :
    (ftW E σ).L :=
  Sum.inl (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))

/-- The cells of the block of a live location: those of the measurement of the gadget of a
measurement, those of the preparations of the data block of the gadget of a preparation. -/
noncomputable def liveCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    Fin 7 → (ftW E σ).L :=
  match opOf E.fixC l with
  | .meas _ => measCell E σ l
  | _ => prepCell E σ l

/-- The qubits of the data block of the qubit `q`. -/
noncomputable def dataQub (E : STower.Circuit Out) (σ : E.L → ℕ) (q : E.Q) (i : Fin 7) :
    (ftW E σ).Q :=
  (Sum.inl q, i)

/-- The record of the simulation read from a configuration: the cells of its measurements. -/
noncomputable def recS (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : Site E.fixC.prog → Bool :=
  fun s => regRec (ftW E σ).prog p.1 (Sum.inl s)

/-- **The two tracked frames before the location `l`**: the trackers of the two pictures after
the locations of `E` before `l` with their EC gadgets, on the record of the configuration. -/
noncomputable def trkBefore (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (recS E σ p) (recS E σ p)
    (E.fixC.prog.takeWhile fun x => decide (x.1 ≠ l)) (⟨0, 0⟩, ⟨0, 0⟩)

/-- **The two tracked frames at the end** of the simulation, on the record of the
configuration. -/
noncomputable def trkEnd (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (recS E σ p) (recS E σ p)
    E.fixC.prog (⟨0, 0⟩, ⟨0, 0⟩)

/-- The word of the seven cells of the preparations of the data block of the gadget of `l`. -/
noncomputable def prepWord (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  fun i => p.1 (prepCell E σ l i)

/-- The word of the seven qubits of the data block of `q`. -/
noncomputable def dataWord (E : STower.Circuit Out) (σ : E.L → ℕ) (q : E.Q)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  fun i => decide (p.2 (dataQub E σ q i) = 1)

/-- **The decoded bit of the block of a location**: the record of the tracking decoder at a
measurement; at a preparation of `q`, the Steane decoding of the cells of the preparations of
the data block in the frame of `q` tracked before the location, in the picture of its basis. -/
noncomputable def liveDec (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : Bool :=
  match opOf E.fixC l with
  | .meas _ => decP E σ p l
  | .prep q =>
    dec (prepWord E σ l p +
      (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q)
  | _ => false

/-- **The frame estimate of the block of a location**: `0` at a measurement; at a preparation
of `q`, the frame of `q` tracked before the location in the picture of the other basis. -/
noncomputable def liveEst (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  match opOf E.fixC l with
  | .prep q => (if E.fixC.basis l then (trkBefore E σ l p).1 else (trkBefore E σ l p).2).est q
  | _ => 0

/-- **The blocks of the \*-decoder of one level** (Section 14.4.2; Lemma 15.7, eq. (15.67)):
the blocks of the measurements and of the preparations of `E` and the data blocks of its
qubits at the end, with their flips, frame estimates and decoded bits. -/
noncomputable def starFam (E : STower.Circuit Out) (σ : E.L → ℕ) :
    BlockFam (Cfg (ftW E σ).L (ftW E σ).Q) ({l : E.L // IsLive E l} ⊕ E.Q) where
  fl := Sum.elim (fun l => flCells (liveCell E σ l.val)) fun q => flQubs (dataQub E σ q)
  e := Sum.elim (fun l => liveEst E σ l.val) fun q p => (trkEnd E σ p).2.est q
  d := Sum.elim (fun l => liveDec E σ l.val)
    fun q p => dec (dataWord E σ q p + (trkEnd E σ p).1.est q)

/-! ### Compatibility -/

/-- The flips of every block are an action of the words of seven bits. -/
theorem starFam_flip (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : IsFlipAction ((starFam E σ).fl i) := by
  rcases i with l | q
  · refine ⟨fun p => ?_, fun u v p => ?_⟩
    · simp only [starFam, Sum.elim_inl, flCells, cellWord_zero, add_zero]
    · simp only [starFam, Sum.elim_inl, flCells, cellWord_add, add_assoc, add_comm (cellWord _ u)]
  · refine ⟨fun p => ?_, fun u v p => ?_⟩
    · simp only [starFam, Sum.elim_inr, flQubs, qubWord_zero, add_zero]
    · simp only [starFam, Sum.elim_inr, flQubs, qubWord_add, add_assoc, add_comm (qubWord _ u)]

/-- The flips of any two blocks commute. -/
theorem starFam_comm (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (u v : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).fl i u ((starFam E σ).fl j v p) =
      (starFam E σ).fl j v ((starFam E σ).fl i u p) := by
  rcases i with l | q <;> rcases j with l' | q' <;>
    simp only [starFam, Sum.elim_inl, Sum.elim_inr, flCells, flQubs, add_right_comm]

-- SKEL unit=g15.ls_tracker size=M route=the frames read comparisons and EC records only
/-- **No flip changes a tracked frame**: the trackers read the cells of the comparisons of the
gadgets and the cells of the EC gadgets, and the record of the measurement of the gadget of a
measurement enters its decoded bit only. -/
theorem trk_starFam_fl (E : STower.Circuit Out) (σ : E.L → ℕ)
    (j : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (∀ l q, (trkBefore E σ l ((starFam E σ).fl j u p)).1.est q = (trkBefore E σ l p).1.est q ∧
      (trkBefore E σ l ((starFam E σ).fl j u p)).2.est q = (trkBefore E σ l p).2.est q) ∧
    ∀ q, (trkEnd E σ ((starFam E σ).fl j u p)).1.est q = (trkEnd E σ p).1.est q ∧
      (trkEnd E σ ((starFam E σ).fl j u p)).2.est q = (trkEnd E σ p).2.est q :=
  sorry

/-- No flip changes a frame estimate. -/
theorem starFam_est (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).e i ((starFam E σ).fl j u p) = (starFam E σ).e i p := by
  obtain ⟨h1, h2⟩ := trk_starFam_fl E σ j u p
  rcases i with l | q
  · simp only [starFam, Sum.elim_inl, liveEst]
    split
    · split_ifs
      · exact (h1 _ _).1
      · exact (h1 _ _).2
    · rfl
  · exact (h2 q).2

-- SKEL unit=g15.ls_tracker size=M route=the record at a measurement is dec of hRec plus frames
/-- **A representative flips the decoded bit of its block.** -/
theorem starFam_dec_self (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (o : Option (Fin 7))
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).d i ((starFam E σ).fl i (oddRep o) p) = !(starFam E σ).d i p :=
  sorry

-- SKEL unit=g15.ls_tracker size=M route=the cells of different blocks are different
/-- **The flips of a block do not change the decoded bits of the other blocks.** -/
theorem starFam_dec_other (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (hij : i ≠ j) (u : W7)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).d j ((starFam E σ).fl i u p) = (starFam E σ).d j p :=
  sorry

/-- **The blocks of the \*-decoder are compatible.** -/
theorem starFam_isOk (E : STower.Circuit Out) (σ : E.L → ℕ) : (starFam E σ).IsOk where
  flip := starFam_flip E σ
  comm := starFam_comm E σ
  est := starFam_est E σ
  dec_self := starFam_dec_self E σ
  dec_other := starFam_dec_other E σ

/-! ### The decoded configuration -/

/-- A preparation or a measurement of a program is a location of the program with its waits on
unprepared qubits turned into preparations. -/
theorem mem_fixP_of_live {Q L : Type} [DecidableEq Q] :
    ∀ (T : Finset Q) (P : List (L × Op Q)) {x : L × Op Q}, x ∈ P →
      ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q) → x ∈ fixP T P
  | _, [], _, h, _ => absurd h List.not_mem_nil
  | T, y :: P, x, h, hx => by
    obtain ⟨l, op⟩ := y
    rcases List.mem_cons.mp h with rfl | hP
    · rcases hx with ⟨q, hq⟩ | ⟨q, hq⟩ <;> simp only at hq <;> subst hq <;>
        exact List.mem_cons_self
    · cases op with
      | prep q => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | cnot a c hac => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | meas q => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | wait q =>
        simp only [fixP]
        split_ifs
        · exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
        · exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)

/-- **The decoded configuration carries the decoded record.** -/
theorem regRec_dCfg_starFam (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    regRec E.prog ((starFam E σ).dCfg (IsLive E) p).1 = decR E σ p := by
  refine regRec_congr_of_meas E.prog fun x hx q hq => ?_
  have hx' : x ∈ E.fixC.prog := mem_fixP_of_live ∅ E.prog hx (Or.inr ⟨q, hq⟩)
  have hl : IsLive E x.1 := ⟨x, hx', rfl, Or.inr ⟨q, hq⟩⟩
  have hop : opOf E.fixC x.1 = Op.meas q := (opOf_eq' E.fixC hx').trans hq
  change (if h : IsLive E x.1 then liveDec E σ x.1 p else false) = decP E σ p x.1
  rw [dite_eq_left hl, liveDec, hop]

/-- **A binary symplectic path flips no cell of a `CNOT` or of a wait.** -/
theorem spath_flip_eq_false {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {β h p : L → Bool} {A : Finset L} {F : L → Bool} :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)}, SPath β h p A P w w' F →
      ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → (∀ q, y.2 ≠ Op.meas q) → F y.1 = false
  | [], _, _, _, y, hy, _, _ => absurd hy List.not_mem_nil
  | x :: P, w, w', hP, y, hy, hprep, hmeas => by
    unfold SPath at hP
    rcases List.mem_cons.mp hy with rfl | hy
    · split_ifs at hP with hA
      · exact hP.1
      · obtain ⟨w₁, hs, -⟩ := hP
        obtain ⟨l, op⟩ := y
        cases op with
        | prep q => exact absurd rfl (hprep q)
        | meas q => exact absurd rfl (hmeas q)
        | cnot a c hac => exact hs.1
        | wait q => exact hs.1
    · split_ifs at hP with hA
      · exact spath_flip_eq_false hP.2.2 y hy hprep hmeas
      · obtain ⟨w₁, -, hP⟩ := hP
        exact spath_flip_eq_false hP y hy hprep hmeas

/-- **The shifts of the spacetime stabilizers flip live cells only**: the frame fixing the
initial state flips no cell, and a frame step through a gate or a wait does not flip its cell,
because the operator of the bit `1` is `0` and that of the bit `0` is not. -/
theorem stab_flip_mem_cfgT (E : STower.Circuit Out) (Ω : Finset E.L) (V : PFrame E.L E.Q)
    (hV : Stab E Ω V) : (V.flip, V.pauli.x) ∈ cfgT (IsLive E) := by
  obtain ⟨U, -, -, hch⟩ := hV
  have hs := spath_of_achain E E.nodup hch
  refine (mem_cfgT _).2 fun l hl => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (E.complete l)
  refine spath_flip_eq_false hs x hx (fun q hq => hl ?_) fun q hq => hl ?_
  · exact ⟨x, mem_fixP_of_live ∅ E.prog hx (Or.inl ⟨q, hq⟩), rfl, Or.inl ⟨q, hq⟩⟩
  · exact ⟨x, mem_fixP_of_live ∅ E.prog hx (Or.inr ⟨q, hq⟩), rfl, Or.inr ⟨q, hq⟩⟩

end QHam
