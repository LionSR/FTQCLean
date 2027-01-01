/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Lift
import FTQCLean.FT.Hamiltonian.UniformDecoder.SymFr
import FTQCLean.FT.Hamiltonian.UniformDecoder.Fill
import FTQCLean.FT.Hamiltonian.UniformDecoder.Exact
import FTQCLean.FT.Hamiltonian.UniformDecoder.Fresh
import FTQCLean.FT.Tower.Clifford.PhaseThreshold

/-!
# Lemma 15.7: the support of the ideal run

On the configurations of the ideal run of the Steane simulation, in the basis of the
\*-decoder, the tracked frame estimates of all the blocks decode to `0` (the records of the
comparisons are words of the simplex code and those of the EC gadgets are words of the Hamming
code). The decoded cell of a wait on an unprepared qubit in the basis `Z`, which the simulation
turns into a preparation of `|0̄⟩`, is `0`: the frame of `Z` on a qubit of the fresh data block
is a stabilizer of the ideal run, which makes the cell of its preparation `0` in the basis `Z`
and leaves the ideal run unchanged under the flip of the cell in the basis `X`, where the
Hadamard transform of the decoder vanishes at the value `1`.

## Main statements

* `QHam.goodRec_recS`: the records read on the support of the ideal run are valid.
* `QHam.starFam_e_eq_zero`, `QHam.dec_e_of_runB0_ne_zero`: the frame estimates vanish.
* `QHam.runC_prep_zPauli`: the ideal run under the frame of `Z` on a fresh qubit.
* `QHam.dCfg_cell_of_runB0_ne_zero_of_basis`: the decoded cells of the waits in the basis `Z`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The records of the ideal run are valid -/

/-- A branch of positive amplitude in the ideal run has a record of positive probability. -/
theorem recDist_ne_zero_of_runC (D : STower.Circuit Out) {m : D.L → Bool} {y : D.Q → F2}
    (h : runC D.prog (idealM D) (m, y) ≠ 0) : D.recDist 0 (regRec D.prog m) ≠ 0 := by
  rw [runC_idealM_prog] at h
  have hb : 0 < D.branchProb 0 m :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr h)
      (single_le_sum (f := fun u => Complex.normSq (D.krausOf 0 m u 0))
        (fun u _ => Complex.normSq_nonneg _) (mem_univ y))
  refine (lt_of_lt_of_le hb ?_).ne'
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m' =>
    if D.qrecord 0 m' = regRec D.prog m then D.branchProb 0 m' else 0)
    (fun m' _ => by split_ifs <;> simp [D.branchProb_nonneg]) (mem_univ m))
  have hq : D.qrecord 0 m = regRec D.prog m := (regRec_eq_qrec_zero D D.prog m).symm
  simp only [hq, ↓reduceIte]

/-- The cells of the measurements of the simulation are not transformed by the decoder. -/
theorem notMem_prepCells_of_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    {x : (ftW E σ).L × Op (ftW E σ).Q} (hx : x ∈ (ftW E σ).prog) {q : (ftW E σ).Q}
    (hq : x.2 = .meas q) : x.1 ∉ prepCells E σ := fun hmem => by
  simp only [prepCells, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨y, hy, ⟨q', hq'⟩, i, -, hxi⟩ := hmem
  rcases mem_wprog.mp hx with ⟨z, hz, rfl⟩ | ⟨c, rfl⟩
  · have hmem : (gs E.fixC.prog y.1 (Sum.inl (Sum.inl (0, Sum.inl i))),
        gadOp y.1 y.2 (Sum.inl (Sum.inl (0, Sum.inl i)))) ∈ CSSTower.ftProg E.fixC.prog :=
      List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _
        (List.mem_map.mpr ⟨_, mem_hLabels _, rfl⟩)⟩
    have hz' := List.inj_on_of_nodup_map (CSSTower.nodup_ftProg E.fixC.nodup) hz hmem
      (Sum.inl_injective hxi)
    subst hz'
    simp only [hq'] at hq
    cases hq
  · exact Sum.inr_ne_inl hxi

/-- **A configuration of the ideal run in the basis of the decoder comes from a configuration
of the ideal run** with the same cells off `QHam.prepCells`. -/
theorem exists_runC_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    ∃ s : (ftW E σ).L → Bool, (∀ l, l ∉ prepCells E σ → s l = p.1 l) ∧
      runC (ftW E σ).prog (idealM (ftW E σ)) (s, p.2 + mCopy E σ p.1) ≠ 0 := by
  rw [runB0_eq_decB] at hp
  have h : cellHad (prepCells E σ) (runC (ftW E σ).prog (idealM (ftW E σ)))
      (p.1, p.2 + mCopy E σ p.1) ≠ 0 := fun h0 => hp (by
    change mSign E σ p * cellHad (prepCells E σ) _ (mShift E σ p) = 0
    rw [mShift, h0, mul_zero])
  rw [cellHad_apply] at h
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  split_ifs at hs with hag
  · exact ⟨s, hag, right_ne_zero_of_mul hs⟩
  · exact absurd rfl hs

/-- The record read by the trackers depends on the cells off `QHam.prepCells` only. -/
theorem recS_congr_of_prepCells (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q} (h : ∀ l, l ∉ prepCells E σ → p'.1 l = p.1 l) :
    recS E σ p' = recS E σ p := by
  unfold recS
  rw [regRec_congr_of_meas (ftW E σ).prog (s := p'.1) (s' := p.1) fun x hx q hq =>
    h x.1 (notMem_prepCells_of_meas E σ hx hq)]

/-- **The records read on the support of the ideal run in the basis of the decoder are
valid**: the comparisons of every verified ancilla agree and the measurements of the EC
gadgets record words of the Hamming code. -/
theorem goodRec_recS (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    GoodRec E.fixC.prog (recS E σ p) := by
  obtain ⟨s, hs, hrun⟩ := exists_runC_of_runB0_ne_zero E σ p hp
  rw [← recS_congr_of_prepCells E σ (p' := (s, p.2 + mCopy E σ p.1)) hs]
  rw [runC_ftW E σ hE hσ] at hrun
  split_ifs at hrun with hw
  · have hC : PrepFirstS ∅ E.fixC.prog := by
      have := prepFirstS_fixP (T := (∅ : Finset E.Q)) (S := ∅) (by simp) hE.prepFirst
      rwa [Finset.coe_empty] at this
    have hrec : recS E σ (s, p.2 + mCopy E σ p.1) =
        regRec (sft E.fixC).prog fun l => s (Sum.inl l) :=
      funext fun l => regRec_wfill (sft E.fixC) (sftTime E.fixC σ) s l
    rw [hrec]
    exact good_of_supportS E.fixC hC _ (recDist_ne_zero_of_runC (sft E.fixC) hrun)
  · exact absurd rfl hrun

/-! ### The frame estimates vanish on valid records -/

/-- **On a valid record the trackers estimate no frame**: from frames `0`, the frames tracked
along any list of locations are `0`. -/
theorem trackS_est_zero {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (had ph β : L → Bool) {ρ : Site P → Bool} (hρ : GoodRec P ρ) :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L), t.1.est = 0 → t.2.est = 0 →
      (trackS P had ph β false ρ ρ xs t).1.est = 0 ∧
        (trackS P had ph β false ρ ρ xs t).2.est = 0
  | [], _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, t, h1, h2 => by
    obtain ⟨e1, e2, -⟩ := trStepS_good had ph β hρ x t h1 h2
    exact trackS_est_zero had ph β hρ xs _ e1 e2

/-- On the ideal run the frames tracked before every location are `0`. -/
theorem trkBefore_est_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) (l : E.L) :
    (trkBefore E σ l p).1.est = 0 ∧ (trkBefore E σ l p).2.est = 0 :=
  trackS_est_zero _ _ _ (goodRec_recS E σ hE hσ p hp) _ _ rfl rfl

/-- On the ideal run the frames tracked at the end are `0`. -/
theorem trkEnd_est_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    (trkEnd E σ p).1.est = 0 ∧ (trkEnd E σ p).2.est = 0 :=
  trackS_est_zero _ _ _ (goodRec_recS E σ hE hσ p hp) _ _ rfl rfl

/-- **On the ideal run the frame estimates of the blocks are `0`.** -/
theorem starFam_e_eq_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : (starFam E σ).e i p = 0 := by
  rcases i with ⟨l, -⟩ | q
  · obtain ⟨h1, h2⟩ := trkBefore_est_zero E σ hE hσ p hp l
    change liveEst E σ l p = 0
    unfold liveEst
    split
    · split_ifs
      · rw [h1]; rfl
      · rw [h2]; rfl
    · rfl
  · change (trkEnd E σ p).2.est q = 0
    rw [(trkEnd_est_zero E σ hE hσ p hp).2]
    rfl

/-- **On the ideal run the frame estimates decode to `0`.** -/
theorem dec_e_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : dec ((starFam E σ).e i p) = false := by
  rw [starFam_e_eq_zero E σ hE hσ p hp i]
  decide

/-- On the ideal run the signs of the decoded frame estimates are `1`. -/
theorem sgE_zero_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (starFam E σ).sgE 0 is p = 1 := by
  simp [BlockFam.sgE, dec_e_of_runB0_ne_zero E σ hE hσ p hp]

/-! ### The frame of `Z` on a fresh qubit -/

section XSingle

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The operator `Z` on the qubit `z`. -/
def zPauli (z : Q) : Pauli Q := ⟨0, Pi.single z 1, 0⟩

/-- Removing a qubit on which an operator acts trivially keeps the operator. -/
theorem offQ_of_triv {π : Pauli Q} {q : Q} (hx : π.x q = 0) (hz : π.z q = 0) :
    offQ π q = π := by
  have e : (⟨Pi.single q (π.x q), Pi.single q (π.z q), 0⟩ : Pauli Q) = 1 := by
    rw [hx, hz]
    ext <;> simp
  rw [offQ, e, inv_one, mul_one]

/-- **A location off the qubit `z` keeps the operator `Z` on `z`** and writes a clean cell. -/
theorem xStep_zPauli_of_notMem (β h p d : Bool) {z : Q} {op : Op Q} (hz : z ∉ op.supp) :
    xStep β h p d false op (zPauli z) = (zPauli z, false, false, false) := by
  cases op with
  | prep q =>
    have hq : q ≠ z := fun e => hz (by simp [Op.supp, e])
    have e : offQ (zPauli z) q = zPauli z := offQ_of_triv rfl (by simp [zPauli, hq])
    simp only [xStep, e]
    cases β <;> simp [zPauli, hq, F2.toBool]
  | meas q =>
    have hq : q ≠ z := fun e => hz (by simp [Op.supp, e])
    cases β <;> simp [xStep, zPauli, abit, hq, F2.toBool]
  | cnot a b hab =>
    have ha : a ≠ z := fun e => hz (by simp [Op.supp, e])
    have hb : b ≠ z := fun e => hz (by simp [Op.supp, e])
    cases β <;> simp [xStep, zPauli, Pauli.cnotFun, ha, hb]
  | wait q =>
    have hq : q ≠ z := fun e => hz (by simp [Op.supp, e])
    cases p <;> cases d <;> cases h <;>
      simp [xStep, zPauli, Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun, hq]

/-- **Every location keeps the identity** and writes a clean cell. -/
theorem xStep_one (β h p d : Bool) (op : Op Q) :
    xStep β h p d false op (1 : Pauli Q) = (1, false, false, false) := by
  cases op with
  | prep q =>
    cases β <;> simp [xStep, offQ_of_triv (π := (1 : Pauli Q)) (q := q) rfl rfl, F2.toBool]
  | meas q =>
    cases β <;> simp [xStep, abit, F2.toBool]
  | cnot a b hab =>
    cases β <;> ext <;> simp [xStep, Pauli.cnotFun]
  | wait q =>
    cases p <;> cases d <;> cases h <;> ext <;>
      simp [xStep, Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun]

/-- **The preparation of `z` absorbs the operator `Z` on `z`**: in the basis `X` it flips its
cell, in the basis `Z` its cell gives the sign. -/
theorem xStep_prep_zPauli (β h p d : Bool) (z : Q) :
    xStep β h p d false (.prep z) (zPauli z) = (1, β, !β, false) := by
  have e : offQ (zPauli z) z = 1 := by
    rw [offQ]
    have h : (⟨Pi.single z ((zPauli z).x z), Pi.single z ((zPauli z).z z), 0⟩ : Pauli Q) =
        zPauli z := by
      ext <;> simp [zPauli]
    rw [h, mul_inv_cancel]
  simp only [xStep, e]
  cases β <;> simp [zPauli, F2.toBool]

end XSingle

section XRunFix

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A program that keeps the operator and writes clean cells keeps a frame clean at its
cells.** -/
theorem xRun_eq_self (β h p d g : L → Bool) (W : XFr L Q) :
    ∀ P : List (L × Op Q),
      (∀ y ∈ P, xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π =
        (W.π, false, false, false)) →
      (∀ y ∈ P, W.c y.1 = false ∧ W.a y.1 = false ∧ W.k y.1 = false) →
      xRun β h p d g P W = W
  | [], _, _ => rfl
  | y :: P, hs, hc => by
    obtain ⟨h1, h2, h3⟩ := hc y List.mem_cons_self
    simp only [xRun, hs y List.mem_cons_self]
    rw [Function.update_eq_self_iff.mpr h1.symm, Function.update_eq_self_iff.mpr h2.symm,
      Function.update_eq_self_iff.mpr h3.symm]
    exact xRun_eq_self β h p d g W P (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      fun y hy => hc y (List.mem_cons_of_mem _ hy)

end XRunFix

/-- **The exact frame of `Z` on a qubit prepared once and untouched before**: the preparation
absorbs it; in the basis `X` it flips the cell of the preparation, in the basis `Z` the value
of the cell gives the sign. -/
theorem xfr_zPauli (D : STower.Circuit Out) {A B : List (D.L × Op D.Q)} {lz : D.L} {z : D.Q}
    (hP : D.prog = A ++ (lz, .prep z) :: B) (hA : ∀ y ∈ A, z ∉ y.2.supp) :
    xfr D (fun _ => false) (Pi.single z 1) =
      ⟨Function.update 0 lz (D.basis lz), Function.update 0 lz (!D.basis lz), 0, 1⟩ := by
  have hnd := D.nodup
  rw [hP, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hB : ∀ y ∈ B, y.1 ≠ lz := fun y hy e => by
    have hm := List.mem_map_of_mem (f := Prod.fst) hy
    rw [e] at hm
    exact (List.nodup_cons.mp hnd.2.1).1 hm
  unfold xfr
  rw [hP, xRun_append]
  have h0 :
      xRun D.basis D.had D.ph D.dg (fun _ => false) A ⟨0, 0, 0, ⟨0, Pi.single z 1, 0⟩⟩ =
      ⟨0, 0, 0, zPauli z⟩ :=
    xRun_eq_self _ _ _ _ _ _ A (fun y hy => xStep_zPauli_of_notMem _ _ _ _ (hA y hy))
      fun _ _ => ⟨rfl, rfl, rfl⟩
  rw [h0]
  have hk : Function.update (0 : D.L → Bool) lz false = 0 := Function.update_eq_self_iff.mpr rfl
  simp only [xRun, xStep_prep_zPauli, hk]
  apply xRun_eq_self
  · exact fun y _ => xStep_one _ _ _ _ _
  · intro y hy
    simp [Function.update_of_ne (hB y hy), show (0 : Bool) = false from rfl]

/-- **The ideal run under the frame of `Z` on a qubit prepared once and untouched before**. -/
theorem runC_prep_zPauli (D : STower.Circuit Out) {A B : List (D.L × Op D.Q)} {lz : D.L} {z : D.Q}
    (hP : D.prog = A ++ (lz, .prep z) :: B) (hA : ∀ y ∈ A, z ∉ y.2.supp) (m : D.L → Bool)
    (y : D.Q → F2) :
    runC D.prog (idealM D) (m, y) = F2.sign ℂ (F2.ofBool (!D.basis lz && m lz)) *
      runC D.prog (idealM D) (m + Function.update (0 : D.L → Bool) lz (D.basis lz), y) := by
  rw [runC_xfr D (fun _ => false) (Pi.single z 1), xfr_zPauli D hP hA]
  congr 1
  · simp only [PFrame.mono, PFrame.ph, XFr.toP]
    rw [Finset.prod_eq_single lz]
    · simp
    · intro l _ hl
      simp [Function.update_of_ne hl, show (0 : Bool) = false from rfl]
    · simp
  · simp [PFrame.shiftE, XFr.toP]

/-- **A preparation in the basis `Z` of a qubit untouched before records `0`** on the support
of the ideal run. -/
theorem cell_eq_false_of_runC_ne_zero (D : STower.Circuit Out) {A B : List (D.L × Op D.Q)}
    {lz : D.L} {z : D.Q} (hP : D.prog = A ++ (lz, .prep z) :: B)
    (hA : ∀ y ∈ A, z ∉ y.2.supp) (hb : D.basis lz = false) {m : D.L → Bool} {y : D.Q → F2}
    (h : runC D.prog (idealM D) (m, y) ≠ 0) : m lz = false := by
  by_contra hm
  rw [Bool.not_eq_false] at hm
  have e := runC_prep_zPauli D hP hA m y
  have hk : Function.update (0 : D.L → Bool) lz false = 0 := Function.update_eq_self_iff.mpr rfl
  rw [hb, hk, add_zero, hm] at e
  simp only [Bool.not_false, Bool.and_self, F2.ofBool_true, F2.sign_one] at e
  exact h (by linear_combination e / 2)

/-- **A preparation in the basis `X` of a qubit untouched before**: the ideal run does not
depend on the value of its cell. -/
theorem runC_update_of_basis (D : STower.Circuit Out) {A B : List (D.L × Op D.Q)}
    {lz : D.L} {z : D.Q} (hP : D.prog = A ++ (lz, .prep z) :: B)
    (hA : ∀ y ∈ A, z ∉ y.2.supp) (hb : D.basis lz = true) (m : D.L → Bool)
    (y : D.Q → F2) :
    runC D.prog (idealM D) (Function.update m lz (!m lz), y) =
      runC D.prog (idealM D) (m, y) := by
  rw [runC_prep_zPauli D hP hA m y, hb]
  have e : m + Function.update (0 : D.L → Bool) lz true = Function.update m lz (!m lz) := by
    funext l
    by_cases hl : l = lz
    · subst hl
      simp only [Pi.add_apply, Function.update_self]
      cases m l <;> rfl
    · simp [Function.update_of_ne hl, show (0 : Bool) = false from rfl]
  simp [e]

/-! ### The decoded cells of the waits turned into preparations -/

section FixP

variable {L Q : Type} [DecidableEq Q]

/-- A location of the program with the waits on unprepared qubits turned into preparations that
is not a preparation is a location of the program. -/
theorem mem_of_mem_fixP {x : L × Op Q} (hx : ∀ q, x.2 ≠ .prep q) :
    ∀ (T : Finset Q) (P : List (L × Op Q)), x ∈ fixP T P → x ∈ P
  | _, [], h => h
  | T, (l, .prep q) :: P, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_fixP hx _ P h)
  | T, (l, .cnot a b hab) :: P, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_fixP hx _ P h)
  | T, (l, .meas q) :: P, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_fixP hx _ P h)
  | T, (l, .wait q) :: P, h => by
    by_cases hq : q ∈ T
    · rw [show fixP T ((l, .wait q) :: P) = (l, .wait q) :: fixP T P by simp [fixP, hq]] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_fixP hx _ P h)
    · rw [show fixP T ((l, .wait q) :: P) = (l, .prep q) :: fixP (insert q T) P by
        simp [fixP, hq]] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl (hx q)
      · exact List.mem_cons_of_mem _ (mem_of_mem_fixP hx _ P h)

/-- **A wait turned into a preparation is the first location of its qubit**: if every `CNOT`
and measurement acts on prepared qubits, a preparation of the program with its waits on
unprepared qubits turned into preparations, at a label where the program prepares nothing,
acts on a qubit outside `T` that no earlier location acts on. -/
theorem fresh_of_fixP :
    ∀ (P : List (L × Op Q)) (S : Set Q) (T : Finset Q), PrepFirst S P → S ⊆ ↑T →
      ∀ {A B : List (L × Op Q)} {l : L} {q : Q}, fixP T P = A ++ (l, .prep q) :: B →
        (∀ x ∈ P, x.1 = l → ∀ q', x.2 ≠ .prep q') →
        q ∉ T ∧ ∀ y ∈ A, q ∉ y.2.supp
  | [], _, _, _, _, A, B, l, q, h, _ => by simp [fixP] at h
  | (l', .prep q') :: P, S, T, hP, hST, A, B, l, q, h, hl => by
    rcases A with _ | ⟨y, A⟩
    · simp only [fixP, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      exact absurd rfl (hl _ List.mem_cons_self h.1.1 q')
    · simp only [fixP, List.cons_append, List.cons.injEq] at h
      have hST' : insert q' S ⊆ ↑(insert q' T) := by
        rw [Finset.coe_insert]
        exact Set.insert_subset_insert hST
      obtain ⟨h1, h2⟩ := fresh_of_fixP P _ _ hP hST' h.2
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [Finset.mem_insert, not_or] at h1
      refine ⟨h1.2, fun y' hy' => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hy'
      · rw [← h.1]
        simpa [Op.supp] using h1.1
      · exact h2 y' hy'
  | (l', .cnot a b hab) :: P, S, T, hP, hST, A, B, l, q, h, hl => by
    rcases A with _ | ⟨y, A⟩
    · simp [fixP] at h
    · simp only [fixP, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := fresh_of_fixP P S T hP.2.2 hST h.2
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, fun y' hy' => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hy'
      · rw [← h.1]
        have ha : a ≠ q := fun e => h1 (e ▸ hST hP.1)
        have hb : b ≠ q := fun e => h1 (e ▸ hST hP.2.1)
        simp [Op.supp, Ne.symm ha, Ne.symm hb]
      · exact h2 y' hy'
  | (l', .meas q') :: P, S, T, hP, hST, A, B, l, q, h, hl => by
    rcases A with _ | ⟨y, A⟩
    · simp [fixP] at h
    · simp only [fixP, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := fresh_of_fixP P S T hP.2 hST h.2
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, fun y' hy' => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hy'
      · rw [← h.1]
        have hq' : q' ≠ q := fun e => h1 (e ▸ hST hP.1)
        simp [Op.supp, Ne.symm hq']
      · exact h2 y' hy'
  | (l', .wait q') :: P, S, T, hP, hST, A, B, l, q, h, hl => by
    by_cases hq : q' ∈ T
    · rw [show fixP T ((l', .wait q') :: P) = (l', .wait q') :: fixP T P by simp [fixP, hq]] at h
      rcases A with _ | ⟨y, A⟩
      · simp at h
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := fresh_of_fixP P S T hP hST h.2
          fun x hx => hl x (List.mem_cons_of_mem _ hx)
        refine ⟨h1, fun y' hy' => ?_⟩
        rcases List.mem_cons.mp hy' with rfl | hy'
        · rw [← h.1]
          have hq' : q' ≠ q := fun e => h1 (e ▸ hq)
          simp [Op.supp, Ne.symm hq']
        · exact h2 y' hy'
    · rw [show fixP T ((l', .wait q') :: P) = (l', .prep q') :: fixP (insert q' T) P by
        simp [fixP, hq]] at h
      rcases A with _ | ⟨y, A⟩
      · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, Op.prep.injEq] at h
        rw [← h.1.2]
        exact ⟨hq, fun _ hy => absurd hy List.not_mem_nil⟩
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := fresh_of_fixP P S (insert q' T) hP
          (hST.trans (by simp)) h.2 fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [Finset.mem_insert, not_or] at h1
        refine ⟨h1.2, fun y' hy' => ?_⟩
        rcases List.mem_cons.mp hy' with rfl | hy'
        · rw [← h.1]
          simpa [Op.supp] using h1.1
        · exact h2 y' hy'

end FixP

section CellHadFlip

variable {L Q : Type} [Fintype L] [DecidableEq L]

/-- **The Hadamard transform of the cells of `C` vanishes where a cell of `C` has the value
`1`**, if the amplitude vector does not depend on the value of that cell. -/
theorem cellHad_eq_zero_of_update (C : Finset L) (ξ : Cfg L Q → ℂ) {c : L} (hc : c ∈ C)
    (hξ : ∀ s y, ξ (Function.update s c (!s c), y) = ξ (s, y)) {p : Cfg L Q}
    (hp : p.1 c = true) : cellHad C ξ p = 0 := by
  rw [cellHad_apply]
  set f : (L → Bool) → ℂ := fun s =>
    if ∀ l, l ∉ C → s l = p.1 l then cellSign C s p.1 * ξ (s, p.2) else 0 with hf
  have hinv : Function.Involutive fun s : L → Bool => Function.update s c (!s c) := fun s => by
    simp only [Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self]
  have hft : ∀ s, f (Function.update s c (!s c)) = -f s := fun s => by
    have hag : (∀ l, l ∉ C → Function.update s c (!s c) l = p.1 l) ↔
        ∀ l, l ∉ C → s l = p.1 l :=
      forall_congr' fun l => imp_congr_right fun hl => by
        rw [Function.update_of_ne (fun e : l = c => hl (e ▸ hc))]
    have hsg : cellSign C (Function.update s c (!s c)) p.1 = -cellSign C s p.1 := by
      rw [cellSign, cellSign, ← Finset.mul_prod_erase C _ hc, ← Finset.mul_prod_erase C _ hc]
      have hrest : ∀ l ∈ C.erase c,
          (if Function.update s c (!s c) l && p.1 l then (-1 : ℂ) else 1) =
            if s l && p.1 l then -1 else 1 := fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [Finset.prod_congr rfl hrest, hp, Function.update_self]
      cases s c <;> simp
    simp only [hf, hag, hsg, hξ]
    split_ifs <;> ring
  have hsum : ∑ s, f s = -∑ s, f s := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm f]
    exact Finset.sum_congr rfl fun s _ => hft s
  rw [show (∑ s, f s) = 0 by linear_combination hsum / 2, mul_zero]

end CellHadFlip

section Split

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The preparation of a position of a fresh data block**: if the preparation of `q` at `l` is
preceded by locations off `q`, then in the simulation the preparation of the position `i` of the
data block of `q` by the copy `0` of the encoder of the gadget of `l` is preceded by locations
off that qubit. -/
theorem exists_ftProg_eq_prep {P A B : List (L × Op Q)} {l : L} {q : Q}
    (hP : P = A ++ (l, .prep q) :: B) (hA : ∀ y ∈ A, q ∉ y.2.supp) (i : Fin 7) :
    ∃ A' B', CSSTower.ftProg P =
      A' ++ (gs P l (Sum.inl (Sum.inl (0, Sum.inl i))), .prep (Sum.inl q, i)) :: B' ∧
        ∀ y ∈ A', ((Sum.inl q, i) : FQ P) ∉ y.2.supp := by
  obtain ⟨H₁, H₂, hH⟩ := List.append_of_mem (mem_hLabels (Sum.inl (Sum.inl (0, Sum.inl i))))
  set f : HLoc → Site P × Op (FQ P) := fun g => (gs P l g, gadOp l (.prep q) g)
  refine ⟨A.flatMap (blockProg P) ++ H₁.map f,
    H₂.map f ++ ecsOf P l [q] ++ B.flatMap (blockProg P), ?_, ?_⟩
  · have e : CSSTower.ftProg P = (A ++ (l, .prep q) :: B).flatMap (blockProg P) :=
      congrArg (fun L => L.flatMap (blockProg P)) hP
    rw [e, List.flatMap_append, List.flatMap_cons, blockProg, gProg, hH]
    simp only [Fin.isValue, List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.append_cancel_left_eq]
    rfl
  · intro y hy hz
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
      rcases supp_blockProg P hyx hz with ⟨q', hq', i', e⟩ | e
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at e
        exact hA x hx (e.1 ▸ hq')
      · simp [ancOwner] at e
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
      have hpw := pairwise_gadOp (Lk := Lnk P) l (.prep q)
      rw [hH] at hpw
      exact (List.pairwise_append.mp hpw).2.2 g hg _ List.mem_cons_self _ rfl hz

end Split

/-- **On the ideal run the decoded cells off the preparations and the measurements of `E` with
the basis `Z` are `0`**: such a cell is not live, or is a wait of `E` on an unprepared qubit that
the simulation turns into a preparation of `|0̄⟩`, whose decoded cell is the decoded fresh
block `0`. -/
theorem dCfg_cell_of_runB0_ne_zero_of_basis (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) (l : E.L)
    (hl : ¬ ∃ x ∈ E.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q))
    (hb : E.basis l = false) :
    ((starFam E σ).dCfg (IsLive E) p).1 l = false := by
  simp only [BlockFam.dCfg]
  split_ifs with hlive
  swap
  · rfl
  obtain ⟨x, hx, hxl, hpm⟩ := id hlive
  have hnp : ∀ y ∈ E.prog, y.1 = l → ∀ q', y.2 ≠ .prep q' :=
    fun y hy hyl q' hq' => hl ⟨y, hy, hyl, Or.inl ⟨q', hq'⟩⟩
  rcases hpm with ⟨q, hq⟩ | ⟨q, hq⟩
  swap
  · refine absurd
      ⟨x, mem_of_mem_fixP (fun q' h => ?_) ∅ E.prog hx, hxl, Or.inr ⟨q, hq⟩⟩ hl
    rw [hq] at h
    cases h
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
  rw [show x = (l, .prep q) from Prod.ext hxl hq] at hAB
  obtain ⟨-, hA⟩ := fresh_of_fixP E.prog ∅ ∅ hE.prepFirst (by simp) hAB hnp
  have hop : opOf E.fixC l = .prep q := by
    rw [← hxl, ← hq]
    exact opOf_eq' E.fixC hx
  obtain ⟨h1, h2⟩ := trkBefore_est_zero E σ hE hσ p hp l
  change liveDec E σ l p = false
  unfold liveDec
  rw [hop]
  have he : (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q =
      0 := by
    split_ifs
    · rw [h2]
      rfl
    · rw [h1]
      rfl
  have hw : prepWord E σ l p = 0 := by
    funext i
    obtain ⟨A', B', hsplit, hA'⟩ := exists_ftProg_eq_prep hAB hA i
    have hbas : (sft E.fixC).basis (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
        decide (i = 0 ∨ i = 1 ∨ i = 3) := by
      rw [sft_basis]
      change E.basis l + decide (i = 0 ∨ i = 1 ∨ i = 3) = _
      rw [hb]
      cases decide (i = 0 ∨ i = 1 ∨ i = 3) <;> rfl
    change p.1 (prepCell E σ l i) = false
    by_cases hi : i = 0 ∨ i = 1 ∨ i = 3
    · have hbX : (sft E.fixC).basis (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
          true := by
        rw [hbas]
        exact decide_eq_true hi
      have hc : prepCell E σ l i ∈ prepCells E σ := by
        simp only [prepCells, mem_filter, mem_univ, true_and]
        exact ⟨x, hx, ⟨q, hq⟩, i, hi, by rw [hxl]; rfl⟩
      by_contra hv
      rw [Bool.not_eq_false] at hv
      apply hp
      rw [runB0_eq_decB]
      change mSign E σ p * cellHad (prepCells E σ) _ (mShift E σ p) = 0
      rw [cellHad_eq_zero_of_update (p := mShift E σ p) _ _ hc (fun s y => ?_) hv, mul_zero]
      rw [runC_ftW E σ hE hσ, runC_ftW E σ hE hσ]
      have hwc : ∀ c, Function.update s (prepCell E σ l i) (!s (prepCell E σ l i)) (Sum.inr c) =
          s (Sum.inr c) := fun c => Function.update_of_ne Sum.inr_ne_inl _ _
      have hcomp : (fun l' => Function.update s (prepCell E σ l i) (!s (prepCell E σ l i))
          (Sum.inl l')) = Function.update (fun l' => s (Sum.inl l'))
            (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) (!s (prepCell E σ l i)) := by
        funext l'
        exact congrFun (Function.update_comp_eq_of_injective s Sum.inl_injective _ _) l'
      have key := runC_update_of_basis (sft E.fixC) hsplit hA' hbX (fun l' => s (Sum.inl l')) y
      simp only [hwc, hcomp]
      split_ifs
      · exact key
      · rfl
    · have hbZ : (sft E.fixC).basis (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) =
          false := by
        rw [hbas]
        exact decide_eq_false hi
      have hc : prepCell E σ l i ∉ prepCells E σ := by
        simp only [prepCells, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro y _ _ i' hi' e
        have hg := (gs_inj (Sum.inl_injective e)).2
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hg
        exact hi (hg ▸ hi')
      obtain ⟨s, hs, hrun⟩ := exists_runC_of_runB0_ne_zero E σ p hp
      rw [← hs _ hc]
      rw [runC_ftW E σ hE hσ] at hrun
      split_ifs at hrun
      · exact cell_eq_false_of_runC_ne_zero (sft E.fixC) hsplit hA' hbZ hrun
      · exact absurd rfl hrun
  simp only [hw, he, add_zero]
  decide

end QHam
