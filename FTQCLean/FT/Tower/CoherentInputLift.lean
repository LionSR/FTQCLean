/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentReadout

/-!
# Lemma 15.7 on encoded inputs: logical Pauli frames through the Steane tower

The coherent threshold for Clifford circuits (`QCoh.exists_level_statDist_le_clifford`) starts
every qubit in `|0⟩`, and its proof of Lemma 15.7 lifts *spacetime stabilizers* of `|0…0⟩`
through the Steane gadgets (`QCoh.LiftSymp`, from an `X`-free start). On a noiselessly encoded
input that is not a stabilizer state (a magic state) there are no such stabilizers at the input;
what survives is **covariance**: a logical Pauli operator applied to the encoded input can be
pushed through the whole level-`L` circuit, avoiding the faults of two good fault paths, and
comes out as a monomial symmetry of the fault runs that shifts the decoded record. This file
proves that covariance for the tower on encoded inputs of `MTower` (`MTower.towerI`:
`C_{k+1} = FT(C_k)`, no wait turned into a preparation, the input encoded once more at every
level).

## The model

* The level-`L` circuit is `MTower.towerI C L`, for **any** Clifford circuit `C` (preparations,
  `CNOT`, `H`, `S`, `S†`, waits, `Z`/`X` measurements); no location needs to act on prepared
  qubits: the qubits that are not prepared carry the input.
* The input is a vector `ψ` on all qubits of `C` (magic states on some of them, `|0⟩` on others),
  encoded `L` times block by block: `QIn.encVI C L ψ` (the vector form of `MTower.inputI`).
* The decoded record of a level-`L` register is `QIn.decI C L` of its record (the composite of the
  decoders `STower.decRecS`); the readout of `towerI C L` factors through it
  (`QIn.readout_towerI`).

## Main statements

* `QIn.cbadI`, `QIn.isLocallyBounded_pushI`, `QIn.norm_sum_cbadI_ne_le` (**Lemma 15.7's level
  reduction for the input tower**): the amplitude level reduction of
  `QCoh.isLocallyBounded_pushS`, with the same constant `10484640`.
* `QIn.liftI` (**the lifting step from an arbitrary start**): a binary symplectic path of a circuit
  `D` avoiding `Ψ`, from *any* frame `w`, lifts to a path of `FT(D)` avoiding two fault paths
  whose bad locations lie in `Ψ`, from the **encoded frame** `QIn.encF cur w` (on every data block
  the bits of `w` times a Fano line, the ancillas trivial), with a codeword-shaped record flip.
  The walk of `QCoh.walk` is run with every qubit counted as prepared.
* `QIn.encF_mul_encM` (**an encoded frame acts as its logical operator**): `X^U Z^V Enc = Enc X^u
  Z^v` for the encoded frame `(U, V)` of `(u, v)`, any lines.
* `QIn.liftL` (**the lift to every level**): a path of `C` from any frame `w` (avoiding nothing)
  gives, for any two good fault paths of the level-`L` circuit, a path of `towerI C L` avoiding
  both, from a frame that acts on the encoded input as `X^{w.1} Z^{w.2}`, whose record flip the
  decoder turns into the record flip of the path of `C`.
* `QIn.exists_frame_of_path` and `QIn.gramI_pmat` (**logical Pauli covariance of the good fault
  runs**, the frame half of Lemma 15.7 on encoded inputs): for every path of `C` from `w` with
  record flip `t`, the fault runs of two good fault paths from the encoded inputs
  `X^{w.1} Z^{w.2} ψ`, `X^{w.1} Z^{w.2} φ` are the images of the runs from `ψ`, `φ` under one
  monomial symmetry, so their decoded Gram form at `r` is the Gram form of the runs from `ψ`, `φ`
  at `r + t`.
* `QIn.decI`, `QIn.readout_towerI`, `QIn.bornLawI_recT` (**Lemma 14.5 and Theorem 14.6 on the
  decoded records, iterated, any input**, from `MTower.bornLawI_sft`): Pauli faults on a fault path
  with empty level-`0` image give the ideal record distribution of `C` on the input.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, Claim 15.8, eq. (15.67)), Section 13.2 (magic states),
Sections 11.3, 12.3, 13.1.2, 14.4 and 14.5.2 (the Steane code, its gadgets, Procedure 14.1).
-/

open Matrix Finset

namespace QIn

open CSSTower HTower STower QCoh CoherentTower MTower QRead

/-! ### The amplitude level reduction of the input tower -/

section Tower

variable {Out : Type}

/-- **The level-`0` fault path** of a fault path of the level-`m` circuit of the input tower, with
the bad locations of Procedure 14.1 at every level. -/
noncomputable def cbadI (C : STower.Circuit Out) : (m : ℕ) → Finset (towerI C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadI C m (badX (towerI C m).nodup Φ)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The level-`0` operators of the level-`m` circuit. -/
noncomputable def pushI (C : STower.Circuit Out) (m : ℕ) (Wt : Finset (towerI C m).L → E)
    (Ω : Finset C.L) : E :=
  ∑ Φ with cbadI C m Φ = Ω, Wt Φ

omit [NormedSpace ℝ E] in
theorem pushI_succ (C : STower.Circuit Out) (m : ℕ) (Wt : Finset (towerI C (m + 1)).L → E) :
    pushI C (m + 1) Wt = pushI C m
      (NonMarkovianLevel.levelWeight (badX (towerI C m).nodup) (AddMonoidHom.id E) Wt) := by
  funext Ω
  simp only [pushI, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact sum_filter_comp_eq (badX (towerI C m).nodup) (cbadI C m) Wt Ω

/-- **Lemma 15.7's level reduction for the input tower** (as `QCoh.isLocallyBounded_pushS`). -/
theorem isLocallyBounded_pushI (C : STower.Circuit Out) {q₀ : ℝ}
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1) :
    ∀ (m : ℕ) (Wt : Finset (towerI C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushI C m Wt) fun _ => NonMarkovianLevel.towerRate cohS 1 q m := by
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushI C 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero cohS_pos]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hsq : (1 + 4 * q) ^ 810 ≤ 2 :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hsmall
    have hstep := DagExRec.Wiring.isLocallyBounded_bad
      (W := wir (towerI C m).nodup) (Le := Bool × HLoc) (Lg := fun _ => HLoc) (t := 1) hq hW
      (fun j => card_exRec_le (towerI C m).toHCircuit.toCircuit j _) hsq
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (truncRate_nonneg _ _ hq) (truncRate_le (t := 1) hq hsq)
    have hq' : 0 ≤ cohS * q ^ (1 + 1) := by have := cohS_pos; positivity
    have hle' : cohS * q ^ (1 + 1) ≤ q₀ := by
      refine (mul_pow_le_self cohS_pos (r := 1 + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans hth
    have h := ih _ (cohS * q ^ (1 + 1)) hq' hle' hstep'
    rw [pushI_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 cohS_pos le_rfl,
      BitTower.towerRate_eq_iterate' 1 cohS_pos le_rfl, Function.iterate_succ_apply]

/-- **The bad part of the input tower**: the fault paths with a nonempty level-`0` fault path
sum to an operator of norm at most `(1 + p_m) ^ T - 1`. -/
theorem norm_sum_cbadI_ne_le (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1) (m : ℕ)
    (Wt : Finset (towerI C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadI C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohS 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushI C hsmall hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushI
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadI C m)
    (fun Φ => if cbadI C m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.symm.mp h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.symm.mpr h')]

end Tower

/-! ### The decoded records of the input tower -/

section Records

variable {Out : Type}

/-- A circuit with another readout. -/
def withRd {Out' : Type} (D : STower.Circuit Out) (g : (D.L → Bool) → Out') :
    STower.Circuit Out' :=
  { D with readout := g }

theorem sft_withRd (D : STower.Circuit Out) {Out' : Type} (g : (D.L → Bool) → Out') :
    sft (withRd D g) = withRd (sft D) fun r => g (decRecS D.prog D.had D.ph D.basis false r) :=
  rfl

/-- **The decoder of the input tower**: the level-`k` records decoded to records of `C`. -/
noncomputable def decI (C : STower.Circuit Out) : (k : ℕ) → ((towerI C k).L → Bool) → C.L → Bool
  | 0, r => r
  | k + 1, r => decI C k
      (decRecS (towerI C k).prog (towerI C k).had (towerI C k).ph (towerI C k).basis false r)

/-- **The readout of the input tower factors through the decoded record.** -/
theorem readout_towerI (C : STower.Circuit Out) :
    ∀ (k : ℕ) (r : (towerI C k).L → Bool), (towerI C k).readout r = C.readout (decI C k r)
  | 0, _ => rfl
  | k + 1, _ => readout_towerI C k _

/-- The level-`k` circuit read out by its decoded record. -/
noncomputable def recT (C : STower.Circuit Out) (k : ℕ) : STower.Circuit (C.L → Bool) :=
  withRd (towerI C k) (decI C k)

theorem recT_succ (C : STower.Circuit Out) (k : ℕ) : recT C (k + 1) = sft (recT C k) := rfl

theorem bornLawI_recT_zero (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (r : C.L → Bool) : bornLawI (recT C 0) ρ 0 r = recDistI C ρ 0 r := by
  change (∑ r', if r' = r then recDistI C ρ 0 r' else 0) = _
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

/-- **Lemma 14.5 and Theorem 14.6 on the decoded records, iterated, any input**: Pauli faults on
a fault path of the level-`m` circuit with empty level-`0` fault path give, on the input encoded
`m` times, the ideal record distribution of `C` on the input (as decoded records). -/
theorem bornLawI_recT (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) :
    ∀ (m : ℕ) (Φ : Finset (towerI C m).L) (F : (towerI C m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadI C m Φ = ∅ →
        bornLawI (recT C m) (inputI C ρ m) F = bornLawI (recT C 0) ρ 0
  | 0, Φ, F, hF, h => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    obtain ⟨G, hG, hlaw⟩ := bornLawI_sft (recT C m) (isDensity_inputI C hρ m) (Φ := Φ) hF
    have h1 := bornLawI_recT C hρ m _ G hG h
    exact hlaw.symm.trans h1

end Records

/-! ### The lifting step from an arbitrary start -/

section Lift

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
/-- With every qubit already prepared, no wait becomes a preparation. -/
theorem fixP_of_forall : ∀ (P : List (L × Op Q)) (T : Finset Q), (∀ q, q ∈ T) → fixP T P = P
  | [], _, _ => rfl
  | (l, op) :: P, T, hT => by
    cases op with
    | prep q =>
      simp only [fixP]
      rw [fixP_of_forall P _ fun q' => mem_insert_of_mem (hT q')]
    | cnot a c h => simp only [fixP]; rw [fixP_of_forall P T hT]
    | meas q => simp only [fixP]; rw [fixP_of_forall P T hT]
    | wait q => simp only [fixP, hT q, ↓reduceIte]; rw [fixP_of_forall P T hT]

omit [DecidableEq Q] [DecidableEq L] in
/-- With every qubit counted as prepared, every program acts on prepared qubits. -/
theorem prepFirstH_univ' (had : L → Bool) : ∀ P : List (L × Op Q), PrepFirstH had Set.univ P
  | [] => trivial
  | (l, op) :: P => by
    cases op with
    | prep q =>
      change PrepFirstH had (insert q Set.univ) P
      rw [Set.insert_eq_of_mem (Set.mem_univ q)]
      exact prepFirstH_univ' had P
    | cnot a c _ => exact ⟨Set.mem_univ _, Set.mem_univ _, prepFirstH_univ' had P⟩
    | meas q => exact ⟨Set.mem_univ _, prepFirstH_univ' had P⟩
    | wait q => exact ⟨fun _ => Set.mem_univ _, prepFirstH_univ' had P⟩

/-- **The encoded frame** of the bits `w`: on the data block of every qubit `q` the bits of `w` at
`q` times the Fano line `cur q` (a Hamming codeword of odd parity); nothing on the ancillas. -/
def encF (P : List (L × Op Q)) (cur : Q → Fin 7) (w : Fr Q) : Fr (FQ P) :=
  (fun y => Sum.elim (fun q => w.1 q * lw (cur q) y.2) (fun _ => 0) y.1,
    fun y => Sum.elim (fun q => w.2 q * lw (cur q) y.2) (fun _ => 0) y.1)

end Lift

section LiftC

variable {Out : Type}

/-- **The lifting step from an arbitrary start**: a binary symplectic path of `D` avoiding `Ψ`,
from any frame `w`, lifts to a path of `FT(D)` avoiding two fault paths whose bad locations lie in
`Ψ`, from the encoded frame of `w`, with a codeword-shaped record flip over the record flip of the
path of `D`. No location of `D` needs to act on prepared qubits. -/
theorem liftI (D : STower.Circuit Out) (Ψ : Finset D.L) (w wf : Fr D.Q) (F : D.L → Bool)
    (hpath : SPath D.basis D.had D.ph Ψ D.prog w wf F) (Φ Φ' : Finset (sft D).L)
    (hΨ : badX D.nodup Φ ∪ badX D.nodup Φ' ⊆ Ψ) :
    ∃ (cur : D.Q → Fin 7) (w' : Fr (sft D).Q) (F' : (sft D).L → Bool),
      SPath (sft D).basis (sft D).had (sft D).ph (Φ ∪ Φ') (sft D).prog (encF D.prog cur w) w'
        F' ∧ CwFlip D.prog (regRec (sft D).prog F') (regRec D.prog F) := by
  set P := D.prog
  have hnd : (P.map Prod.fst).Nodup := D.nodup
  have hndF : ((ftProg P).map Prod.fst).Nodup := nodup_ftProg hnd
  obtain ⟨ln, hok⟩ := exists_lineOK hnd Ψ Φ Φ' hΨ
  let cur : D.Q → Fin 7 := fun q => (BitTower.firstUse (skel D.prog) q).elim 0 ln
  have hfix : fixP univ P = P := fixP_of_forall P univ fun q => mem_univ q
  obtain ⟨W', F', hs, hgad, hec⟩ := walk P D.basis D.had D.ph (Φ ∪ Φ') Ψ ln hnd hok D.prog univ
    Set.univ w wf F cur (encF P cur w) ⟨[], by rw [hfix]; rfl⟩ (fun q _ => mem_univ q)
    (prepFirstH_univ' _ _) hpath
    (fun q i => by
      rw [(effw_of_mem (Set.mem_univ q) w).1, (effw_of_mem (Set.mem_univ q) w).2]
      exact ⟨rfl, rfl⟩)
    (fun q l h => congrArg (fun o => Option.elim o 0 ln) h)
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  rw [hfix] at hs
  refine ⟨cur, W', F', hs, ?_⟩
  change CwFlip P (regRec (ftProg P) F') (regRec D.prog F)
  have hc : ∀ l : D.L, ∃ op, (l, op) ∈ D.prog := fun l => by
    obtain ⟨⟨l', op⟩, hm, rfl⟩ := List.mem_map.mp (D.complete l)
    exact ⟨op, hm⟩
  have hrg : ∀ l g, (isMeas (gadOp (Lk := Lnk P) l ((hc l).choose) g) = true ∨
      opWait (gadOp (Lk := Lnk P) l ((hc l).choose) g) = true) →
      regRec (ftProg P) F' (gs P l g) = F' (gs P l g) := fun l g h =>
    regRec_eq_of_mw hndF hs (mem_ftProg_gad P (hc l).choose_spec g) h
  have hre : ∀ (k : Lnk P) b g, (isMeas (ecOp (L := D.L) k.val.2 k b g) = true ∨
      opWait (ecOp (L := D.L) k.val.2 k b g) = true) →
      regRec (ftProg P) F' (es P k b g) = F' (es P k b g) := fun k b g h => by
    obtain ⟨op, hm⟩ := hc k.val.1
    exact regRec_eq_of_mw hndF hs (mem_ftProg_ec P hnd hm k rfl b g) h
  have hkind : ∀ (l : D.L) (op : Op D.Q) (j : Fin 2) (i : Fin 7),
      (isMeas (gadOp (Lk := Lnk P) l op (Sum.inl (Sum.inr (j, true, i)))) = true ∨
        opWait (gadOp (Lk := Lnk P) l op (Sum.inl (Sum.inr (j, true, i)))) = true) ∧
      (isMeas (gadOp (Lk := Lnk P) l op (Sum.inr (true, i))) = true ∨
        opWait (gadOp (Lk := Lnk P) l op (Sum.inr (true, i))) = true) := fun l op j i => by
    cases op <;> simp [gadOp, pOp, hOp, isMeas, opWait]
  have hpg : ∀ l j, pRec (gs P l) (regRec (ftProg P) F') j = pRec (gs P l) F' j :=
    fun l j => funext fun i => hrg l _ (hkind l _ j i).1
  have hhg : ∀ l, hRec (gs P l) (regRec (ftProg P) F') = hRec (gs P l) F' :=
    fun l => funext fun i => hrg l _ (hkind l _ 0 i).2
  have hpe : ∀ k b j, pRec (es P k b) (regRec (ftProg P) F') j = pRec (es P k b) F' j :=
    fun k b j => funext fun i => hre k b _ (Or.inl rfl)
  have hhe : ∀ k b, hRec (es P k b) (regRec (ftProg P) F') = hRec (es P k b) F' :=
    fun k b => funext fun i => hre k b _ (Or.inl rfl)
  have hkl : ∀ k : Lnk P, k.val.1 ∈ D.prog.map Prod.fst := fun k => by
    have := BitTower.mem_of_mem_outs k.property.1
    rwa [map_fst_skel] at this
  refine ⟨fun k b j => ?_, fun k b => ?_, fun l j => ?_, fun l => ?_, fun l => ?_⟩
  · rw [hpe]; exact (hec k (hkl k) b).1 j
  · rw [hhe]; exact (hec k (hkl k) b).2
  · rw [hpg]; obtain ⟨op, hm⟩ := hc l; exact (hgad (l, op) hm).1 j
  · rw [hhg]; obtain ⟨op, hm⟩ := hc l; exact (hgad (l, op) hm).2.1
  · rw [hhg]
    obtain ⟨op, hm⟩ := hc l
    rw [(hgad (l, op) hm).2.2]
    exact (regRec_of_mem D.nodup F hm).symm

end LiftC

/-! ### An encoded frame acts on an encoded input as its logical operator -/

section Enc

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)}

omit [Fintype Q] [DecidableEq Q] in
theorem toF_tb {X : Type} (x : X → F2) : toF (fun y => tb (x y)) = x :=
  funext fun y => by simp

omit [Fintype Q] [Fintype L] in
/-- The encoded frame is a lift of its bits: Hamming codewords of the parities of the bits on the
data blocks, nothing on the ancillas. -/
theorem liftS_encF (cur : Q → Fin 7) (w : Fr Q) :
    LiftS (P := P) (false, fun q => tb (w.1 q), fun q => tb (w.2 q))
      (false, fun y => tb ((encF P cur w).1 y), fun y => tb ((encF P cur w).2 y)) := by
  refine ⟨rfl, fun q => ⟨syn_sc_lw (w.1 q) (cur q), par_sc_lw (w.1 q) (cur q),
    syn_sc_lw (w.2 q) (cur q), par_sc_lw (w.2 q) (cur q)⟩, 
    fun b i => ⟨by simp [encF, tb], by simp [encF, tb]⟩⟩

omit [Fintype L] [DecidableEq L] in
theorem pmat_mul_apply_rect {R : Type} (a b : Q → F2) (N : Matrix (Q → F2) R ℂ) (u : Q → F2)
    (v : R) : (pmat a b * N) u v = sg (b ⬝ᵥ (u + a)) * N (u + a) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u + a)]
  · rw [pmat_apply, ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro k _ hk
    rw [pmat_apply, ite_eq_right, zero_mul]
    intro h
    exact hk (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · intro h
    exact absurd (mem_univ _) h

/-- **An encoded frame acts on the encoder as its logical operator**:
`X^U Z^V Enc = Enc X^u Z^v`, whatever the lines. -/
theorem encF_mul_encM (cur : Q → Fin 7) (w : Fr Q) :
    pmat (encF P cur w).1 (encF P cur w).2 * encM P = encM P * pmat w.1 w.2 := by
  have hL := liftS_encF (P := P) cur w
  set U : FQ P → Bool := fun y => tb ((encF P cur w).1 y)
  set V : FQ P → Bool := fun y => tb ((encF P cur w).2 y)
  have eU : (encF P cur w).1 = toF U := (toF_tb _).symm
  have eV : (encF P cur w).2 = toF V := (toF_tb _).symm
  have eu : w.1 = toF fun q => tb (w.1 q) := (toF_tb _).symm
  have ev : w.2 = toF fun q => tb (w.2 q) := (toF_tb _).symm
  ext y z
  rw [eU, eV, pmat_mul_apply_rect, encM_mul, pmat_apply]
  have hE : ∀ y' : FQ P → F2, encM P y' z = if Valid y' ∧ lval y' = z then (nrm Q : ℂ) else 0 :=
    fun _ => rfl
  rw [hE]
  by_cases hy : Valid y
  · have hy' : Valid (y + toF U) := (valid_add hL y).mpr hy
    rw [lval_add hL, dot_lval hL hy', lval_add hL, ← eu, ← ev]
    simp only [hy, hy', true_and, ↓reduceIte]
    by_cases h : lval y + w.1 = z
    · have h' : lval y = z + w.1 := by rw [← h, add_assoc, F2.vec_add_self, add_zero]
      rw [ite_eq_left h, ite_eq_left h', h]
      ring
    · have h' : ¬ lval y = z + w.1 := fun e => h (by rw [e, add_assoc, F2.vec_add_self, add_zero])
      rw [ite_eq_right h, ite_eq_right h']
      ring
  · have hy' : ¬ Valid (y + toF U) := fun h => hy ((valid_add hL y).mp h)
    simp [hy, hy']

theorem encF_mulVec (cur : Q → Fin 7) (w : Fr Q) (φ : (Q → F2) → ℂ) :
    pmat (encF P cur w).1 (encF P cur w).2 *ᵥ (encM P *ᵥ φ) = encM P *ᵥ (pmat w.1 w.2 *ᵥ φ) := by
  rw [mulVec_mulVec, encF_mul_encM, ← mulVec_mulVec]

end Enc

/-! ### The lift to every level -/

section Levels

variable {Out : Type}

/-- **The encoded input of the level `k`**: the input encoded `k` times, block by block (the
vector form of `MTower.inputI`). -/
noncomputable def encVI (C : STower.Circuit Out) :
    (k : ℕ) → ((C.Q → F2) → ℂ) → ((towerI C k).Q → F2) → ℂ
  | 0, φ => φ
  | k + 1, φ => encM (towerI C k).prog *ᵥ encVI C k φ

/-- **The lift of a path of `C` to every level of the input tower**: a binary symplectic path of
`C` from any frame `w` gives, for any two good fault paths of the level-`L` circuit, a path of
`towerI C L` avoiding both, from a frame acting on the encoded input as `X^{w.1} Z^{w.2}`, whose
record flip the decoder turns, for every record, into the record flip of the path of `C`. -/
theorem liftL (C : STower.Circuit Out) (w wf : Fr C.Q) (F : C.L → Bool)
    (hpath : SPath C.basis C.had C.ph ∅ C.prog w wf F) :
    ∀ (L : ℕ) (Φ Φ' : Finset (towerI C L).L), cbadI C L Φ = ∅ → cbadI C L Φ' = ∅ →
      ∃ (W₀ W' : Fr (towerI C L).Q) (F' : (towerI C L).L → Bool),
        (∀ φ, pmat W₀.1 W₀.2 *ᵥ encVI C L φ = encVI C L (pmat w.1 w.2 *ᵥ φ)) ∧
        SPath (towerI C L).basis (towerI C L).had (towerI C L).ph (Φ ∪ Φ') (towerI C L).prog
          W₀ W' F' ∧
        ∀ r, decI C L (r + regRec (towerI C L).prog F') = decI C L r + regRec C.prog F
  | 0, Φ, Φ', hΦ, hΦ' => by
    change Φ = ∅ at hΦ
    change Φ' = ∅ at hΦ'
    subst hΦ hΦ'
    exact ⟨w, wf, F, fun φ => rfl, by rw [union_empty]; exact hpath, fun r => rfl⟩
  | L + 1, Φ, Φ', hΦ, hΦ' => by
    obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftL C w wf F hpath L _ _ hΦ hΦ'
    obtain ⟨cur, w'', F'', hs', hcw⟩ := liftI (towerI C L) _ W₀ W' F' hs Φ Φ' subset_rfl
    refine ⟨encF (towerI C L).prog cur W₀, w'', F'', fun φ => ?_, hs', fun r => ?_⟩
    · change pmat _ _ *ᵥ (encM (towerI C L).prog *ᵥ encVI C L φ) =
        encM (towerI C L).prog *ᵥ encVI C L (pmat w.1 w.2 *ᵥ φ)
      rw [encF_mulVec, hlog]
    · have e : ∀ r' : (towerI C (L + 1)).L → Bool, decI C (L + 1) r' = decI C L
          (decRecS (towerI C L).prog (towerI C L).had (towerI C L).ph (towerI C L).basis false
            r') := fun _ => rfl
      have h2 := decRecS_add (towerI C L).nodup hcw (towerI C L).had (towerI C L).ph
        (towerI C L).basis false (fun x hx hm => ?_)
        (fun l hl => absurd ((towerI C L).complete l) hl) r
      · rw [e, e]
        exact (congrArg (decI C L) h2).trans (hdec _)
      refine regRec_apply_of_notMeas _ _ _ fun z hz hzl => ?_
      rw [List.inj_on_of_nodup_map (towerI C L).nodup hz hx hzl]
      exact hm

end Levels

/-! ### Logical Pauli covariance of the good fault runs -/

section Runs

variable {Out : Type}

theorem act_cfgOf' {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]
    (U : PFrame L Q) (hf : U.flip = 0) (hc : ∀ l b, U.cph l b = 1) (φ : (Q → F2) → ℂ) :
    U.act (cfgOf φ) = cfgOf (Pauli.toMatrix U.pauli *ᵥ φ) := by
  funext p
  simp only [PFrame.act, PFrame.ph, hc, prod_const_one, one_mul, hf, add_zero, cfgOf]
  by_cases h : p.1 = 0
  · simp [h]
  · simp only [h, ite_false]
    exact congrFun (Matrix.mulVec_zero _) p.2

/-- **The fault run of the level-`L` circuit from the encoded input `ψ`**, with the location
operators `M`. -/
noncomputable def runI (C : STower.Circuit Out) (L : ℕ)
    (M : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ)
    (ψ : (C.Q → F2) → ℂ) : Cfg (towerI C L).L (towerI C L).Q → ℂ :=
  runF (cfgOf (encVI C L ψ)) (towerI C L).prog M

/-- **The decoded record of a configuration** of the level-`L` circuit. -/
noncomputable def recI (C : STower.Circuit Out) (L : ℕ) :
    Cfg (towerI C L).L (towerI C L).Q → C.L → Bool :=
  fun p => decI C L (regRec (towerI C L).prog p.1)

/-- **A logical Pauli frame through the level-`L` circuit**: for a path of `C` from `w` and two
good fault paths, one monomial symmetry of the configurations, shifting the decoded record by the
record flip of the path, maps the fault runs on both paths from the encoded input `ψ` to those
from the encoded input `X^{w.1} Z^{w.2} ψ`. -/
theorem exists_frame_of_path (C : STower.Circuit Out) {w wf : Fr C.Q} {F : C.L → Bool}
    (hpath : SPath C.basis C.had C.ph ∅ C.prog w wf F) (L : ℕ)
    {Φ Φ' : Finset (towerI C L).L} (hΦ : cbadI C L Φ = ∅) (hΦ' : cbadI C L Φ' = ∅)
    {M M' : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerI C L) Φ) (hM' : M' ∈ Frames (towerI C L) Φ') :
    ∃ V : PFrame (towerI C L).L (towerI C L).Q, (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, recI C L (V.shiftE p) = recI C L p + regRec C.prog F) ∧
      (∀ ψ, runI C L M (pmat w.1 w.2 *ᵥ ψ) = V.act (runI C L M ψ)) ∧
      ∀ ψ, runI C L M' (pmat w.1 w.2 *ᵥ ψ) = V.act (runI C L M' ψ) := by
  obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftL C w wf F hpath L Φ Φ' hΦ hΦ'
  set U : PFrame (towerI C L).L (towerI C L).Q := ⟨0, fun _ _ => 1, ⟨W₀.1, W₀.2, 0⟩⟩ with hU
  obtain ⟨V, hV, -, -, hfl⟩ := exists_achain_of_spath (towerI C L) (towerI C L).prog U W' F'
    (towerI C L).nodup (fun _ _ => ⟨rfl, rfl⟩) hs
  have hsub : ∀ x ∈ (towerI C L).prog, x ∈ (towerI C L).prog := fun _ h => h
  have hcph : ∀ l b, star (V.cph l b) * V.cph l b = 1 :=
    chain_cph_unit (chain_of_achain _ (idealM_mem_frames _ ∅) (empty_subset _) hV hsub)
      fun _ _ => by simp [hU]
  have hrun : ∀ {Ψ : Finset (towerI C L).L}
      {N : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ},
      N ∈ Frames (towerI C L) Ψ → Ψ ⊆ Φ ∪ Φ' →
        ∀ ψ, runI C L N (pmat w.1 w.2 *ᵥ ψ) = V.act (runI C L N ψ) := by
    intro Ψ N hN hΨ ψ
    have hch := chain_of_achain (towerI C L) hN hΨ hV hsub
    have h := foldl_slotC_act N _ U V (cfgOf (encVI C L ψ)) hch
    rw [act_cfgOf' U rfl fun _ _ => rfl] at h
    unfold runI runF
    rw [← hlog ψ]
    exact h
  refine ⟨V, hcph, fun p => ?_, hrun hM subset_union_left, hrun hM' subset_union_right⟩
  obtain ⟨s, x⟩ := p
  change decI C L (regRec _ (s + V.flip)) = decI C L (regRec _ s) + _
  rw [regRec_add, regRec_congr _ (s' := F') fun y hy => hfl y hy, hdec]

/-- **Logical Pauli covariance of the decoded Gram form** (the frame half of Lemma 15.7 on
encoded inputs): for a path of `C` from `w` with record flip `t` and two good fault paths, the
decoded Gram form at `r` of the fault runs from `X^{w.1} Z^{w.2} ψ` and `X^{w.1} Z^{w.2} φ` is
that of the fault runs from `ψ` and `φ` at `r + t`. -/
theorem gramI_pmat (C : STower.Circuit Out) {w wf : Fr C.Q} {F : C.L → Bool}
    (hpath : SPath C.basis C.had C.ph ∅ C.prog w wf F) (L : ℕ)
    {Φ Φ' : Finset (towerI C L).L} (hΦ : cbadI C L Φ = ∅) (hΦ' : cbadI C L Φ' = ∅)
    {M M' : (towerI C L).L → Bool → Matrix ((towerI C L).Q → F2) ((towerI C L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerI C L) Φ) (hM' : M' ∈ Frames (towerI C L) Φ')
    (ψ φ : (C.Q → F2) → ℂ) (r : C.L → Bool) :
    gramQ (recI C L) (runI C L M (pmat w.1 w.2 *ᵥ ψ)) (runI C L M' (pmat w.1 w.2 *ᵥ φ)) r =
      gramQ (recI C L) (runI C L M ψ) (runI C L M' φ) (r + regRec C.prog F) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_of_path C hpath L hΦ hΦ' hM hM'
  rw [h1, h2, PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm (recI C L) V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ r

end Runs

end QIn
