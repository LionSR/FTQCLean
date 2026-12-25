/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicTower
import FTQCLean.FT.Tower.QuantumLocalTower

/-!
# Magic states injected into the code inside the tower: one level

`MTower` (Theorem 14.7 for Clifford + `T`) takes its magic states as a noiseless input encoded
`l` times. This file proves the level reduction that removes that assumption for one level: the
magic states enter as a *physical* register at the input of a non-fault-tolerant encoder (step 1
of Gottesman's magic state preparation, "Encode `|ψ⟩` non-fault-tolerantly", L11774, L11813),
and the faults of that encoder are moved onto the first location of the simulated circuit acting
on the register qubit, which is then declared bad.

## The model

* `MInj.Pre`: a measurement-free prefix (preparations, `CNOT`s, plain waits); `MInj.preCat S E`:
  the prefix `E` followed by the circuit `S`. Pauli faults on all locations.
* `MInj.embed ι σ`: the density matrix `σ` of a register `R` on the qubits `ι`, `|0⟩` elsewhere.
* `MInj.encProg`: the 18-location injection encoder of the Steane code on one block: the input on
  qubit `2` (a wait), `|+⟩` on `0, 1, 3`, `|0⟩` on `4, 5, 6`, two `CNOT`s copying `X₂` onto
  `X̄ = X₂ X₄ X₅`, and the nine `CNOT`s of the encoder of `|0̄⟩`. `MInj.epre ι`: one encoder on
  every block `ι r`.
* `MInj.FirstOn q s P`: the location `s` of `P` is a plain wait on `q`, and no earlier location
  acts on `q`.

## Main statements

* `MInj.enc_back` (kernel `decide` on the 16 × 16 codeword pairs): the Heisenberg evolution of
  `X^U Z^V` (Hamming codewords) through the encoder is `X^{par U} Z^{par V}` on the input qubit.
* `MInj.Pre.back_frame`, `MInj.sback_addWaits`: the faults of a prefix act on a Pauli operator by
  the sign of the pairing with their frame; faults added at first plain waits act by the sign
  `eterm`. Together: an encoder fault is the same as Pauli faults on the transversal wait of the
  first location on its block.
* `MInj.bornLawI_sft_of`: the simulation theorem (Lemma 14.5, Theorem 14.6) for any input `ω` of
  `FT(C)` that simulates an input `ρ` of `C` (`MInj.SimIn`).
* `MInj.simIn_inj`: the register `σ` at the inputs of the ideal encoders simulates the register
  `σ` on the qubits `ι` of `C`, if every location of `C` acts on `ι` or on prepared qubits.
* `MInj.bornLawI_inj` (**level reduction of a slice with injection**): `FT(C)` preceded by the
  encoders, with Pauli faults confined to `Φ`, has the Born law of `C` on the register with Pauli
  faults confined to the bad locations (`CSSTower.badX`, Procedure 14.1) of `MInj.phiS C wl Φ`:
  the faulty locations of `FT(C)`, plus the transversal waits of the first locations `wl r` of
  the register qubits whose encoder is faulty.

## Restrictions

Pauli faults (no CP faults); the encoder is not fault tolerant, so one fault in it is a logical
error on the injected state (a bad location of the simulated circuit, not a malignant pair).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 (L11774, L11813), 14.2–14.4 (Lemma 14.5, Procedure 14.1,
Theorem 14.6).
-/

open Matrix Finset

open scoped ComplexOrder

namespace MInj

open CSSTower HTower STower ATower MTower

/-! ### The simulation theorem for inputs known through their lifted expectations -/

section SimOf

variable {Out : Type} (C : STower.Circuit Out)

/-- **An input of `FT(C)` simulating an input of `C`**: on every admissible character, the
expectation on `ω` of the Heisenberg evolution of the identity through `FT(C)` is the expectation
on `ρ` of that through `C` with the decoded character. The encoded input `MTower.encIn C ρ` is
one (`MTower.heisI_sft`). -/
def SimIn (ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    Prop :=
  ∀ c : (sft C).L → Bool, Adm C.prog c →
    trace (ω * pmatO ((sft C).heis 0 c)) = trace (ρ * pmatO (C.heis 0 (aOf C.prog c)))

variable {C}

theorem fhat_of {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) (c : (sft C).L → Bool)
    (hc : Adm C.prog c) :
    fhat (recDistI (sft C) ω 0) c = fhat (recDistI C ρ 0) (aOf C.prog c) := by
  rw [fourier_recDistI, fourier_recDistI, hs c hc]

theorem dot_of_support_of {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) (hω : IsDensity ω)
    (hρ : IsDensity ρ) (c : (sft C).L → Bool) (hc : Adm C.prog c)
    (ha : aOf C.prog c = fun _ => false) (r : (sft C).L → Bool)
    (hr : recDistI (sft C) ω 0 r ≠ 0) : c ⬝ᵥ r = false := by
  have h1 := fhat_of hs c hc
  rw [ha] at h1
  have h2 : fhat (recDistI C ρ 0) (fun _ => false) = 1 := by
    rw [← sum_recDistI_eq_one C hρ 0]
    simp [fhat, chiR]
  have hsum : ∑ r', recDistI (sft C) ω 0 r' * (1 - chiR c r') = 0 := by
    have := sum_recDistI_eq_one (sft C) hω 0
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, ← fhat, h1, h2, sub_self]
  have hnn : ∀ r', 0 ≤ recDistI (sft C) ω 0 r' * (1 - chiR c r') := by
    intro r'
    refine mul_nonneg (recDistI_nonneg (sft C) hω.psd 0 r') ?_
    rcases chiR_pm c r' with h | h <;> rw [h] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').mp hsum r (Finset.mem_univ r)
  have hchi : chiR c r = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr
    · linarith
  exact (chiR_eq_one_iff c r).mp hchi

theorem good_of_support_of {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) (hω : IsDensity ω)
    (hρ : IsDensity ρ) (r : (sft C).L → Bool) (hr : recDistI (sft C) ω 0 r ≠ 0) :
    GoodRec C.prog r := by
  have d := dot_of_support_of hs hω hρ
  refine ⟨fun l => ⟨?_, fun j => ⟨?_, ?_⟩⟩, fun k h => ⟨?_, fun j => ⟨?_, ?_⟩⟩⟩
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkG l (syn_rowW k) (par_rowW k)).1 (adm_chkG l (syn_rowW k) (par_rowW k)).2
      r hr
    exact (chkG_dot _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkGP l j (syn_rowW k)).1 (adm_chkGP l j (syn_rowW k)).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkGP l j syn_ones).1 (adm_chkGP l j syn_ones).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).1
      (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).2 r hr
    exact (chkE_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkEP k h j (syn_rowW k')).1 (adm_chkEP k h j (syn_rowW k')).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkEP k h j syn_ones).1 (adm_chkEP k h j syn_ones).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this

theorem push_of {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) :
    (fun m => ∑ r, if tm C.prog r = m then recDistI (sft C) ω 0 r else 0) = recDistI C ρ 0 := by
  refine eq_of_fhat_eq fun a => ?_
  have e1 : fhat (fun m => ∑ r, if tm C.prog r = m then recDistI (sft C) ω 0 r
      else 0) a = fhat (recDistI (sft C) ω 0) (cOf C.prog a) := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (tm C.prog r)]
    · simp only [↓reduceIte]
      congr 1
      exact chiR_tm a r
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  rw [e1, fhat_of hs _ (adm_cOf a).1, (adm_cOf a).2]
  exact fhat_maskI C ρ 0 fun x hx hm => by
    rw [isMeasAt_of_mem C.nodup (l := x.1) (op := x.2) hx, hm, Bool.and_true]

variable [DecidableEq Out]

/-- **The simulation theorem for an input of `FT(C)` simulating one of `C`** (Lemma 14.5 and
Theorem 14.6 for the Born rule): with Pauli faults `F` confined to `Φ`, the Born-rule outcome
distribution of `FT(C)` on `ω` is that of `C` on `ρ` with Pauli faults confined to the bad
locations of `Φ`. `MTower.bornLawI_sft` is the case of the encoded input. -/
theorem bornLawI_sft_of {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) (hω : IsDensity ω)
    (hρ : IsDensity ρ) {Φ : Finset (sft C).L} {F : (sft C).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧
      bornLawI C ρ G = bornLawI (sft C) ω F := by
  obtain ⟨G, hG, hfr⟩ := frame_simS C hF
  obtain ⟨G', hG', hd⟩ := exists_confinedI C ρ _ G hG
  refine ⟨G', hG', funext fun x => ?_⟩
  rw [bornLawI_eq, bornLawI_eq, hd, recDistI_shift (sft C) _ F, recDistI_shift C ρ G]
  set φ := (sft C).frec F
  set R : (C.L → Bool) → Prop := fun m => C.readout (m + C.frec G) = x
  have step1 : ∑ r, (if (sft C).readout r = x then recDistI (sft C) ω 0 (r + φ)
      else 0) = ∑ r', if R (tm C.prog r') then recDistI (sft C) ω 0 r' else 0 := by
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans (Finset.sum_congr rfl fun r' _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, bvec_add_self, add_zero]
    by_cases h0 : recDistI (sft C) ω 0 r' = 0
    · simp [h0]
    · have hg := good_of_support_of hs hω hρ r' h0
      have hr : (sft C).readout (r' + φ) = C.readout (tm C.prog r' + C.frec G) := by
        rw [sft_readout, add_comm]
        refine congrArg C.readout ((decRecS_add C.had C.ph C.basis φ r' hg).trans ?_)
        rw [← hfr, decRecS_good C.nodup _ _ _ hg, add_comm]
      simp only [hr, R]
  have step2 : ∑ r', (if R (tm C.prog r') then recDistI (sft C) ω 0 r' else 0) =
      ∑ m, if R m then ∑ r', (if tm C.prog r' = m then recDistI (sft C) ω 0 r'
        else 0) else 0 := by
    have e : ∀ m, (if R m then ∑ r', (if tm C.prog r' = m then
        recDistI (sft C) ω 0 r' else 0) else 0) =
        ∑ r', if tm C.prog r' = m then (if R (tm C.prog r') then
          recDistI (sft C) ω 0 r' else 0) else 0 := by
      intro m
      split_ifs with hR
      · refine Finset.sum_congr rfl fun r' _ => ?_
        split_ifs <;> simp_all
      · symm
        refine Finset.sum_eq_zero fun r' _ => ?_
        split_ifs <;> simp_all
    simp only [e]
    rw [Finset.sum_comm]
    simp
  have step3 : ∑ m, (if R m then recDistI C ρ 0 m else 0) =
      ∑ r, if C.readout r = x then recDistI C ρ 0 (r + C.frec G) else 0 := by
    refine ((Equiv.sum_comp (Equiv.addRight (C.frec G)) _).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_)).symm
    simp only [Equiv.coe_addRight, R, add_assoc, bvec_add_self, add_zero]
  have hp : ∀ m, ∑ r', (if tm C.prog r' = m then recDistI (sft C) ω 0 r'
      else 0) = recDistI C ρ 0 m := fun m => congrFun (push_of hs) m
  rw [step1, step2]
  simp only [hp]
  exact step3.symm

end SimOf


/-! ### Heisenberg evolution through measurement-free programs -/

section Gen

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem sback_map_fst {L' : Type} (f : L → L') (β had ph dg a : L' → Bool) (F : L' → Fault)
    (P : List (L × Op Q)) (W : PW Q) :
    sback β had ph dg a F (P.map fun x => (f x.1, x.2)) W =
      sback (β ∘ f) (had ∘ f) (ph ∘ f) (dg ∘ f) (a ∘ f) (F ∘ f) P W := by
  unfold sback
  rw [List.foldr_map]
  rfl

/-- A program without measurement. -/
def NoMeas (P : List (L × Op Q)) : Prop :=
  ∀ x ∈ P, isMeas x.2 = false

/-- Away from measurements the Heisenberg step does not read the character. -/
theorem sstep_char (β h p d c c' : Bool) {op : Op Q} (hop : isMeas op = false) (f : Fault)
    (w : PV Q) : sstep β h p d c op f w = sstep β h p d c' op f w := by
  cases op <;> simp_all [sstep, hstep, hbase, fsgn, measFlip, isMeas]

theorem sback_char {P : List (L × Op Q)} (hP : NoMeas P) (β had ph dg a a' : L → Bool)
    (F : L → Fault) (W : PW Q) : sback β had ph dg a F P W = sback β had ph dg a' F P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, sback_cons, ih fun y hy => hP y (List.mem_cons_of_mem _ hy)]
    rcases sback β had ph dg a' F P W with _ | w
    · rfl
    · exact sstep_char _ _ _ _ _ _ (hP x List.mem_cons_self) _ _

omit [Fintype Q] in
theorem fstepS_r [DecidableEq L] (β h p : Bool) (l : L) {op : Op Q} (hop : isMeas op = false)
    (f : Fault) (s : PSt Q L × PSt Q L) :
    (fstepS β h p l op f s).1.r = s.1.r ∧ (fstepS β h p l op f s).2.r = s.2.r := by
  cases op with
  | meas q => simp [isMeas] at hop
  | wait q =>
    simp only [fstepS, fstep, pstep, step]
    split_ifs <;> simp
  | prep q => simp [fstepS, fstep, pstep, step]
  | cnot a c h =>
    simp only [fstepS, fstep, pstep, step]
    split_ifs <;> simp

omit [Fintype Q] in
/-- **The frame of a measurement-free program has no record.** -/
theorem frun_r [DecidableEq L] {P : List (L × Op Q)} (hP : NoMeas P) (β had ph : L → Bool)
    (F : L → Fault) (s : PSt Q L × PSt Q L) :
    (frun β had ph F P s).1.r = s.1.r ∧ (frun β had ph F P s).2.r = s.2.r := by
  induction P generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x P ih =>
    have h1 := fstepS_r (β x.1) (had x.1) (ph x.1) x.1 (hP x List.mem_cons_self) (F x.1) s
    have h2 := ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (F x.1) s)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **The faults of a measurement-free program are a sign**: the symplectic pairing of their
Pauli frame with the evolved operator. -/
theorem sback_frame_noMeas [Finite L] [DecidableEq L] {P : List (L × Op Q)} (hP : NoMeas P)
    (hn : (P.map Prod.fst).Nodup) (β had ph dg a : L → Bool) (F : L → Fault) (w : PV Q) :
    sback β had ph dg a F P (some w) =
      addPh (sgn4 (spair (frun β had ph F P 0) w)) (sback β had ph dg a 0 P (some w)) := by
  cases nonempty_fintype L
  rw [sback_frame β had ph dg a F P hn w]
  obtain ⟨h1, h2⟩ := frun_r hP β had ph F (0 : PSt Q L × PSt Q L)
  have hc : crec β (frun β had ph F P 0) = 0 := by
    funext l
    simp only [crec, h1, h2]
    split_ifs <;> rfl
  rw [hc, dotProduct_zero]
  simp

theorem sstep_one (β d c : Bool) {op : Op Q} (hop : isMeas op = false) :
    sstep β false false d c op 0 ((0, 0, 0) : PV Q) = some (0, 0, 0) := by
  cases op with
  | meas q => simp [isMeas] at hop
  | wait q => simp [sstep, hstep, hbase, fsgn_zero, sgn4]
  | prep q =>
    cases β <;> simp [sstep, hstep, hbase, fsgn_zero, sgn4, Function.update_eq_self_iff] <;> rfl
  | cnot a b h =>
    cases β <;> simp [sstep, hstep, hbase, fsgn_zero, sgn4]

/-- **A measurement-free program without gates preserves the trace**: the Heisenberg evolution of
the identity is the identity. -/
theorem sback_one {P : List (L × Op Q)} (hP : NoMeas P) (β dg a : L → Bool) :
    sback β (fun _ => false) (fun _ => false) dg a 0 P (some (0, 0, 0)) = some (0, 0, 0) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, ih fun y hy => hP y (List.mem_cons_of_mem _ hy)]
    exact sstep_one _ _ _ (hP x List.mem_cons_self)

end Gen

/-! ### A measurement-free prefix -/

section Prefix

/-- **A measurement-free prefix** on the qubits `Q`: preparations, `CNOT`s and waits (no
measurement, no Hadamard or phase gate), with pairwise distinct labels of the finite type `Lp`,
every label occurring, and the basis of every location. -/
structure Pre (Q : Type) where
  /-- The labels. -/
  Lp : Type
  [fintypeLp : Fintype Lp]
  [decEqLp : DecidableEq Lp]
  /-- The locations, in order. -/
  prog : List (Lp × Op Q)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : Lp, l ∈ prog.map Prod.fst
  /-- The basis bit of every location. -/
  basis : Lp → Bool
  /-- No location is a measurement. -/
  noMeas : NoMeas prog

attribute [instance] Pre.fintypeLp Pre.decEqLp

namespace Pre

variable {Q : Type} [Fintype Q] [DecidableEq Q] (E : Pre Q)

omit [Fintype Q] [DecidableEq Q] in
theorem length_prog : E.prog.length = Fintype.card E.Lp := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup E.nodup]
  congr 1
  exact Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (E.complete l)

/-- The Heisenberg evolution through the prefix with the faults `F`. -/
def back (F : E.Lp → Fault) (W : PW Q) : PW Q :=
  sback E.basis (fun _ => false) (fun _ => false) (fun _ => false) 0 F E.prog W

/-- The Kraus operator of the fault-free prefix on the branch `m`. -/
noncomputable def kraus (m : E.Lp → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  skprod E.basis (fun _ => false) (fun _ => false) (fun _ => false) 0 E.prog m

/-- **The output of the fault-free prefix** on the input `ρ`: `∑_m K_m ρ K_mᴴ`. -/
noncomputable def out (ρ : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  ∑ m, E.kraus m * ρ * (E.kraus m)ᴴ

theorem sum_heis (W : PW Q) : ∑ m, (E.kraus m)ᴴ * pmatO W * E.kraus m = pmatO (E.back 0 W) := by
  have h := heis_progS E.basis (fun _ => false) (fun _ => false) (fun _ => false) 0 0 E.prog
    E.nodup W
  rw [E.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card E.Lp)
    (two_ne_zero : (2 : ℂ) ≠ 0)) h
  simp only [chiR_comm 0, chiR_zero, Complex.ofReal_one, one_smul] at h'
  exact h'

/-- **The expectations on the output of the prefix** are those of the Heisenberg evolution on the
input. -/
theorem trace_out (ρ : Matrix (Q → F2) (Q → F2) ℂ) (W : PW Q) :
    trace (E.out ρ * pmatO W) = trace (ρ * pmatO (E.back 0 W)) := by
  rw [← E.sum_heis, out, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (E.kraus m)]
  simp only [Matrix.mul_assoc]

theorem back_one : E.back 0 (some (0, 0, 0)) = some (0, 0, 0) :=
  sback_one E.noMeas _ _ _

/-- **The output of the prefix on a density matrix is a density matrix.** -/
theorem isDensity_out {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : IsDensity ρ) :
    IsDensity (E.out ρ) where
  psd := Matrix.posSemidef_sum _ fun m _ => hρ.psd.mul_mul_conjTranspose_same (E.kraus m)
  trace_eq := by
    have h := E.trace_out ρ (some (0, 0, 0))
    rw [E.back_one, pmatO, pmat4_zero, Matrix.mul_one, Matrix.mul_one] at h
    rw [h, hρ.trace_eq]

/-- **The faults of the prefix are a sign**: the pairing of their frame with the operator. -/
theorem back_frame (F : E.Lp → Fault) (w : PV Q) :
    E.back F (some w) = addPh (sgn4 (spair (frun E.basis (fun _ => false) (fun _ => false) F
      E.prog 0) w)) (E.back 0 (some w)) :=
  sback_frame_noMeas E.noMeas E.nodup _ _ _ _ _ F w

end Pre

end Prefix

/-! ### A prefix followed by a circuit -/

section PreCat

variable {Out : Type}

/-- **A measurement-free prefix followed by a circuit**: the qubits of `S`, the labels of the
prefix and of `S`, the prefix first; the prefix has no Hadamard or phase gate; the readout is
that of `S`. -/
abbrev preCat (S : STower.Circuit Out) (E : Pre S.Q) : STower.Circuit Out where
  Q := S.Q
  L := E.Lp ⊕ S.L
  prog := E.prog.map (fun x => (Sum.inl x.1, x.2)) ++ S.prog.map (fun x => (Sum.inr x.1, x.2))
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map, show (Prod.fst ∘ fun x : E.Lp × Op S.Q => ((Sum.inl x.1 : E.Lp ⊕ S.L),
        x.2)) = Sum.inl ∘ Prod.fst from rfl, ← List.map_map]
      exact E.nodup.map Sum.inl_injective
    · rw [List.map_map, show (Prod.fst ∘ fun x : S.L × Op S.Q => ((Sum.inr x.1 : E.Lp ⊕ S.L),
        x.2)) = Sum.inr ∘ Prod.fst from rfl, ← List.map_map]
      exact S.nodup.map Sum.inr_injective
    intro a ha b hb
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    simp
  complete := by
    intro l
    rcases l with l | l
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (E.complete l)
      exact List.mem_map.mpr ⟨(Sum.inl x.1, x.2), List.mem_append_left _
        (List.mem_map_of_mem hx), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (S.complete l)
      exact List.mem_map.mpr ⟨(Sum.inr x.1, x.2), List.mem_append_right _
        (List.mem_map_of_mem hx), rfl⟩
  basis := Sum.elim E.basis S.basis
  readout := fun r => S.readout (r ∘ Sum.inr)
  had := Sum.elim (fun _ => false) S.had
  ph := Sum.elim (fun _ => false) S.ph
  dg := Sum.elim (fun _ => false) S.dg

variable (S : STower.Circuit Out) (E : Pre S.Q)

/-- **The Heisenberg evolution through `E` followed by `S`.** -/
theorem heis_preCat (F : (preCat S E).L → Fault) (c : (preCat S E).L → Bool) :
    (preCat S E).heis F c = E.back (F ∘ Sum.inl) (S.heis (F ∘ Sum.inr) (c ∘ Sum.inr)) := by
  unfold STower.Circuit.heis
  rw [show (preCat S E).prog = E.prog.map (fun x => ((Sum.inl x.1 : E.Lp ⊕ S.L), x.2)) ++
    S.prog.map (fun x => ((Sum.inr x.1 : E.Lp ⊕ S.L), x.2)) from rfl, sback_append,
    sback_map_fst, sback_map_fst]
  exact sback_char E.noMeas _ _ _ _ _ _ _ _

/-- A record distribution of `S` seen on the labels of `preCat S E`: the prefix records nothing. -/
def liftR (μ : (S.L → Bool) → ℝ) (r : E.Lp ⊕ S.L → Bool) : ℝ :=
  if r ∘ Sum.inl = 0 then μ (r ∘ Sum.inr) else 0

theorem fhat_liftR (μ : (S.L → Bool) → ℝ) (c : E.Lp ⊕ S.L → Bool) :
    fhat (liftR S E μ) c = fhat μ (c ∘ Sum.inr) := by
  unfold fhat liftR
  rw [← (Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : E.Lp → Bool)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inr = r := by
      funext l; rfl
    simp only [e1, e2, ↓reduceIte]
    congr 1
    unfold chiR
    rw [Fintype.prod_sum_type]
    simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (b, r)) ∘ Sum.inl = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

/-- **The Born law of `E` followed by `S` from that of `S`**: if the expectations of the
Heisenberg evolutions through `preCat S E` on `ρ` are those through `S` with the faults `G` on
`ω`, the outcome distributions agree. -/
theorem recDistI_preCat (ρ : Matrix (S.Q → F2) (S.Q → F2) ℂ)
    (F : (preCat S E).L → Fault) (ω : Matrix (S.Q → F2) (S.Q → F2) ℂ) (G : S.L → Fault)
    (h : ∀ c : S.L → Bool, (trace (ρ * pmatO (E.back (F ∘ Sum.inl) (S.heis (F ∘ Sum.inr) c)))).re =
      (trace (ω * pmatO (S.heis G c))).re) :
    recDistI (preCat S E) ρ F = liftR S E (recDistI S ω G) := by
  refine eq_of_fhat_eq fun c => ?_
  rw [fhat_liftR, fourier_recDistI, fourier_recDistI, heis_preCat]
  exact h _

theorem bornLawI_preCat [DecidableEq Out] (ρ : Matrix (S.Q → F2) (S.Q → F2) ℂ)
    (F : (preCat S E).L → Fault) (ω : Matrix (S.Q → F2) (S.Q → F2) ℂ) (G : S.L → Fault)
    (h : ∀ c : S.L → Bool, (trace (ρ * pmatO (E.back (F ∘ Sum.inl) (S.heis (F ∘ Sum.inr) c)))).re =
      (trace (ω * pmatO (S.heis G c))).re) :
    bornLawI (preCat S E) ρ F = bornLawI S ω G := by
  have hr := recDistI_preCat S E ρ F ω G h
  funext x
  rw [bornLawI_eq, bornLawI_eq, hr]
  unfold liftR
  rw [← (Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : E.Lp → Bool)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (0, r)) ∘ Sum.inr = r := by
      funext l; rfl
    change (if S.readout (_ ∘ Sum.inr) = x then _ else _) = _
    simp only [e1, e2, ↓reduceIte]
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp S.L Bool).symm (b, r)) ∘ Sum.inl = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

end PreCat

/-! ### Moving a Pauli operator on the input into faults of the first waits -/

section Move

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- **The location `s` is a wait on `q`, the first location acting on `q`.** -/
def FirstOn (q : Q) (s : L) (P : List (L × Op Q)) : Prop :=
  ∃ P1 P2, P = P1 ++ (s, .wait q) :: P2 ∧ ∀ x ∈ P1, q ∉ x.2.supp

/-- The sign of the fault `e` of a wait on `q` against the operator `w`. -/
def eterm (e : Fault) (q : Q) (w : PV Q) : Bool :=
  e.2.1.1 * w.2.1 q + w.2.2 q * e.1.1.1

theorem sstep_plainWait (β d c : Bool) (q : Q) (f : Fault) (w : PV Q) :
    sstep β false false d c (.wait q) f w = some (w.1 + sgn4 (eterm f q w), w.2.1, w.2.2) := by
  obtain ⟨k, u, v⟩ := w
  simp [sstep, hstep, hbase, fsgn, faultX, faultZ, measFlip, eterm, liftW]

theorem sback_local {P : List (L × Op Q)} {q : Q} (hq : ∀ x ∈ P, q ∉ x.2.supp)
    (β had ph dg a : L → Bool) (F : L → Fault) {w w' : PV Q}
    (h : sback β had ph dg a F P (some w) = some w') :
    w'.2.1 q = w.2.1 q ∧ w'.2.2 q = w.2.2 q := by
  induction P generalizing w' with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons x P ih =>
    rw [sback_cons] at h
    cases hb : sback β had ph dg a F P (some w) with
    | none => rw [hb] at h; cases h
    | some w'' =>
      rw [hb, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := sstep_local h (hq x List.mem_cons_self)
      obtain ⟨h3, h4⟩ := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy)) hb
      exact ⟨h1.trans h3, h2.trans h4⟩

theorem sback_congrF {P : List (L × Op Q)} (β had ph dg a : L → Bool) {F F' : L → Fault}
    (h : ∀ x ∈ P, F x.1 = F' x.1) (W : PW Q) :
    sback β had ph dg a F P W = sback β had ph dg a F' P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, sback_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      h x List.mem_cons_self]

variable [DecidableEq L]

/-- **A fault added at the first wait on `q` is a sign**: that of the added fault against the
evolved operator on `q`. -/
theorem sback_addWait {P : List (L × Op Q)} {s : L} {q : Q} (hn : (P.map Prod.fst).Nodup)
    (hf : FirstOn q s P) (β had ph dg a : L → Bool) (hh : had s = false) (hp : ph s = false)
    (F : L → Fault) (e : Fault) (W : PW Q) :
    sback β had ph dg a (Function.update F s (F s + e)) P W =
      (sback β had ph dg a F P W).map fun w => (w.1 + sgn4 (eterm e q w), w.2) := by
  obtain ⟨P1, P2, rfl, h1⟩ := hf
  rw [List.map_append, List.nodup_append] at hn
  obtain ⟨hn1, hn2, hd⟩ := hn
  have hs1 : ∀ x ∈ P1, x.1 ≠ s := fun x hx he =>
    hd _ (List.mem_map_of_mem hx) _ List.mem_cons_self he
  have hs2 : ∀ x ∈ P2, x.1 ≠ s := by
    intro x hx he
    rw [List.map_cons, List.nodup_cons] at hn2
    exact hn2.1 (List.mem_map.mpr ⟨x, hx, he⟩)
  rw [sback_append, sback_append, sback_cons, sback_cons,
    sback_congrF β had ph dg a (F' := F) (fun x hx => Function.update_of_ne (hs2 x hx) _ _),
    sback_congrF β had ph dg a (F' := F) (fun x hx => Function.update_of_ne (hs1 x hx) _ _)]
  cases hW : sback β had ph dg a F P2 W with
  | none => simp [sback_none]
  | some w =>
    simp only [Option.bind_some, hh, hp, Function.update_self, sstep_plainWait]
    have e1 : eterm (F s + e) q w = eterm (F s) q w + eterm e q w := by
      simp only [eterm, Prod.fst_add, Prod.snd_add]
      ring
    rw [e1, sgn4_add, ← add_assoc]
    have e2 : (some (w.1 + sgn4 (eterm (F s) q w) + sgn4 (eterm e q w), w.2.1, w.2.2) : PW Q) =
        addPh (sgn4 (eterm e q w)) (some (w.1 + sgn4 (eterm (F s) q w), w.2.1, w.2.2)) := rfl
    rw [e2, sback_addPh]
    cases hR : sback β had ph dg a F P1 (some (w.1 + sgn4 (eterm (F s) q w), w.2.1, w.2.2)) with
    | none => rfl
    | some w' =>
      obtain ⟨l1, l2⟩ := sback_local h1 β had ph dg a F hR
      simp only [addPh, Option.map_some, Option.some.injEq]
      have : eterm e q w' = eterm e q w := by simp only [eterm, l1, l2]
      rw [this]

/-- **Faults added at first waits are a sign**: the sum of the signs of the added faults. -/
theorem sback_addWaits {K : Type} {P : List (L × Op Q)}
    (hn : (P.map Prod.fst).Nodup) (site : K → L) (qb : K → Q)
    (hf : ∀ k, FirstOn (qb k) (site k) P) (β had ph dg a : L → Bool)
    (hh : ∀ k, had (site k) = false) (hp : ∀ k, ph (site k) = false) (F : L → Fault)
    (e : K → Fault) (T : Finset K) (W : PW Q) :
    sback β had ph dg a (F + ∑ k ∈ T, Pi.single (site k) (e k)) P W =
      (sback β had ph dg a F P W).map
        fun w => (w.1 + sgn4 (∑ k ∈ T, eterm (e k) (qb k) w), w.2) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    rcases sback β had ph dg a F P W with _ | ⟨k, u, v⟩
    · rfl
    · simp [sgn4]
  | insert k T hk ih =>
    have hF : F + ∑ j ∈ insert k T, Pi.single (site j) (e j) =
        Function.update (F + ∑ j ∈ T, Pi.single (site j) (e j)) (site k)
          ((F + ∑ j ∈ T, Pi.single (site j) (e j) : L → Fault) (site k) + e k) := by
      funext l
      by_cases hl : l = site k
      · subst hl
        rw [Function.update_self, Finset.sum_insert hk, Pi.add_apply, Pi.add_apply,
          Pi.add_apply, Pi.single_eq_same]
        abel
      · rw [Function.update_of_ne hl, Finset.sum_insert hk, Pi.add_apply, Pi.add_apply,
          Pi.add_apply, Pi.single_eq_of_ne hl, zero_add]
    rw [hF, sback_addWait hn (hf k) β had ph dg a (hh k) (hp k), ih]
    rcases sback β had ph dg a F P W with _ | ⟨c, u, v⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq, Finset.sum_insert hk, sgn4_add, eterm]
      congr 1
      ring

end Move

/-! ### Inputs on a register -/

section Embed

variable {R Q : Type} (ι : R → Q)

/-- The extension by `0` of a basis state of the register to all qubits. -/
noncomputable def ext (t : R → F2) : Q → F2 :=
  Function.extend ι t 0

variable {ι}

theorem ext_comp (hι : Function.Injective ι) (t : R → F2) : ext ι t ∘ ι = t :=
  funext fun r => hι.extend_apply t 0 r

theorem ext_injective (hι : Function.Injective ι) : Function.Injective (ext ι) :=
  fun t t' h => by rw [← ext_comp hι t, h, ext_comp hι]

theorem ext_off (t : R → F2) {z : Q} (hz : z ∉ Set.range ι) : ext ι t z = 0 := by
  unfold ext
  rw [Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => hz ⟨r, hr⟩]
  rfl

theorem ext_add (hι : Function.Injective ι) (t t' : R → F2) :
    ext ι (t + t') = ext ι t + ext ι t' := by
  funext z
  by_cases hz : z ∈ Set.range ι
  · obtain ⟨r, rfl⟩ := hz
    simp only [Pi.add_apply]
    rw [show ext ι (t + t') (ι r) = (ext ι (t + t') ∘ ι) r from rfl, ext_comp hι,
      show ext ι t (ι r) = (ext ι t ∘ ι) r from rfl, ext_comp hι,
      show ext ι t' (ι r) = (ext ι t' ∘ ι) r from rfl, ext_comp hι, Pi.add_apply]
  · simp [ext_off _ hz]

variable [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]

variable (ι) in
/-- The isometry placing the register on the qubits `ι`, the other qubits in `|0⟩`. -/
noncomputable def isoM : Matrix (Q → F2) (R → F2) ℂ :=
  fun x t => if x = ext ι t then 1 else 0

variable (ι) in
/-- **The input `σ` of the register on the qubits `ι`**, the other qubits in `|0⟩`. -/
noncomputable def embed (σ : Matrix (R → F2) (R → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  isoM ι * σ * (isoM ι)ᴴ

omit [Fintype R] [DecidableEq R] in
theorem conj_isoM (N : Matrix (Q → F2) (Q → F2) ℂ) (t t' : R → F2) :
    ((isoM ι)ᴴ * N * isoM ι) t t' = N (ext ι t) (ext ι t') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, isoM]
  rw [Finset.sum_eq_single (ext ι t')]
  · rw [Finset.sum_eq_single (ext ι t)] <;> simp +contextual
  · intro y _ hy
    simp [hy]
  · simp

omit [DecidableEq R] in
theorem isoM_iso (hι : Function.Injective ι) : (isoM ι)ᴴ * isoM ι = 1 := by
  have h := conj_isoM (ι := ι) 1
  rw [Matrix.mul_one] at h
  funext t t'
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp only [(ext_injective hι).eq_iff]

omit [DecidableEq R] [DecidableEq Q] in
theorem dot_ext (hι : Function.Injective ι) (b : Q → F2) (t : R → F2) :
    b ⬝ᵥ ext ι t = (b ∘ ι) ⬝ᵥ t := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨ι, hι⟩)) fun z _ hz => by
      rw [ext_off t fun ⟨r, hr⟩ => hz (by simp [← hr]), mul_zero],
    Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  rw [show ext ι t (ι r) = (ext ι t ∘ ι) r from rfl, ext_comp hι]

theorem conj_pmat (hι : Function.Injective ι) (a b : Q → F2) (ha : ∀ z ∉ Set.range ι, a z = 0) :
    (isoM ι)ᴴ * pmat a b * isoM ι = pmat (a ∘ ι) (b ∘ ι) := by
  have hae : a = ext ι (a ∘ ι) := by
    funext z
    by_cases hz : z ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hz
      rw [show ext ι (a ∘ ι) (ι r) = (ext ι (a ∘ ι) ∘ ι) r from rfl, ext_comp hι]
      rfl
    · rw [ha z hz, ext_off _ hz]
  funext t t'
  rw [conj_isoM, pmat_apply, pmat_apply, dot_ext hι]
  conv_lhs => rw [hae, ← ext_add hι]
  simp only [(ext_injective hι).eq_iff]

/-- **The expectation of a Pauli operator on an input of the register**: that of its restriction
to the register, if it has no `X` part outside the register. -/
theorem trace_embed_pmat4 (hι : Function.Injective ι) (σ : Matrix (R → F2) (R → F2) ℂ)
    (w : PV Q) (hu : ∀ z ∉ Set.range ι, w.2.1 z = false) :
    trace (embed ι σ * pmat4 w) = trace (σ * pmat4 ((w.1, w.2.1 ∘ ι, w.2.2 ∘ ι) : PV R)) := by
  have h := conj_pmat hι (toF w.2.1) (toF w.2.2) fun z hz => by simp [toF, hu z hz]
  have key : ∀ M : Matrix (Q → F2) (Q → F2) ℂ,
      trace (isoM ι * σ * (isoM ι)ᴴ * M) = trace (σ * ((isoM ι)ᴴ * M * isoM ι)) := by
    intro M
    rw [Matrix.mul_assoc (isoM ι * σ), Matrix.trace_mul_comm (isoM ι * σ), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
  rw [embed, pmat4, pmat4, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, key, h]
  rfl

theorem isDensity_embed (hι : Function.Injective ι) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) : IsDensity (embed ι σ) where
  psd := hσ.psd.mul_mul_conjTranspose_same (isoM ι)
  trace_eq := by
    rw [embed, Matrix.trace_mul_comm, ← Matrix.mul_assoc, isoM_iso hι, Matrix.one_mul,
      hσ.trace_eq]

end Embed

/-! ### The locality of Pauli frames -/

section FrameLocal

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem fstepS_plain (β : Bool) (l : L) (op : Op Q) (f : Fault) (s : PSt Q L × PSt Q L) :
    fstepS β false false l op f s = pstep β l op f false s := by
  cases op <;> rfl

theorem step_v_out (b : Bool) (l : L) {op : Op Q} (f : PF) (w : Bool) (s : PSt Q L) {z : Q}
    (hz : z ∉ op.supp) : (step b l op f w s).v z = s.v z := by
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hz
    simp [step, Function.update_of_ne hz]
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    cases b <;> simp [step, Function.update_of_ne hz.1, Function.update_of_ne hz.2]
  | meas q =>
    simp only [Op.supp, List.mem_singleton] at hz
    cases b <;> simp [step, Function.update_of_ne hz]
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hz
    simp [step, Function.update_of_ne hz]

theorem step_v_zero (b : Bool) (l : L) {op : Op Q} (hop : isMeas op = false) (s : PSt Q L)
    (hs : ∀ z ∈ op.supp, s.v z = false) {z : Q} (hz : z ∈ op.supp) :
    (step b l op 0 false s).v z = false := by
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hz
    subst hz
    cases b
    · simp [step]; rfl
    · simp [step]
  | cnot a c h =>
    have ha := hs a (by simp [Op.supp])
    have hc := hs c (by simp [Op.supp])
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> cases b <;> simp [step, Function.update_apply, ha, hc]
  | meas q => simp [isMeas] at hop
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hz
    subst hz
    simp [step, hs z (by simp [Op.supp])]

/-- **A Pauli frame stays trivial on the qubits `Z`** if every location either avoids `Z` or acts
only on `Z` without fault. -/
theorem frun_zero {P : List (L × Op Q)} (hP : NoMeas P) (Z : Set Q) (β : L → Bool)
    (F : L → Fault)
    (hZ : ∀ x ∈ P, (∀ z ∈ x.2.supp, z ∉ Z) ∨ ((∀ z ∈ x.2.supp, z ∈ Z) ∧ F x.1 = 0))
    (s : PSt Q L × PSt Q L) (hs : ∀ z ∈ Z, s.1.v z = false ∧ s.2.v z = false) :
    ∀ z ∈ Z, (frun β (fun _ => false) (fun _ => false) F P s).1.v z = false ∧
      (frun β (fun _ => false) (fun _ => false) F P s).2.v z = false := by
  induction P generalizing s with
  | nil => exact hs
  | cons x P ih =>
    refine ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (fun y hy => hZ y (List.mem_cons_of_mem _ hy)) _ fun z hz => ?_
    dsimp only
    rw [fstepS_plain]
    simp only [pstep]
    rcases hZ x List.mem_cons_self with h | ⟨h, hF⟩
    · have hz' : z ∉ x.2.supp := fun hm => h z hm hz
      rw [step_v_out _ _ _ _ _ hz', step_v_out _ _ _ _ _ hz']
      exact hs z hz
    · by_cases hm : z ∈ x.2.supp
      · rw [hF]
        exact ⟨step_v_zero _ _ (hP x List.mem_cons_self) _
          (fun z' hz' => (hs z' (h z' hz')).1) hm,
          step_v_zero _ _ (hP x List.mem_cons_self) _
          (fun z' hz' => (hs z' (h z' hz')).2) hm⟩
      · rw [step_v_out _ _ _ _ _ hm, step_v_out _ _ _ _ _ hm]
        exact hs z hz

end FrameLocal

/-! ### The injection encoder -/

section Encoder

/-- **The injection encoder on a block of seven qubits**: the qubit `2` carries the input (a wait,
location `0`); the qubits `0, 1, 3` are prepared in `|+⟩` and `4, 5, 6` in `|0⟩`; `CNOT`s from
`2` to `4` and `5` copy the input onto the logical `X̄ = X₂ X₄ X₅`; the nine `CNOT`s of the
encoder of `|0̄⟩` (`CSSTower.src`, `CSSTower.tgt`) add the stabilizers. -/
def encProg : List (Fin 18 × Op (Fin 7)) :=
  [(0, .wait 2), (1, .prep 0), (2, .prep 1), (3, .prep 3), (4, .prep 4), (5, .prep 5),
   (6, .prep 6), (7, .cnot 2 4 (by decide)), (8, .cnot 2 5 (by decide)),
   (9, .cnot 0 2 (by decide)), (10, .cnot 0 4 (by decide)), (11, .cnot 0 6 (by decide)),
   (12, .cnot 1 2 (by decide)), (13, .cnot 1 5 (by decide)), (14, .cnot 1 6 (by decide)),
   (15, .cnot 3 4 (by decide)), (16, .cnot 3 5 (by decide)), (17, .cnot 3 6 (by decide))]

/-- The bases of the encoder: the preparations of `0, 1, 3` in the `X` basis. -/
def encBasis (k : Fin 18) : Bool :=
  k == 1 || k == 2 || k == 3

theorem encProg_noMeas : NoMeas encProg := by
  unfold NoMeas
  decide

theorem encProg_nodup : (encProg.map Prod.fst).Nodup := by decide

theorem encProg_complete : ∀ k : Fin 18, k ∈ encProg.map Prod.fst := by decide

/-- The codewords of the Hamming code. -/
def cws : List W7 :=
  ((List.finRange 128).map fun n => fun i : Fin 7 => Nat.testBit n.val i.val).filter
    fun v => decide (syn v = 0)

theorem mem_cws : ∀ v : W7, syn v = 0 → v ∈ cws := by decide +kernel

/-- **The encoder encodes** (checked on the `16 × 16` pairs of codewords): the Heisenberg
evolution of a Pauli operator `X^U Z^V` with `U`, `V` Hamming codewords is `X^{par U} Z^{par V}`
on the input qubit `2`. -/
theorem enc_back : ∀ U ∈ cws, ∀ V ∈ cws,
    sback encBasis (fun _ => false) (fun _ => false) (fun _ => false) 0 0 encProg
      (some (0, U, V)) = some (0, Pi.single 2 (par U), Pi.single 2 (par V)) := by
  decide +kernel

variable {B : Type} [DecidableEq B]

/-- A location of a block moved to the block `b`. -/
def mapOp7 (b : B) : Op (Fin 7) → Op (B × Fin 7)
  | .prep i => .prep (b, i)
  | .cnot i j h => .cnot (b, i) (b, j) fun he => h (congrArg Prod.snd he)
  | .meas i => .meas (b, i)
  | .wait i => .wait (b, i)

omit [DecidableEq B] in
theorem supp_mapOp7 (b : B) (op : Op (Fin 7)) {z : B × Fin 7} (hz : z ∈ (mapOp7 b op).supp) :
    z.1 = b := by
  cases op <;> simp only [mapOp7, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
    rcases hz with rfl | rfl <;> rfl

/-- The word `u` with its block `b` replaced by `u7`. -/
def patch (b : B) (u : B × Fin 7 → Bool) (u7 : Fin 7 → Bool) : B × Fin 7 → Bool :=
  fun z => if z.1 = b then u7 z.2 else u z

theorem patch_self (b : B) (u : B × Fin 7 → Bool) : patch b u (fun i => u (b, i)) = u := by
  funext z
  unfold patch
  split_ifs with h
  · rw [← h]
  · rfl

theorem patch_restrict (b : B) (u : B × Fin 7 → Bool) (u7 : Fin 7 → Bool) :
    (fun i => patch b u u7 (b, i)) = u7 := by
  funext i
  simp [patch]

theorem patch_patch (b : B) (u : B × Fin 7 → Bool) (u7 u7' : Fin 7 → Bool) :
    patch b (patch b u u7) u7' = patch b u u7' := by
  funext z
  unfold patch
  split_ifs <;> rfl

theorem patch_update (b : B) (u : B × Fin 7 → Bool) (u7 : Fin 7 → Bool) (i : Fin 7) (x : Bool) :
    patch b u (Function.update u7 i x) = Function.update (patch b u u7) (b, i) x := by
  funext z
  obtain ⟨b', j⟩ := z
  unfold patch
  by_cases h : b' = b
  · subst h
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (fun he : (b', j) = (b', i) =>
        hj (congrArg Prod.snd he))]
  · simp [h]

variable [Fintype B]

theorem sstep_mapOp7 (β d c : Bool) (b : B) (op : Op (Fin 7)) (k : ZMod 4)
    (u v : B × Fin 7 → Bool) :
    sstep β false false d c (mapOp7 b op) 0 (k, u, v) =
      (sstep β false false d c op 0 (k, fun i => u (b, i), fun i => v (b, i))).map
        fun w => (w.1, patch b u w.2.1, patch b v w.2.2) := by
  have hu := patch_self b u
  have hv := patch_self b v
  cases op with
  | prep i =>
    cases β <;> simp only [sstep, hstep, hbase, fsgn_zero, mapOp7] <;> split_ifs <;>
      simp [liftW, patch_update, hu, hv]
  | cnot i j h =>
    cases β <;> simp [sstep, hstep, hbase, fsgn_zero, mapOp7, liftW, patch_update, hu, hv]
  | meas i =>
    cases β <;> simp only [sstep, hstep, hbase, fsgn_zero, mapOp7] <;> split_ifs <;>
      simp [liftW, patch_update, hu, hv]
  | wait i => simp [sstep, hstep, hbase, fsgn_zero, mapOp7, liftW, hu, hv]

theorem sback_mapOp7 {L : Type} (P : List (L × Op (Fin 7))) (β dg c : L → Bool) (b : B)
    (k : ZMod 4) (u v : B × Fin 7 → Bool) :
    sback β (fun _ => false) (fun _ => false) dg c 0 (P.map fun x => (x.1, mapOp7 b x.2))
        (some (k, u, v)) =
      (sback β (fun _ => false) (fun _ => false) dg c 0 P
        (some (k, fun i => u (b, i), fun i => v (b, i)))).map
          fun w => (w.1, patch b u w.2.1, patch b v w.2.2) := by
  induction P with
  | nil => simp [sback_nil, patch_self]
  | cons x P ih =>
    rw [List.map_cons, sback_cons, sback_cons, ih]
    rcases sback β (fun _ => false) (fun _ => false) dg c 0 P
      (some (k, fun i => u (b, i), fun i => v (b, i))) with _ | ⟨k', u', v'⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, Pi.zero_apply]
      rw [sstep_mapOp7, patch_restrict, patch_restrict]
      rcases sstep (β x.1) false false (dg x.1) (c x.1) x.2 0 (k', u', v') with _ | w
      · rfl
      · simp [patch_patch]

end Encoder

/-! ### The injection prefix -/

section Epre

variable {R : Type} {B : Type}

theorem isMeas_mapOp7 (b : B) (op : Op (Fin 7)) : isMeas (mapOp7 b op) = isMeas op := by
  cases op <;> rfl

/-- The encoder of the register qubit `r` on the block `ι r`, with the labels `(r, k)`. -/
def eblock (ι : R → B) (r : R) : List ((R × Fin 18) × Op (B × Fin 7)) :=
  (encProg.map fun x => (x.1, mapOp7 (ι r) x.2)).map fun x => ((r, x.1), x.2)

theorem map_fst_eblock (ι : R → B) (r : R) :
    (eblock ι r).map Prod.fst = (encProg.map Prod.fst).map fun k => (r, k) := by
  simp [eblock, List.map_map, Function.comp_def]

theorem mem_eblock {ι : R → B} {r : R} {y : (R × Fin 18) × Op (B × Fin 7)}
    (hy : y ∈ eblock ι r) : ∃ x ∈ encProg, y = ((r, x.1), mapOp7 (ι r) x.2) := by
  simp only [eblock, List.map_map, List.mem_map, Function.comp_apply] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl⟩

/-- **The injection prefix**: the encoder of every register qubit `r` on the block `ι r`, the
input on the qubit `(ι r, 2)`. -/
noncomputable def epre [Fintype R] [DecidableEq R] (ι : R → B) : Pre (B × Fin 7) where
  Lp := R × Fin 18
  prog := (Finset.univ : Finset R).toList.flatMap (eblock ι)
  nodup := by
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · rw [map_fst_eblock]
      exact encProg_nodup.map fun a b h => by simpa using h
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun r _ r' _ hne => ?_
      refine List.disjoint_left.mpr fun x hx hx' => ?_
      dsimp only at hx hx'
      rw [map_fst_eblock] at hx hx'
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k', -, he⟩ := List.mem_map.mp hx'
      exact hne (congrArg Prod.fst he).symm
  complete := fun x => by
    rw [List.map_flatMap, List.mem_flatMap]
    exact ⟨x.1, Finset.mem_toList.mpr (Finset.mem_univ _), by
      rw [map_fst_eblock]; exact List.mem_map.mpr ⟨x.2, encProg_complete x.2, rfl⟩⟩
  basis x := encBasis x.2
  noMeas := by
    intro y hy
    obtain ⟨r, -, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_eblock hy
    rw [isMeas_mapOp7]
    exact encProg_noMeas x hx

theorem sback_flatMap {Q L : Type} [Fintype Q] [DecidableEq Q] (β had ph dg a : L → Bool)
    (F : L → Fault) (l : List R) (g : R → List (L × Op Q)) (W : PW Q) :
    sback β had ph dg a F (l.flatMap g) W =
      l.foldr (fun r W => sback β had ph dg a F (g r) W) W := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.flatMap_cons, sback_append, ih, List.foldr_cons]

/-- **One block of the prefix encodes**: on a pair of codewords in the block `ι r`, the
Heisenberg evolution replaces the block by the logical operator on the input qubit `2`. -/
theorem back_eblock [Fintype B] [DecidableEq B] (ι : R → B) (r : R) (k : ZMod 4)
    (U V : B × Fin 7 → Bool)
    (hU : syn (fun i => U (ι r, i)) = 0) (hV : syn (fun i => V (ι r, i)) = 0) :
    sback (fun x : R × Fin 18 => encBasis x.2) (fun _ => false) (fun _ => false)
        (fun _ => false) 0 0 (eblock ι r) (some (k, U, V)) =
      some (k, patch (ι r) U (Pi.single 2 (par fun i => U (ι r, i))),
        patch (ι r) V (Pi.single 2 (par fun i => V (ι r, i)))) := by
  have h1 : sback (fun x : R × Fin 18 => encBasis x.2) (fun _ => false) (fun _ => false)
      (fun _ => false) 0 0 (eblock ι r) (some (k, U, V)) =
      sback encBasis (fun _ => false) (fun _ => false) (fun _ => false) 0 0
        (encProg.map fun x => (x.1, mapOp7 (ι r) x.2)) (some (k, U, V)) :=
    sback_map_fst _ _ _ _ _ _ _ _ _
  have h2 : (some (k, fun i => U (ι r, i), fun i => V (ι r, i)) : PW (Fin 7)) =
      addPh k (some (0, fun i => U (ι r, i), fun i => V (ι r, i))) := by
    simp [addPh]
  rw [h1, sback_mapOp7, h2, sback_addPh, enc_back _ (mem_cws _ hU) _ (mem_cws _ hV)]
  simp [addPh]

/-- The words after the prefix: the blocks of the register qubits of `l` replaced by their
parities on the input qubit `2`. -/
def tr [DecidableEq B] (ι : R → B) (l : List R) (U : B × Fin 7 → Bool) : B × Fin 7 → Bool :=
  fun z => if z.1 ∈ l.map ι then (if z.2 = 2 then par fun i => U (z.1, i) else false) else U z

theorem foldr_back_eblock [Fintype B] [DecidableEq B] {ι : R → B} (hι : Function.Injective ι)
    (k : ZMod 4) (U V : B × Fin 7 → Bool) (hU : ∀ r, syn (fun i => U (ι r, i)) = 0)
    (hV : ∀ r, syn (fun i => V (ι r, i)) = 0) :
    ∀ l : List R, l.Nodup → l.foldr (fun r W => sback (fun x : R × Fin 18 => encBasis x.2)
      (fun _ => false) (fun _ => false) (fun _ => false) 0 0 (eblock ι r) W) (some (k, U, V)) =
        some (k, tr ι l U, tr ι l V)
  | [], _ => by
    have h : ∀ W : B × Fin 7 → Bool, tr ι [] W = W := fun W => funext fun z => by simp [tr]
    simp [h]
  | r :: l, hl => by
    rw [List.foldr_cons, foldr_back_eblock hι k U V hU hV l (List.nodup_cons.mp hl).2]
    have hr : ι r ∉ l.map ι := fun h => by
      obtain ⟨r', hr', he⟩ := List.mem_map.mp h
      exact (List.nodup_cons.mp hl).1 (hι he ▸ hr')
    have hb : ∀ (W : B × Fin 7 → Bool), (fun i => tr ι l W (ι r, i)) = fun i => W (ι r, i) := by
      intro W
      funext i
      simp [tr, hr]
    rw [back_eblock ι r k _ _ (by rw [hb]; exact hU r) (by rw [hb]; exact hV r), hb, hb]
    have key : ∀ (W : B × Fin 7 → Bool),
        patch (ι r) (tr ι l W) (Pi.single 2 (par fun i => W (ι r, i))) = tr ι (r :: l) W := by
      intro W
      funext z
      obtain ⟨b, i⟩ := z
      unfold patch tr
      by_cases h : b = ι r
      · subst h
        by_cases hi : i = 2
        · simp [hi]
        · simp [hi]; rfl
      · simp [h]
    rw [key, key]

/-- **The prefix encodes the register**: on a lifted operator (codewords on the blocks of the
register), its Heisenberg evolution is the logical operator on the input qubits. -/
theorem epre_back [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] {ι : R → B}
    (hι : Function.Injective ι) (k : ZMod 4) (U V : B × Fin 7 → Bool)
    (hU : ∀ r, syn (fun i => U (ι r, i)) = 0) (hV : ∀ r, syn (fun i => V (ι r, i)) = 0) :
    (epre ι).back 0 (some (k, U, V)) =
      some (k, tr ι Finset.univ.toList U, tr ι Finset.univ.toList V) := by
  unfold Pre.back
  exact (sback_flatMap _ _ _ _ _ _ _ (eblock ι) _).trans
    (foldr_back_eblock hι k U V hU hV _ (Finset.nodup_toList _))

/-- **The Pauli frame of the prefix is confined to the blocks with a fault.** -/
theorem epre_frame [Fintype R] [DecidableEq R] [DecidableEq B] {ι : R → B}
    (hι : Function.Injective ι) (Fp : R × Fin 18 → Fault)
    (z : B × Fin 7) (hz : ∀ r, z.1 = ι r → ∀ k, Fp (r, k) = 0) :
    (frun (epre ι).basis (fun _ => false) (fun _ => false) Fp (epre ι).prog 0).1.v z = false ∧
      (frun (epre ι).basis (fun _ => false) (fun _ => false) Fp (epre ι).prog 0).2.v z =
        false := by
  refine frun_zero (epre ι).noMeas {z | ∀ r, z.1 = ι r → ∀ k, Fp (r, k) = 0} _ Fp ?_ 0
    (fun _ _ => ⟨rfl, rfl⟩) z hz
  intro y hy
  obtain ⟨r, -, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨x, -, rfl⟩ := mem_eblock hy
  by_cases hr : ∀ k, Fp (r, k) = 0
  · refine Or.inr ⟨fun z' hz' r' hr' => ?_, hr x.1⟩
    rw [supp_mapOp7 _ _ hz'] at hr'
    rw [hι hr'] at hr
    exact hr
  · exact Or.inl fun z' hz' hm => hr (hm r (supp_mapOp7 _ _ hz'))

end Epre

/-! ### The ideal simulation on an injected input -/

section SimInj

variable {Out : Type} {R : Type} [Fintype R] [DecidableEq R] (C : STower.Circuit Out)

/-- The data block of `FT(C)` of a qubit of `C`. -/
abbrev dB (q : C.Q) : BN C.Q C.L (Lnk C.prog) := Sum.inl q

/-- **The injection prefix of `FT(C)`** for the register `ι`: the encoder of every register qubit
on the data block of `ι r`, its input on the qubit `2` of the block. -/
noncomputable abbrev injPre (ι : R → C.Q) : Pre (sft C).Q := epre fun r => dB C (ι r)

/-- The input qubit of the injection prefix of the register qubit `r`. -/
abbrev injQ (ι : R → C.Q) (r : R) : (sft C).Q := (dB C (ι r), 2)

variable {C}

omit [Fintype R] [DecidableEq R] in
theorem injQ_injective {ι : R → C.Q} (hι : Function.Injective ι) :
    Function.Injective (injQ C ι) := fun _ _ h =>
  hι (Sum.inl_injective (congrArg Prod.fst h))

omit [Fintype R] [DecidableEq R] in
theorem dB_injective {ι : R → C.Q} (hι : Function.Injective ι) :
    Function.Injective fun r => dB C (ι r) := fun _ _ h => hι (Sum.inl_injective h)

/-- **The injected input simulates the input** (Section 13.2, the injection of a state into the
code): the register `σ` on the input qubits of the injection prefix, run through the ideal
prefix, simulates for `FT(C)` the register `σ` on the qubits `ι` of `C`, if every location of `C`
acts on qubits of `ι` or prepared earlier. -/
theorem trace_injPre {ι : R → C.Q} (hι : Function.Injective ι)
    (σ : Matrix (R → F2) (R → F2) ℂ) (W : PW C.Q) (X : PW (sft C).Q)
    (L1 : LiftO (P := C.prog) W X) (Z1 : ZeroP (Set.range ι) W)
    (Z2 : ∀ y, X = some y → ∀ q, q ∉ Set.range ι →
      pU y (Sum.inl q) = 0 ∧ pV y (Sum.inl q) = 0) :
    trace (embed (injQ C ι) σ * pmatO ((injPre C ι).back 0 X)) =
      trace (embed ι σ * pmatO W) := by
  rcases W with _ | w <;> rcases X with _ | x
  · simp [Pre.back, sback_none, pmatO]
  · exact L1.elim
  · exact L1.elim
  · obtain ⟨h1, -, hblk, hanc⟩ := (L1 : Lift4 w x)
    have hU : ∀ r, syn (fun i => x.2.1 (dB C (ι r), i)) = 0 := fun r => (hblk (ι r)).1
    have hV : ∀ r, syn (fun i => x.2.2 (dB C (ι r), i)) = 0 := fun r => (hblk (ι r)).2.2.1
    have hb : (injPre C ι).back 0 (some x) = _ := epre_back (dB_injective hι) x.1 x.2.1 x.2.2 hU hV
    have hoff : ∀ (Y : (sft C).Q → Bool), (∀ q, q ∉ Set.range ι → ∀ i, Y (dB C q, i) = false) →
        (∀ b i, Y (Sum.inr b, i) = false) → ∀ z ∉ Set.range (injQ C ι),
          tr (fun r => dB C (ι r)) Finset.univ.toList Y z = false := by
      intro Y hY hA z hz
      obtain ⟨b, i⟩ := z
      unfold tr
      split_ifs with h1 h2
      · obtain ⟨r, -, hr⟩ := List.mem_map.mp h1
        exact absurd ⟨r, Prod.ext hr h2.symm⟩ hz
      · rfl
      · rcases b with q | b
        · refine hY q (fun ⟨r, hr⟩ => h1 ?_) i
          exact List.mem_map.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), by rw [hr]⟩
        · exact hA b i
    have hzU : ∀ q, q ∉ Set.range ι → ∀ i, x.2.1 (dB C q, i) = false := fun q hq i =>
      congrFun (Z2 x rfl q hq).1 i
    have htr : ∀ (Y : (sft C).Q → Bool) r,
        tr (fun r => dB C (ι r)) Finset.univ.toList Y (injQ C ι r) =
          par fun i => Y (dB C (ι r), i) := by
      intro Y r
      simp [tr]
    rw [hb]
    refine (trace_embed_pmat4 (injQ_injective hι) σ
      (x.1, tr (fun r => dB C (ι r)) Finset.univ.toList x.2.1,
        tr (fun r => dB C (ι r)) Finset.univ.toList x.2.2)
      (hoff _ hzU fun b i => (hanc b i).1)).trans
      (Eq.trans ?_ (trace_embed_pmat4 hι σ w fun z hz => (Z1 w rfl z hz).1).symm)
    have e : ((x.1, tr (fun r => dB C (ι r)) Finset.univ.toList x.2.1 ∘ injQ C ι,
        tr (fun r => dB C (ι r)) Finset.univ.toList x.2.2 ∘ injQ C ι) : PV R) =
        (w.1, w.2.1 ∘ ι, w.2.2 ∘ ι) :=
      Prod.ext h1 (Prod.ext (funext fun r => (htr _ r).trans (hblk (ι r)).2.1)
        (funext fun r => (htr _ r).trans (hblk (ι r)).2.2.2))
    exact congrArg (fun v => trace (σ * pmat4 v)) e

/-- **The injected input simulates the input** (Section 13.2, the injection of a state into the
code): the register `σ` on the input qubits of the injection prefix, run through the ideal
prefix, simulates for `FT(C)` the register `σ` on the qubits `ι` of `C`, if every location of `C`
acts on qubits of `ι` or prepared earlier. -/
theorem simIn_inj {ι : R → C.Q} (hι : Function.Injective ι)
    (hS : PrepFirstS (Set.range ι) C.prog) (σ : Matrix (R → F2) (R → F2) ℂ) :
    SimIn C ((injPre C ι).out (embed (injQ C ι) σ)) (embed ι σ) := by
  intro c hc
  obtain ⟨L1, Z1, Z2⟩ := lift_suffixS C.nodup C.basis C.had C.ph C.dg c hc C.prog []
    (Set.range ι) rfl hS
  rw [Pre.trace_out]
  exact trace_injPre hι σ _ _ L1 Z1 Z2

end SimInj

/-! ### The first location on a data block of `FT(C)` -/

section FirstFT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The locations of the block of `x` act on the data blocks of its qubits and on ancillas.** -/
theorem supp_blockProg (x : L × Op Q) {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x)
    {z : FQ P} (hz : z ∈ y.2.supp) :
    (∃ q ∈ x.2.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ b i, z = (Sum.inr b, i) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rcases QLocal.supp_gadOp x.1 x.2 g hz with h | ⟨c, i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, i, h⟩
  · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
    by_cases hl : BitTower.IsLink (skel P) (x.1, q)
    · rw [dite_eq_left hl] at hy
      rcases List.mem_append.mp hy with hy | hy <;>
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        rcases QLocal.supp_ecOp _ _ _ g hz with ⟨i, h⟩ | ⟨c, i, h⟩
        · exact Or.inl ⟨q, hq, i, h⟩
        · exact Or.inr ⟨_, i, h⟩
    · rw [dite_eq_right hl] at hy
      exact absurd hy List.not_mem_nil

theorem notMem_supp_gadOp_wait (l : L) (q : Q) (i : Fin 7) {g : HLoc}
    (hg : g ≠ Sum.inr (false, i)) :
    ((Sum.inl q, i) : FQ P) ∉ (gadOp (Lk := Lnk P) l (.wait q) g).supp := by
  rcases g with p | ⟨_ | _, j⟩
  · simp [gadOp, Op.supp, idle, gb]
  · have hj : j ≠ i := fun h => hg (by rw [h])
    simp [gadOp, Op.supp, Ne.symm hj]
  · simp [gadOp, Op.supp, idle, gb]

/-- **The transversal wait of the first location on a qubit is the first location on its data
block** in `FT(C)`. -/
theorem firstOn_ft {l : L} {q : Q} (h : FirstOn q l P) (i : Fin 7) :
    FirstOn ((Sum.inl q, i) : FQ P) (gs P l (Sum.inr (false, i))) (ftProg P) := by
  obtain ⟨P1, P2, he, hP1⟩ := h
  obtain ⟨H1, H2, hH⟩ := List.append_of_mem (mem_hLabels (Sum.inr (false, i)))
  have hn : Sum.inr (false, i) ∉ H1 := by
    have := nodup_hLabels
    rw [hH] at this
    exact fun hm => (List.nodup_append.mp this).2.2 _ hm _ List.mem_cons_self rfl
  have hft : ftProg P = (P1.flatMap (blockProg P) ++
      H1.map fun g => (gs P l g, gadOp l (.wait q) g)) ++
      (gs P l (Sum.inr (false, i)), .wait (Sum.inl q, i)) ::
        ((H2.map fun g => (gs P l g, gadOp l (.wait q) g)) ++ ecsOf P l [q] ++
          P2.flatMap (blockProg P)) := by
    have e1 : ftProg P = (P1 ++ (l, .wait q) :: P2).flatMap (blockProg P) :=
      congrArg (fun A => A.flatMap (blockProg P)) he
    rw [e1, List.flatMap_append, List.flatMap_cons, blockProg, gProg, hH]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rfl
  refine ⟨_, _, hft, fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    intro hz
    rcases supp_blockProg x hy hz with ⟨q', hq', j, hq⟩ | ⟨b, j, hb⟩
    · have : q' = q := (Sum.inl_injective (congrArg Prod.fst hq)).symm
      exact hP1 x hx (this ▸ hq')
    · exact Sum.inl_ne_inr (congrArg Prod.fst hb)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact notMem_supp_gadOp_wait l q i fun h => hn (h ▸ hg)

end FirstFT

/-! ### Level reduction of one slice with an injection prefix -/

section Slice

variable {Out : Type} {R : Type} [Fintype R] [DecidableEq R] {C : STower.Circuit Out}

/-- The fault with the `X` part `x` and the `Z` part `z` on a wait. -/
def mkF (x z : Bool) : Fault := (((x, false), false), ((z, false), false))

theorem mkF_ff : mkF false false = 0 := rfl

variable (C) in
/-- **The faulty locations of `FT(C)` seen by the simulation of `FT(C)` with an injection
prefix**: the faulty locations of `FT(C)`, and the transversal waits of the first locations
`wl r` on the register qubits `r` whose encoder has a faulty location. -/
noncomputable def phiS (wl : R → C.L) (Φ : Finset ((R × Fin 18) ⊕ (sft C).L)) :
    Finset (sft C).L := by
  classical
  exact Finset.univ.filter fun s => Sum.inr s ∈ Φ ∨
    ∃ r, (∃ k, Sum.inl (r, k) ∈ Φ) ∧ ∃ i : Fin 7, s = gs C.prog (wl r) (Sum.inr (false, i))

theorem mem_phiS_of_inr {wl : R → C.L} {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {s : (sft C).L}
    (h : Sum.inr s ∈ Φ) : s ∈ phiS C wl Φ := by
  classical
  simp only [phiS, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl h

theorem mem_phiS_of_wait {wl : R → C.L} {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {r : R}
    {k : Fin 18} (h : Sum.inl (r, k) ∈ Φ) (i : Fin 7) :
    gs C.prog (wl r) (Sum.inr (false, i)) ∈ phiS C wl Φ := by
  classical
  unfold phiS
  convert (Finset.mem_filter (p := fun s => Sum.inr s ∈ Φ ∨ ∃ r', (∃ k', Sum.inl (r', k') ∈ Φ) ∧
      ∃ i', s = gs C.prog (wl r') (Sum.inr (false, i')))).mpr
    ⟨Finset.mem_univ _, Or.inr ⟨r, ⟨k, h⟩, i, rfl⟩⟩

variable (C) in
/-- The Pauli frame of the faults of the injection encoders. -/
noncomputable def injFr (ι : R → C.Q)
    (F : (preCat (sft C) (injPre C ι)).L → Fault) :=
  frun (injPre C ι).basis (fun _ => false) (fun _ => false) (F ∘ Sum.inl) (injPre C ι).prog 0

variable (C) in
/-- **The faults of `FT(C)` after an injection prefix**: the faults `F` of `FT(C)`, and the Pauli
frame of the faults of the encoder of every register qubit `r` on the transversal wait of the
first location `wl r` on it. -/
noncomputable def injF2 (ι : R → C.Q) (wl : R → C.L)
    (F : (preCat (sft C) (injPre C ι)).L → Fault) : (sft C).L → Fault :=
  F ∘ Sum.inr + ∑ k ∈ (Finset.univ : Finset (R × Fin 7)),
    (Pi.single (gs C.prog (wl k.1) (Sum.inr (false, k.2)))
      (mkF ((injFr C ι F).1.v (dB C (ι k.1), k.2)) ((injFr C ι F).2.v (dB C (ι k.1), k.2))) :
        (sft C).L → Fault)

theorem injFr_eq_zero {ι : R → C.Q} (hι : Function.Injective ι)
    {F : (preCat (sft C) (injPre C ι)).L → Fault} {z : (sft C).Q}
    (hz : ∀ r, z.1 = dB C (ι r) → ∀ k, F (Sum.inl (r, k)) = 0) :
    (injFr C ι F).1.v z = false ∧ (injFr C ι F).2.v z = false :=
  epre_frame (dB_injective hι) (F ∘ Sum.inl) z hz

theorem injF2_eq_zero {ι : R → C.Q} (hι : Function.Injective ι) {wl : R → C.L}
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {F : (preCat (sft C) (injPre C ι)).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) : ∀ s, s ∉ phiS C wl Φ → injF2 C ι wl F s = 0 := by
  classical
  intro s hs
  have h1 : F (Sum.inr s) = 0 := hF _ fun h => hs (mem_phiS_of_inr h)
  simp only [injF2, Pi.add_apply, Function.comp_apply, h1, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : s = gs C.prog (wl k.1) (Sum.inr (false, k.2))
  · subst hk
    refine (Pi.single_eq_same _ _).trans ?_
    have hz : ∀ k', F (Sum.inl (k.1, k')) = 0 := fun k' =>
      hF _ fun h => hs (mem_phiS_of_wait h k.2)
    have := injFr_eq_zero hι (F := F) (z := (dB C (ι k.1), k.2)) fun r hr k' => by
      rw [← dB_injective hι hr]
      exact hz k'
    simp only [this.1, this.2, mkF_ff]
  · exact Pi.single_eq_of_ne hk _

/-- **The encoder errors act as faults of `FT(C)`**: `FT(C)` after the injection prefix with the
faults `F` has the Born law of `FT(C)` with the faults `injF2 C ι wl F` on the encoded register. -/
theorem bornLawI_injF2 [DecidableEq Out] {ι : R → C.Q} (hι : Function.Injective ι) {wl : R → C.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) C.prog) (hh : ∀ r, C.had (wl r) = false)
    (hp : ∀ r, C.ph (wl r) = false) (σ : Matrix (R → F2) (R → F2) ℂ)
    (F : (preCat (sft C) (injPre C ι)).L → Fault) :
    bornLawI (preCat (sft C) (injPre C ι)) (embed (injQ C ι) σ) F =
      bornLawI (sft C) ((injPre C ι).out (embed (injQ C ι) σ)) (injF2 C ι wl F) := by
  classical
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = frun (injPre C ι).basis (fun _ => false) (fun _ => false)
      (F ∘ Sum.inl) (injPre C ι).prog 0 := ⟨injFr C ι F, rfl⟩
  let site : R × Fin 7 → (sft C).L := fun k => gs C.prog (wl k.1) (Sum.inr (false, k.2))
  let qb : R × Fin 7 → (sft C).Q := fun k => (dB C (ι k.1), k.2)
  let e : R × Fin 7 → Fault := fun k => mkF (Fr.1.v (qb k)) (Fr.2.v (qb k))
  let F2 : (sft C).L → Fault := F ∘ Sum.inr + ∑ k ∈ Finset.univ, Pi.single (site k) (e k)
  have hqb : Function.Injective qb := by
    intro k k' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (hι (Sum.inl_injective h1)) h2
  have hpair : ∀ w : PV (sft C).Q, spair Fr w = ∑ k, eterm (e k) (qb k) w := by
    intro w
    have h0 : spair Fr w = ∑ z, (Fr.1.v z * w.2.2 z + Fr.2.v z * w.2.1 z) := by
      rw [spair, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    rw [h0]
    refine (Fintype.sum_of_injective qb hqb _ _ (fun z hz => ?_) fun k => ?_).symm
    · have := injFr_eq_zero hι (F := F) (z := z) fun r hr =>
        absurd ⟨(r, z.2), Prod.ext hr.symm rfl⟩ hz
      rw [hFr, ← injFr, this.1, this.2]
      rfl
    · simp only [eterm, e, mkF]
      ring
  have hhad : ∀ k, (sft C).had (site k) = false := fun k => by
    change isHAt C.prog C.had (wl k.1) = false
    simp [isHAt, hh]
  have hph : ∀ k, (sft C).ph (site k) = false := fun k => by
    change isHAt C.prog C.ph (wl k.1) = false
    simp [isHAt, hp]
  have hheis : ∀ c, (sft C).heis F2 c = ((sft C).heis (F ∘ Sum.inr) c).map
      fun w => (w.1 + sgn4 (∑ k, eterm (e k) (qb k) w), w.2) := fun c =>
    sback_addWaits (sft C).nodup site qb (fun k => firstOn_ft (hwl k.1) k.2) _ _ _ _ c hhad
      hph _ e Finset.univ _
  have hF2 : injF2 C ι wl F = F2 := by rw [injF2, injFr, ← hFr]
  rw [hF2]
  refine bornLawI_preCat _ _ _ F _ F2 fun c => ?_
  congr 1
  rw [hheis c]
  rcases (sft C).heis (F ∘ Sum.inr) c with _ | w
  · simp [Pre.back, sback_none, pmatO]
  · rw [Pre.back_frame, ← hFr, Pre.back, ← sback_addPh, ← Pre.back, ← Pre.trace_out, hpair]
    simp only [addPh, Option.map_some]

/-- **Level reduction of a slice with an injection prefix** (Section 13.2 with Lemma 14.5 and
Theorem 14.6): run on the register `σ` at the input qubits of the encoders, `FT(C)` preceded by
the injection prefix, with Pauli faults `F` confined to `Φ`, has the Born-rule outcome
distribution of `C` on the register `σ` at the qubits `ι`, with Pauli faults confined to the bad
locations of `phiS C wl Φ`: the faults of an encoder act on its block as a Pauli error, moved
to the transversal wait of the first location `wl r` on its qubit. -/
theorem bornLawI_inj [DecidableEq Out] {ι : R → C.Q} (hι : Function.Injective ι)
    (hS : PrepFirstS (Set.range ι) C.prog) {wl : R → C.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) C.prog) (hh : ∀ r, C.had (wl r) = false)
    (hp : ∀ r, C.ph (wl r) = false) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {F : (preCat (sft C) (injPre C ι)).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup (phiS C wl Φ) → G l = 0) ∧
      bornLawI C (embed ι σ) G =
        bornLawI (preCat (sft C) (injPre C ι)) (embed (injQ C ι) σ) F := by
  obtain ⟨G, hG, hl⟩ := bornLawI_sft_of (simIn_inj hι hS σ)
    ((injPre C ι).isDensity_out (isDensity_embed (injQ_injective hι) hσ))
    (isDensity_embed hι hσ) (injF2_eq_zero hι hF)
  exact ⟨G, hG, hl.trans (bornLawI_injF2 hι hwl hh hp σ F).symm⟩

end Slice

end MInj
