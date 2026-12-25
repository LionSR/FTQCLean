/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Threshold
import FTQCLean.FT.Tower.CSSInputBorn

/-!
# The `[[25, 1, 5]]` tower on encoded input states, with the Born rule

`FTQCLean.FT.Tower.BaconShor5Threshold` proves Lemma 14.5 for the `[[25, 1, 5]]` Bacon–Shor
simulation `FT(C)` (`BS5Tower.ft`) in the two-bit sampling model of CSS circuits, from the all-zero
initial point. This file proves it in the **Born rule, on every input density matrix** of `C`,
encoded into the code by a noiseless isometry: the inputs may be magic states (`|A⟩ = T|+⟩`) or
other non-stabilizer states (`|Y⟩ = S|+⟩`).

## The encoding

A basis word `X` of the qubits of `FT(C)` is *valid with logical value `x`* (`BS5Tower.ValidX`)
when its ancillas are `0` and the line parities (orientation `o`) of every data block `q` are all
`x q`. The encoder `BS5Tower.encW` maps `|x⟩` to the uniform superposition of the valid words of
logical value `x` (a gauge-fixed Bacon–Shor codeword, the ancillas in `|0⟩`); it is an isometry
(`BS5Tower.encW_isometry`), and `BS5Tower.encode ρ = W ρ Wᴴ` is a density matrix when `ρ` is
(`BS5Tower.isDensity_encode`).

The encoder is stated for any type `D` of ancillas, `(Q × Pos) ⊕ D` (`D = Lnk P × Chk` for
`FT(C)`, `D = Q` for the compact `FT(C)` of `FTQCLean.FT.Tower.BaconShor5Line`).

## The argument

* `BS5Tower.encW_ppo`: the encoder maps the phase-point operator `A(x, z)` to the uniform mixture
  of the phase-point operators `A(X, Z)` with `X` valid of logical value `x` and `Z` a word whose
  line parities in the opposite orientation are all `z q` (`BS5Tower.Zof`, any ancilla bits).
  This is a character-sum computation, block by block.
* `BS5Tower.sim_picE`: Lemma 14.5 of `BS5Tower` (one picture) from every such initial point: the
  run of `FT(C)` from `(X, Z)`, decoded, is the run of `C` from `(x, z)` with the faults at the bad
  locations and a coupled tape. The faults and the shift of the tape do not depend on the initial
  point. The invariant of `BS5Tower` holds at an encoded initial point, and the frame
  decomposition (`BS5Tower.track_add`) applies to the ideal run from it.
* `BS5Tower.bornLawI_ft` (**Lemma 14.5 and Theorem 14.6 on any input, Born rule**): with Pauli
  faults confined to `Φ`, the Born-rule outcome distribution of `FT(C)` on the encoded input is
  that of `C` on the input with faults confined to the bad locations of `Φ`. By
  `CSSInput.recDistI_eq` both are combinations of sampling laws from phase points.

## Restrictions

* CSS circuits (preparations, `CNOT`, waits, `Z`/`X` measurements) with Pauli faults; the input
  is noiseless and encoded by `encW`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Theorem 14.6, Section 13.2 (magic states as inputs), Section 15.2.2 (a distance-5
code), Section 18.3 (Bacon–Shor codes).
-/

open Finset Matrix

open scoped ComplexOrder

set_option synthInstance.maxSize 1024

namespace BS5Tower

open CSSTower PhaseTower CSSInput

/-! ### Lemma 14.5 from an encoded initial point -/

section Pic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

/-- The data block `q` of a word of the qubits of `FT(C)`. -/
def blkW {D : Type} (X : (Q × Pos) ⊕ D → Bool) (q : Q) : Pos → Bool := fun p => X (.inl (q, p))

/-- **An encoded initial point in one picture** (orientation `o`): the line parities of every
data block `q` are all `s q`. -/
def EncP {D : Type} (o : Bool) (s : Q → Bool) (X : (Q × Pos) ⊕ D → Bool) : Prop :=
  ∀ q, lp o (blkW X q) = cst5 (s q)

theorem inv_initE (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) (Φ : Finset (Site P))
    (F : Site P → PF) {s : Q → Bool} {X : BQ P → Bool} (hX : EncP o s X) :
    Inv hP β o Φ F P ⟨s, 0⟩ ⟨X, 0⟩ ⟨0, 0⟩ := by
  refine ⟨fun _ _ => rfl, fun q j _ _ => ?_⟩
  have h0 : cw o (⟨X, 0⟩ : PSt (BQ P) (Site P)) (⟨0, 0⟩ : Tr5 Q L) q +
      cst5 ((⟨s, 0⟩ : PSt Q L).v q) = 0 := by
    unfold cw
    have : lp o (bw (⟨X, 0⟩ : PSt (BQ P) (Site P)) q) = cst5 (s q) := hX q
    rw [this]
    funext k
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    cases cst5 (s q) k <;> rfl
  rw [h0, wt_zero]
  exact Nat.zero_le _

/-- **Lemma 14.5 along the circuit from an encoded initial point** (X picture, `t = 2`). -/
theorem exists_runE (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    {Φ : Finset (Site P)} {F : Site P → PF} (ω : Site P → Bool) (hF : ∀ s, s ∉ Φ → F s = 0)
    {s : Q → Bool} {X : BQ P → Bool} (hX : EncP o s X) :
    ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      (∀ l, β l = false → (run β P G τ ⟨s, 0⟩).r l =
        (track P β o (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r).reg l) ∧
      (Φ = ∅ → (∀ x ∈ P, τ x.1 = phT P o ω x.1) ∧
        AllV (fun C x => ValidBlock β o x (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r C)
          (trStep P β o (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r) P ⟨0, 0⟩) := by
  set r' := (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r
  exact exists_run_gen hP β (blockProg P) (ftBasis P β o) F ω r' (Inv hP β o Φ F)
    (trStep P β o r') (badS hP Φ) (phT P o ω) (fun C x => ValidBlock β o x r' C) (Φ = ∅)
    (fun sC tr => ∀ l, β l = false → sC.r l = tr.reg l)
    (fun hpre hinv hrB => inv_step hF hpre hinv hrB)
    (fun _ _ _ hinv => hinv.1) (fun x y _ _ hne s hs => blk_disj x y hne s hs) P [] rfl
    ⟨s, 0⟩ ⟨X, 0⟩ ⟨0, 0⟩ (inv_initE hP β o Φ F hX) (fun _ => rfl)

omit [Fintype L] in
/-- **The frame decomposition in one picture**: if the faults `G` with the tape `τ` simulate the X
picture of `FT(C)` with the faults `F` from the zero point on the zero tape, then from every
encoded point `X` of `s` and on every tape `ω` the decoded record of `FT(C)` is the record of `C`
from `s` with the faults `G` and the tape `phHom ω + τ`. -/
theorem pic_of_run [Finite L] (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    {F : Site P → PF} {G : L → PF} {τ0 : L → Bool}
    (hrun0 : ∀ l, β l = false → (run β P G τ0 0).r l =
      (track P β o (run (ftBasis P β o) (ftProg P) F 0 0).r).reg l)
    {s : Q → Bool} {X : BQ P → Bool} (hX : EncP o s X) (ω : Site P → Bool) (l : L)
    (hl : β l = false) :
    (track P β o (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r).reg l =
      (run β P G (phHom P o ω + τ0) ⟨s, 0⟩).r l := by
  have := Fintype.ofFinite L
  obtain ⟨G0, τ1, hG0, hrun1, hid⟩ := exists_runE hP β o (Φ := ∅) (F := 0) ω
    (fun _ _ => rfl) hX
  have hGz : ∀ l, G0 l = 0 := fun l => hG0 l (by rw [badS_empty]; exact Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid rfl
  have hsplit : (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r =
      (run (ftBasis P β o) (ftProg P) F 0 0).r +
        (run (ftBasis P β o) (ftProg P) 0 ω ⟨X, 0⟩).r := by
    have e : (0 : PSt (BQ P) (Site P)) + ⟨X, 0⟩ = ⟨X, 0⟩ := by ext x <;> simp
    have := run_add (ftBasis P β o) (ftProg P) F 0 0 ω (0 : PSt (BQ P) (Site P)) ⟨X, 0⟩
    rw [add_zero, zero_add, e] at this
    rw [this]
    rfl
  rw [hsplit, track_add _ _ hval, Pi.add_apply]
  have e0 : (track P β o (run (ftBasis P β o) (ftProg P) F 0 0).r).reg l =
      (run β P G τ0 0).r l := (hrun0 l hl).symm
  have e1 : (track P β o (run (ftBasis P β o) (ftProg P) 0 ω ⟨X, 0⟩).r).reg l =
      (run β P 0 (phHom P o ω) ⟨s, 0⟩).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (β := β) (β' := β) (P := P) (F := G0) (F' := 0) (ω := τ1) (ω' := phHom P o ω)
        (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) _))
  rw [e0, e1]
  have e : (0 : PSt Q L) + ⟨s, 0⟩ = ⟨s, 0⟩ := by ext x <;> simp
  have := run_add β P G 0 τ0 (phHom P o ω) (0 : PSt Q L) ⟨s, 0⟩
  rw [add_zero, e] at this
  rw [add_comm (phHom P o ω), this]
  rfl

/-- **Lemma 14.5 and the frame decomposition in one picture, from every encoded initial point**:
the decoded record of `FT(C)` from `X` (X picture), for the faults `F` confined to `Φ` and every
tape `ω`, is the record of `C` from `s` with faults `G` at the bad locations and the tape
`phHom ω + h`, where `G` and `h` depend on the faults only. -/
theorem sim_picE (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) {Φ : Finset (Site P)}
    {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      ∀ (s : Q → Bool) (X : BQ P → Bool), EncP o s X → ∀ (ω : Site P → Bool) (l : L),
        β l = false →
        (track P β o (run (ftBasis P β o) (ftProg P) F ω ⟨X, 0⟩).r).reg l =
          (run β P G (phHom P o ω + h) ⟨s, 0⟩).r l := by
  obtain ⟨G, τ0, hG, hrun0, -⟩ := exists_run hP β o 0 hF
  exact ⟨G, τ0, hG, fun _ _ => pic_of_run hP β o hrun0⟩

end Pic

section Circ

variable {Out : Type}

/-- **Lemma 14.5 on the two pictures gives Lemma 14.5 on the outcomes**: if the faults `Gx`, `Gz`
of `C` with the tape shifts `hx`, `hz` simulate the X and Z pictures of `FT(C)`, the outcome of
`FT(C)` run from an encoded point is that of `C` run from the point with the faults `(Gx, Gz)`. -/
theorem readout_of_pictures (o : Bool) (C : Circuit Out) {F : (ft o C).L → Fault}
    {Gx Gz : C.L → PF} {hx hz : C.L → Bool}
    (ex : ∀ (s : C.Q → Bool) (X : BQ C.prog → Bool), EncP o s X →
      ∀ (ω : Site C.prog → Bool) (l : C.L), C.basis l = false →
        (track C.prog C.basis o (run (ftBasis C.prog C.basis o) (ftProg C.prog)
          (fun s => (F s).1) ω ⟨X, 0⟩).r).reg l =
        (run C.basis C.prog Gx (phHom C.prog o ω + hx) ⟨s, 0⟩).r l)
    (ez : ∀ (s : C.Q → Bool) (X : BQ C.prog → Bool), EncP (!o) s X →
      ∀ (ω : Site C.prog → Bool) (l : C.L), (!C.basis l) = false →
        (track C.prog (fun l => !C.basis l) (!o) (run (ftBasis C.prog (fun l => !C.basis l) (!o))
          (ftProg C.prog) (fun s => (F s).2) ω ⟨X, 0⟩).r).reg l =
        (run (fun l => !C.basis l) C.prog Gz (phHom C.prog (!o) ω + hz) ⟨s, 0⟩).r l)
    {x z : C.Q → Bool} {X Z : BQ C.prog → Bool} (hX : EncP o x X) (hZ : EncP (!o) z Z)
    (ω : (ft o C).L → Bool) :
    (ft o C).readout (grecord (ft o C) X Z F ω) =
      C.readout (grecord C x z (fun l => (Gx l, Gz l)) (piHom C.prog C.basis o ω +
        fun l => if C.basis l then hx l else hz l)) := by
  have hdual : (fun s => !(ft o C).basis s) = ftBasis C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftBasis_dual C.prog C.basis o s).symm
  have tz : track C.prog (fun l => !C.basis l) (!o) (grecord (ft o C) X Z F ω) =
      track C.prog (fun l => !C.basis l) (!o) (run (ftBasis C.prog (fun l => !C.basis l) (!o))
        (ftProg C.prog) (fun s => (F s).2) ω ⟨Z, 0⟩).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = true := by
      rw [ftBasis_dual] at hs
      have h2 : ftBasis C.prog C.basis o s = true := by simpa using hs
      exact h2
    simp only [grecord, grec, grun, hb, ↓reduceIte, hdual]
    rfl
  have tx : track C.prog C.basis o (grecord (ft o C) X Z F ω) = track C.prog C.basis o
      (run (ftBasis C.prog C.basis o) (ftProg C.prog) (fun s => (F s).1) ω ⟨X, 0⟩).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = false := hs
    simp only [grecord, grec, grun, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [ft_readout, tz, tx]
  congr 1
  funext l
  simp only [grecord, grec, grun]
  split_ifs with hb
  · rw [ez z Z hZ ω l (by simp [hb])]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) _
    have : C.basis x.1 = false := by simpa using hx'
    simp [piHom, this]
  · rw [ex x X hX ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) _
    simp [piHom, hx']

/-- **Lemma 14.5 for CSS circuits and a distance-5 code from every encoded initial point** (both
pictures, with the frame decomposition): for every fault path `Φ` of `FT(C)` and Pauli faults `F`
confined to it, there are Pauli faults `G` of `C` confined to the bad locations and a tape shift
`h` such that for every point `(x, z)` of `C`, every point `(X, Z)` of `FT(C)` encoding it and
every tape `ω` of `FT(C)`, the outcome of `FT(C)` run from `(X, Z)` is the outcome of `C` run
from `(x, z)` with the faults `G` and the tape `piHom ω + h`. -/
theorem exists_simE (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ (x z : C.Q → Bool) (X Z : BQ C.prog → Bool), EncP o x X → EncP (!o) z Z →
        ∀ ω, (ft o C).readout (grecord (ft o C) X Z F ω) =
          C.readout (grecord C x z G (piHom C.prog C.basis o ω + h)) := by
  obtain ⟨Gx, hx, cx, ex⟩ := sim_picE C.nodup C.basis o (Φ := Φ) (F := fun s => (F s).1)
    fun s hs => by rw [hF s hs]; rfl
  obtain ⟨Gz, hz, cz, ez⟩ := sim_picE C.nodup (fun l => !C.basis l) (!o) (Φ := Φ)
    (F := fun s => (F s).2) fun s hs => by rw [hF s hs]; rfl
  exact ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l,
    fun _ _ _ _ hX hZ => readout_of_pictures o C ex ez hX hZ⟩

end Circ

/-! ### The encoder -/

section Enc

variable {Q : Type} [Fintype Q] [DecidableEq Q] (D : Type) [Fintype D] [DecidableEq D] (o : Bool)

/-- **A valid word of logical value `x`**: its ancillas are `0` and the line parities of every
data block `q` are all `x q`. -/
def ValidX (x : Q → Bool) (X : ((Q × Pos) ⊕ D) → Bool) : Prop :=
  (∀ a, X (.inr a) = false) ∧ EncP o x X

instance (x : Q → Bool) : DecidablePred (ValidX D o x) := fun X => by
  unfold ValidX EncP; infer_instance

/-- The valid words of logical value `x`. -/
def VX (x : Q → Bool) : Finset (((Q × Pos) ⊕ D) → Bool) := univ.filter (ValidX D o x)

/-- A valid word of logical value `x`: the first position of every line of block `q` is
`x q`. -/
def ex (x : Q → Bool) : ((Q × Pos) ⊕ D) → Bool
  | .inl (q, p) => x q && decide (placeOf o p = 0)
  | .inr _ => false

theorem bool_add_self (b : Bool) : b + b = false := by cases b <;> rfl

theorem sum_line_single (b : Bool) : ∑ m : Fin 5, (b && decide (m = 0)) = b := by
  cases b <;> decide

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem lp_ex (x : Q → Bool) (q : Q) : lp o (blkW (ex D o x) q) = cst5 (x q) := by
  funext k
  simp only [lp, blkW, ex, placeOf_cell, cst5]
  exact sum_line_single (x q)

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem lp_blkW_add (X Y : ((Q × Pos) ⊕ D) → Bool) (q : Q) :
    lp o (blkW (X + Y) q) = lp o (blkW X q) + lp o (blkW Y q) := lp_add o _ _

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem validX_iff_add (x : Q → Bool) (X : ((Q × Pos) ⊕ D) → Bool) :
    ValidX D o x X ↔ ValidX D o 0 (X + ex D o x) := by
  unfold ValidX EncP
  refine and_congr (forall_congr' fun a => by simp [ex]) (forall_congr' fun q => ?_)
  rw [lp_blkW_add, lp_ex]
  constructor
  · intro h
    rw [h, ← cst5_add]
    cases x q <;> rfl
  · intro h
    have h' := congrArg (· + cst5 (x q)) h
    simp only [add_assoc, add_self5, add_zero] at h'
    rw [h']
    funext k
    simp [cst5]

theorem card_VX (x : Q → Bool) : #(VX D o x) = #(VX D o (0 : Q → Bool)) := by
  refine Finset.card_bij (fun X _ => X + ex D o x) (fun X hX => ?_) (fun X _ Y _ h => ?_)
    (fun Y hY => ⟨Y + ex D o x, ?_, ?_⟩)
  · simp only [VX, mem_filter, mem_univ, true_and] at hX ⊢
    exact (validX_iff_add D o x X).mp hX
  · simpa using h
  · simp only [VX, mem_filter, mem_univ, true_and] at hY ⊢
    rw [validX_iff_add, add_assoc, show ex D o x + ex D o x = 0 by funext i; exact bool_add_self _]
    simpa using hY
  · rw [add_assoc, show ex D o x + ex D o x = 0 by funext i; exact bool_add_self _, add_zero]

theorem zero_mem_VX : (0 : ((Q × Pos) ⊕ D) → Bool) ∈ VX D o 0 := by
  simp only [VX, mem_filter, mem_univ, true_and, ValidX, EncP]
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [show blkW (0 : ((Q × Pos) ⊕ D) → Bool) q = 0 from rfl, lp_zero]
  rfl

theorem card_VX_pos : 0 < #(VX D o (0 : Q → Bool)) := Finset.card_pos.mpr ⟨0, zero_mem_VX D o⟩

/-- The logical value of a word: the parity of the first line of every block. -/
def lg (X : ((Q × Pos) ⊕ D) → Bool) (q : Q) : Bool := lp o (blkW X q) 0

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem validX_iff (x : Q → Bool) (X : ((Q × Pos) ⊕ D) → Bool) :
    ValidX D o x X ↔ ValidX D o (lg D o X) X ∧ x = lg D o X := by
  constructor
  · intro h
    have hx : x = lg D o X := funext fun q => by
      simp only [lg]
      rw [h.2 q]
      rfl
    exact ⟨hx ▸ h, hx⟩
  · rintro ⟨h, rfl⟩
    exact h

/-- The `Z` part of an encoded point: block `q` has the bit `c q k` on the line `k` of
orientation `o`, the ancillas the bits `a`. -/
def Zof (c : Q → Fin 5 → Bool) (a : D → Bool) : ((Q × Pos) ⊕ D) → Bool
  | .inl (q, p) => c q (lineOf o p)
  | .inr k => a k

/-- The line bits of the `Z` part of a point encoding `z`: of parity `z q` on block `q`. -/
def CZ (z : Q → Bool) : Finset (Q → Fin 5 → Bool) :=
  univ.filter fun c => ∀ q, ∑ k, c q k = z q

theorem lineOf_cell_not (o : Bool) (k m : Fin 5) : lineOf o (cell (!o) k m) = m := by
  cases o <;> rfl

omit [DecidableEq D] [Fintype D] in
theorem encP_Zof {z : Q → Bool} {c : Q → Fin 5 → Bool} (hc : c ∈ CZ z)
    (a : D → Bool) : EncP (!o) z (Zof D o c a) := by
  intro q
  simp only [CZ, mem_filter, mem_univ, true_and] at hc
  funext k
  simp only [lp, blkW, Zof, lineOf_cell_not, cst5]
  exact hc q

/-- The `F2` parities of the lines of a block of an `F2` vector. -/
def ell (w : ((Q × Pos) ⊕ D) → F2) (q : Q) (k : Fin 5) : F2 := ∑ m, w (.inl (q, cell o k m))

theorem sum_pos_lines {M : Type} [AddCommMonoid M] (g : Pos → M) :
    ∑ p, g p = ∑ k, ∑ m, g (cell o k m) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ⟨fun p => (lineOf o p, placeOf o p), fun km => cell o km.1 km.2,
    fun p => cell_lineOf o p, fun km => by simp [lineOf_cell, placeOf_cell]⟩ _ _
    fun p => by simp [cell_lineOf])

omit [DecidableEq D] [DecidableEq Q] in
theorem dot_Zof (c : Q → Fin 5 → Bool) (a : D → Bool) (w : ((Q × Pos) ⊕ D) → F2) :
    toF (Zof D o c a) ⬝ᵥ w = (∑ q, ∑ k, bf (c q k) * ell D o w q k) +
      toF a ⬝ᵥ fun k => w (.inr k) := by
  simp only [dotProduct, Fintype.sum_sum_type, toF_apply, Zof, ell]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sum_pos_lines o]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lineOf_cell]

/-- **The character sum over the line bits** of the encoded `Z` parts. -/
theorem sum_CZ_sg (z : Q → Bool) (ℓ : Q → Fin 5 → F2) :
    ∑ c ∈ CZ z, sg (∑ q, ∑ k, bf (c q k) * ℓ q k) =
      if ∀ q k, ℓ q k = ℓ q 0 then (#(CZ z) : ℂ) * sg (∑ q, bf (z q) * ℓ q 0) else 0 := by
  split_ifs with hℓ
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [CZ, mem_filter, mem_univ, true_and] at hc
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hℓ q]
    rw [← Finset.sum_mul, ← bf_sum, hc q]
  · push Not at hℓ
    obtain ⟨q0, k1, hk1⟩ := hℓ
    have hk10 : k1 ≠ 0 := fun h => hk1 (h ▸ rfl)
    set δ : Q → Fin 5 → Bool := fun q => if q = q0 then Pi.single 0 true + Pi.single k1 true
      else 0
    have hδ : ∀ q, ∑ k, δ q k = false := by
      intro q
      simp only [δ]
      split_ifs
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
        rfl
      · simp only [Pi.zero_apply, Finset.sum_const_zero]
        rfl
    have hδδ : δ + δ = 0 := funext fun q => funext fun k => bool_add_self _
    have hmem : ∀ c, c ∈ CZ z ↔ c + δ ∈ CZ z := by
      intro c
      simp only [CZ, mem_filter, mem_univ, true_and, Pi.add_apply, Finset.sum_add_distrib, hδ]
      simp
    have hflip : ∀ c, sg (∑ q, ∑ k, bf ((c + δ) q k) * ℓ q k) =
        -sg (∑ q, ∑ k, bf (c q k) * ℓ q k) := by
      intro c
      have e : (∑ q, ∑ k, bf ((c + δ) q k) * ℓ q k) =
          (∑ q, ∑ k, bf (c q k) * ℓ q k) + (ℓ q0 0 + ℓ q0 k1) := by
        simp only [Pi.add_apply, bf_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single q0 (fun q _ hq => by simp [δ, hq]) (by simp)]
        simp only [δ, ↓reduceIte, Pi.add_apply, bf_add, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single (0 : Fin 5) (fun k _ hk => by simp [hk]) (by simp),
          Finset.sum_eq_single k1 (fun k _ hk => by simp [hk]) (by simp)]
        simp
      have h1 : ℓ q0 0 + ℓ q0 k1 = 1 := by
        rcases F2.eq_zero_or_eq_one (ℓ q0 0) with h | h <;>
          rcases F2.eq_zero_or_eq_one (ℓ q0 k1) with h' | h' <;> simp_all
      rw [e, h1, sg_add, sg_one, mul_neg_one]
    have hs : ∑ c ∈ CZ z, sg (∑ q, ∑ k, bf (c q k) * ℓ q k) =
        ∑ c ∈ CZ z, sg (∑ q, ∑ k, bf ((c + δ) q k) * ℓ q k) := by
      refine Finset.sum_nbij' (· + δ) (· + δ) (fun c hc => (hmem c).mp hc)
        (fun c hc => (hmem c).mp hc)
        (fun c _ => by rw [add_assoc, hδδ, add_zero])
        (fun c _ => by rw [add_assoc, hδδ, add_zero]) ?_
      intro c _
      rw [add_assoc, hδδ, add_zero]
    simp only [hflip, Finset.sum_neg_distrib] at hs
    have h2 : (2 : ℂ) * ∑ c ∈ CZ z, sg (∑ q, ∑ k, bf (c q k) * ℓ q k) = 0 := by
      linear_combination hs
    simpa using h2

/-- **The character sum over the `Z` parts** of the points encoding `z`. -/
theorem sum_Zof_sg (z : Q → Bool) (w : ((Q × Pos) ⊕ D) → F2) :
    ∑ c ∈ CZ z, ∑ a : D → Bool, sg (toF (Zof D o c a) ⬝ᵥ w) =
      if (∀ q k, ell D o w q k = ell D o w q 0) ∧ (fun k => w (.inr k)) = 0 then
        ((#(CZ z) * 2 ^ Fintype.card (D) : ℕ) : ℂ) *
          sg (∑ q, bf (z q) * ell D o w q 0)
      else 0 := by
  simp only [dot_Zof, sg_add]
  rw [← Finset.sum_mul_sum, sum_CZ_sg, sum_sg_dot]
  by_cases h1 : ∀ q k, ell D o w q k = ell D o w q 0
  · by_cases h2 : (fun k => w (.inr k)) = 0
    · simp only [h1, h2, implies_true, and_self, ↓reduceIte]
      push_cast
      ring
    · simp [h2]
  · simp [h1]

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
/-- The `F2` line parities of a sum of two bit vectors. -/
theorem ell_toF_add (A B : ((Q × Pos) ⊕ D) → Bool) (q : Q) (k : Fin 5) :
    ell D o (toF A + toF B) q k = bf (lp o (blkW A q) k + lp o (blkW B q) k) := by
  simp only [ell, Pi.add_apply, toF_apply, bf_add, lp, blkW, bf_sum, Finset.sum_add_distrib]

/-- The normalization of the encoder: `1 / √N`, `N` the number of valid words of a logical
value. -/
noncomputable def kap : ℝ := (Real.sqrt (#(VX D o (0 : Q → Bool)) : ℝ))⁻¹

theorem kap_sq :
    (kap (Q := Q) D o : ℂ) * (kap (Q := Q) D o : ℂ) = ((#(VX D o (0 : Q → Bool)) : ℕ) : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) < #(VX D o (0 : Q → Bool)) := by exact_mod_cast card_VX_pos D o
  rw [← Complex.ofReal_mul, kap, ← mul_inv, Real.mul_self_sqrt hpos.le]
  push_cast
  rfl

/-- **The encoder** of the `[[25, 1, 5]]` code: `|x⟩` goes to the uniform superposition of the
valid words of logical value `x` (the ancillas in `|0⟩`). -/
noncomputable def encW : Matrix (((Q × Pos) ⊕ D) → F2) (Q → F2) ℂ :=
  Matrix.of fun A u => if ValidX D o (ofF u) (ofF A) then (kap (Q := Q) D o : ℂ) else 0

theorem encW_toF (Y : ((Q × Pos) ⊕ D) → Bool) (u : Q → Bool) :
    encW D o (toF Y) (toF u) = if ValidX D o u Y then (kap (Q := Q) D o : ℂ) else 0 := by
  simp [encW, ofF_toF]

theorem sum_toF {X : Type} [Fintype X] [DecidableEq X] {M : Type} [AddCommMonoid M]
    (f : (X → F2) → M) : ∑ A, f A = ∑ Y : X → Bool, f (toF Y) :=
  (Fintype.sum_equiv (eqvF X) _ _ fun _ => rfl).symm

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem validX_unique {x x' : Q → Bool} {X : ((Q × Pos) ⊕ D) → Bool} (h : ValidX D o x X)
    (h' : ValidX D o x' X) : x = x' := by
  rw [((validX_iff D o x X).mp h).2, ((validX_iff D o x' X).mp h').2]

/-- **The encoder is an isometry.** -/
theorem encW_isometry : (encW (Q := Q) D o)ᴴ * encW (Q := Q) D o = 1 := by
  ext u v
  rw [Matrix.mul_apply, sum_toF, Matrix.one_apply]
  simp only [conjTranspose_apply]
  rw [← toF_ofF u, ← toF_ofF v]
  simp only [encW_toF]
  by_cases huv : ofF u = ofF v
  · rw [huv, ite_eq_left rfl]
    have e : ∀ Y : ((Q × Pos) ⊕ D) → Bool,
        star (if ValidX D o (ofF v) Y then (kap (Q := Q) D o : ℂ) else 0) *
        (if ValidX D o (ofF v) Y then (kap (Q := Q) D o : ℂ) else 0) =
        if Y ∈ VX D o (ofF v) then (kap (Q := Q) D o : ℂ) * (kap (Q := Q) D o : ℂ) else 0 := by
      intro Y
      simp only [VX, mem_filter, mem_univ, true_and]
      split_ifs <;> simp [Complex.conj_ofReal]
    simp only [e]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, kap_sq,
      card_VX]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_VX_pos D o).ne')
  · rw [ite_eq_right (fun h => huv (toF_injective h))]
    refine Finset.sum_eq_zero fun Y _ => ?_
    split_ifs with h1 h2
    · exact absurd (validX_unique D o h1 h2) huv
    all_goals simp

omit [DecidableEq D] [DecidableEq Q] [Fintype D] [Fintype Q] in
theorem cond_iff {x : Q → Bool} {A B : ((Q × Pos) ⊕ D) → Bool} (hB : ValidX D o x B) :
    ((∀ q k, ell D o (toF A + toF B) q k = ell D o (toF A + toF B) q 0) ∧
      (fun k => (toF A + toF B) (.inr k)) = 0) ↔ ValidX D o (lg D o A) A := by
  have hl : ∀ q k, ell D o (toF A + toF B) q k = bf (lp o (blkW A q) k + x q) := by
    intro q k
    rw [ell_toF_add, hB.2 q]
    rfl
  simp only [hl]
  unfold ValidX EncP
  rw [and_comm]
  refine and_congr ?_ ?_
  · constructor
    · intro h a
      have := congrFun h a
      simp only [Pi.add_apply, toF_apply, hB.1 a, bf_false, add_zero, Pi.zero_apply] at this
      cases ha : A (.inr a)
      · rfl
      · rw [ha] at this; exact absurd this one_ne_zero
    · intro h
      funext a
      simp [h a, hB.1 a]
  · constructor
    · intro h q
      funext k
      have := bf_injective (h q k)
      simp only [lg, cst5]
      cases hx : x q <;> simp_all
    · intro h q k
      rw [h q]
      rfl

omit [DecidableEq D] [DecidableEq Q] [Fintype D] in
theorem dot_eq {x : Q → Bool} {A B : ((Q × Pos) ⊕ D) → Bool} (hB : ValidX D o x B) (z : Q → Bool) :
    ∑ q, bf (z q) * ell D o (toF A + toF B) q 0 = toF z ⬝ᵥ (toF (lg D o A) + toF x) := by
  simp only [dotProduct, Pi.add_apply, toF_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ell_toF_add, hB.2 q, bf_add]
  rfl

/-- **An encoded phase point**: the uniform mixture of the phase-point operators `A(X, Z)`, `X`
valid of logical value `x`, `Z` of line parities `z` in the opposite orientation (any ancilla
bits). -/
noncomputable def encPt (x z : Q → Bool) : Matrix (((Q × Pos) ⊕ D) → F2) (((Q × Pos) ⊕ D) → F2) ℂ :=
  ((#(VX D o x) * (#(CZ z) * 2 ^ Fintype.card (D)) : ℕ) : ℂ)⁻¹ •
    ∑ X ∈ VX D o x, ∑ c ∈ CZ z, ∑ a : D → Bool, ppoB X (Zof D o c a)

/-- **The encoder maps a phase-point operator to an encoded phase point.** -/
theorem encW_ppo (x z : Q → Bool) : encW D o * ppoB x z * (encW D o)ᴴ = encPt D o x z := by
  ext A B
  rw [← toF_ofF A, ← toF_ofF B]
  generalize ofF A = A'
  generalize ofF B = B'
  have hu : ∀ u : Q → Bool, ValidX D o u A' → u = lg D o A' := fun u h =>
    ((validX_iff D o u A').mp h).2
  have hL : (encW (Q := Q) D o * ppoB x z * (encW (Q := Q) D o)ᴴ) (toF A') (toF B') =
      if ValidX D o x B' ∧ ValidX D o (lg D o A') A' then
        (kap (Q := Q) D o : ℂ) * (kap (Q := Q) D o : ℂ) * sg (toF z ⬝ᵥ (toF (lg D o A') + toF x))
      else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, ppoB, ppo_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (toF x) (fun v _ hv => by simp [hv]) (by simp)]
    simp only [↓reduceIte]
    rw [sum_toF]
    simp only [encW_toF]
    rw [Finset.sum_eq_single (lg D o A') (fun u _ hu' => ?_) (by simp)]
    · by_cases h1 : ValidX D o x B' <;> by_cases h2 : ValidX D o (lg D o A') A'
      · simp only [h1, h2, and_self, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
        ring
      all_goals simp [h1, h2]
    · rw [ite_eq_right fun h => absurd (hu u h) hu']
      simp
  have hR : encPt D o x z (toF A') (toF B') =
      if ValidX D o x B' ∧ ValidX D o (lg D o A') A' then
        ((#(VX D o x) : ℕ) : ℂ)⁻¹ * sg (toF z ⬝ᵥ (toF (lg D o A') + toF x)) else 0 := by
    simp only [encPt, Matrix.smul_apply, Matrix.sum_apply, ppoB, ppo_apply, smul_eq_mul,
      toF_injective.eq_iff]
    have e : ∀ X : ((Q × Pos) ⊕ D) → Bool, (∑ c ∈ CZ z, ∑ a : D → Bool,
        if B' = X then sg (toF (Zof D o c a) ⬝ᵥ (toF A' + toF X)) else 0) =
        if B' = X then ∑ c ∈ CZ z, ∑ a : D → Bool,
          sg (toF (Zof D o c a) ⬝ᵥ (toF A' + toF B')) else 0 := by
      intro X
      split_ifs with h
      · subst h; rfl
      · simp
    simp only [e]
    rw [Finset.sum_ite_eq]
    simp only [VX, mem_filter, mem_univ, true_and]
    by_cases h1 : ValidX D o x B'
    · rw [ite_eq_left h1, sum_Zof_sg, dot_eq D o h1]
      by_cases h2 : ValidX D o (lg D o A') A'
      · rw [ite_eq_left ((cond_iff D o h1).mpr h2), ite_eq_left ⟨h1, h2⟩]
        have hc : ((#(CZ z) * 2 ^ Fintype.card (D) : ℕ) : ℂ) ≠ 0 := by
          have : 0 < #(CZ z) * 2 ^ Fintype.card (D) := by
            refine Nat.mul_pos (Finset.card_pos.mpr ?_) (by positivity)
            refine ⟨fun q k => z q && decide (k = 0), ?_⟩
            simp only [CZ, mem_filter, mem_univ, true_and]
            exact fun q => sum_line_single (z q)
          exact_mod_cast this.ne'
        rw [Nat.cast_mul (#(filter (ValidX D o x) univ)), mul_inv, mul_assoc,
          inv_mul_cancel_left₀ hc]
      · rw [ite_eq_right fun h => h2 ((cond_iff D o h1).mp h), ite_eq_right fun h => h2 h.2,
          mul_zero]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1, mul_zero]
  rw [hL, hR, kap_sq, card_VX D o x]

end Enc

/-! ### The Born rule on encoded inputs -/

section Born

variable {Out : Type}

/-- `FT(C)` (`BS5Tower.ft`) as a reducible definition, so that its qubits and labels unfold to
`BQ C.prog` and `Site C.prog` with their instances. -/
noncomputable abbrev ftR (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := BQ C.prog
  L := Site C.prog
  prog := ftProg C.prog
  nodup := nodup_ftProg C.nodup
  complete := mem_ftProg C.complete
  basis := ftBasis C.prog C.basis o
  readout := (ft o C).readout

theorem exists_simR (o : Bool) (C : Circuit Out) {Φ : Finset (ftR o C).L}
    {F : (ftR o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ (x z : C.Q → Bool) (X Z : BQ C.prog → Bool), EncP o x X → EncP (!o) z Z →
        ∀ ω, (ftR o C).readout (grecord (ftR o C) X Z F ω) =
          C.readout (grecord C x z G (piHom C.prog C.basis o ω + h)) :=
  exists_simE o C hF

/-- **The encoded input** of `FT(C)`: `W ρ Wᴴ`, the input `ρ` of `C` encoded block by block into
the `[[25, 1, 5]]` code, the ancillas in `|0⟩`. -/
noncomputable def encode (o : Bool) (C : Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    Matrix ((ftR o C).Q → F2) ((ftR o C).Q → F2) ℂ :=
  encW (Lnk C.prog × Chk) o * ρ * (encW (Lnk C.prog × Chk) o)ᴴ

/-- **The encoded input of a density matrix is a density matrix.** -/
theorem isDensity_encode (o : Bool) (C : Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) : MTower.IsDensity (encode o C ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [encode, Matrix.trace_mul_comm, ← Matrix.mul_assoc, encW_isometry, Matrix.one_mul,
      hρ.trace_eq]

/-- The encoded input is the combination of the encoded phase points. -/
theorem encode_eq (o : Bool) (C : Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    encode o C ρ =
      ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z • encPt (Lnk C.prog × Chk) o x z := by
  rw [encode]
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, encW_ppo]

theorem lawOf_eq_avg {α : Type} [Fintype α] [DecidableEq α] [DecidableEq Out]
    (f : (α → Bool) → Out) (x : Out) :
    ((lawOf f x : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card α)⁻¹ *
      ∑ ω, (if f ω = x then (1 : ℂ) else 0) := by
  rw [lawOf, Finset.sum_boole]
  push_cast
  ring

/-- The weighted trace of an encoded phase point of `FT(C)` is that of the phase point of `C`,
with the faults of the simulation. -/
theorem wtr_ft_encPt [DecidableEq Out] (o : Bool) (C : Circuit Out) {F : (ftR o C).L → Fault}
    {G : C.L → Fault} {h : C.L → Bool}
    (hsim : ∀ (x z : C.Q → Bool) (X Z : BQ C.prog → Bool), EncP o x X → EncP (!o) z Z →
      ∀ ω, (ftR o C).readout (grecord (ftR o C) X Z F ω) =
        C.readout (grecord C x z G (piHom C.prog C.basis o ω + h)))
    (out : Out) (x z : C.Q → Bool) :
    wtr (ftR o C) F (fun r => if (ftR o C).readout r = out then 1 else 0)
      (encPt (Lnk C.prog × Chk) o x z) =
      wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z) := by
  have hpt : ∀ X ∈ VX (Lnk C.prog × Chk) o x, ∀ c ∈ CZ z, ∀ a : Lnk C.prog × Chk → Bool,
      wtr (ftR o C) F (fun r => if (ftR o C).readout r = out then 1 else 0)
        (ppoB X (Zof (Lnk C.prog × Chk) o c a)) =
      wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z) := by
    intro X hX c hc a
    have hX' : EncP o x X := by
      simp only [VX, mem_filter, mem_univ, true_and] at hX
      exact hX.2
    rw [wtr_ppoB, wtr_ppoB]
    have e1 := lawOf_eq_avg
      (fun ω => (ftR o C).readout (grecord (ftR o C) X (Zof (Lnk C.prog × Chk) o c a) F ω)) out
    have e2 := lawOf_eq_avg (fun τ => C.readout (grecord C x z G τ)) out
    rw [← e1, ← e2]
    refine congrArg Complex.ofReal ?_
    have e3 : (fun ω => (ftR o C).readout
        (grecord (ftR o C) X (Zof (Lnk C.prog × Chk) o c a) F ω)) =
        fun ω => C.readout (grecord C x z G (piHom C.prog C.basis o ω + h)) :=
      funext fun ω => hsim x z X _ hX' (encP_Zof (Lnk C.prog × Chk) o hc a) ω
    rw [e3]
    exact congrFun (lawOf_comp_add (piHom C.prog C.basis o) (piHom_surjective C.basis o) h
      fun τ => C.readout (grecord C x z G τ)) out
  set W := wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z)
  have eX : ∀ X ∈ VX (Lnk C.prog × Chk) o x, wtr (ftR o C) F
      (fun r => if (ftR o C).readout r = out then 1 else 0)
      (∑ c ∈ CZ z, ∑ a : Lnk C.prog × Chk → Bool, ppoB X (Zof (Lnk C.prog × Chk) o c a)) =
      (#(CZ z) : ℂ) * ((2 : ℂ) ^ Fintype.card (Lnk C.prog × Chk) * W) := by
    intro X hX
    rw [wtr_finsum]
    have ec : ∀ c ∈ CZ z, wtr (ftR o C) F (fun r => if (ftR o C).readout r = out then 1 else 0)
        (∑ a : Lnk C.prog × Chk → Bool, ppoB X (Zof (Lnk C.prog × Chk) o c a)) =
        (2 : ℂ) ^ Fintype.card (Lnk C.prog × Chk) * W := by
      intro c hc
      rw [wtr_finsum, Finset.sum_congr rfl fun a _ => hpt X hX c hc a, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl ec, Finset.sum_const, nsmul_eq_mul]
  rw [encPt, wtr_smul, wtr_finsum, Finset.sum_congr rfl eX, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℕ) <
      #(VX (Lnk C.prog × Chk) o x) * (#(CZ z) * 2 ^ Fintype.card (Lnk C.prog × Chk)) := by
    refine Nat.mul_pos ?_ (Nat.mul_pos (Finset.card_pos.mpr ⟨fun q k => z q && decide (k = 0),
      by simp only [CZ, mem_filter, mem_univ, true_and]; exact fun q => sum_line_single (z q)⟩)
      (by positivity))
    rw [card_VX]
    exact card_VX_pos (Lnk C.prog × Chk) o
  have hne : ((#(VX (Lnk C.prog × Chk) o x) *
      (#(CZ z) * 2 ^ Fintype.card (Lnk C.prog × Chk)) : ℕ) : ℂ) ≠
      0 := by exact_mod_cast hpos.ne'
  have key : ∀ a b c w : ℂ, a * (b * c) ≠ 0 → (a * (b * c))⁻¹ * (a * (b * (c * w))) = w := by
    intro a b c w hn
    rw [show a * (b * (c * w)) = a * (b * c) * w by ring, ← mul_assoc, inv_mul_cancel₀ hn,
      one_mul]
  push_cast at hne ⊢
  exact key _ _ _ _ hne

/-- **Lemma 14.5 and Theorem 14.6 for the `[[25, 1, 5]]` code, on every input, in the Born
rule**: for Pauli faults `F` of `FT(C)` confined to `Φ` there are Pauli faults `G` of `C`
confined to the bad locations of `Φ` (Procedure 14.1, `t = 2`) such that, for **every** input `ρ`
of `C`, the Born-rule outcome distribution of `FT(C)` with the faults `F` on the encoded input is
that of `C` with the faults `G` on `ρ`. -/
theorem bornLawI_ft [DecidableEq Out] (o : Bool) (C : Circuit Out) {Φ : Finset (ftR o C).L}
    {F : (ftR o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup Φ → G l = 0) ∧
      ∀ ρ, bornLawI (ftR o C) (encode o C ρ) F = bornLawI C ρ G := by
  obtain ⟨G, hG, h, hsim⟩ := exists_simR o C hF
  refine ⟨G, hG, fun ρ => funext fun out => ?_⟩
  rw [bornLawI_eq_wtr, bornLawI_eq_wtr, encode_eq]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum, wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wtr_sum, wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [wtr_ft_encPt o C hsim]

end Born

end BS5Tower
