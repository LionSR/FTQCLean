/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.KitStab
import FTQCLean.FT.Generic.Kit.Top
import FTQCLean.FT.Generic.Scheduling.RegisterAlphabet
import FTQCLean.Stabilizer.Bounds.PropagationRules

/-!
# A gadget table for all logical qubits of a stabilizer code (Chapters 12 and 13)

A block of a stabilizer code with `k` logical qubits encodes a register of `k` qubits. Gottesman,
Sections 12.4 and 13.4, gives fault-tolerant gadgets for the locations on any logical qubits of the
blocks: a rotation by a logical Pauli operator is a joint measurement with an ancilla block, for a
`CNOT` between two logical qubits of one block or of two blocks alike. This file reads them as a
gadget table from the alphabet of registers (`Kit.Alphabet.reg`) to the qubit alphabet. The code
has distance at least `2 t + 1` and any number of logical qubits.

The table is the top level of a concatenation. The levels below encode qubits, not registers, and
can use any code `S'` with one logical qubit. For a code `S` with `k ≥ 1` the subcode of `S` in
which the other `k - 1` logical qubits are stabilized is such a code, on the same qubits and with a
distance not smaller (`StabKit.exists_subcode_one`).

## Main definitions

* `StabKit.frameTable`: the table for given logical operators, generators and corrections.
* `StabKit.stabRegTable`: the table of a stabilizer code with a logical qubit.

## Main statements

* `StabKit.stabRegTable_isFT`, `stabRegTable_isFTF`: the gadgets for all logical qubits are fault
  tolerant (**Theorem 13.3 as a gadget table for every stabilizer code**), with the magic state as
  fragile shape or without it.
* `StabKit.stabRegTable_inTimeSteps`: the gadgets run in time steps with a wait location on every
  idle qubit (Definition 10.1).
* `StabKit.isSpanFamily_top_stabCode`: **Lemma 15.7** for a level with `k` logical qubits in a block
  above any number of levels with one.
* `StabKit.exists_level_statDist_regs_stabCode`: **Theorem 14.7** for circuits on registers.

In this file the blocks of the levels below the highest encode one qubit each. The concatenation
with `k` logical qubits in every block at every level is in `FTQCLean.FT.Generic.Stabilizer.Tower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.2.3, 12.4, 13.3, 13.4, Theorems 13.3, 14.7,
Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open HilbertStrip Compile QHam KitMeas KitCode SteaneKit CoherentTower NonMarkovianLevel Kit

/-! ### The table -/

section Table

variable {ι κ lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} {U Uc Cl : Type} [Fintype U] [DecidableEq U] [DecidableEq Uc] [DecidableEq Cl]
  [Fintype Uc] [Fintype Cl] (cl : ι → Cl) (uc : U → Uc)
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState) [Fintype κ]
  [DecidableEq κ] (t : ℕ) (i₀ : ι) (u₀ : U) (rep : LA Cl Uc → LA ι U) (u : Prop)

omit [DecidableEq ι] [DecidableEq κ] in
variable (ι κ) in
/-- The number of copies of a bit is positive. -/
theorem one_le_two_mul_cL : 1 ≤ 2 * cL ι κ t := by
  rw [cL]
  omega

/-- **The gadget table for all logical qubits of a stabilizer code** (Gottesman, Definition 10.5,
Sections 12.2.3, 12.4, 13.3, 13.4) for given logical operators, generators and corrections `F`: the
gadget of a location on registers acts on the logical qubits of the blocks with the numbers of the
systems of the registers. A readout of the qubits of a block shows nothing about the logical qubits;
the measurements of the alphabet are gadgets. The columns `cl` enter the filters of the code: a
filter counts the columns of the errors. The gadgets run in time steps; in every step every idle
register `c`, of the registers `lcl cl uc` of the qubits, has a wait location on the qubit `rep c`
(Definition 10.1). -/
noncomputable def frameTable : Kit ((alph u fun _ => ()).reg lam) (alph u fun _ => ()) (LA ι U)
    (Fin (2 * waitLen (2 * cL ι κ t) (Fintype.card (LA Cl Uc))) → F2) (LR κ ι lam U) :=
  haveI : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
  ofTableW (A' := (alph u fun _ => ()).reg lam) (fun _ => ()) (lay cl F z₀ (Equiv.refl (lam → F2)))
    (fun _ _ => ()) (fun _ _ _ _ => rfl) (L := 2 * cL ι κ t) (one_le_two_mul_cL ι κ t)
    (ecP := ecL F (wA u₀) t ((0, ()), i₀))
    (fun m hm => ⟨(nice_ecL F (wA u₀) t _ m hm).1, fun a ha =>
      absurd rfl ((nice_ecL F (wA u₀) t _ _ (ha ▸ hm)).2 a)⟩)
    (sh := fun σ => shQ (prg F t i₀ u₀ (Equiv.refl (Fin σ.2.1 × lam))) σ.1 σ.2.2.val)
    (fun σ => shQ_fits (fun k _ => prg_ok F t i₀ u₀ _ k) (prg_prepT F t i₀ u₀ _) σ.1 σ.2.2.val)
    (fun σ => par σ.1) (fun σ => labQ (prg F t i₀ u₀ (Equiv.refl (Fin σ.2.1 × lam)))
      (fun q => prgO F t i₀ q.2) σ.1 σ.2.2.val)
    (Alphabet.reg_ar_pos ar_pos) 2 (Alphabet.reg_ar_le ar_le_two) (lcl cl uc) rep

variable {cl uc F z₀ t i₀ u₀ rep u}

omit [Fintype U] [DecidableEq U] in
/-- The gadgets of the shapes have at most `2 L` locations. -/
theorem length_shQ_prg_le (σ : ((alph u fun _ => ()).reg lam).Sh) :
    (shQ (prg F t i₀ u₀ (Equiv.refl (Fin σ.2.1 × lam)) (Bc := Fin 2)) σ.1 σ.2.2.val).length ≤
      2 * cL ι κ t :=
  length_shQ_le (fun k => (length_prg_le F t i₀ u₀ _ k).trans (by rw [cL]; omega)) σ.1 _

omit [Fintype Uc] [Fintype Cl] in
/-- The gadgets of the locations on the logical qubits satisfy the GPP and the GCP. -/
theorem prg_progSim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1)) (a : ℕ) (Bc : Type) :
    ProgSim (lay cl F z₀ (Equiv.refl (lam → F2))) (lcl cl uc) (lpass cl F)
      (cQ (Equiv.refl (lam → F2)) (Equiv.refl (Fin a × lam))) Prod.fst t
      (prg F t i₀ u₀ (Equiv.refl (Fin a × lam)) (Bc := Bc)) fun q => prgO F t i₀ q.2 :=
  fun k hk hi hw _ _ _ hT hs _ hρ _ _ h _ hv => prg_sim hF hd k hk hi hw hT hs hρ h hv

omit [Fintype Uc] [Fintype Cl] in
/-- The gadgets of the shapes satisfy the GPP and the GCP for the operators of the alphabet of
registers. -/
theorem shQ_prg_sim (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (σ : ((alph u fun _ => ()).reg lam).Sh) (p : ((alph u fun _ => ()).reg lam).P σ)
    (r : Fin σ.2.1 → ℕ) (s : ℕ) (hT : isInj σ.1 = true → s = 0) (hs : ∑ b, r b + s ≤ t)
    (ρ : Fin σ.2.1 → LR κ ι lam U) (hρ : ∀ b, lpass cl F (r b) (ρ b)) (r' : ℕ → F2)
    (M : Matrix (Fin σ.2.1 × LA ι U → F2) (Fin σ.2.1 × LA ι U → F2) ℂ)
    (h : MRun (Prod.map id (lcl cl uc)) (par σ.1 p) 0
      (shQ (prg F t i₀ u₀ (Equiv.refl (Fin σ.2.1 × lam))) σ.1 σ.2.2.val) s 0 r'
      M) : M * encCol (lay cl F z₀ (Equiv.refl (lam → F2))) ρ ∈
        outs (lay cl F z₀ (Equiv.refl (lam → F2))) (lpass cl F) (fun _ => ∑ b, r b + s)
          {((alph u fun _ => ()).reg lam).gate σ p (labQ (prg F t i₀ u₀ (Equiv.refl _))
            (fun q => prgO F t i₀ q.2) σ.1 σ.2.2.val r')} :=
  shQ_sim (prg_progSim hF hd σ.2.1 (Fin 2)) σ.1 σ.2.2.val σ.2.2.property p r s hT hs ρ hρ r' M h

/-- **The gadget table for all logical qubits is fault tolerant** (Gottesman, Definition 10.5,
Theorem 13.3), the gadgets of the magic states being correct without faults: a fault acts on the
registers `lcl cl uc` of the qubits of its location, and the errors of the code are counted in the
columns `cl`. -/
theorem frameTable_isFTFOn (hF : F.IsMinCol cl) (hd : S.ColDistGE cl (2 * t + 1))
    (hrep : ∀ c, lcl cl uc (rep c) = c) :
    (frameTable cl uc F z₀ t i₀ u₀ rep u).IsFTFOn (lcl cl uc) t fun σ => isInj σ.1 :=
  have : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
  ofTableW_isFTFOn _ _ _ _ _ _ _ _ _ _ _ _ (pass := lpass cl F) (fun _ => rfl)
    (fun _ _ _ h h' => le_trans h' h) hrep one_le_two
    (fun r Q hr ρ hρ M hM => lay_waits uc u₀ hF hd r Q hr ρ hρ M hM)
    length_shQ_prg_le (shQ_prg_sim hF hd)
    ((length_ecL_le F (wA u₀) _).trans (by rw [cL]; omega)) fun s hs _ _ h ρ =>
      ecL_sim _ hF hd s hs h ρ

/-- **The gadgets for all logical qubits run in time steps with every register in a location**
(Gottesman, Definition 10.1). -/
theorem frameTable_inTimeSteps (hrep : ∀ c, lcl cl uc (rep c) = c) :
    (frameTable cl uc F z₀ t i₀ u₀ rep u).InTimeSteps (lcl cl uc) :=
  have : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
  ofTableW_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ hrep one_le_two length_shQ_prg_le

/-- **With one qubit in every register the gadget table for all logical qubits is fault tolerant**
(Gottesman, Definition 10.5, Theorem 13.3). -/
theorem frameTable_isFTF (hF : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) :
    (frameTable id id F z₀ t i₀ u₀ id u).IsFTF t fun σ => isInj σ.1 := by
  have h := frameTable_isFTFOn (z₀ := z₀) (i₀ := i₀) (u₀ := u₀) (u := u) (F.isMinCol_id.2 hF)
    (StabCode.colDistGE_id.2 hd) (uc := id) (rep := id) fun c => congrFun lcl_id c
  rw [lcl_id] at h
  exact h.isFTF

variable (cl uc F z₀ t i₀ u₀ rep u) in
/-- **The magic state is prepared at most once in a gadget**, and only in the gadgets of the magic
states (Gottesman, Sections 13.3, 13.5). -/
theorem frameTable_fragLocal :
    (frameTable cl uc F z₀ t i₀ u₀ rep u).FragLocal (fun σ => isInj σ.1) isInj :=
  have : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
  ofTableW_fragLocal _ _ _ _ _ _ _ _ _ _ _ _
    (fun a h => (nice_ecL F (wA u₀) t _ _ h).2 a rfl)
    (fun σ hσ => prepT_notMem_shQ (prg_prepT F t i₀ u₀ _) σ.1 hσ _)
    (fun σ => shQ_unique (prg_prepT F t i₀ u₀ _) (prg_unique F t i₀ u₀ _) σ.1 _)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The size of the gadgets is larger than the number of the faults. -/
theorem lt_waitLen (C U' : Type) [Fintype C] [Fintype U'] [Nonempty C] :
    t < waitLen (2 * cL ι κ t) (Fintype.card (LA C U')) := by
  have h1 : 0 < Fintype.card (LA C U') :=
    Fintype.card_pos_iff.2 ⟨.inl (0, Classical.arbitrary C)⟩
  have h2 : t < 2 * cL ι κ t + 1 := by
    rw [cL]
    omega
  exact h2.trans_le (Nat.le_mul_of_pos_right _ h1)

variable (cl uc F z₀ t i₀ u₀ rep u) in
/-- **The size of the extended rectangles** of the table: at most `6 (2 L + 1) n`, `L` the number of
copies of a bit in the gadgets and `n` the number of registers of a block. -/
theorem recSize_frameTable_le : (frameTable cl uc F z₀ t i₀ u₀ rep u).recSize t ≤
    6 * waitLen (2 * cL ι κ t) (Fintype.card (LA Cl Uc)) := by
  have : Nonempty Cl := ⟨cl i₀⟩
  have : Nonempty (LA Cl Uc) := ⟨.inl (0, cl i₀)⟩
  refine (recSize_ofTableW_le _ _ _ _ _ _ _ _ _ _ _ _
    ((lt_waitLen Cl Uc).trans_le (Nat.le_mul_of_pos_left _ two_pos))).trans (by omega)

end Table

/-! ### The tables of a stabilizer code -/

variable {ι : Type} [Fintype ι] {S : StabCode ι} {t : ℕ}

variable (S t) in
/-- **The number of locations of a gadget on one block**, at most: `L + 1` time steps with one
location or wait location on every qubit of the block, `L` the bound on the number of the other
locations. -/
noncomputable def wL : ℕ := waitLen (2 * cL ι (Fin S.rank) t) (Fintype.card (LA ι))

variable [DecidableEq ι]

/-- **The gadget table for all logical qubits of a stabilizer code** with a logical qubit
(Gottesman, Definition 10.5, Chapters 12 and 13), from registers of `k` qubits to qubits, `k` the
number of logical qubits: the gadgets `frameTable` for a table of corrections of least weight. The
alphabet contains the preparation of the magic state when `u` holds. -/
noncomputable def stabRegTable (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    Kit ((alph u fun _ => ()).reg (Fin S.numLogical)) (alph u fun _ => ()) (LA ι)
      (Fin (2 * wL S t) → F2) (LR (Fin S.rank) ι (Fin S.numLogical)) :=
  haveI : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_of_card (S := S) (Fintype.card_fin _)
  frameTable id id h.choose h.choose_spec.2.1.some t h.choose_spec.2.2.some () id u

/-- **The gadgets for all logical qubits of a stabilizer code of distance at least `2 t + 1` are
fault tolerant** (Gottesman, Theorem 13.3, Definition 10.5), those of the magic states being correct
without faults. -/
theorem stabRegTable_isFTF (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    (stabRegTable hk t u).IsFTF t fun σ => isInj σ.1 :=
  haveI : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  frameTable_isFTF (exists_frame_of_card (S := S) (Fintype.card_fin _)).choose_spec.1 hd

/-- **Without the magic state the gadgets for all logical qubits are fault tolerant** (Gottesman,
Theorem 13.3, Definition 10.5). -/
theorem stabRegTable_isFT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) {u : Prop}
    (hu : ¬u) : (stabRegTable hk t u).IsFT t :=
  (stabRegTable_isFTF hk hd u).isFT _ fun σ => isInj_eq_false hu σ.1

/-- The magic state is prepared at most once in a gadget. -/
theorem stabRegTable_fragLocal (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (stabRegTable hk t u).FragLocal (fun σ => isInj σ.1) isInj :=
  frameTable_fragLocal _ _ _ _ _ _ _ _ _

/-- **The gadgets run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem stabRegTable_inTimeSteps (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (stabRegTable hk t u).InTimeSteps id := by
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_of_card (S := S) (Fintype.card_fin _)
  have h1 := frameTable_inTimeSteps (F := h.choose) (z₀ := h.choose_spec.2.1.some) (t := t)
    (i₀ := h.choose_spec.2.2.some) (u₀ := ()) (u := u) (cl := id) (uc := id) (rep := id)
    fun c => congrFun lcl_id c
  rwa [lcl_id] at h1

/-- The size of the extended rectangles of the table. -/
theorem recSize_stabRegTable_le (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (stabRegTable hk t u).recSize t ≤ 6 * wL S t :=
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  recSize_frameTable_le (S := S) (lam := Fin S.numLogical) id id _ _ _ _ _ _ _

/-! ### The threshold theorems -/

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {S' : StabCode ι'} {t' : ℕ} {Out : Type}
  [DecidableEq Out]

/-- **Lemma 15.7 for all logical qubits of a stabilizer code** (Gottesman, Section 15.8.3, eqs.
(15.91)-(15.96)): a level of blocks of the code `S`, of distance at least `2 t + 1` and with any
number of logical qubits, above the level `k` of the concatenation of a code `S'` with one logical
qubit and distance at least `2 t' + 1`, `t' ≥ 1`. There is a decoder, which depends on the circuit
over the alphabet of registers alone, such that the decoded family of every family of fault-path
operators with the rate `p ≤ p_T` is a family of fault-path operators of the circuit with the rate
`Kit.topRate`. -/
theorem isSpanFamily_top_stabCode (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {u : Prop} (hu : ¬u)
    (s : KSpec ((alph u fun _ => ()).reg (Fin S.numLogical)) Out) (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hle : p ≤ (stabTable hk' hd' u).cohThreshold t')
    (hsmall : (1 + 4 * towerRate (truncConst ((stabTable hk' hd' u).recSize t') t') t' p k) ^
      (stabRegTable hk t u).recSize t ≤ 2) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).circ.Rec ×
        (((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).B → F2) → ℂ) →ₗ[ℂ]
          ((s.circ.Rec × (s.B → Fin S.numLogical → F2)) × J → ℂ))
      (hDec : IsSpanDecoder
        ((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).circ.runSpan s.circ.runSpan
        ((stabRegTable hk t u).badTop (stabTable hk' hd' u) t t' s k)
        ((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).circ.readR s.circ.readR J
          Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin (((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).n + 2)) →
          H₀ →L[ℂ] StateSp
            (((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).circ.Rec ×
              (((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).B → F2)) H),
        IsSpanFamily
            ((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) k).circ.runSpan Wt p →
          IsSpanFamily s.circ.runSpan (spanFam hDec Wt)
            ((stabRegTable hk t u).topRate (stabTable hk' hd' u) t t' p k) :=
  Kit.isSpanFamily_top (stabRegTable_isFT hk hd hu) (stabTable_isFT hk' hd' hu) ht s k hp hle
    hsmall

/-- **Theorem 14.7 for all logical qubits of a stabilizer code** (Gottesman, Section 14.5): a
circuit of Clifford gates, preparations and measurements on registers of `k` qubits, `k` the number
of logical qubits of the code `S` of distance at least `2 t + 1`, is simulated by blocks of `S`
whose qubits are encoded in the concatenation of a code `S'` with one logical qubit and distance at
least `2 t' + 1`, `t' ≥ 1`. For every rate below the threshold of the table of `S'` and every `ε >
0`, from some level on, noise that acts on the blocks of the faulty locations and an environment
gives an outcome distribution within `ε` of the ideal one. -/
theorem exists_level_statDist_regs_stabCode [Fintype Out] (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (hk' : S'.numLogical = 1) (ht : 1 ≤ t')
    (hd' : S'.DistGE (2 * t' + 1)) {u : Prop} (hu : ¬u)
    (s : KSpec ((alph u fun _ => ()).reg (Fin S.numLogical)) Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' u).fragThreshold t') {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((stabTable hk' hd' u).towerF ((stabRegTable hk t u).ftSpec s) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out s.noisy.ideal ≤ ε :=
  Kit.exists_level_statDist_top_of_isFT (stabRegTable_isFT hk hd hu) (stabTable_isFT hk' hd' hu) ht
    s hp0 hp hε

/-- **Theorem 14.7 for all logical qubits of a stabilizer code, given distillation programs**
(Gottesman, Theorems 10.4, 13.3 and 14.7 with Section 13.5): with the preparation of the magic state
in the alphabet, distillation programs for `τ` over the alphabet of registers at a fragile rate `x`
above the bound of the table of `S'` give, for every `ε > 0`, a number `r` of rounds and a level
`l₀` from which on the simulation of the program with `r` rounds has an outcome distribution within
`ε` of `τ`. -/
theorem threshold_regs_stabCode_of_distills [Fintype Out] (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (hk' : S'.numLogical = 1) (ht : 1 ≤ t')
    (hd' : S'.DistGE (2 * t' + 1)) {u : Prop} {p x : ℝ} {τ : Out → ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' u).fragThreshold t')
    (hx : (stabTable hk' hd' u).injRate t' p < x)
    (D : Distills ((alph u fun _ => ()).reg (Fin S.numLogical)) (fun σ => isInj σ.1) τ x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I] (ν : AdvNoise
      ((stabTable hk' hd' u).towerF ((stabRegTable hk t u).ftSpec (D.spec r)) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ ε :=
  Kit.threshold_top_of_distills _ _ (stabRegTable_isFTF hk hd u) (stabRegTable_fragLocal hk t u)
    (stabTable_isFTF hk' hd' u) (stabTable_fragLocal hk' hd' u) ht hp0 hp hx D hε

end StabKit

end HilbertMB
