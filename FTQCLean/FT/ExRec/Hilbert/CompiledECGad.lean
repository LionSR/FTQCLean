/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.CompiledEC
import FTQCLean.FT.ExRec.CompiledIndex

/-!
# The compiled circuit of a circuit of idles and `CNOT`s with an EC gadget on every link

The **compiled circuit `FT(C)` of a circuit of idles and `CNOT`s of any depth** (Gottesman,
Definition 10.6) as a `HilbertStrip.ChCircuit` of the level below, for any EC gadget of the
Steane code written as channel locations on the qubits of a block (`ECGad`): the construction
uses of the gadget only its ideal locations, their qubits, that they are projective instruments,
and Theorem 12.5 for chains of maps. The gadget of `FTQCLean.FT.ExRec.Hilbert.Steane.FTEC` with
verified ancillas (`118` locations, measurements among them) is `ECGad.steane`; the
measurement-free gadget of Section 15.3.1 is another one
(`FTQCLean.FT.MeasurementFree.Universal.TwoCode.Level`).

## The compiled circuit

* The location `v` becomes `7 + G.N · #(links leaving v)` locations (`GSpec.SlotG`, in the time
  order `GSpec.locEqG`): the column `i` of its transversal gadget (the column gate on the qubits
  `(c, dq i)`, `c` a block of `v`), then for each link leaving `v` the locations of the EC gadget
  on the qubits of the block of the link (`GSpec.slotGateG`).
* The input is the encoded input with zero syndromes and the workspaces in `|0⟩`; the readout
  decodes the data qubits of every block with the Hamming decoder (`GSpec.compileG`).
* Every location is a projective instrument (`GSpec.isProj_slotGateG`), so `compileG` is a channel
  circuit; the qubits of a location are `GSpec.blk1G`.

## Main definitions

* `resK`: the restriction to one block of a map of the next level.
* `ECGad`, `ECGad.steane`: EC gadgets of the Steane code as channel locations.
* `GSpec.compileG`, `GSpec.blk1G`, `GSpec.embG`: the compiled circuit, the qubits of its
  locations, and its locations as locations of `FT(C)`.
* `GSpec.compileEC`, `GSpec.blk1`, `GSpec.emb`: the case of the gadget `ECGad.steane`.

## Main results

* `res_chain`, `isECb_chain`: the EC gadget of a link, read on the qubits of its block, is a
  chain of maps satisfying the hypotheses of Theorem 12.5 (`SteaneCh.ftGad_isECb`): it satisfies
  the ECRP and ECCP with as many faults as faulty locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6, 10.17, 10.18, Section 12.3.1, Theorem 12.5,
Sections 13.1, 15.3.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh

/-! ### The EC gadget of one block, read on the qubits of the block -/

section ECBlock

variable {B Q E : Type} [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]

/-- The restriction to one block of a map of the next level. -/
def resK (b : B) (g0 : B → (Q → F2) × (Q → E))
    (K : KFam ((B × Q → F2) × (B × Q → E))) : KFam ((Q → F2) × (Q → E)) :=
  ⟨K.idx, fun x => res b g0 (gOp (K.op x))⟩

/-- **The restriction of an ideal location placed on the block `b`** is the ideal location times
the restricted environment operator. -/
theorem res_gOp_liftI_kron (b : B) (g0 : B → (Q → F2) × (Q → E))
    (G : Matrix (Q → F2) (Q → F2) ℂ) (A : Matrix (B × Q → E) (B × Q → E) ℂ) :
    res b g0 (gOp (liftI (fun q : Q => (b, q)) G ⊗ₖ A)) =
      G ⊗ₖ Matrix.of fun e e' => A (envLift b g0 e) (envLift b g0 e') := by
  ext ⟨σ, e⟩ ⟨σ', e'⟩
  simp only [res, gOp, of_apply, submatrix_apply, grp_symm_update, kroneckerMap_apply, liftI]
  have hoff : F2.EqOffRange (fun q : Q => (b, q)) (fun x => if x.1 = b then σ x.2 else (g0 x.1).1
      x.2)
      (fun x => if x.1 = b then σ' x.2 else (g0 x.1).1 x.2) := by
    rintro ⟨c, q⟩ hcq
    have hc : c ≠ b := fun h => hcq q (by rw [h])
    simp [hc]
  rw [ite_eq_left hoff]
  congr 2 <;> funext q <;> simp

omit [DecidableEq B] [DecidableEq Q] in
theorem gOp_one [DecidableEq E] :
    gOp (1 : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ) = 1 :=
  submatrix_one_equiv _

/-- **A chain of maps on the qubits of the block `b`, grouped by block, acts on the block `b`,
and its restriction to the block is the chain of the restrictions.** -/
theorem res_chain [Fintype E] [DecidableEq E] (b : B) (g0 : B → (Q → F2) × (Q → E))
    (f : ℕ → KFam ((B × Q → F2) × (B × Q → E))) (a0 N : ℕ)
    (hf : ∀ i < N, ∀ x, Matrix.IsSupportedOn (X := fun _ : B => (Q → F2) × (Q → E))
      (gOp ((f (a0 + i)).op x)) {b}) :
    ∀ m ≤ N, ∀ p, Matrix.IsSupportedOn (X := fun _ : B => (Q → F2) × (Q → E))
        (gOp ((KFam.chain f a0 m).op p)) {b} ∧
      ∃ p', res b g0 (gOp ((KFam.chain f a0 m).op p)) =
        (KFam.chain (fun l => resK b g0 (f l)) a0 m).op p'
  | 0, _, _ => by
    change Matrix.IsSupportedOn (gOp 1) {b} ∧ ∃ _p' : Unit, res b g0 (gOp 1) = 1
    rw [gOp_one]
    refine ⟨Matrix.isSupportedOn_one _, (), ?_⟩
    conv_lhs => rw [← place1_one (B := B) b]
    exact res_place1 b g0 1
  | m + 1, hm, p => by
    obtain ⟨h1, p', h2⟩ := res_chain b g0 f a0 N hf m (by omega) p.1
    refine ⟨?_, (p', p.2), ?_⟩
    · change Matrix.IsSupportedOn (gOp ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1)) {b}
      rw [gOp_mul]
      exact (hf m (by omega) p.2).mul h1
    · change res b g0 (gOp ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1)) =
        res b g0 (gOp ((f (a0 + m)).op p.2)) *
          (KFam.chain (fun l => resK b g0 (f l)) a0 m).op p'
      rw [gOp_mul, res_mul (hf m (by omega) p.2) h1, h2]

end ECBlock

/-! ### Theorem 12.5 for a chain of maps on the qubits of one block -/

section ECChain

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The Steane EC gadget with verified ancillas, as any chain of maps on the qubits of one
block, satisfies the ECRP and ECCP** (Theorem 12.5, `t = 1`, plain location count): if the
maps at the faulty locations `F` act on the qubits of their locations and their environments
and the others are ideal Kraus operators times environment operators, every Kraus operator of
the chain satisfies the decoded ECRP and ECCP with `#F` faults (the argument of
`SteaneCh.ftGad_isECb`, without the trace-preservation of the environment operators). -/
theorem isECb_chain (e₀ : EnvE2 Eb) (f : ℕ → KFam (Reg2 × (ECQ2 → Eb))) (a0 : ℕ)
    (F : Finset ℕ) (hloc : ∀ l < 118, l ∈ F → ∀ k, IsBlockLocal ((f (a0 + l)).op k) (ftSupp l))
    (hid : ∀ l < 118, l ∉ F → ∀ k, ∃ g A, (f (a0 + l)).op k = (ftGate l).op g ⊗ₖ A)
    (p : (KFam.chain f a0 118).idx) :
    (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 ((KFam.chain f a0 118).op p)) F.card := by
  by_cases hF1 : F.card ≤ 1
  · refine steaneEC_envExt_isECb sFrame_isMinWeight e₀ fun u u' => ?_
    have hmem : ∀ e e' : ECQ2 → Eb, esl e e' ((KFam.chain f a0 118).op p) ∈
        Submodule.span ℂ (prodSet (ftLocSet F) 118) := by
      refine esl_chain_mem f a0 (ftLocSet F) 118 (fun l hl k e e' => ?_) 118 le_rfl p
      by_cases hF : l ∈ F
      · rw [ftLocSet, ite_eq_left hF, faultSet2, ← supportedOperators_eq_span_piKron]
        exact DepthOne.isSupportedOn_esl (hloc l hl hF k) e e'
      · rw [ftLocSet, ite_eq_right hF]
        obtain ⟨g, A, hK⟩ := hid l hl hF k
        rw [hK, esl_kron]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    obtain ⟨⟨a, b, r, x⟩, e⟩ := u
    obtain ⟨⟨a', b', r', x'⟩, e'⟩ := u'
    rw [esl_blkOp2]
    have h := hmem e e'
    generalize esl e e' ((KFam.chain f a0 118).op p) = M at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact ftSl_mem hF1 hY a b a' b' r r' x x'
    | zero =>
      have : vsl a b a' b' (rslR r r' (xsl x x' 0)) = 0 := by ext; rfl
      rw [this]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [xsl_add, rslR_add, vsl_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [xsl_smul, rslR_smul, vsl_smul]
      exact Submodule.smul_mem _ c hy
  · exact isECb_of_lt _ (t := 1) (by omega) _

end ECChain

/-! ### EC gadgets of the Steane code -/

/-- **An EC gadget for the Steane code as channel locations on the qubits of a block** (the data
qubits and the workspace `ECQ2`): `N` ideal locations with their qubits, each a projective
instrument acting on its qubits, such that every chain of maps which are ideal Kraus operators
times environment operators outside a set `F` of locations, and act on the qubits of their
locations and their environments on `F`, satisfies the decoded ECRP and ECCP of the Steane code
(Definitions 10.17, 10.18, `t = 1`) with `#F` faults, the workspace and the environments in the
syndrome register. -/
structure ECGad where
  /-- The number of locations. -/
  N : ℕ
  /-- The ideal channel of each location. -/
  gate : ℕ → KFam Reg2
  /-- The qubits of each location. -/
  supp : ℕ → Finset ECQ2
  /-- Every location is a projective instrument. -/
  proj : ∀ l < N, (gate l).IsProj
  /-- Every ideal location acts on its qubits. -/
  loc : ∀ l < N, ∀ k, ((gate l).op k).IsSupportedOn (supp l)
  /-- Theorem 12.5 for chains of maps, plain location count. -/
  isECb : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    (f : ℕ → KFam (Reg2 × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < N, l ∈ F → ∀ k, IsBlockLocal ((f (a0 + l)).op k) (supp l)) →
    (∀ l < N, l ∉ F → ∀ k, ∃ g A, (f (a0 + l)).op k = (gate l).op g ⊗ₖ A) →
    ∀ p : (KFam.chain f a0 N).idx,
      (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 ((KFam.chain f a0 N).op p)) F.card

/-- **The Steane EC gadget with verified ancillas and measurements** of
`FTQCLean.FT.ExRec.Hilbert.Steane.FTEC` (`118` locations). -/
noncomputable def ECGad.steane : ECGad where
  N := 118
  gate := ftGate
  supp := ftSupp
  proj _ hl := isProj_ftGate hl
  loc _ hl k := ftGate_local hl k
  isECb e₀ f a0 F hloc hid p := isECb_chain e₀ f a0 F hloc hid p

/-! ### The compiled circuit -/

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- The compiled circuit with the EC gadget `G` has `n1G + 2` locations. -/
abbrev n1G (G : ECGad) : ℕ :=
  FTIx.n1 D.blk G.N 6

/-- **The locations of the compiled circuit for the location `v`**: a column of its gadget, or
a location of the EC gadget of a link leaving it. -/
abbrev SlotG (G : ECGad) (v : Fin (n + 2)) : Type :=
  FTIx.Slot D.blk G.N 6 v

/-- **The locations of the compiled circuit**, in time order: for every location `v` of the
circuit, the columns of its gadget, then the EC gadgets of the links leaving it. -/
abbrev locEqG (G : ECGad) : Fin (D.n1G G + 2) ≃ Σ v, D.SlotG G v :=
  FTIx.locEq D.blk G.N 6

/-- **The embedding of the locations of the compiled circuit into the locations of `FT(C)`.** -/
noncomputable abbrev embG (G : ECGad) : Fin (D.n1G G + 2) ↪ Site n D.Lk (Fin G.N) (Fin 7) :=
  FTIx.emb D.blk G.N 6

/-- **The ideal channel of each slot**: the column gate on the qubits `(c, dq i)` of the blocks
of `v`, or the location `l` of the Steane EC gadget with verified ancillas on the qubits of the
block of the link. -/
noncomputable def slotGateG (G : ECGad) (v : Fin (n + 2)) : D.SlotG G v → KFam (B × ECQ2 → F2)
  | Sum.inl i => liftK (colι (D.kind v).blk i) (KFam.unitFam (D.kind v).colGate)
  | Sum.inr (m, l) => liftK (fun q : ECQ2 => (D.lay.lblk (FTIx.seg D.blk v m), q)) (G.gate l)

/-- **The qubits of each slot.** -/
noncomputable def slotBlkG (G : ECGad) (v : Fin (n + 2)) : D.SlotG G v → Finset (B × ECQ2)
  | Sum.inl i => (D.kind v).blk ×ˢ {dq i}
  | Sum.inr (m, l) => {D.lay.lblk (FTIx.seg D.blk v m)} ×ˢ G.supp l

/-- The ideal channel of every slot is a projective instrument. -/
theorem isProj_slotGateG (G : ECGad) (v : Fin (n + 2)) : ∀ s, (D.slotGateG G v s).IsProj
  | Sum.inl i => by
    have : Nonempty ({c // c ∈ (D.kind v).blk} → F2) := ⟨fun _ => 0⟩
    exact isProj_liftK (colι_injective _ i) (KFam.isProj_unitFam (D.kind v).colGate_unitary)
  | Sum.inr (m, l) => isProj_liftK (fun q q' h => (Prod.mk.injEq _ _ _ _ ▸ h).2)
      (G.proj l l.isLt)

/-- **The compiled circuit `FT(C)` with error correction** (Gottesman, Definition 10.6): every
location `v` of the circuit of idles and `CNOT`s becomes the `7` locations of its transversal
gadget, each followed, for every link leaving `v`, by the `G.N` locations of the EC gadget `G`
on the qubits of the block of the link. A block of the circuit becomes the qubits `(b, q)`,
`q : ECQ2`: its `7` data qubits `(b, dq i)` and the workspace of its EC gadgets. The input is
encoded with zero syndromes, the workspaces start in `|0⟩`; the readout decodes the data qubits
of every block with the Hamming decoder. -/
noncomputable def compileG (G : ECGad) : ChCircuit (D.n1G G) (B × ECQ2 → F2) Out where
  gate p := D.slotGateG G (D.locEqG G p).1 (D.locEqG G p).2
  gate_proj p := D.isProj_slotGateG G _ _
  input σ := encIn D.input (qsplit B σ).1 * (if (qsplit B σ).2 = 0 then 1 else 0)
  input_norm := by
    refine Eq.trans ?_ (encIn_norm D.input_norm)
    rw [dotProduct, dotProduct, ← (qsplit B).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single 0 (fun w _ hw => by simp [hw]) (by simp)]
    simp
  read σ := D.read (dmap (qsplit B σ).1)

/-- **The qubits of each location of the compiled circuit.** -/
noncomputable def blk1G (G : ECGad) (p : Fin (D.n1G G + 2)) : Finset (B × ECQ2) :=
  D.slotBlkG G (D.locEqG G p).1 (D.locEqG G p).2

/-- The number of locations of `compileEC`, minus two. -/
noncomputable abbrev n1 : ℕ :=
  D.n1G ECGad.steane

/-- The locations of `compileEC` as locations of `FT(C)`. -/
noncomputable abbrev emb : Fin (D.n1 + 2) ↪ Site n D.Lk (Fin 118) (Fin 7) :=
  D.embG ECGad.steane

/-- **The compiled circuit `FT(C)` with error correction** (Gottesman, Definition 10.6): every
location `v` of the circuit of idles and `CNOT`s becomes the `7` locations of its transversal
gadget, each followed, for every link leaving `v`, by the `118` locations of the Steane EC gadget
with verified ancillas on the qubits of the block of the link
(`FTQCLean.FT.ExRec.Hilbert.Steane.FTEC`): `GSpec.compileG` for the gadget `ECGad.steane`. -/
noncomputable abbrev compileEC : ChCircuit D.n1 (B × ECQ2 → F2) Out :=
  D.compileG ECGad.steane

/-- The qubits of each location of `compileEC`. -/
noncomputable abbrev blk1 (p : Fin (D.n1 + 2)) : Finset (B × ECQ2) :=
  D.blk1G ECGad.steane p

end GSpec

end CompiledEC

end HilbertMB
