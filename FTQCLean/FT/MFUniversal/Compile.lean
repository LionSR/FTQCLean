/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCompiledECLevel

/-!
# `FT(C)` with an arbitrary EC gadget on the qubits of a Steane block

`FTQCLean.FT.ExRec.HilbertCompiledEC` compiles a circuit of idles and `CNOT`s with the Steane EC
gadget with verified ancillas (`118` locations, measurements among them) on every link. The
construction uses of the gadget only its ideal locations, their qubits, that they are projective
instruments, and Theorem 12.5 for chains of maps. This file records these data as `ECGad` and
repeats the compilation for any such gadget (`GSpec.compileG`), so that the measurement-free
gadget of Section 15.3.1 can be inserted (`FTQCLean.FT.MFUniversal.Level`).

## Main definitions

* `ECGad`: an EC gadget for the Steane code written as channel locations on the qubits `ECQ2` of
  a block (data qubits, ancilla blocks, record bits, verification qubits), satisfying the ECRP
  and ECCP under block-local faults with the plain location count; `ECGad.steane`: the gadget of
  `FTQCLean.FT.ExRec.HilbertSteaneFTEC`.
* `GSpec.compileG`, `GSpec.blk1G`, `GSpec.embG`: the compiled circuit, the qubits of its
  locations, and its locations as locations of `FT(C)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6, 10.17, 10.18, Theorem 12.5, Section 15.3.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh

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
`FTQCLean.FT.ExRec.HilbertSteaneFTEC` (`118` locations). -/
noncomputable def ECGad.steane : ECGad where
  N := 118
  gate := ftGate
  supp := ftSupp
  proj _ hl := isProj_ftGate hl
  loc _ hl k := ftGate_local hl k
  isECb e₀ f a0 F hloc hid p := isECb_chain e₀ f a0 F hloc hid p

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- The number of locations of the compiled circuit for the location `v`: the `7` columns of
its transversal gadget, and `G.N` locations for the EC gadget of each link leaving it. -/
def lenG (G : ECGad) (v : Fin (n + 2)) : ℕ :=
  7 + D.cnt v * G.N

/-- **The locations of the compiled circuit for the location `v`**: a column of its gadget, or
a location of the EC gadget of a link leaving it. -/
abbrev SlotG (G : ECGad) (v : Fin (n + 2)) : Type :=
  Fin 7 ⊕ (Fin (D.cnt v) × Fin G.N)

/-- The slots in time order. -/
def slotEG (G : ECGad) (v : Fin (n + 2)) : D.SlotG G v ≃ Fin (D.lenG G v) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem slotEG_inl (G : ECGad) (v : Fin (n + 2)) (i : Fin 7) :
    (D.slotEG G v (Sum.inl i) : ℕ) = i :=
  rfl

theorem slotEG_inr (G : ECGad) (v : Fin (n + 2)) (m : Fin (D.cnt v)) (l : Fin G.N) :
    (D.slotEG G v (Sum.inr (m, l)) : ℕ) = 7 + (l + G.N * m) :=
  rfl

/-- The number of locations of the compiled circuit. -/
def totalG (G : ECGad) : ℕ :=
  ∑ v, D.lenG G v

/-- The compiled circuit has `n1 + 2` locations. -/
def n1G (G : ECGad) : ℕ :=
  (D.totalG G) - 2

theorem totalG_eq (G : ECGad) : (D.totalG G) = (D.n1G G) + 2 := by
  have h : 2 ≤ (D.totalG G) := by
    have h1 : ∑ _v : Fin (n + 2), 7 ≤ (D.totalG G) := Finset.sum_le_sum fun v _ => by
      simp [lenG]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  rw [n1G]
  omega

/-- **The locations of the compiled circuit**, in time order: for every location `v` of the
circuit, the columns of its gadget, then the EC gadgets of the links leaving it. -/
def locEqG (G : ECGad) : Fin (D.n1G G + 2) ≃ Σ v, D.SlotG G v :=
  (finCongr (D.totalG_eq G).symm).trans
    (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun v => (D.slotEG G v).symm))

/-- The number of locations of the compiled circuit for the location `u` (`0` past the end). -/
def lenNG (G : ECGad) (u : ℕ) : ℕ :=
  if h : u < n + 2 then D.lenG G ⟨u, h⟩ else 0

/-- **The first location of the compiled circuit for the location `v`.** -/
def startG (G : ECGad) (v : ℕ) : ℕ :=
  ∑ u ∈ range v, D.lenNG G u

theorem startG_succ (G : ECGad) (v : ℕ) : D.startG G (v + 1) = D.startG G v + D.lenNG G v :=
  Finset.sum_range_succ _ _

theorem locEqG_symm_val (G : ECGad) (v : Fin (n + 2)) (s : D.SlotG G v) :
    ((D.locEqG G).symm ⟨v, s⟩ : ℕ) = D.startG G v + D.slotEG G v s := by
  have h : ∑ i : Fin v, D.lenG G (Fin.castLE v.isLt.le i) = D.startG G v := by
    rw [startG, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lenNG, show (i : ℕ) < n + 2 by omega]
    rfl
  have e1 : ((D.locEqG G).symm ⟨v, s⟩ : ℕ) =
      (finSigmaFinEquiv (n := D.lenG G) ⟨v, D.slotEG G v s⟩ : ℕ) :=
    rfl
  rw [e1, finSigmaFinEquiv_apply, h]

/-- **The location of `FT(C)` of each slot**: the column `i` of the gadget of `v`, or the
location `l` of the EC gadget of the `m`-th link leaving `v`. -/
noncomputable def slotSiteG (G : ECGad) (v : Fin (n + 2)) :
    D.SlotG G v → Site n D.Lk (Fin G.N) (Fin 7)
  | Sum.inl i => DagExRec.Site.gad v i
  | Sum.inr (m, l) => DagExRec.Site.ec (D.seg v m) l

theorem slotSiteG_injective (G : ECGad) : ∀ x y : Σ v, D.SlotG G v,
    D.slotSiteG G x.1 x.2 = D.slotSiteG G y.1 y.2 → x = y
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inl i'⟩, h => by
    simp only [slotSiteG, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inr (m, l)⟩, h => by
    simp [slotSiteG, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inl i⟩, h => by
    simp [slotSiteG, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inr (m', l')⟩, h => by
    obtain ⟨hk, rfl⟩ := DagExRec.Site.ec_injective2 h
    have hv : v = v' := by rw [← D.prod_seg v m, hk, D.prod_seg]
    subst hv
    rw [D.seg_injective v hk]

/-- **The embedding of the locations of the compiled circuit into the locations of `FT(C)`.** -/
noncomputable def embG (G : ECGad) : Fin (D.n1G G + 2) ↪ Site n D.Lk (Fin G.N) (Fin 7) where
  toFun p := D.slotSiteG G (D.locEqG G p).1 (D.locEqG G p).2
  inj' _ _ h := (D.locEqG G).injective (D.slotSiteG_injective G _ _ h)

/-- **The ideal channel of each slot**: the column gate on the qubits `(c, dq i)` of the blocks
of `v`, or the location `l` of the Steane EC gadget with verified ancillas on the qubits of the
block of the link. -/
noncomputable def slotGateG (G : ECGad) (v : Fin (n + 2)) : D.SlotG G v → KFam (B × ECQ2 → F2)
  | Sum.inl i => liftK (colι (D.kind v).blk i) (KFam.unitFam (D.kind v).colGate)
  | Sum.inr (m, l) => liftK (fun q : ECQ2 => (D.lay.lblk (D.seg v m), q)) (G.gate l)

/-- **The qubits of each slot.** -/
noncomputable def slotBlkG (G : ECGad) (v : Fin (n + 2)) : D.SlotG G v → Finset (B × ECQ2)
  | Sum.inl i => (D.kind v).blk ×ˢ {dq i}
  | Sum.inr (m, l) => {D.lay.lblk (D.seg v m)} ×ˢ G.supp l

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

end GSpec

end CompiledEC

end HilbertMB
