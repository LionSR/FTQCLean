/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Kit
import FTQCLean.FT.ExRec.Hilbert.Memory.FTEC
import FTQCLean.FT.Generic.Compiled.CompileRect

/-!
# The EC gadget of the Steane kit is fault tolerant

Every realization of the EC gadget of the Steane kit alone, with an environment, is a
realization of the Steane EC gadget `MemEC.ecOp` in the sense of `MemEC.GadRealE`; Theorem 12.5
for these realizations (`MemEC.cmFtGad_isECbE`) gives the ECRP and the ECCP for the code of a
block.

## Main definitions

* `SteaneKit.SlotGad.slotProg`: the program of the locations `MemEC.QOp` of a gadget on the
  qubits of a block, with one slot of memory per qubit.
* `SteaneKit.SlotGad.toGadRealE`: a realization of such a program as a `MemEC.GadRealE` of the
  gadget.

## Main statements

* `SteaneKit.SlotGad.exists_chain_eq_pOp`: the Kraus operators of the paths of a realization
  are those of the composition of its locations.
* `SteaneKit.ec_exists_gadRealE`: a realization of the EC gadget alone is a `MemEC.GadRealE`.
* `SteaneKit.steane_ecFT`: **the EC gadget of the Steane kit is fault tolerant**, `t = 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.17, 10.18, Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

namespace SlotGad

/-! ### Locations placed with a memory of one slot per qubit -/

section Slot

variable {α V R : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)

/-- The outcome of a location read from that of the location placed with one slot of memory per
qubit. -/
def slotO : (a : QOp α R) → (slotOp ι rd a).O → a.O
  | .prep _, o => o
  | .had _, o => o
  | .cx _ _, o => o
  | .meas _ _, o => o
  | .measX _ _, o => o
  | .pauli _ _, o => o
  | .phase _ _, o => o
  | .inj _, o => o

/-- The outcome of the placed location of an outcome of a location. -/
def slotI : (a : QOp α R) → a.O → (slotOp ι rd a).O
  | .prep _, o => o
  | .had _, o => o
  | .cx _ _, o => o
  | .meas _ _, o => o
  | .measX _ _, o => o
  | .pauli _ _, o => o
  | .phase _ _, o => o
  | .inj _, o => o

/-- The outcomes of a location and of the placed location correspond one to one. -/
theorem slotO_eq_iff : ∀ (a : QOp α R) (o : (slotOp ι rd a).O) (o' : a.O),
    slotO ι rd a o = o' ↔ o = slotI ι rd a o'
  | .prep _, _, _ => Iff.rfl
  | .had _, _, _ => Iff.rfl
  | .cx _ _, _, _ => Iff.rfl
  | .meas _ _, _, _ => Iff.rfl
  | .measX _ _, _, _ => Iff.rfl
  | .pauli _ _, _, _ => Iff.rfl
  | .phase _ _, _, _ => Iff.rfl
  | .inj _, _, _ => Iff.rfl

/-- **The memory update of a placed location, read through `rd`, is that of the location**, when
its measurements write the slots their records are read from. -/
theorem rd_slotOp_upd : ∀ (a : QOp α R), LensOK ι rd a →
    ∀ (m : V → F2) (o : (slotOp ι rd a).O),
      rd ((slotOp ι rd a).upd m o) = a.upd (rd m) (slotO ι rd a o)
  | .prep _, _, _, _ => rfl
  | .had _, _, _, _ => rfl
  | .cx _ _, _, _, _ => rfl
  | .meas x w, h, m, o => h x w (Or.inl rfl) m o
  | .measX x w, h, m, o => h x w (Or.inr rfl) m o
  | .pauli _ _, _, _, _ => rfl
  | .phase _ _, _, _, _ => rfl
  | .inj _, _, _, _ => rfl

end Slot

section SlotId

variable {V R : Type} [DecidableEq V] (rd : (V → F2) → R)

/-- A location placed along the identity acts on the qubits of the location. -/
theorem slotOp_id_supp : ∀ a : QOp V R, (slotOp id rd a).supp = a.supp
  | .prep _ => rfl
  | .had _ => rfl
  | .cx _ _ => rfl
  | .meas _ _ => rfl
  | .measX _ _ => rfl
  | .pauli _ _ => rfl
  | .phase _ _ => rfl
  | .inj _ => rfl

variable [Fintype V]

/-- **A location placed along the identity has the instrument of the location**, its controls
reading the memory through `rd`. -/
theorem slotOp_id_gate : ∀ (a : QOp V R) (m : V → F2) (o : (slotOp id rd a).O),
    (slotOp id rd a).gate m o = a.gate (rd m) (slotO id rd a o)
  | .prep _, _, _ => rfl
  | .had _, _, _ => rfl
  | .cx _ _, _, _ => rfl
  | .meas _ _, _, _ => rfl
  | .measX _ _, _, _ => rfl
  | .pauli _ _, _, _ => rfl
  | .phase _ _, _, _ => rfl
  | .inj _, _, _ => rfl

end SlotId

/-! ### Paths of a realization as paths of the chain of its locations -/

/-- The location `l` of a circuit of `n + 2` locations, the locations after the last being the
last. -/
def clampLoc (n l : ℕ) : Fin (n + 2) :=
  ⟨min l (n + 1), by omega⟩

/-- The location `l` of a circuit of `n + 2` locations is `l` for `l < n + 2`. -/
theorem clampLoc_val {n l : ℕ} (h : l < n + 2) : (clampLoc n l).val = l := by
  simp only [clampLoc]
  omega

/-- The location `0 + l` of a circuit of `n + 2` locations is `l` for `l < n + 2`. -/
theorem clampLoc_zero_add_val {n l : ℕ} (h : l < n + 2) : (clampLoc n (0 + l)).val = l := by
  simp only [clampLoc]
  omega

section Chain

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {E : Type} [Fintype E] [DecidableEq E] {F : Finset (Fin (n + 2))} (r : C.ViewRealization E F)

/-- A path through a list of locations is a path through an equal list. -/
theorem exists_pOp_of_eq {l l' : List (Fin (n + 2))} (h : l = l') (m : M) (p : r.PIdx l') :
    ∃ p' : r.PIdx l, r.pOp l m p' = r.pOp l' m p ∧ r.pNxt l m p' = r.pNxt l' m p := by
  subst h
  exact ⟨p, rfl, rfl⟩

/-- A Kraus operator of a location is a Kraus operator of an equal location. -/
theorem exists_loc_of_eq {j x : Fin (n + 2)} (h : j = x) (m : M) (k : r.I x) :
    ∃ k' : ((r.loc j).fam m).idx, ((r.loc j).fam m).op k' = r.op x (C.gate x m) k ∧
      (r.loc j).nxt m k' = C.upd x m (r.outc x (C.gate x m) k) := by
  subst h
  exact ⟨k, rfl, rfl⟩

/-- **The paths through the first `m` locations are paths of the chain of the locations**: the
Kraus operator of a path is a Kraus operator of the composition of the first `m` locations of
the realization, with the same memory after it. -/
theorem exists_chain_eq_pOp :
    ∀ m ≤ n + 2, ∀ (s : M) (p : r.PIdx ((List.finRange (n + 2)).take m)),
    ∃ q : ((CKFam.chain (fun l => r.loc (clampLoc n l)) 0 m).fam s).idx,
      ((CKFam.chain (fun l => r.loc (clampLoc n l)) 0 m).fam s).op q =
          r.pOp ((List.finRange (n + 2)).take m) s p ∧
        (CKFam.chain (fun l => r.loc (clampLoc n l)) 0 m).nxt s q =
          r.pNxt ((List.finRange (n + 2)).take m) s p
  | 0, _, _, _ => ⟨(), rfl, rfl⟩
  | m + 1, hm, s, p => by
    have hx : m < (List.finRange (n + 2)).length := by
      rw [List.length_finRange]
      omega
    obtain ⟨p', hop, hnxt⟩ := exists_pOp_of_eq r (List.take_succ_eq_append_getElem hx).symm s p
    obtain ⟨p₁, p₂, rfl⟩ : ∃ (p₁ : r.PIdx ((List.finRange (n + 2)).take m))
        (p₂ : r.PIdx [(List.finRange (n + 2))[m]]), p' = r.pJoin _ _ p₁ p₂ :=
      ⟨((r.pJoinEquiv _ _).symm p').1, ((r.pJoinEquiv _ _).symm p').2,
        ((r.pJoinEquiv _ _).apply_symm_apply p').symm⟩
    rw [r.pOp_pJoin] at hop
    rw [r.pNxt_pJoin] at hnxt
    obtain ⟨q₁, hq₁, hn₁⟩ := exists_chain_eq_pOp m (by omega) s p₁
    obtain ⟨k, hk, hkn⟩ := exists_loc_of_eq r (j := clampLoc n (0 + m))
      (x := (List.finRange (n + 2))[m]) (Fin.ext (by
        rw [clampLoc_val (by omega), List.getElem_finRange]
        simp)) ((CKFam.chain (fun l => r.loc (clampLoc n l)) 0 m).nxt s q₁) p₂.1
    refine ⟨⟨q₁, k⟩, ?_, ?_⟩
    · refine Eq.trans ?_ hop
      change ((r.loc (clampLoc n (0 + m))).fam _).op k * _ = 1 * _ * _
      rw [hk, hq₁, hn₁, Matrix.one_mul]
    · refine Eq.trans ?_ hnxt
      change (r.loc (clampLoc n (0 + m))).nxt _ k = _
      rw [hkn, hn₁]
      rfl

end Chain

/-! ### Programs of locations placed along the identity -/

section Prog

variable {V R : Type} [DecidableEq V] {n : ℕ} {op : ℕ → QOp V R}
  {rd : (V → F2) → R} {hinj : ∀ i : Fin (n + 2), InjOK u (slotOp id rd (op i.val))}
  {hcx : ∀ i : Fin (n + 2), CxNe (slotOp id rd (op i.val))}

variable (op rd hinj hcx) in
/-- **The program of the locations `op 0, …, op (n + 1)`** on the qubits `V`, with one slot of
memory per qubit read through `rd`. -/
abbrev slotProg : Prog (alphabet u) V (V → F2) n :=
  progOf (fun i : Fin (n + 2) => slotOp id rd (op i.val)) hinj hcx

/-- The outcome of the location `j` of the program as an outcome of the location `op l`,
`l = j`. -/
def pO (j : Fin (n + 2)) {l : ℕ} (h : j.val = l)
    (o : (alphabet u).O ((slotProg op rd hinj hcx).sh j)) : (op l).O :=
  cast (congrArg (fun t => (op t).O) h)
    (slotO id rd (op j.val) (SteaneKit.toO (slotOp id rd (op j.val)) (hinj j) o))

/-- The outcome of the location `j` of the program of an outcome of the location `op l`,
`l = j`. -/
def pI (j : Fin (n + 2)) {l : ℕ} (h : j.val = l) (o : (op l).O) :
    (alphabet u).O ((slotProg op rd hinj hcx).sh j) :=
  ofO (slotOp id rd (op j.val)) (hinj j)
    (slotI id rd (op j.val) (cast (congrArg (fun t => (op t).O) h.symm) o))

/-- The outcomes of the location `j` of the program and of the location `op l`, `l = j`,
correspond one to one. -/
theorem pO_eq_iff (j : Fin (n + 2)) {l : ℕ} (h : j.val = l)
    (o : (alphabet u).O ((slotProg op rd hinj hcx).sh j)) (o' : (op l).O) :
    pO j h o = o' ↔ o = pI j h o' := by
  subst h
  change slotO id rd _ (SteaneKit.toO _ _ o) = o' ↔ o = ofO _ _ (slotI id rd _ o')
  rw [slotO_eq_iff]
  constructor
  · intro h
    exact (ofO_toO _ _ o).symm.trans (congrArg (ofO _ _) h)
  · intro h
    subst h
    exact toO_ofO _ _ _

/-- The location `j` of the program acts on the qubits of `op l`, `l = j`. -/
theorem slotProg_blk (j : Fin (n + 2)) {l : ℕ} (h : j.val = l) :
    (slotProg op rd hinj hcx).blk j = (op l).supp := by
  subst h
  exact (progOf_blk _ hinj hcx j).trans (slotOp_id_supp rd _)

variable [Fintype V] {Out : Type} {ψ : (V → F2) → ℂ} {hψ : star ψ ⬝ᵥ ψ = 1}
  {m0 : V → F2} {read : (V → F2) → (V → F2) → Out}

/-- **The instrument of the location `j` of the circuit of the program is that of `op l`**,
`l = j`, its controls reading the memory through `rd`. -/
theorem slotProg_gate (j : Fin (n + 2)) {l : ℕ} (h : j.val = l) (m : V → F2)
    (o : (alphabet u).O ((slotProg op rd hinj hcx).sh j)) :
    ((slotProg op rd hinj hcx).cm ψ hψ m0 read).gate j m o = (op l).gate (rd m) (pO j h o) := by
  subst h
  exact (progOf_gate _ hinj hcx ψ hψ m0 read j m o).trans (slotOp_id_gate rd _ m _)

/-- **The memory update of the location `j` of the circuit of the program, read through `rd`,
is that of `op l`**, `l = j`, when the measurements write the slots their records are read
from. -/
theorem rd_slotProg_upd (hl : ∀ l, LensOK id rd (op l)) (j : Fin (n + 2)) {l : ℕ}
    (h : j.val = l) (m : V → F2) (o : (alphabet u).O ((slotProg op rd hinj hcx).sh j)) :
    rd (((slotProg op rd hinj hcx).cm ψ hψ m0 read).upd j m o) =
      (op l).upd (rd m) (pO j h o) := by
  subst h
  exact (congrArg rd (progOf_upd _ hinj hcx ψ hψ m0 read j m o)).trans
    (rd_slotOp_upd id rd _ (hl j.val) m _)

/-- **A realization of a program of locations placed along the identity is a realization of the
gadget `op`** (`MemEC.GadRealE`): its location `l` is the location `l` of the realization, the
outcomes read as outcomes of `op l`, and the faulty locations are those of the realization. -/
noncomputable def toGadRealE {E : Type} [Fintype E] [DecidableEq E] {F : Finset (Fin (n + 2))}
    (r : ((slotProg op rd hinj hcx).cm ψ hψ m0 read).ViewRealization E F)
    (hr : ∀ i m k, RegLocal (r.op i (((slotProg op rd hinj hcx).cm ψ hψ m0 read).gate i m) k)
      ((slotProg op rd hinj hcx).blk i))
    (hl : ∀ l, LensOK id rd (op l)) :
    GadRealE op (n + 2) (V → F2) E (F.image Fin.val) where
  rd := rd
  f l := r.loc (clampLoc n l)
  a0 := 0
  outc l mr k := if h : l < n + 2 then
      pO (clampLoc n (0 + l)) (clampLoc_zero_add_val h)
        (r.outc _ (((slotProg op rd hinj hcx).cm ψ hψ m0 read).gate _ mr) k)
    else defO (op l)
  rd_nxt l hl' mr k := by
    simp only [hl', ↓reduceDIte]
    exact rd_slotProg_upd (ψ := ψ) (hψ := hψ) (m0 := m0) (read := read) hl _ _ mr _
  loc_local l hl' mr k e e' := by
    rw [← slotProg_blk (hinj := hinj) (hcx := hcx) _ (clampLoc_zero_add_val hl')]
    exact hr _ mr k e e'
  loc_ideal l hl' hF mr := by
    have hy : clampLoc n (0 + l) ∉ F := fun hm =>
      hF (Finset.mem_image.2 ⟨_, hm, clampLoc_zero_add_val hl'⟩)
    simp only [hl', ↓reduceDIte]
    exact idealCM_transport
      (G := ((slotProg op rd hinj hcx).cm ψ hψ m0 read).gateK (clampLoc n (0 + l)) mr)
      (G' := (op l).gateK (rd mr))
      (pO _ (clampLoc_zero_add_val hl')) (pI _ (clampLoc_zero_add_val hl'))
      (pO_eq_iff _ (clampLoc_zero_add_val hl'))
      (fun o => slotProg_gate (ψ := ψ) (hψ := hψ) (m0 := m0) (read := read) _
        (clampLoc_zero_add_val hl') mr o) (r.ideal _ hy mr)

/-- **The Kraus operators of the paths of a realization of a program of locations placed along
the identity are Kraus operators of a realization of the gadget `op`** whose faulty locations
are those of the realization. -/
theorem exists_gadRealE {N : ℕ} (hN : n + 2 = N) {E : Type} [Fintype E] [DecidableEq E]
    {F : Finset (Fin (n + 2))}
    (r : ((slotProg op rd hinj hcx).cm ψ hψ m0 read).ViewRealization E F)
    (hr : ∀ i m k, RegLocal (r.op i (((slotProg op rd hinj hcx).cm ψ hψ m0 read).gate i m) k)
      ((slotProg op rd hinj hcx).blk i))
    (hl : ∀ l, LensOK id rd (op l)) (s : V → F2) (p : r.PIdx (List.finRange (n + 2))) :
    ∃ (G : GadRealE op N (V → F2) E (F.image Fin.val)) (q : (G.gad.fam s).idx),
      (G.gad.fam s).op q = r.pOp (List.finRange (n + 2)) s p := by
  subst hN
  obtain ⟨p', hp'⟩ := exists_pOp_of_eq r
    (List.take_of_length_le (List.length_finRange.le)) s p
  obtain ⟨q, hq, -⟩ := exists_chain_eq_pOp r _ le_rfl s p'
  exact ⟨toGadRealE r hr hl, q, hq.trans hp'.1⟩

end Prog

/-- The measurements of the EC gadget write the slots of the block read by `ecRd1`. -/
theorem ecRd1_lensOK (l : ℕ) : LensOK id ecRd1 (ecOp l) := by
  intro x w hx m o
  obtain ⟨c, t, rfl, rfl⟩ := ecOp_meas l hx
  funext c' p
  simp only [ecRd1, id, Function.update_apply, ecSlot_inj]
  by_cases hc : c' = c
  · subst hc
    simp [Function.update_apply, ecRd1]
  · simp [hc, ecRd1]

end SlotGad

/-- **A realization of the EC gadget of the Steane kit alone is a realization of the Steane EC
gadget**: the Kraus operators of its paths are Kraus operators of a `MemEC.GadRealE` of
`MemEC.ecOp` whose faulty locations are those of the realization. -/
theorem ec_exists_gadRealE {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ne + 2))} (r : (steaneKit u).ecC.ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i ((steaneKit u).ecC.gate i m) k) ((steaneKit u).ec.blk i))
    (s : MQ → F2) (p : r.PIdx (List.finRange ((steaneKit u).ne + 2))) :
    ∃ (G : GadRealE ecOp 226 (MQ → F2) R (F.image Fin.val)) (q : (G.gad.fam s).idx),
      (G.gad.fam s).op q = r.pOp (List.finRange ((steaneKit u).ne + 2)) s p := by
  exact SlotGad.exists_gadRealE (n := (steaneKit u).ne) (N := 226) (op := ecOp) (rd := ecRd1)
    (hinj := fun i => injOK_ecQ i.val) (hcx := fun i => cxNe_ecQ i.val) rfl r hr
    SlotGad.ecRd1_lensOK s p

/-- **The EC gadget of the Steane kit is fault tolerant** (Gottesman, Definitions 10.17, 10.18,
Theorem 12.5, `t = 1`). -/
theorem steane_ecFT : (steaneKit u).ECFT 1 := fun r hr e₀ s p => by
  obtain ⟨G, q, hq⟩ := ec_exists_gadRealE r hr s p
  have h := cmFtGad_isECbE DepthOne.sFrame_isMinWeight (z := DepthOne.sZero)
    ((0, e₀) : EME _) G s q
  rw [hq, Finset.card_image_of_injective _ Fin.val_injective] at h
  exact isECb_of_blkOpM _ e₀ h

end SteaneKit

end HilbertMB
