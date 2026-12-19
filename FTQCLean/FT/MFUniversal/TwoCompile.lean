/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCompiledECLevel
import FTQCLean.FT.MFUniversal.WireSpec
import FTQCLean.FT.MFUniversal.TwoCode
/-!
# `FT(C)` of a circuit with classical wires, with two codes (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–290): in the measurement-free protocol the qubits are
encoded in a quantum code and the bits holding classical data in a classical code. This file
compiles a circuit with classical wires (`WSpec`) into a circuit with classical wires of the
next level: every wire `w` becomes a block of wires `(w, x)`, `x : X`; every location becomes
the locations of its gadget, followed by the locations of the EC gadget of the code of every
wire leaving it. The gadgets (`WGad`) and the two codes (`WCode`) are parameters.

## Main definitions

* `FTIx`: the locations of a compiled circuit in time order (`FTIx.locEq`, `FTIx.emb`), for any
  wires of the locations `blk`, EC gadgets of `N` locations and gadgets of `M + 1` locations.
* `WCode X Rb`: the codes of a qubit and of a bit on the wires `X`, with the classical decoding
  of the final readout.
* `WCode.codeE`: the codes of the blocks with the environments in the syndrome registers.
* `WGad W X`: gadgets as lists of locations with classical wires; `WGad.WF`: they are well
  typed, act on the blocks of their locations, and write copies onto bits they reset;
  `WGad.Correct`: the EC gadgets satisfy the ECRP and ECCP, the gadgets the GPP and the GCP up
  to the labels, for chains of block-local faults and coherently ideal locations.
* `WSpec.ft`: the compiled circuit.

## Main statements

* `WLoc.spanLE_map_liftK`: the labelled Kraus operators of a location placed on other wires.
* `WSpec.ft_ok`, `WSpec.ft_fresh`, `WSpec.ftInput_norm`: the compiled circuit is a circuit with
  classical wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.5, 10.6,
10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-! ### The locations of a compiled circuit -/

namespace FTIx

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] (blk : Fin (n + 2) → Finset B)
  (N M : ℕ)

/-- The links leaving the location `v`. -/
def outs (v : Fin (n + 2)) : Finset (Layout.ULink blk) :=
  MBSim.outL (Layout.ofUses blk) v

/-- The number of links leaving the location `v`. -/
def cnt (v : Fin (n + 2)) : ℕ :=
  (outs blk v).card

/-- **The order of the EC gadgets after the location `v`** in the compiled circuit. -/
noncomputable def segL (v : Fin (n + 2)) : List (Layout.ULink blk) :=
  (outs blk v).toList.reverse

theorem length_segL (v : Fin (n + 2)) : (segL blk v).length = cnt blk v := by
  simp [segL, cnt]

/-- The `m`-th link leaving `v`, in the order of the compiled circuit. -/
noncomputable def seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) : Layout.ULink blk :=
  (segL blk v).get (Fin.cast (length_segL blk v).symm m)

theorem seg_mem (v : Fin (n + 2)) (m : Fin (cnt blk v)) : seg blk v m ∈ outs blk v := by
  have h := List.get_mem (segL blk v) (Fin.cast (length_segL blk v).symm m)
  exact Finset.mem_toList.1 (List.mem_reverse.1 h)

theorem prod_seg (v : Fin (n + 2)) (m : Fin (cnt blk v)) :
    (Layout.ofUses blk).W.prod (seg blk v m) = v :=
  (Finset.mem_filter.1 (seg_mem blk v m)).2

theorem seg_injective (v : Fin (n + 2)) : Function.Injective (seg blk v) := by
  intro m m' h
  have hnd : (segL blk v).Nodup := List.nodup_reverse.2 (Finset.nodup_toList _)
  have := hnd.get_inj_iff.1 h
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- The position of a link among the links leaving its producer. -/
noncomputable def segIdx (k : Layout.ULink blk) :
    Fin (cnt blk ((Layout.ofUses blk).W.prod k)) :=
  ⟨(segL blk ((Layout.ofUses blk).W.prod k)).idxOf k, by
    rw [← length_segL]
    refine List.idxOf_lt_length_iff.2 ?_
    simp [segL, outs, MBSim.outL]⟩

theorem seg_segIdx (k : Layout.ULink blk) :
    seg blk ((Layout.ofUses blk).W.prod k) (segIdx blk k) = k := by
  simp [seg, segIdx]

/-- The number of locations of the compiled circuit for the location `v`: the `M + 1` locations
of its gadget, and `N` locations for the EC gadget of each link leaving it. -/
def len (v : Fin (n + 2)) : ℕ :=
  (M + 1) + cnt blk v * N

/-- **The locations of the compiled circuit for the location `v`**: a location of its gadget,
or a location of the EC gadget of a link leaving it. -/
abbrev Slot (v : Fin (n + 2)) : Type :=
  Fin (M + 1) ⊕ (Fin (cnt blk v) × Fin N)

/-- The slots in time order. -/
def slotE (v : Fin (n + 2)) : Slot blk N M v ≃ Fin (len blk N M v) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem slotE_inl (v : Fin (n + 2)) (i : Fin (M + 1)) :
    (slotE blk N M v (Sum.inl i) : ℕ) = i :=
  rfl

theorem slotE_inr (v : Fin (n + 2)) (m : Fin (cnt blk v)) (l : Fin N) :
    (slotE blk N M v (Sum.inr (m, l)) : ℕ) = (M + 1) + (l + N * m) :=
  rfl

/-- The number of locations of the compiled circuit. -/
def total : ℕ :=
  ∑ v, len blk N M v

/-- The compiled circuit has `n1 + 2` locations. -/
def n1 : ℕ :=
  total blk N M - 2

theorem total_eq : total blk N M = n1 blk N M + 2 := by
  have h : 2 ≤ total blk N M := by
    have h1 : ∑ _v : Fin (n + 2), 1 ≤ total blk N M := Finset.sum_le_sum fun v _ => by
      simp only [len]
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  rw [n1]
  omega

/-- **The locations of the compiled circuit**, in time order: for every location `v` of the
circuit, the locations of its gadget, then the EC gadgets of the links leaving it. -/
def locEq : Fin (n1 blk N M + 2) ≃ Σ v, Slot blk N M v :=
  (finCongr (total_eq blk N M).symm).trans
    (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun v => (slotE blk N M v).symm))

/-- The number of locations of the compiled circuit for the location `u` (`0` past the end). -/
def lenN (u : ℕ) : ℕ :=
  if h : u < n + 2 then len blk N M ⟨u, h⟩ else 0

/-- **The first location of the compiled circuit for the location `v`.** -/
def start (v : ℕ) : ℕ :=
  ∑ u ∈ range v, lenN blk N M u

theorem start_succ (v : ℕ) : start blk N M (v + 1) = start blk N M v + lenN blk N M v :=
  Finset.sum_range_succ _ _

theorem locEq_symm_val (v : Fin (n + 2)) (s : Slot blk N M v) :
    ((locEq blk N M).symm ⟨v, s⟩ : ℕ) = start blk N M v + slotE blk N M v s := by
  have h : ∑ i : Fin v, len blk N M (Fin.castLE v.isLt.le i) = start blk N M v := by
    rw [start, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lenN, show (i : ℕ) < n + 2 by omega]
    rfl
  have e1 : ((locEq blk N M).symm ⟨v, s⟩ : ℕ) =
      (finSigmaFinEquiv (n := len blk N M) ⟨v, slotE blk N M v s⟩ : ℕ) :=
    rfl
  rw [e1, finSigmaFinEquiv_apply, h]

/-- The location of the compiled circuit of a slot. -/
def pos (v : Fin (n + 2)) (s : Slot blk N M v) : Fin (n1 blk N M + 2) :=
  (locEq blk N M).symm ⟨v, s⟩

theorem locEq_pos (v : Fin (n + 2)) (s : Slot blk N M v) :
    locEq blk N M (pos blk N M v s) = ⟨v, s⟩ :=
  (locEq blk N M).apply_symm_apply _

/-- **The location of `FT(C)` of each slot**: the location `i` of the gadget of `v`, or the
location `l` of the EC gadget of the `m`-th link leaving `v`. -/
noncomputable def slotSite (v : Fin (n + 2)) :
    Slot blk N M v → Site n (Layout.ULink blk) (Fin N) (Fin (M + 1))
  | Sum.inl i => DagExRec.Site.gad v i
  | Sum.inr (m, l) => DagExRec.Site.ec (seg blk v m) l

theorem slotSite_injective : ∀ x y : Σ v, Slot blk N M v,
    slotSite blk N M x.1 x.2 = slotSite blk N M y.1 y.2 → x = y
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inl i'⟩, h => by
    simp only [slotSite, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inr (m, l)⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inl i⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inr (m', l')⟩, h => by
    obtain ⟨hk, rfl⟩ := DagExRec.Site.ec_injective2 h
    have hv : v = v' := by rw [← prod_seg blk v m, hk, prod_seg]
    subst hv
    rw [seg_injective blk v hk]

/-- **The embedding of the locations of the compiled circuit into the locations of `FT(C)`.** -/
noncomputable def emb :
    Fin (n1 blk N M + 2) ↪ Site n (Layout.ULink blk) (Fin N) (Fin (M + 1)) where
  toFun p := slotSite blk N M (locEq blk N M p).1 (locEq blk N M p).2
  inj' _ _ h := (locEq blk N M).injective (slotSite_injective blk N M _ _ h)

theorem emb_pos (v : Fin (n + 2)) (s : Slot blk N M v) :
    emb blk N M (pos blk N M v s) = slotSite blk N M v s := by
  change slotSite blk N M (locEq blk N M (pos blk N M v s)).1 _ = _
  rw [locEq_pos]

/-- The first location of the EC gadget of the link `k`. -/
noncomputable def ecStart (k : Layout.ULink blk) : ℕ :=
  start blk N M ((Layout.ofUses blk).W.prod k) + (M + 1) + N * (segIdx blk k)

/-- The location of the compiled circuit of a slot is the first location of `v` shifted by the
place of the slot. -/
theorem pos_val (v : Fin (n + 2)) (s : Slot blk N M v) :
    (pos blk N M v s : ℕ) = start blk N M v + slotE blk N M v s :=
  locEq_symm_val blk N M v s

/-- Every location of the compiled circuit is the location of a slot. -/
theorem exists_pos (p : Fin (n1 blk N M + 2)) :
    ∃ x : Σ v, Slot blk N M v, pos blk N M x.1 x.2 = p :=
  ⟨locEq blk N M p, (locEq blk N M).symm_apply_apply p⟩

/-- **A location of the compiled circuit between two slots of `v` is a slot of `v`**, placed
between them. -/
theorem exists_pos_of_lt {v : Fin (n + 2)} {s₁ s₂ : Slot blk N M v} {p : Fin (n1 blk N M + 2)}
    (h₁ : (pos blk N M v s₁ : ℕ) < p) (h₂ : (p : ℕ) < pos blk N M v s₂) :
    ∃ s, p = pos blk N M v s ∧ (slotE blk N M v s₁ : ℕ) < slotE blk N M v s ∧
      (slotE blk N M v s : ℕ) < slotE blk N M v s₂ := by
  rw [pos_val] at h₁ h₂
  have hlt := (slotE blk N M v s₂).isLt
  refine ⟨(slotE blk N M v).symm ⟨p - start blk N M v, by omega⟩, Fin.ext ?_, ?_⟩ <;>
    simp only [pos_val, Equiv.apply_symm_apply] <;> omega

end FTIx

/-! ### Locations placed on other wires -/

namespace Wire

variable {W W' : Type} [DecidableEq W] [DecidableEq W']

/-- **A value of the wires `ι '' D` is recovered from its values on the wires `D`**, read
along `ι`. -/
theorem labOf_extend_labOf_comp (ι : W ↪ W') {D : Finset W} {D' : Finset W'}
    (hD : D.map ι = D') (b : Lab D') :
    labOf D' (Function.extend ι (labOf D (b.val ∘ ι)).val 0) = b := by
  subst hD
  rw [show labOf D (b.val ∘ ι) = labPull ι D b from labOf_val D (labPull ι D b)]
  exact (labOf_val _ (labPush ι D (labPull ι D b))).trans ((labEquiv ι D).right_inv b)

variable [Fintype W] [Fintype W']

/-- Every Kraus operator `U' P_b` of a gate reading the wires `ι '' D` is a Kraus operator
`U P_a` of the gate reading the wires `D`, placed on the wires `ι w`. -/
theorem exists_liftI_mul_projOn (ι : W ↪ W') {U : Matrix (W → F2) (W → F2) ℂ}
    {U' : Matrix (W' → F2) (W' → F2) ℂ} (hU : liftI ι U = U') {D : Finset W} {D' : Finset W'}
    (hD : D.map ι = D') (b : Lab D') :
    ∃ a : Lab D, liftI ι (U * projOn D a) = U' * projOn D' b :=
  ⟨_, (liftI_mul_projOn ι hU hD _).trans (by rw [labOf_extend_labOf_comp ι hD b])⟩

/-- Every Kraus operator `|ζ'⟩⟨b|` on the wires `ι '' S` is a Kraus operator `|ζ⟩⟨a|` on the
wires `S`, placed on the wires `ι w`. -/
theorem exists_liftI_eraseOp (ι : W ↪ W') {S : Finset W} {S' : Finset W'} (hS : S.map ι = S')
    {ζ : Lab S → ℂ} {ζ' : Lab S' → ℂ} (hζ : ∀ σ, ζ' (labOf S' σ) = ζ (labOf S (σ ∘ ι)))
    (b : Lab S') : ∃ a : Lab S, liftI ι (eraseOp S ζ a) = eraseOp S' ζ' b :=
  ⟨_, (liftI_eraseOp ι hS hζ _).trans (by rw [labOf_extend_labOf_comp ι hS b])⟩

end Wire

namespace WLoc

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **The ideal channel of a location placed on other wires**, converse of
`WLoc.spanLE_liftK_map`: every labelled Kraus operator of the placed location is a combination
of the Kraus operators of the location placed on the wires `ι w`. -/
theorem spanLE_map_liftK (ι : W ↪ W') (k : WLoc W) :
    KFam.SpanLE (k.map ι).fam (liftK ι k.fam) := by
  suffices h : ∀ b, ∃ a, liftI ι (k.fam.op a) = (k.map ι).fam.op b from fun b => by
    obtain ⟨a, ha⟩ := h b
    rw [← ha]
    exact Submodule.subset_span ⟨a, rfl⟩
  cases k with
  | idle S => exact exists_liftI_mul_projOn ι (liftI_one _) (Finset.map_empty ι)
  | hold S => exact exists_liftI_mul_projOn ι (liftI_one _) rfl
  | cnot x y =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι x y) (offImg_cnotMap ι x y))
      (Finset.map_empty ι)
  | had x =>
    have hU : liftI ι (on1 x hadM) = on1 (ι x) hadM := by
      rw [on1_eq_ctl1, on1_eq_ctl1]
      exact liftI_ctl1 ι (Finset.map_empty ι) x fun _ => rfl
    exact exists_liftI_mul_projOn ι hU (Finset.map_empty ι)
  | prep S ζ =>
    exact exists_liftI_eraseOp ι rfl (ζ := ζ) (ζ' := fun s => ζ (labPull ι S s))
      fun σ => by simp only [labPull_labOf_map]
  | reset c =>
    exact exists_liftI_eraseOp ι (Finset.map_singleton ι c)
      (ζ := fun s => if s.val c = 0 then 1 else 0)
      (ζ' := fun s => if s.val (ι c) = 0 then 1 else 0) fun σ => by simp [labOf]
  | copy q c =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι q c) (offImg_cnotMap ι q c))
      (by rw [Finset.map_insert, Finset.map_singleton])
  | bgate S g =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (bgMap_comp ι S g) (offImg_bgMap ι S _)) rfl
  | cpauli S q x y =>
    exact exists_liftI_mul_projOn ι
      (liftI_ctl1 ι rfl q fun σ => by simp only [labPull_labOf_map]) rfl
  | cphase c q j =>
    exact exists_liftI_mul_projOn ι (liftI_ctl1 ι (toFinset_optionMap ι c).symm q fun σ => by
      simp only [forall_toFinset_optionMap_iff]) (toFinset_optionMap ι c).symm

omit [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] in
/-- A placed location is a copy only if the location is a copy between the wires read back. -/
theorem exists_eq_copy_of_map_eq_copy {ι : W ↪ W'} {k : WLoc W} {q c : W'}
    (h : k.map ι = copy q c) : ∃ q₀ c₀, k = copy q₀ c₀ ∧ ι q₀ = q ∧ ι c₀ = c := by
  cases k with
  | copy q₀ c₀ =>
    simp only [map, copy.injEq] at h
    exact ⟨q₀, c₀, rfl, h⟩
  | _ => simp [map] at h

end WLoc

/-! ### Two codes and their gadgets -/

/-- **The codes of the wires of one level** (Gottesman, Section 15.3.1, p. 287): the code
`code false` of a qubit and the code `code true` of a bit, both on the wires `X` of a block
with the syndrome register `Rb`, and the classical decoding `rd b` of the readout of a block:
the \*-decoder maps a basis state `y` of the block to logical basis states `rd b y` only. -/
structure WCode (X Rb : Type) [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] where
  /-- The code of a qubit (`false`) and of a bit (`true`). -/
  code : Bool → BlockCode (X → F2) F2 Rb
  /-- The classical decoding of the readout of a block. -/
  rd : Bool → (X → F2) → F2
  /-- Decoding a basis state gives the logical basis state of its classical decoding. -/
  reads : ∀ b l r y, (code b).D (l, r) y ≠ 0 → rd b y = l

/-- **The codes of the blocks with the environments of their wires in the syndrome
registers**: the block of the wire `w` carries the code of a bit or of a qubit, extended by
the environments of its wires, the trivial syndrome having the environments `e`. -/
noncomputable def WCode.codeE {W X Rb : Type} [Fintype X] [DecidableEq X] [Fintype Rb]
    [DecidableEq Rb] (Wc : WCode X Rb) (bit : W → Bool) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e : W × X → Eb) (w : W) :
    BlockCode ((X → F2) × (X → Eb)) F2 (Rb × (X → Eb)) :=
  (Wc.code (bit w)).envExt (X → Eb) fun x => e (w, x)

/-- **Gadgets of one level as lists of locations with classical wires** (Gottesman,
Section 15.3.1): the EC gadget `ec b` of a qubit block (`b = false`) and of a bit block
(`b = true`), `N` locations on the wires `X` of the block; the gadget `gad k` of every
location `k` on the wires `W`, `M + 1` locations on the wires `W × X`; and the bits `xbit`
among the wires of a qubit block (all wires of a bit block are bits). Shorter gadgets are
padded by idle locations on no wire. -/
structure WGad (W X : Type) where
  /-- The number of locations of an EC gadget. -/
  N : ℕ
  /-- The gadget of a location has `M + 1` locations. -/
  M : ℕ
  /-- The bits among the wires of a qubit block. -/
  xbit : X → Bool
  /-- The EC gadgets of a qubit block and of a bit block. -/
  ec : Bool → ℕ → WLoc X
  /-- The gadget of each location. -/
  gad : WLoc W → ℕ → WLoc (W × X)

namespace WGad

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (G : WGad W X)

/-- **The bits of the next level**: all wires of the block of a bit, and the bits among the
wires of the block of a qubit. -/
def bit1 (bit : W → Bool) (p : W × X) : Bool :=
  bit p.1 || G.xbit p.2

/-- **The gadgets are well formed** for the bits `bit` of the wires `W` and the locations
`dom`: their locations are well typed, the gadget of a location acts on the blocks of the wires
of the location, and every copy inside a gadget writes onto a bit reset earlier in the same
gadget and not touched in between. -/
structure WF (bit : W → Bool) (dom : Set (WLoc W)) : Prop where
  ec_ok : ∀ b l, (G.ec b l).Ok fun x => b || G.xbit x
  gad_ok : ∀ k ∈ dom, k.Ok bit → ∀ l, (G.gad k l).Ok (G.bit1 bit)
  gad_supp : ∀ k ∈ dom, ∀ l, (G.gad k l).supp ⊆ k.supp ×ˢ univ
  ec_fresh : ∀ b l q c, G.ec b l = WLoc.copy q c →
    ∃ i < l, G.ec b i = WLoc.reset c ∧ ∀ m, i < m → m < l → c ∉ (G.ec b m).supp
  gad_fresh : ∀ k ∈ dom, ∀ l q c, G.gad k l = WLoc.copy q c →
    ∃ i < l, G.gad k i = WLoc.reset c ∧ ∀ m, i < m → m < l → c ∉ (G.gad k m).supp

/-- **The gadgets are correct for the codes `Wc` with at most `t` faults** (Gottesman,
Definitions 10.10, 10.11, 10.17, 10.18 with Section 15.3.1), for the bits `bit` and the
locations `dom`. For every chain of maps on the wires and their environments which act on the
wires of their locations and are coherently ideal locations outside the fault path `F`:
* the chain of the `N` locations of the EC gadget of a block satisfies the ECRP and ECCP of
  the code of the block (with the environments in the syndrome register) with `#F` faults;
* the chain of the `M + 1` locations of the gadget of a location `k ∈ dom`, grouped by block,
  satisfies the GPP and the GCP up to the labels for the ideal channel of `k` with `#F`
  faults. -/
structure Correct {Rb : Type} [Fintype Rb] [DecidableEq Rb] (Wc : WCode X Rb) (bit : W → Bool)
    (dom : Set (WLoc W)) (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Wc.code b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card
  gad : ∀ k ∈ dom, ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeE bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card

end WGad

/-! ### The compiled circuit -/

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} (Ws : WSpec W n Out) (G : WGad W X) (Wc : WCode X Rb)

/-- The links of the circuit: a location and a wire it acts on, if a later location acts on
the wire. -/
abbrev Lk : Type := Layout.ULink Ws.supp

/-- The block structure of the circuit: its wires are its blocks. -/
abbrev lay : Layout n W Ws.Lk := Layout.ofUses Ws.supp

/-- The compiled circuit has `ftN + 2` locations. -/
abbrev ftN : ℕ := FTIx.n1 Ws.supp G.N G.M

/-- **The location of each slot of the compiled circuit**: the location `i` of the gadget of
the location `v`, or the location `l` of the EC gadget of the code of the wire of the `m`-th
link leaving `v`, placed on the block of the wire. -/
noncomputable def slotKind (v : Fin (n + 2)) : FTIx.Slot Ws.supp G.N G.M v → WLoc (W × X)
  | Sum.inl i => G.gad (Ws.kind v) i
  | Sum.inr (m, l) => (G.ec (Ws.bit (Ws.lay.lblk (FTIx.seg Ws.supp v m))) l).map
      (Function.Embedding.sectR (Ws.lay.lblk (FTIx.seg Ws.supp v m)) X)

/-- The locations of the compiled circuit. -/
noncomputable def ftKind (p : Fin (Ws.ftN G + 2)) : WLoc (W × X) :=
  Ws.slotKind G (FTIx.locEq Ws.supp G.N G.M p).1 (FTIx.locEq Ws.supp G.N G.M p).2

/-- The codes of the wires of the circuit. -/
abbrev codes (w : W) : BlockCode (X → F2) F2 Rb :=
  Wc.code (Ws.bit w)

/-- **The input of the compiled circuit**: the input of the circuit encoded wire by wire, with
trivial syndromes. -/
noncomputable def ftInput (σ : W × X → F2) : ℂ :=
  ((BlockCode.fDec (Ws.codes Wc))ᴴ *ᵥ fun p : (W → F2) × (W → Rb) =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codes Wc w).zero) then 1 else 0) fun w x => σ (w, x)

omit [Fintype X] [DecidableEq X] in
/-- The location of the compiled circuit at a slot is the location of the slot. -/
theorem ftKind_pos (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) :
    Ws.ftKind G (FTIx.pos Ws.supp G.N G.M v s) = Ws.slotKind G v s := by
  rw [ftKind, FTIx.locEq_pos]

variable {dom : Set (WLoc W)}

/-- The locations of the compiled circuit are well typed. -/
theorem ft_ok (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) (p : Fin (Ws.ftN G + 2)) :
    (Ws.ftKind G p).Ok (G.bit1 Ws.bit) := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos Ws.supp G.N G.M p
  rw [ftKind_pos]
  rcases s with i | ⟨m, l⟩
  · exact hG.gad_ok _ (hdom v) (Ws.ok v) i
  · exact WLoc.ok_map _ (fun _ => rfl) (hG.ec_ok _ l)

/-- Every copy of the compiled circuit writes onto a fresh bit: one reset earlier in the same
gadget. -/
theorem ft_fresh (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) (p : Fin (Ws.ftN G + 2))
    (q c : W × X) (h : Ws.ftKind G p = WLoc.copy q c) : FreshAt (Ws.ftKind G) p.val c := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos Ws.supp G.N G.M p
  rw [ftKind_pos] at h
  rcases s with j | ⟨m, l⟩
  · obtain ⟨i, hij, hi, hmid⟩ := hG.gad_fresh _ (hdom v) j q c h
    refine ⟨FTIx.pos Ws.supp G.N G.M v (Sum.inl ⟨i, hij.trans j.isLt⟩), ?_, ?_, fun p' h₁ h₂ => ?_⟩
    · simp only [FTIx.pos_val, FTIx.slotE_inl]
      omega
    · rw [ftKind_pos]
      exact hi
    obtain ⟨s, rfl, hs₁, hs₂⟩ := FTIx.exists_pos_of_lt Ws.supp G.N G.M h₁ h₂
    rw [ftKind_pos]
    rcases s with i' | ⟨m', l'⟩
    · simp only [FTIx.slotE_inl] at hs₁ hs₂
      exact hmid i' hs₁ hs₂
    · simp only [FTIx.slotE_inl, FTIx.slotE_inr] at hs₂
      omega
  · obtain ⟨q₀, c₀, hk, -, rfl⟩ := WLoc.exists_eq_copy_of_map_eq_copy h
    obtain ⟨i, hil, hi, hmid⟩ := hG.ec_fresh _ l q₀ c₀ hk
    refine ⟨FTIx.pos Ws.supp G.N G.M v (Sum.inr (m, ⟨i, hil.trans l.isLt⟩)), ?_, ?_,
      fun p' h₁ h₂ => ?_⟩
    · simp only [FTIx.pos_val, FTIx.slotE_inr]
      omega
    · rw [ftKind_pos]
      simp only [slotKind, hi, WLoc.map]
    obtain ⟨s, rfl, hs₁, hs₂⟩ := FTIx.exists_pos_of_lt Ws.supp G.N G.M h₁ h₂
    rw [ftKind_pos]
    rcases s with i' | ⟨m', l'⟩
    · simp only [FTIx.slotE_inl, FTIx.slotE_inr] at hs₁
      omega
    simp only [FTIx.slotE_inr] at hs₁ hs₂
    have hl := l.isLt
    have hl' := l'.isLt
    obtain rfl : m' = m := by
      by_contra hne
      have key : ∀ {a b : ℕ}, a < b → G.N * a + G.N ≤ G.N * b := fun hab =>
        (Nat.mul_succ G.N _).symm.trans_le (Nat.mul_le_mul_left G.N hab)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := key hlt
        omega
      · have := key hlt
        omega
    rw [slotKind, WLoc.supp_map, Finset.mem_map']
    exact hmid l' (by omega) (by omega)

/-- The encoded input is normalized. -/
theorem ftInput_norm : star (Ws.ftInput Wc) ⬝ᵥ Ws.ftInput Wc = 1 := by
  set z : W → Rb := fun w => (Ws.codes Wc w).zero
  set v : (W → F2) × (W → Rb) → ℂ := fun p => Ws.input p.1 * if p.2 = z then 1 else 0
  set U := BlockCode.fDec (Ws.codes Wc)
  have h1 : star (Ws.ftInput Wc) ⬝ᵥ Ws.ftInput Wc = star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) :=
    Fintype.sum_equiv (Equiv.curry W X F2) _ _ fun _ => rfl
  have h2 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, BlockCode.fDec_unitary, Matrix.one_mulVec]
  have h3 : star v ⬝ᵥ v = star Ws.input ⬝ᵥ Ws.input := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single z fun r hr => by simp [hr]]
    simp
  rw [h1, h2, h3, Ws.input_norm]

/-- **The compiled circuit `FT(C)` of a circuit with classical wires, with two codes**
(Gottesman, Definition 10.6 with Section 15.3.1): every wire `w` becomes the wires `(w, x)` of
a block, in the code of a qubit or of a bit; every location becomes the `M + 1` locations of
its gadget followed, for every link leaving it, by the `N` locations of the EC gadget of the
code of the wire of the link. The bits of a block of a bit are all its wires. The input is
encoded with trivial syndromes; the readout decodes every block classically. -/
noncomputable def ft (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) :
    WSpec (W × X) (Ws.ftN G) Out where
  bit := G.bit1 Ws.bit
  kind := Ws.ftKind G
  ok := Ws.ft_ok G hG hdom
  fresh := Ws.ft_fresh G hG hdom
  input := Ws.ftInput Wc
  input_norm := Ws.ftInput_norm Wc
  read σ := Ws.read fun w => Wc.rd (Ws.bit w) fun x => σ (w, x)

end WSpec

end HilbertMB
