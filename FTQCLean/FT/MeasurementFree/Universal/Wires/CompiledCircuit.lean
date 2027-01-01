/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Level
import FTQCLean.FT.MeasurementFree.Universal.Wires.Spec
/-!
# The measurement-free `FT(C)` as a circuit with classical wires (Section 15.3.1)

The measurement-free compiled circuit `GSpec.compileMF` of
`FTQCLean.FT.MeasurementFree.Universal.TwoCode.Level` is a circuit with classical wires (`WSpec`):
its wires are the qubits `(b, q)` of the blocks, the record bits of the EC gadgets and of the
verifications being the bits; its locations are transversal `CNOT`s and idles, preparations of
ancilla blocks, `CNOT`s, Hadamard gates, resets of record bits, copies of a qubit onto a record bit
(each onto a bit reset just before) and Pauli corrections of one qubit controlled by fourteen record
bits. Every Kraus operator of a location of `compileMF` is a combination of the Kraus operators of
the corresponding location of the circuit with classical wires, which has the finer labels, so the
two circuits have the same ideal outcome distribution.

## Main definitions

* `MFSteane.mfBit`: the record bits among the qubits of a block.
* `GSpec.wMF`: the measurement-free compiled circuit as a circuit with classical wires.

## Main statements

* `MFSteane.exists_wloc_mfGate`: the measurement-free EC gadget, location by location.
* `GSpec.exists_wloc_col`: the columns of the transversal gadgets.
* `GSpec.exists_wspec_compileMF`, `GSpec.spanLE_wMF`, `GSpec.ideal_wMF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Wire

namespace Wire

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A gate is a combination of the Kraus operators of the gate reading wires.** -/
theorem mem_span_labFam (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) :
    U ∈ Submodule.span ℂ (Set.range (labFam U D).op) := by
  have h : ∑ s, U * projOn D s ∈ Submodule.span ℂ (Set.range (labFam U D).op) :=
    Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨s, rfl⟩
  rwa [← Matrix.mul_sum, sum_projOn, Matrix.mul_one] at h

/-- The single-qubit operator `e` on the wire `w` as a product operator. -/
theorem piKron_update_one (w : W) (e : Matrix F2 F2 ℂ) :
    piKron (Function.update (fun _ : W => (1 : Matrix F2 F2 ℂ)) w e) = on1 w e := by
  ext σ τ
  rw [piKron_update_apply, on1, Matrix.of_apply]
  by_cases h : ∀ v, v ≠ w → σ v = τ v
  · rw [ite_eq_left h, Finset.prod_eq_one fun v hv => ?_, mul_one]
    rw [Matrix.one_apply, ite_eq_left (h v (by simpa using hv))]
  · rw [ite_eq_right h]
    simp only [not_forall] at h
    obtain ⟨v, hv, hne⟩ := h
    rw [Finset.prod_eq_zero (i := v) (by simpa using hv)
      (by rw [Matrix.one_apply, ite_eq_right hne]), mul_zero]

end Wire

/-- **A placed location is a copy only if it is the placement of a copy**, onto the image of
the bit. -/
theorem WLoc.eq_copy_of_map_eq_copy {W W' : Type} (ι : W ↪ W') {k : WLoc W} {q c : W'}
    (h : k.map ι = WLoc.copy q c) : ∃ q₀ c₀, k = WLoc.copy q₀ c₀ ∧ c = ι c₀ := by
  cases k with
  | copy q₀ c₀ =>
    simp only [WLoc.map, WLoc.copy.injEq] at h
    exact ⟨q₀, c₀, rfl, h.2.symm⟩
  | _ => simp [WLoc.map] at h

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 EnvSlice SteaneCh

/-- **The record bits among the qubits of a block**: the records of the EC gadget and of the two
verifications of its ancillas. -/
def mfBit : ECQ2 → Bool
  | Sum.inl (Sum.inl _) => false
  | Sum.inl (Sum.inr _) => true
  | Sum.inr (_, Sum.inl _) => false
  | Sum.inr (_, Sum.inr _) => true

/-- The record bits among the qubits of the Steane EC gadget. -/
def ecBit : ECQ → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- The qubits of a verification are record bits exactly when they are in the gadget. -/
theorem mfBit_ιV (κ : Fin 2) (w : ECQ) : mfBit (ιV κ w) = ecBit w := by
  rcases w with ⟨c, i⟩ | q
  · by_cases hc : c = 0
    · subst hc
      rfl
    · rw [ιV_inl_ne κ hc]
      rfl
  · rfl

/-- The qubits of the gadget are record bits exactly when they are in the gadget. -/
theorem mfBit_inl (w : ECQ) : mfBit (Sum.inl w) = ecBit w := by
  rcases w with q | q <;> rfl

/-- **A location with classical wires refines a location** `g` (its channel and its qubits): it
is well typed for the bits `bit`, acts on qubits of `g`, and its labelled Kraus operators span
the Kraus operators of `g`. -/
def Refines {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool)
    (g : KFam (W → F2) × Finset W) (k : WLoc W) : Prop :=
  k.Ok bit ∧ k.supp ⊆ g.2 ∧ KFam.SpanLE g.1 k.fam

/-- Spans of Kraus operators are preserved by placing the operators on other qubits. -/
theorem spanLE_liftK {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α → β)
    {G G' : KFam (α → F2)} (h : KFam.SpanLE G G') : KFam.SpanLE (liftK ι G) (liftK ι G') :=
  fun k => mem_of_span_of_linear (liftI ι) (liftI_add ι) (liftI_smul ι) (h k) (by
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩)

/-- **A refinement placed on other qubits** is a refinement of the placed location, if the
placement maps qubits to qubits and bits to bits. -/
theorem Refines.map {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (ι : W ↪ W') {bit : W → Bool} {bit' : W' → Bool} (hb : ∀ w, bit' (ι w) = bit w)
    {g : KFam (W → F2) × Finset W} {k : WLoc W} (h : Refines bit g k) :
    Refines bit' (liftK ι g.1, g.2.map ι) (k.map ι) :=
  ⟨WLoc.ok_map ι hb h.1, by rw [WLoc.supp_map]; exact Finset.map_subset_map.2 h.2.1,
    (spanLE_liftK ι h.2.2).trans (WLoc.spanLE_liftK_map ι k)⟩

/-- A refinement by a gate: a gate is a combination of the Kraus operators of the gate reading
wires. -/
theorem spanLE_unitFam_labFam {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) :
    KFam.SpanLE (KFam.unitFam U) (labFam U D) :=
  fun _ => mem_span_labFam U D

/-! ### The kinds of locations as locations with classical wires -/

/-- **The preparation of the block `c` in the state `ζ`** as a location with classical wires. -/
noncomputable def prepK (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) : WLoc ECQ :=
  WLoc.prep ((blkSet c).disjSum ∅) fun s => ζ fun i => s.val (Sum.inl (c, i))

/-- **The `CNOT` from the qubit `(c, k)` to the qubit `(g, k)`.** -/
def cxK (c g : Fin 3) (k : Fin 7) : WLoc ECQ := WLoc.cnot (Sum.inl (c, k)) (Sum.inl (g, k))

/-- **The Hadamard gate on the qubit `s`.** -/
def hadK (s : Fin 3 × Fin 7) : WLoc ECQ := WLoc.had (Sum.inl s)

/-- **The reset of the record bit `q`.** -/
def resetK (q : RIdx) : WLoc ECQ := WLoc.reset (Sum.inr q)

/-- **The copy of the qubit `s` onto the record bit `q`.** -/
def copyK (s : Fin 3 × Fin 7) (q : RIdx) : WLoc ECQ := WLoc.copy (Sum.inl s) (Sum.inr q)

/-- The record bits read by the correction of the data qubit `k`: its copies of the records. -/
def ctlSet (k : Fin 7) : Finset ECQ :=
  (∅ : Finset (Fin 3 × Fin 7)).disjSum (univ.filter fun q : RIdx => q.2.2 = k)

/-- The values of the record bits in a value of some qubits of the gadget. -/
def rgOf {S : Finset ECQ} (s : Lab S) : Rg := fun q => s.val (Sum.inr q)

/-- **The correction of the data qubit `k`**, controlled by its copies of the records. -/
noncomputable def corrK (k : Fin 7) : WLoc ECQ :=
  WLoc.cpauli (ctlSet k) (Sum.inl (0, k)) (fun s => corrX (rgOf s) k) fun s => corrZ (rgOf s) k

/-- **The correction of the kept qubit `i` of a verification**, controlled by its copies of the
records. -/
def vcorrK (i : Fin 7) : WLoc ECQ :=
  WLoc.cpauli (ctlSet i) (Sum.inl (0, i)) (fun s => gbit (rgOf s) i) fun _ => 0

/-! ### The Kraus operators of the kinds -/

/-- The Hadamard gate on a qubit is the single-qubit operator on its wire. -/
theorem hAt_eq_on1 (s : Fin 3 × Fin 7) : hAt s = on1 (Sum.inl s) hadM := by
  rw [hAt, onQ, kr_piKron_one, ← piKron_update_one]
  congr 1
  funext w
  rcases w with q | q
  · by_cases hq : q = s
    · subst hq
      simp
    · simp [Function.update_of_ne hq, Function.update_of_ne (Sum.inl_injective.ne hq)]
  · simp

/-- An operator on the qubits of the blocks given by a map of basis states, times the identity on
the record bits. -/
theorem kr_permM_one (f : V → V) :
    kr (DepthOne.permM f) 1 =
      DepthOne.permM fun σ : Reg => Sum.elim (f (σ ∘ Sum.inl)) (σ ∘ Sum.inr) := by
  ext σ τ
  rw [kr_apply, DepthOne.permM_apply, DepthOne.permM_apply, Matrix.one_apply]
  have e : σ = Sum.elim (f (τ ∘ Sum.inl)) (τ ∘ Sum.inr) ↔
      σ ∘ Sum.inl = f (τ ∘ Sum.inl) ∧ σ ∘ Sum.inr = τ ∘ Sum.inr := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2, Sum.elim_comp_inl_inr]
  by_cases h1 : σ ∘ Sum.inl = f (τ ∘ Sum.inl) <;> by_cases h2 : σ ∘ Sum.inr = τ ∘ Sum.inr <;>
    simp [h1, h2, e]

/-- The `CNOT` from the qubit `(c, k)` to the qubit `(g, k)` is the `CNOT` between their wires. -/
theorem cxOp_eq (c g : Fin 3) (k : Fin 7) :
    cxOp c g k = DepthOne.permM (F2.cnotMap (Sum.inl (c, k)) (Sum.inl (g, k))) := by
  rw [cxOp, cx1, kr_permM_one]
  congr 1
  funext σ w
  rcases w with q | q
  · simp only [Sum.elim_inl, cnot1Map, Function.comp_apply, F2.cnotMap, Function.update_apply,
      Sum.inl.injEq]
    split_ifs <;> simp_all
  · simp [F2.cnotMap]

/-- The copy of a qubit onto a record bit is the `CNOT` between their wires. -/
theorem copyOp_eq (s : Fin 3 × Fin 7) (q : RIdx) :
    copyOp s q = DepthOne.permM (F2.cnotMap (Sum.inl s) (Sum.inr q)) := by
  rw [copyOp]
  congr 1
  funext σ x
  simp only [copyMap, F2.cnotMap, Function.update_apply]
  split_ifs with h
  · rw [h]
  · rw [add_zero]

/-- The values of a single wire `c` are the values of `c`. -/
theorem labOf_singleton_eq_iff {W : Type} [DecidableEq W] (c : W)
    (σ τ : W → F2) : labOf {c} σ = labOf {c} τ ↔ σ c = τ c := by
  rw [Subtype.ext_iff, funext_iff]
  constructor
  · intro h
    simpa [labOf] using h c
  · intro h w
    by_cases hw : w = c
    · subst hw
      simp [labOf, h]
    · simp [labOf, hw]

/-- The write `|0⟩⟨r₀|` on the wire `c` is the Kraus operator of the reset of `c` for the value
`r₀`. -/
theorem on1_wrF {W : Type} [Fintype W] [DecidableEq W] (c : W) (r0 : F2) :
    on1 c (wrF 0 r0) =
      eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) (labOf {c} fun _ => r0) := by
  ext σ τ
  simp only [on1, eraseOp, wrF, Matrix.of_apply, labOf_singleton_eq_iff, Finset.mem_singleton]
  have hl : (labOf {c} σ).val c = σ c := by simp [labOf]
  rw [hl]
  split_ifs <;> simp_all

/-- The Kraus operators of the reset of a record bit are those of the reset of its wire. -/
theorem resetOp_eq (q : RIdx) (r0 : F2) :
    resetOp q r0 = eraseOp {Sum.inr q} (fun s => if s.val (Sum.inr q) = 0 then 1 else 0)
      (labOf {Sum.inr q} fun _ => r0) := by
  rw [← on1_wrF, ← piKron_update_one, piKron_ECQ, resetOp]
  refine congrArg₂ kr ?_ (congrArg piKron (funext fun q' => ?_))
  · rw [← piKron_one]
    refine congrArg piKron (funext fun w => ?_)
    simp
  · by_cases h : q' = q
    · subst h
      simp
    · simp [h]

/-- The qubits outside the block `c` and the record bits. -/
theorem notMem_blk {c : Fin 3} {w : ECQ} :
    w ∉ (blkSet c).disjSum (∅ : Finset RIdx) ↔ ∀ q, w = Sum.inl q → q.1 ≠ c := by
  rcases w with q | q <;> simp [blkSet]

/-- **The preparation of a block is the preparation of its wires.** -/
theorem prepOp_eq (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    prepOp c ζ x = eraseOp ((blkSet c).disjSum ∅) (fun s => ζ fun i => s.val (Sum.inl (c, i)))
      (labOf _ (Sum.elim (fun q => x q.2) 0)) := by
  ext σ τ
  have h1 : (fun i => (labOf ((blkSet c).disjSum ∅) σ).val (Sum.inl (c, i))) =
      fun i => σ (Sum.inl (c, i)) := funext fun i => by simp [labOf, blkSet]
  have h2 : labOf ((blkSet c).disjSum ∅) τ = labOf _ (Sum.elim (fun q => x q.2) 0) ↔
      (fun i => τ (Sum.inl (c, i))) = x := by
    rw [Subtype.ext_iff, funext_iff, funext_iff]
    constructor
    · intro h i
      simpa [labOf, blkSet] using h (Sum.inl (c, i))
    · intro h w
      rcases w with ⟨c', i⟩ | q
      · by_cases hc : c' = c
        · subst hc
          simp [labOf, blkSet, h i]
        · simp [labOf, blkSet, Ne.symm hc]
      · simp [labOf]
  have h3 : (∀ w, w ∉ (blkSet c).disjSum (∅ : Finset RIdx) → σ w = τ w) ↔
      (∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ (Sum.inl q) = τ (Sum.inl q)) ∧
        σ ∘ Sum.inr = τ ∘ Sum.inr := by
    constructor
    · intro h
      exact ⟨fun q hq => h _ (notMem_blk.2 fun q' e => by rw [← Sum.inl_injective e]; exact hq),
        funext fun q => h _ (notMem_blk.2 fun q' e => by simp at e)⟩
    · rintro ⟨ha, hb⟩ w hw
      rcases w with q | q
      · exact ha q (notMem_blk.1 hw q rfl)
      · exact congrFun hb q
  simp only [prepOp, kr_apply, resetV, eraseOp, Matrix.of_apply, Matrix.one_apply, h1, h2, h3]
  by_cases ha : (fun i => τ (Sum.inl (c, i))) = x <;>
    by_cases hc : σ ∘ Sum.inr = τ ∘ Sum.inr <;> simp [ha, hc]

/-- **A single-qubit operator on a data qubit controlled by the record bits** is the operator on
the wire of the qubit controlled by the wires of its copies of the records, if it reads only
these copies. -/
theorem ctrl_lift0_eq_ctl1 (k : Fin 7) (G : Rg → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (e : Rg → Matrix F2 F2 ℂ)
    (hG : ∀ ρ d d', G ρ d d' = if ∀ i, i ≠ k → d i = d' i then e ρ (d k) (d' k) else 0)
    (he : ∀ ρ ρ' : Rg, (∀ q : RIdx, q.2.2 = k → ρ q = ρ' q) → e ρ = e ρ') :
    ctrl (fun ρ => lift0 (G ρ)) = ctl1 (ctlSet k) (Sum.inl (0, k)) fun s => e (rgOf s) := by
  ext σ τ
  have hρ : e (τ ∘ Sum.inr) = e (rgOf (labOf (ctlSet k) τ)) := he _ _ fun q hq => by
    have hmem : (Sum.inr q : ECQ) ∈ ctlSet k := by simp [ctlSet, hq]
    simp [rgOf, labOf, hmem]
  have key : (σ ∘ Sum.inr = τ ∘ Sum.inr ∧ (b1 (σ ∘ Sum.inl) = b1 (τ ∘ Sum.inl) ∧
      b2 (σ ∘ Sum.inl) = b2 (τ ∘ Sum.inl)) ∧
        ∀ i, i ≠ k → b0 (σ ∘ Sum.inl) i = b0 (τ ∘ Sum.inl) i) ↔
      ∀ w, w ≠ Sum.inl (0, k) → σ w = τ w := by
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩ w hw
      rcases w with ⟨c, i⟩ | q
      · fin_cases c
        · exact h4 i fun e => hw (by rw [e]; rfl)
        · exact congrFun h2 i
        · exact congrFun h3 i
      · exact congrFun h1 q
    · intro h
      exact ⟨funext fun q => h _ Sum.inr_ne_inl, ⟨funext fun i => h _ (by simp),
        funext fun i => h _ (by simp)⟩, fun i hi => h _ (by simpa using hi)⟩
  simp only [ctrl, lift0, ctl1, Matrix.of_apply, hG, hρ]
  by_cases h : ∀ w, w ≠ Sum.inl (0, k) → σ w = τ w
  · obtain ⟨h1, h2, h3⟩ := key.2 h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    split_ifs with h1 h2 h3
    · exact absurd (key.1 ⟨h1, h2, h3⟩) h
    all_goals rfl

/-- A bit string differs from another by a bit at one position. -/
theorem eq_add_single_iff (d d' : Fin 7 → F2) (k : Fin 7) (a : F2) :
    d = d' + Pi.single k a ↔ (∀ i, i ≠ k → d i = d' i) ∧ d k = d' k + a := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => by simp [hi], by simp⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i = k
    · subst hi
      simp [h2]
    · simp [hi, h1 i hi]

/-- The sign `(-1)^(b y)` of two bits. -/
theorem neg_one_pow_mul_val (b y : F2) :
    ((-1 : ℂ) ^ (b * y).val) = if b = 1 ∧ y = 1 then -1 else 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl]

/-- **The correction of a data qubit is a Pauli gate on its wire controlled by the wires of its
copies of the records.** -/
theorem corrOp_eq (k : Fin 7) :
    corrOp k = ctl1 (ctlSet k) (Sum.inl (0, k))
      fun s => pauli1 (corrX (rgOf s) k) (corrZ (rgOf s) k) := by
  refine ctrl_lift0_eq_ctl1 k (fun ρ => Pauli.toMatrix (cpS ρ fun i => i = k))
    (fun ρ => pauli1 (corrX ρ k) (corrZ ρ k)) (fun ρ d d' => ?_) (fun ρ ρ' h => ?_)
  · have hx : (cpS ρ fun i => i = k).x = Pi.single k (corrX ρ k) := funext fun i => by
      by_cases hi : i = k
      · subst hi
        simp [cpS]
      · simp [cpS, hi]
    have hz : (cpS ρ fun i => i = k).z ⬝ᵥ d' = corrZ ρ k * d' k := by
      simp [cpS, dotProduct]
    rw [Pauli.toMatrix_apply, hx, hz, show (cpS ρ fun i => i = k).phase = 0 from rfl]
    simp only [eq_add_single_iff]
    simp only [pauli1, Matrix.of_apply, neg_one_pow_mul_val, ZMod.val_zero, pow_zero, one_mul]
    by_cases h1 : ∀ i, i ≠ k → d i = d' i
    · by_cases h2 : d k = d' k + corrX ρ k <;> simp [h2]
    · simp [h1]
  · have hX : corrX ρ k = corrX ρ' k := by
      unfold corrX
      rw [show (fun j => ρ (1, j, k)) = fun j => ρ' (1, j, k) from funext fun j => h _ rfl]
    have hZ : corrZ ρ k = corrZ ρ' k := by
      unfold corrZ
      rw [show (fun j => ρ (0, j, k)) = fun j => ρ' (0, j, k) from funext fun j => h _ rfl]
    rw [hX, hZ]

/-- **The correction of a kept qubit of a verification is an `X` gate on its wire controlled by
the wires of its copies of the records.** -/
theorem vcorrOp_eq (i : Fin 7) :
    vcorrOp i = ctl1 (ctlSet i) (Sum.inl (0, i)) fun s => pauli1 (gbit (rgOf s) i) 0 := by
  refine ctrl_lift0_eq_ctl1 i (fun ρ => xw (Pi.single i (gbit ρ i)))
    (fun ρ => pauli1 (gbit ρ i) 0) (fun ρ d d' => ?_) (fun ρ ρ' h => ?_)
  · rw [xw, DepthOne.permM_apply]
    simp only [eq_add_single_iff]
    simp only [pauli1, Matrix.of_apply]
    by_cases h1 : ∀ j, j ≠ i → d j = d' j
    · by_cases h2 : d i = d' i + gbit ρ i <;> simp [h2]
    · simp [h1]
  · have hB : rowB ρ i = rowB ρ' i := funext fun j => h _ rfl
    have hC : rowC ρ i = rowC ρ' i := funext fun j => h _ rfl
    rw [gbit, gbit, hB, hC]

/-- The state `|0̄⟩` of the verified preparation is normalized. -/
theorem sum_normSq_zeta0 : ∑ x, Complex.normSq (zeta0 x) = 1 := by
  have h : ((∑ x, Complex.normSq (zeta0 x) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← zeta0_norm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  exact_mod_cast h

/-! ### The kinds refine the locations of the gadget -/

/-- **The preparation of a block refines the preparation location of the gadget.** -/
theorem refines_prepK (c : Fin 3) :
    Refines ecBit (⟨Fin 7 → F2, prepOp c zeta0⟩, (blkSet c).disjSum ∅) (prepK c zeta0) := by
  refine ⟨⟨fun w hw => ?_, ?_⟩, subset_rfl, fun (x : Fin 7 → F2) => ?_⟩
  · rcases w with q | q
    · rfl
    · simp at hw
  · refine Eq.trans ?_ sum_normSq_zeta0
    refine Finset.sum_nbij' (fun s i => s.val (Sum.inl (c, i)))
      (fun x => labOf _ (Sum.elim (fun q => x q.2) 0)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => by simp only [Finset.mem_univ]) (fun s _ => Subtype.ext (funext fun w => ?_))
      (fun x _ => funext fun i => ?_) fun _ _ => rfl
    · rcases w with ⟨c', i⟩ | q
      · by_cases hc : c' = c
        · subst hc
          simp [labOf, blkSet]
        · have h0 : s.val (Sum.inl (c', i)) = 0 := s.property _ (by simpa [blkSet] using hc)
          simp [labOf, blkSet, Ne.symm hc, h0]
      · simp [labOf, s.property (Sum.inr q) (by simp)]
    · simp [labOf, blkSet]
  · change prepOp c zeta0 x ∈ _
    rw [prepOp_eq]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- **A transversal `CNOT` gate on one pair of qubits refines the corresponding location.** -/
theorem refines_cxK {c g : Fin 3} (h : c ≠ g) (k : Fin 7) :
    Refines ecBit (KFam.unitFam (cxOp c g k),
      ({(c, k), (g, k)} : Finset (Fin 3 × Fin 7)).disjSum ∅) (cxK c g k) := by
  refine ⟨⟨fun e => h (congrArg Prod.fst (Sum.inl_injective e)), rfl, rfl⟩, ?_, ?_⟩
  · intro w hw
    simp only [cxK, WLoc.supp, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp
  · rw [cxOp_eq]
    exact spanLE_unitFam_labFam _ _

/-- **A Hadamard gate refines the corresponding location.** -/
theorem refines_hadK (s : Fin 3 × Fin 7) :
    Refines ecBit (KFam.unitFam (hAt s), ({s} : Finset (Fin 3 × Fin 7)).disjSum ∅) (hadK s) :=
  ⟨rfl, by simp [hadK, WLoc.supp], by rw [hAt_eq_on1]; exact spanLE_unitFam_labFam _ _⟩

/-- **A reset of a record bit refines the corresponding location.** -/
theorem refines_resetK (q : RIdx) :
    Refines ecBit (resetR q, (∅ : Finset (Fin 3 × Fin 7)).disjSum {q}) (resetK q) := by
  refine ⟨rfl, by simp [resetK, WLoc.supp], fun (r0 : F2) => ?_⟩
  change resetOp q r0 ∈ _
  rw [resetOp_eq]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- **A copy of a qubit onto a record bit refines the corresponding location.** -/
theorem refines_copyK (s : Fin 3 × Fin 7) (q : RIdx) :
    Refines ecBit (KFam.unitFam (copyOp s q), ({s} : Finset (Fin 3 × Fin 7)).disjSum {q})
      (copyK s q) := by
  refine ⟨⟨rfl, rfl⟩, ?_, by rw [copyOp_eq]; exact spanLE_unitFam_labFam _ _⟩
  intro w hw
  simp only [copyK, WLoc.supp, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> simp

/-- The record bits read by a correction are record bits. -/
theorem ecBit_of_mem_ctlSet {k : Fin 7} {w : ECQ} (hw : w ∈ ctlSet k) : ecBit w = true := by
  rcases w with q | q
  · simp [ctlSet] at hw
  · rfl

/-- The qubits of a correction. -/
theorem insert_ctlSet_subset (k : Fin 7) :
    insert (Sum.inl (0, k)) (ctlSet k) ⊆ ({(0, k)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = k) :=
  Finset.insert_subset_iff.2 ⟨by simp, Finset.disjSum_mono (Finset.empty_subset _) subset_rfl⟩

/-- **A correction controlled by the record bits refines the corresponding location.** -/
theorem refines_corrK (k : Fin 7) :
    Refines ecBit (KFam.unitFam (corrOp k), ({(0, k)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = k)) (corrK k) :=
  ⟨⟨fun _ hw => ecBit_of_mem_ctlSet hw, rfl⟩, insert_ctlSet_subset k,
    by rw [corrOp_eq]; exact spanLE_unitFam_labFam _ _⟩

/-- **A correction of a verification refines the corresponding location.** -/
theorem refines_vcorrK (i : Fin 7) :
    Refines ecBit (KFam.unitFam (vcorrOp i), ({(0, i)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = i)) (vcorrK i) :=
  ⟨⟨fun _ hw => ecBit_of_mem_ctlSet hw, rfl⟩, insert_ctlSet_subset i,
    by rw [vcorrOp_eq]; exact spanLE_unitFam_labFam _ _⟩

/-! ### The locations of the gadget that are not measurements -/

/-- **The location `l` of the verified preparation with classical wires**, if it is not a
measurement. -/
noncomputable def vK (l : ℕ) : WLoc ECQ :=
  if h : l < 3 then prepK ⟨l, h⟩ zeta0
  else if l < 10 then cxK 0 1 (fin7 (l - 3))
  else if l < 17 then cxK 0 2 (fin7 (l - 10))
  else if l < 31 then WLoc.idle ∅
  else vcorrK (fin7 (l - 31))

/-- **A location of the verified preparation that is not a measurement is refined.** -/
theorem refines_vK {t : ℕ} (ht : t < 38) (hm : ¬(17 ≤ t ∧ t < 31)) :
    Refines ecBit (vGate t, vSupp t) (vK t) := by
  by_cases hp : t < 3
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 3, t = c.val := ⟨⟨t, hp⟩, rfl⟩
    rw [vGate_prep, vSupp_prep, vK, dite_eq_left c.isLt]
    exact refines_prepK c
  by_cases hc1 : t < 10
  · obtain ⟨u, rfl⟩ : ∃ u, t = 3 + u := ⟨t - 3, by omega⟩
    rw [vGate_cxB (by omega), vSupp_cxB (by omega), vK, dite_eq_right hp, ite_eq_left hc1,
      Nat.add_sub_cancel_left]
    exact refines_cxK (by decide) _
  by_cases hc2 : t < 17
  · obtain ⟨u, rfl⟩ : ∃ u, t = 10 + u := ⟨t - 10, by omega⟩
    rw [vGate_cxC (by omega), vSupp_cxC (by omega), vK, dite_eq_right hp, ite_eq_right hc1,
      ite_eq_left hc2, Nat.add_sub_cancel_left]
    exact refines_cxK (by decide) _
  · obtain ⟨u, rfl⟩ : ∃ u, t = 31 + u := ⟨t - 31, by omega⟩
    rw [vGate_corr (by omega), vSupp_corr (by omega), vK, dite_eq_right hp, ite_eq_right hc1,
      ite_eq_right hc2, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact refines_vcorrK _

/-- **The location `l` of the Steane EC gadget with classical wires** (`2 ≤ l`), if it is not a
measurement. -/
noncomputable def ecK (l : ℕ) : WLoc ECQ :=
  if l < 9 then cxK 1 0 (fin7 (l - 2))
  else if l < 16 then cxK 0 2 (fin7 (l - 9))
  else if l < 30 then WLoc.idle ∅
  else corrK (fin7 (l - 30))

/-- **A location of the Steane EC gadget that is not a measurement is refined.** -/
theorem refines_ecK {t : ℕ} (h2 : 2 ≤ t) (ht : t < 37) (hm : ¬(16 ≤ t ∧ t < 30)) :
    Refines ecBit (ecGate t, ecSupp t) (ecK t) := by
  by_cases hc1 : t < 9
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 + u := ⟨t - 2, by omega⟩
    rw [ecGate_cx1 (by omega), ecSupp_cx1 (by omega), ecK, ite_eq_left hc1,
      Nat.add_sub_cancel_left]
    exact refines_cxK (by decide) _
  by_cases hc2 : t < 16
  · obtain ⟨u, rfl⟩ : ∃ u, t = 9 + u := ⟨t - 9, by omega⟩
    rw [ecGate_cx2 (by omega), ecSupp_cx2 (by omega), ecK, ite_eq_right hc1, ite_eq_left hc2,
      Nat.add_sub_cancel_left]
    exact refines_cxK (by decide) _
  · obtain ⟨u, rfl⟩ : ∃ u, t = 30 + u := ⟨t - 30, by omega⟩
    rw [ecGate_corr (by omega), ecSupp_corr (by omega), ecK, ite_eq_right hc1, ite_eq_right hc2,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact refines_corrK _

/-- **The location `l` of the Steane EC gadget with verified ancillas with classical wires**, if
it is not a measurement. -/
noncomputable def ftK (l : ℕ) : WLoc ECQ2 :=
  if l < 38 then (vK l).map ⟨ιV 0, ιV_injective 0⟩
  else if l < 76 then (vK (l - 38)).map ⟨ιV 1, ιV_injective 1⟩
  else if l < 83 then (hadK (2, fin7 (l - 76))).map ⟨Sum.inl, Sum.inl_injective⟩
  else (ecK (l - 81)).map ⟨Sum.inl, Sum.inl_injective⟩

/-- **A location of the Steane EC gadget with verified ancillas that is not a measurement is
refined.** -/
theorem refines_ftK {l : ℕ} (hl : l < 118) (hm : ¬IsMeasLoc l) :
    Refines mfBit (ftGate l, ftSupp l) (ftK l) := by
  simp only [IsMeasLoc, not_or] at hm
  by_cases h0 : l < 38
  · obtain ⟨t, rfl⟩ : ∃ t, l = 0 + t := ⟨l, by omega⟩
    rw [ftGate_ver0 (by omega), ftSupp_ver0 (by omega), ftK, ite_eq_left h0, zero_add]
    exact (refines_vK (by omega) (by omega)).map ⟨ιV 0, ιV_injective 0⟩ (mfBit_ιV 0)
  by_cases h1 : l < 76
  · obtain ⟨t, rfl⟩ : ∃ t, l = 38 + t := ⟨l - 38, by omega⟩
    rw [ftGate_ver1 (by omega), ftSupp_ver1 (by omega), ftK, ite_eq_right h0, ite_eq_left h1,
      Nat.add_sub_cancel_left]
    exact (refines_vK (by omega) (by omega)).map ⟨ιV 1, ιV_injective 1⟩ (mfBit_ιV 1)
  by_cases h2 : l < 83
  · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
    rw [ftGate_had (by omega), ftSupp_had (by omega), ftK, ite_eq_right h0, ite_eq_right h1,
      ite_eq_left h2, Nat.add_sub_cancel_left]
    exact (refines_hadK _).map ⟨Sum.inl, Sum.inl_injective⟩ mfBit_inl
  · obtain ⟨t, rfl⟩ : ∃ t, l = 83 + t := ⟨l - 83, by omega⟩
    rw [ftGate_ec (by omega), ftSupp_ec (by omega), ftK, ite_eq_right h0, ite_eq_right h1,
      ite_eq_right h2, show 83 + t - 81 = 2 + t by omega]
    exact (refines_ecK (by omega) (by omega) (by omega)).map ⟨Sum.inl, Sum.inl_injective⟩
      mfBit_inl

/-! ### The measurement-free gadget with classical wires -/

/-- **The circuit replacing the measurement `t` with classical wires**: the Hadamard gate if
`xb`, the resets of the seven copies of the record, and the copies of the qubit onto them. -/
def measK (xb : Bool) (t : ℕ) : List (WLoc ECQ) :=
  (if xb then [hadK (sV t)] else []) ++ ((List.finRange 7).map fun i => resetK (regOf t i)) ++
    (List.finRange 7).map fun i => copyK (sV t) (regOf t i)

/-- **The circuit replacing a measurement with classical wires refines it** location by
location. -/
theorem forall₂_measK (xb : Bool) (t : ℕ) :
    List.Forall₂ (Refines ecBit) (measSub xb t) (measK xb t) := by
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · cases xb
    · exact List.Forall₂.nil
    · exact List.Forall₂.cons (refines_hadK _) List.Forall₂.nil
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun i _ => refines_resetK _
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun i _ => refines_copyK _ _

/-- The circuit replacing a measurement has `15` locations with a Hadamard gate, `14`
otherwise. -/
theorem length_measK (xb : Bool) (t : ℕ) : (measK xb t).length = (if xb then 1 else 0) + 14 := by
  cases xb <;> simp [measK]

/-- The first location of the circuit replacing a measurement in the `X` basis is the Hadamard
gate. -/
theorem getD_measK_had {xb : Bool} {t j : ℕ} (hj : j < if xb then 1 else 0) (d : WLoc ECQ) :
    (measK xb t).getD j d = hadK (sV t) := by
  cases xb
  · simp at hj
  · obtain rfl : j = 0 := by simpa using hj
    rfl

/-- The resets of the copies of the record in the circuit replacing a measurement. -/
theorem getD_measK_reset (xb : Bool) (t : ℕ) (a : Fin 7) (d : WLoc ECQ) :
    (measK xb t).getD ((if xb then 1 else 0) + a) d = resetK (regOf t a) := by
  cases xb <;> simp [measK, List.getD_eq_getElem?_getD, List.getElem?_cons,
    List.getElem?_append_left]

/-- The copies of the qubit onto the copies of the record in the circuit replacing a
measurement. -/
theorem getD_measK_copy (xb : Bool) (t : ℕ) (a : Fin 7) (d : WLoc ECQ) :
    (measK xb t).getD ((if xb then 1 else 0) + 7 + a) d = copyK (sV t) (regOf t a) := by
  cases xb <;> simp [measK, List.getD_eq_getElem?_getD, List.getElem?_cons,
    List.getElem?_append_right]

/-- **Every location of the circuit replacing a measurement** is its Hadamard gate, the reset of
a copy `a` of the record, or the copy of the qubit onto the copy `a`. -/
theorem measK_cases {xb : Bool} {t j : ℕ} (hj : j < (if xb then 1 else 0) + 14) (d : WLoc ECQ) :
    (j < (if xb then 1 else 0) ∧ (measK xb t).getD j d = hadK (sV t)) ∨ ∃ a : Fin 7,
      (j = (if xb then 1 else 0) + a ∧ (measK xb t).getD j d = resetK (regOf t a)) ∨
      (j = (if xb then 1 else 0) + 7 + a ∧ (measK xb t).getD j d = copyK (sV t) (regOf t a)) := by
  by_cases h1 : j < if xb then 1 else 0
  · exact Or.inl ⟨h1, getD_measK_had h1 d⟩
  set h0 : ℕ := if xb then 1 else 0 with hh0
  by_cases h2 : j < h0 + 7
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 7, j = h0 + a :=
      ⟨⟨j - h0, by omega⟩, by change j = h0 + (j - h0); omega⟩
    exact Or.inr ⟨a, Or.inl ⟨rfl, getD_measK_reset xb t a d⟩⟩
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 7, j = h0 + 7 + a :=
      ⟨⟨j - h0 - 7, by omega⟩, by change j = h0 + 7 + (j - h0 - 7); omega⟩
    exact Or.inr ⟨a, Or.inr ⟨rfl, getD_measK_copy xb t a d⟩⟩

/-- **The locations with classical wires replacing the location `l`** of the Steane EC gadget
with verified ancillas. -/
noncomputable def kSub (l : ℕ) : List (WLoc ECQ2) :=
  if 17 ≤ l ∧ l < 31 then (measK false (l - 17)).map (WLoc.map ⟨ιV 0, ιV_injective 0⟩)
  else if 55 ≤ l ∧ l < 69 then (measK false (l - 55)).map (WLoc.map ⟨ιV 1, ιV_injective 1⟩)
  else if 97 ≤ l ∧ l < 111 then
    (measK (decide (l - 97 < 7)) (l - 97)).map (WLoc.map ⟨Sum.inl, Sum.inl_injective⟩)
  else [ftK l]

/-- The number of locations with classical wires replacing a location. -/
theorem length_kSub (l : ℕ) : (kSub l).length = mlen l := by
  unfold kSub mlen
  split_ifs <;> simp_all [length_measK]

/-- **The locations with classical wires replacing a location refine the locations replacing
it**, one by one. -/
theorem forall₂_kSub {l : ℕ} (hl : l < 118) :
    List.Forall₂ (Refines mfBit) (mfSub l) (kSub l) := by
  unfold mfSub kSub
  split_ifs with h1 h2 h3
  · rw [liftSub, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_measK _ _).imp fun _ _ h => h.map _ (mfBit_ιV 0)
  · rw [liftSub, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_measK _ _).imp fun _ _ h => h.map _ (mfBit_ιV 1)
  · rw [liftSub, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_measK _ _).imp fun _ _ h => h.map _ mfBit_inl
  · exact List.Forall₂.cons (refines_ftK hl (by simp only [IsMeasLoc]; omega)) List.Forall₂.nil

/-- The locations replacing a measurement are the circuit replacing it, placed on other
qubits. -/
theorem kSub_meas {l : ℕ} (hm : IsMeasLoc l) :
    ∃ (ι : ECQ ↪ ECQ2) (xb : Bool) (t : ℕ), kSub l = (measK xb t).map (WLoc.map ι) := by
  unfold kSub
  split_ifs with h1 h2 h3
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact absurd hm (by simp only [IsMeasLoc]; omega)

/-- The location replacing a location that is not a measurement is the location itself. -/
theorem kSub_gate {l : ℕ} (hm : ¬IsMeasLoc l) : kSub l = [ftK l] := by
  simp only [IsMeasLoc, not_or] at hm
  rw [kSub, ite_eq_right hm.1, ite_eq_right hm.2.1, ite_eq_right hm.2.2]

/-- **A location of the Steane EC gadget with verified ancillas that is not a measurement is not
a copy.** -/
theorem ftK_ne_copy (l : ℕ) (q c : ECQ2) : ftK l ≠ WLoc.copy q c := by
  unfold ftK vK ecK
  split_ifs <;> simp [WLoc.map, prepK, cxK, hadK, vcorrK, corrK]

/-- The entry of a mapped list is the image of the entry, whatever the default values. -/
theorem getD_map_of_lt {α β : Type*} (f : α → β) {L : List α} {j : ℕ} (hj : j < L.length)
    (d : α) (d' : β) : (L.map f).getD j d' = f (L.getD j d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
    List.getElem_map]

/-- Refinements one by one of two lists give refinements of their entries. -/
theorem refines_getD {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}
    {L : List (KFam (W → F2) × Finset W)} {K : List (WLoc W)}
    (h : List.Forall₂ (Refines bit) L K) {i : ℕ} (hi : i < L.length)
    (d : KFam (W → F2) × Finset W) (d' : WLoc W) : Refines bit (L.getD i d) (K.getD i d') := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h.length_eq ▸ hi)]
  exact h.get hi _

/-- **The location `p` of the measurement-free Steane EC gadget with classical wires.** -/
noncomputable def mfK (p : ℕ) : WLoc ECQ2 :=
  ((List.range 118).flatMap kSub).getD p (WLoc.idle ∅)

/-- The locations with classical wires of the group `l` are the locations `mfStart l + i`. -/
theorem mfK_mfStart_add {l i : ℕ} (hl : l < 118) (hi : i < mlen l) :
    mfK (mfStart l + i) = (kSub l).getD i (WLoc.idle ∅) := by
  have h := getD_flatMap_range kSub (WLoc.idle ∅) hl (i := i) (by rwa [length_kSub])
  simp only [length_kSub] at h
  exact h

/-- **The measurement-free Steane EC gadget as locations of a circuit with classical wires**:
every location is a well-typed location on its qubits whose labelled Kraus operators span the
Kraus operators of the location, and every copy writes onto a record bit reset earlier in the
gadget and not touched in between. -/
theorem exists_wloc_mfGate : ∃ κ : ℕ → WLoc ECQ2,
    (∀ p < mfN, (κ p).Ok mfBit ∧ (κ p).supp ⊆ mfSupp p ∧ KFam.SpanLE (mfGate p) (κ p).fam) ∧
      ∀ p < mfN, ∀ q c, κ p = WLoc.copy q c →
        ∃ i < p, κ i = WLoc.reset c ∧ ∀ l, i < l → l < p → c ∉ (κ l).supp := by
  refine ⟨mfK, fun p hp => ?_, fun p hp q c hpc => ?_⟩
  · obtain ⟨l, i, hl, hi, rfl⟩ := exists_mfStart_add hp
    have hr := refines_getD (forall₂_kSub hl) (i := i) (by rwa [length_mfSub]) (KFam.one, ∅)
      (WLoc.idle ∅)
    rw [← (getD_mfList hl hi).1, ← mfK_mfStart_add hl hi] at hr
    exact hr
  obtain ⟨l, j, hl, hj, rfl⟩ := exists_mfStart_add hp
  rw [mfK_mfStart_add hl hj] at hpc
  by_cases hm : IsMeasLoc l
  swap
  · have h1 := length_kSub l
    rw [kSub_gate hm] at h1 hpc
    obtain rfl : j = 0 := by simp only [List.length_singleton] at h1; omega
    exact absurd hpc (ftK_ne_copy l q c)
  obtain ⟨ι, xb, t, hk⟩ := kSub_meas hm
  have hml : mlen l = (if xb then 1 else 0) + 14 := by
    rw [← length_kSub, hk, List.length_map, length_measK]
  have hget : ∀ j' < mlen l, mfK (mfStart l + j') = ((measK xb t).getD j' (WLoc.idle ∅)).map ι :=
    fun j' hj' => by
      rw [mfK_mfStart_add hl hj', hk, getD_map_of_lt _ (by rw [length_measK]; omega)]
  rw [← mfK_mfStart_add hl hj, hget j hj] at hpc
  rcases measK_cases (xb := xb) (t := t) (by omega : j < _) (WLoc.idle ∅) with
    ⟨-, he⟩ | ⟨a, ⟨-, he⟩ | ⟨rfl, he⟩⟩
  · rw [he] at hpc
    simp [hadK, WLoc.map] at hpc
  · rw [he] at hpc
    simp [resetK, WLoc.map] at hpc
  rw [he] at hpc
  simp only [copyK, WLoc.map, WLoc.copy.injEq] at hpc
  obtain ⟨rfl, rfl⟩ := hpc
  refine ⟨mfStart l + ((if xb then 1 else 0) + a), by omega, ?_, fun l' h1 h2 => ?_⟩
  · rw [hget _ (by omega), getD_measK_reset]
    rfl
  obtain ⟨j', rfl⟩ : ∃ j', l' = mfStart l + j' := ⟨l' - mfStart l, by omega⟩
  rw [hget j' (by omega), WLoc.supp_map]
  rcases measK_cases (xb := xb) (t := t) (by omega : j' < _) (WLoc.idle ∅) with
    ⟨hj', -⟩ | ⟨b, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩
  · omega
  · rw [he]
    simp only [resetK, WLoc.supp, Finset.map_singleton, Finset.mem_singleton,
      EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
    intro h
    obtain rfl := regOf_injective t h
    omega
  · rw [he]
    simp only [copyK, WLoc.supp, Finset.map_insert, Finset.map_singleton, Finset.mem_insert,
      Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inr.injEq, false_or]
    intro h
    obtain rfl := regOf_injective t h
    omega

end MFSteane

namespace CompiledEC

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh MFSteane

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- **The transversal `CNOT` on the column `i` of two blocks** is the `CNOT` between their data
qubits `i`. -/
theorem liftI_colι_blkCX (b₁ b₂ : B) (i : Fin 7) :
    liftI (colι (pairBlocks b₁ b₂) i)
        (blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2) =
      DepthOne.permM (F2.cnotMap (b₁, dq i) (b₂, dq i)) := by
  set j₁ : {c // c ∈ pairBlocks b₁ b₂} := ⟨b₁, mem_pairBlocks_left b₁ b₂⟩
  set j₂ : {c // c ∈ pairBlocks b₁ b₂} := ⟨b₂, mem_pairBlocks_right b₁ b₂⟩
  have hj : ∀ c : {c // c ∈ pairBlocks b₁ b₂}, colι _ i c = (b₂, dq i) ↔ c = j₂ := fun c => by
    simp [colι, j₂, Subtype.ext_iff]
  have key : ∀ σ τ : B × ECQ2 → F2, σ = F2.cnotMap (b₁, dq i) (b₂, dq i) τ ↔
      F2.EqOffRange (colι (pairBlocks b₁ b₂) i) σ τ ∧
        σ ∘ colι _ i = blkCXBits j₁ j₂ (τ ∘ colι _ i) := by
    intro σ τ
    constructor
    · rintro rfl
      refine ⟨fun x hx => ?_, funext fun c => ?_⟩
      · rw [F2.cnotMap,
          Function.update_of_ne (show x ≠ (b₂, dq i) from fun e => hx j₂ e.symm)]
      · by_cases hc : c = j₂
        · rw [hc]
          simp [F2.cnotMap, blkCXBits, colι, j₁, j₂]
        · rw [Function.comp_apply, F2.cnotMap, Function.update_of_ne (fun e => hc ((hj c).1 e)),
            blkCXBits, Function.update_of_ne hc]
          rfl
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hx : ∃ c, colι (pairBlocks b₁ b₂) i c = x
      · obtain ⟨c, rfl⟩ := hx
        have e := congrFun h2 c
        by_cases hc : c = j₂
        · rw [hc] at e ⊢
          simp only [Function.comp_apply, blkCXBits, Function.update_self] at e
          change σ (b₂, dq i) = Function.update τ (b₂, dq i) _ (b₂, dq i)
          rw [Function.update_self]
          exact e
        · rw [Function.comp_apply, blkCXBits, Function.update_of_ne hc] at e
          rw [F2.cnotMap, Function.update_of_ne (fun e' => hc ((hj c).1 e')), e]
          rfl
      · simp only [not_exists] at hx
        rw [h1 x hx, F2.cnotMap,
          Function.update_of_ne (show x ≠ (b₂, dq i) from fun e => hx j₂ e.symm)]
  ext σ τ
  simp only [liftI, blkCX, DepthOne.permM_apply, Matrix.of_apply]
  by_cases h' : σ = F2.cnotMap (b₁, dq i) (b₂, dq i) τ
  · obtain ⟨h1, h2⟩ := (key σ τ).1 h'
    rw [ite_eq_left h', ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h']
    by_cases h1 : F2.EqOffRange (colι (pairBlocks b₁ b₂) i) σ τ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h' ((key σ τ).2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-- **A column of a transversal gadget as a location of a circuit with classical wires**: an
idle or a `CNOT` on the data qubits `i` of the blocks of the gate. -/
theorem exists_wloc_col (g : DGate B) (i : Fin 7) : ∃ k : WLoc (B × ECQ2),
    k.Ok (fun x => mfBit x.2) ∧ k.supp ⊆ g.blk ×ˢ {dq i} ∧
      KFam.SpanLE (liftK (colι g.blk i) (KFam.unitFam g.colGate)) k.fam := by
  cases g with
  | idle S =>
    refine ⟨WLoc.idle (S ×ˢ {dq i}), fun w hw => ?_, subset_rfl, fun _ => ?_⟩
    · rw [Finset.mem_product, Finset.mem_singleton] at hw
      change mfBit w.2 = false
      rw [hw.2]
      rfl
    · change liftI (colι S i) 1 ∈ _
      rw [liftI_one]
      exact mem_span_labFam 1 ∅
  | cx b₁ b₂ h =>
    refine ⟨WLoc.cnot (b₁, dq i) (b₂, dq i), ⟨fun e => h (congrArg Prod.fst e), rfl, rfl⟩, ?_,
      fun _ => ?_⟩
    · intro w hw
      simp only [WLoc.supp, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [DGate.blk]
    · have e : liftI (colι (DGate.cx b₁ b₂ h).blk i) (DGate.cx b₁ b₂ h).colGate =
          DepthOne.permM (F2.cnotMap (b₁, dq i) (b₂, dq i)) := liftI_colι_blkCX b₁ b₂ i
      change liftI (colι (DGate.cx b₁ b₂ h).blk i) (DGate.cx b₁ b₂ h).colGate ∈ _
      rw [e]
      exact mem_span_labFam _ ∅

/-- **The locations with classical wires of the slots of the measurement-free compiled
circuit**, from locations `kc` of the columns and `κ` of the measurement-free gadget: the
column `i` of the gadget of `v`, or the location `l` of the gadget on the block of the `m`-th
link leaving `v`. -/
noncomputable def slotK (κ : ℕ → WLoc ECQ2) (kc : DGate B → Fin 7 → WLoc (B × ECQ2)) :
    (Σ v, D.SlotG ECGad.mf v) → WLoc (B × ECQ2)
  | ⟨v, Sum.inl i⟩ => kc (D.kind v) i
  | ⟨v, Sum.inr (m, l)⟩ =>
    (κ l.val).map ⟨fun q => (D.lay.lblk (FTIx.seg D.blk v m), q), fun _ _ h => (Prod.mk.inj h).2⟩

/-- **The measurement-free compiled circuit is a circuit with classical wires** (Gottesman,
Section 15.3.1): there is a circuit with classical wires on the qubits of `compileMF`, with the
record bits as bits, the same input and readout, locations acting on qubits of the locations of
`compileMF`, whose labelled Kraus operators span the Kraus operators of `compileMF`. -/
theorem exists_wspec_compileMF : ∃ Ws : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out,
    (∀ x, Ws.bit x = mfBit x.2) ∧ Ws.input = D.compileMF.input ∧ Ws.read = D.compileMF.read ∧
      (∀ p, Ws.supp p ⊆ D.blk1MF p) ∧
        ∀ p, KFam.SpanLE (D.compileMF.gate p) (Ws.kind p).fam := by
  obtain ⟨κ, hκ, hfr⟩ := exists_wloc_mfGate
  choose kc hkc using exists_wloc_col (B := B)
  have hK : ∀ x : Σ v, D.SlotG ECGad.mf v, (D.slotK κ kc x).Ok (fun x => mfBit x.2) ∧
      (D.slotK κ kc x).supp ⊆ D.slotBlkG ECGad.mf x.1 x.2 ∧
      KFam.SpanLE (D.slotGateG ECGad.mf x.1 x.2) (D.slotK κ kc x).fam := by
    rintro ⟨v, i | ⟨m, l⟩⟩
    · exact hkc (D.kind v) i
    obtain ⟨h1, h2, h3⟩ := hκ l l.isLt
    simp only [slotK, slotBlkG, slotGateG]
    refine ⟨WLoc.ok_map _ (fun _ => rfl) h1, ?_, KFam.SpanLE.trans
      (spanLE_liftK (fun q : ECQ2 => (D.lay.lblk (FTIx.seg D.blk v m), q)) h3)
      (WLoc.spanLE_liftK_map _ _)⟩
    rw [WLoc.supp_map]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_product.2 ⟨Finset.mem_singleton_self _, h2 hw⟩
  have hfresh : ∀ (j : Fin (D.n1G ECGad.mf + 2)) (q c : B × ECQ2),
      D.slotK κ kc (D.locEqG ECGad.mf j) = WLoc.copy q c →
        FreshAt (fun p => D.slotK κ kc (D.locEqG ECGad.mf p)) j.val c := by
    intro j q c hj
    obtain ⟨⟨v, s⟩, rfl⟩ := (D.locEqG ECGad.mf).symm.surjective j
    rw [Equiv.apply_symm_apply] at hj
    rcases s with i | ⟨m, l⟩
    · obtain ⟨h1, h2, -⟩ := hkc (D.kind v) i
      change kc (D.kind v) i = WLoc.copy q c at hj
      rw [hj] at h1 h2
      have hc := h2 (by simp [WLoc.supp] : c ∈ (WLoc.copy q c).supp)
      rw [Finset.mem_product, Finset.mem_singleton] at hc
      have h3 : mfBit c.2 = true := h1.2
      rw [hc.2] at h3
      exact absurd h3 Bool.false_ne_true
    have hl := l.isLt
    obtain ⟨q₀, c₀, hk, rfl⟩ := WLoc.eq_copy_of_map_eq_copy _ hj
    obtain ⟨i, hi, hr, hn⟩ := hfr l l.isLt q₀ c₀ hk
    obtain ⟨i', hi'⟩ : ∃ i' : Fin ECGad.mf.N, i'.val = i := ⟨⟨i, by omega⟩, rfl⟩
    refine ⟨(D.locEqG ECGad.mf).symm ⟨v, Sum.inr (m, i')⟩, ?_, ?_, fun l' h1 h2 => ?_⟩
    · rw [FTIx.locEq_symm_val, FTIx.locEq_symm_val, FTIx.slotE_inr, FTIx.slotE_inr]
      omega
    · simp only [Equiv.apply_symm_apply, slotK, hi', hr]
      rfl
    rw [FTIx.locEq_symm_val, FTIx.slotE_inr] at h1 h2
    obtain ⟨l'', hl''⟩ : ∃ l'' : Fin ECGad.mf.N,
        l''.val = l'.val - (FTIx.start D.blk ECGad.mf.N 6 v + 7 + ECGad.mf.N * m) :=
      ⟨⟨_, by omega⟩, rfl⟩
    have e : l' = (D.locEqG ECGad.mf).symm ⟨v, Sum.inr (m, l'')⟩ := by
      ext
      rw [FTIx.locEq_symm_val, FTIx.slotE_inr]
      omega
    rw [e]
    simp only [Equiv.apply_symm_apply, slotK, WLoc.supp_map, Finset.mem_map']
    exact fun hc => absurd hc (hn _ (by omega) (by omega))
  exact ⟨{ bit := fun x => mfBit x.2
           kind := fun p => D.slotK κ kc (D.locEqG ECGad.mf p)
           ok := fun p => (hK _).1
           fresh := hfresh
           input := D.compileMF.input
           input_norm := D.compileMF.input_norm
           read := D.compileMF.read },
    fun _ => rfl, rfl, rfl, fun p => (hK _).2.1, fun p => (hK _).2.2⟩

/-- **The measurement-free compiled circuit as a circuit with classical wires.** -/
noncomputable def wMF : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out :=
  Classical.choose D.exists_wspec_compileMF

/-- The bits of the circuit with classical wires are the record bits. -/
theorem wMF_bit (x : B × ECQ2) : D.wMF.bit x = mfBit x.2 :=
  (Classical.choose_spec D.exists_wspec_compileMF).1 x

/-- The circuit with classical wires has the input of the compiled circuit. -/
theorem wMF_input : D.wMF.input = D.compileMF.input :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.1

/-- The circuit with classical wires has the readout of the compiled circuit. -/
theorem wMF_read : D.wMF.read = D.compileMF.read :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.1

/-- Every location of the circuit with classical wires acts on qubits of the location of the
compiled circuit. -/
theorem wMF_supp_subset (p : Fin (D.n1G ECGad.mf + 2)) : D.wMF.supp p ⊆ D.blk1MF p :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.1 p

/-- Every Kraus operator of a location of the measurement-free compiled circuit is a
combination of the labelled Kraus operators of the location of the circuit with classical
wires. -/
theorem spanLE_wMF (p : Fin (D.n1G ECGad.mf + 2)) :
    KFam.SpanLE (D.compileMF.gate p) (D.wMF.kind p).fam :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.2 p

/-- **The measurement-free compiled circuit and its description with classical wires have the
same ideal outcome distribution**: the labels of the classical data dephase nothing that the
readout sees. -/
theorem ideal_wMF [DecidableEq Out] : D.compileMF.ideal = D.wMF.circuit.ideal :=
  ChCircuit.ideal_eq_of_spanLE D.wMF_input.symm D.wMF_read.symm D.spanLE_wMF D.wMF.isClassical

end GSpec

end CompiledEC

end HilbertMB
