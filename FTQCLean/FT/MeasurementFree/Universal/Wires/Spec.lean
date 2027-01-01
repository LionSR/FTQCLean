/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.Loc
import FTQCLean.FT.MeasurementFree.Universal.Wires.Level
/-!
# Circuits with classical wires (Section 15.3.1)

A circuit with classical wires (`WSpec`) has wires `W`, each a qubit or a bit, and locations
`WLoc W` in time order: gates and preparations on qubits, resets and reversible gates on bits,
copies of a qubit onto a bit and Pauli gates controlled by bits; no measurement except the
final readout. A copy writes onto a fresh bit: one reset earlier and not touched since. (A bit
onto which two qubits are copied is the ancilla of a parity measurement, and a phase error on
it is an error on the qubits.)

Its noise (`WSpec.noisy`) is the block-local noise in which a location outside the fault path
is coherently ideal: the ideal gate up to operators diagonal in the bits of the location, with
the environment (Gottesman, Section 15.3.1: phase errors on the classical data do not matter,
and a classical code does not correct them). The values of the bits are a classical record of
the circuit (`WSpec.isClassical`), so without faults the outcome distribution is the ideal one.

## Main definitions

* `Wire.bcfg`, `Wire.FreshAt`.
* `WSpec`, `WSpec.circuit`, `WSpec.supp`, `WSpec.inv`, `WSpec.noisy`.

## Main statements

* `WLoc.cfg_inj`, `WLoc.cfg_sep`, `WLoc.reset_out`: the record at one location.
* `WSpec.inv_step`, `WSpec.isClassical`, `WSpec.gateLocal`, `WSpec.nonempty_real`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

variable {W : Type} [Fintype W] [DecidableEq W]

namespace Wire

/-- **The values of the bits** of a configuration (`0` on the qubits). -/
def bcfg (bit : W → Bool) (σ : W → F2) : W → F2 :=
  fun w => if bit w then σ w else 0

omit [Fintype W] in
/-- **The bit `c` is fresh before the location `m`**: an earlier location is its reset, and it only
waits in between. -/
def FreshAt {n : ℕ} (kind : Fin (n + 2) → WLoc W) (m : ℕ) (c : W) : Prop :=
  ∃ i : Fin (n + 2), i.val < m ∧ kind i = WLoc.reset c ∧
    ∀ l : Fin (n + 2), i.val < l.val → l.val < m → c ∈ (kind l).supp → ∃ S, kind l = WLoc.hold S

/-- An entry of the Kraus operator `U P_s` of a gate reading the wires of `D` vanishes unless
its column has the value `s` on `D`; it is then the entry of `U`. -/
theorem labFam_op_ne_zero {U : Matrix (W → F2) (W → F2) ℂ} {D : Finset W} {s : Lab D}
    {x y : W → F2} (h : (labFam U D).op s y x ≠ 0) : labOf D x = s ∧ U y x ≠ 0 := by
  change (U * projOn D s) y x ≠ 0 at h
  rw [projOn, Matrix.mul_diagonal] at h
  by_cases hs : labOf D x = s
  · exact ⟨hs, by simpa [hs] using h⟩
  · simp [hs] at h

omit [DecidableEq W] in
/-- A nonzero entry of the matrix of a map of basis states is a transition `x ↦ f x`. -/
theorem eq_of_permM_ne_zero {f : (W → F2) → W → F2} {x y : W → F2}
    (h : DepthOne.permM f y x ≠ 0) : y = f x := by
  by_contra hne
  exact h (by rw [DepthOne.permM_apply, ite_eq_right hne])

/-- A nonzero entry of an operator acting on the wire `q` changes no other wire. -/
theorem eq_of_ctl1_ne_zero {S : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ}
    {x y : W → F2} (h : ctl1 S q P y x ≠ 0) : ∀ w, w ≠ q → y w = x w := by
  by_contra hne
  exact h (by simp only [ctl1, Matrix.of_apply, ite_eq_right hne])

/-- A nonzero entry of the Kraus operator `|ζ⟩⟨s|` on the wires of `S` changes no wire outside
`S`, its column has the value `s` on `S`, and the amplitude of its row does not vanish. -/
theorem eraseOp_ne_zero {S : Finset W} {ζ : Lab S → ℂ} {s : Lab S} {x y : W → F2}
    (h : eraseOp S ζ s y x ≠ 0) :
    (∀ w, w ∉ S → y w = x w) ∧ labOf S x = s ∧ ζ (labOf S y) ≠ 0 := by
  simp only [eraseOp, Matrix.of_apply] at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, h⟩
  · exact absurd rfl h

omit [Fintype W] in
/-- Two configurations with different values on the wires of `D` differ on a wire of `D`. -/
theorem exists_ne_of_labOf_ne {D : Finset W} {x x' : W → F2} (h : labOf D x ≠ labOf D x') :
    ∃ w ∈ D, x w ≠ x' w := by
  by_contra hne
  push Not at hne
  exact h (Subtype.ext (funext fun w => by
    by_cases hw : w ∈ D <;> simp [labOf, hw, hne w]))

/-- **Two Kraus operators of a preparation in a normalized state never have orthogonal
ranges**: the entry of `(|ζ⟩⟨a|)ᴴ |ζ⟩⟨b|` between the configurations `a`, `b` is `‖ζ‖² = 1`. -/
theorem eraseOp_gram_ne_zero (S : Finset W) {ζ : Lab S → ℂ}
    (hζ : ∑ s, Complex.normSq (ζ s) = 1) (a b : Lab S) :
    (eraseOp S ζ a)ᴴ * eraseOp S ζ b ≠ 0 := by
  have hlab : ∀ s : Lab S, labOf S s.val = s := fun s =>
    Subtype.ext (funext fun w => by
      by_cases hw : w ∈ S
      · simp [labOf, hw]
      · simp [labOf, hw, s.property w hw])
  have hop : ∀ (c : Lab S) σ, eraseOp S ζ c σ c.val =
      if ∀ w, w ∉ S → σ w = 0 then ζ (labOf S σ) else 0 := by
    intro c σ
    by_cases hσ : ∀ w, w ∉ S → σ w = 0
    · rw [ite_eq_left hσ, eraseOp, Matrix.of_apply,
        ite_eq_left ⟨fun w hw => (hσ w hw).trans (c.property w hw).symm, hlab c⟩]
    · rw [ite_eq_right hσ, eraseOp, Matrix.of_apply, ite_eq_right]
      rintro ⟨h1, -⟩
      exact hσ fun w hw => (h1 w hw).trans (c.property w hw)
  intro h0
  have e := congrFun (congrFun h0 a.val) b.val
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, hop] at e
  have e2 : ∑ σ : W → F2, (if ∀ w, w ∉ S → σ w = 0 then
      ((Complex.normSq (ζ (labOf S σ)) : ℝ) : ℂ) else 0) = 0 := by
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans e
    split_ifs
    · rw [Complex.normSq_eq_conj_mul_self]
      rfl
    · simp
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := fun σ : W → F2 => ∀ w, w ∉ S → σ w = 0) (F := inferInstance) _
      (fun σ => by simp)] at e2
  simp only [hlab] at e2
  rw [← Complex.ofReal_sum, hζ] at e2
  exact one_ne_zero (Complex.ofReal_eq_zero.1 e2)

omit [Fintype W] [DecidableEq W] in
/-- Two configurations whose values differ on a bit have different values of the bits. -/
theorem bcfg_ne_of {bit : W → Bool} {y y' : W → F2} {w : W} (hb : bit w = true)
    (hne : y w ≠ y' w) : bcfg bit y ≠ bcfg bit y' := fun e =>
  hne (by simpa [bcfg, hb] using congrFun e w)

end Wire

namespace WLoc

variable {bit : W → Bool} {k : WLoc W}

/-- **The bits of a well-typed location are read by its Kraus operators**: all transitions of
one Kraus operator start from the same values on the bits of the location. -/
theorem exists_bits_eq (h : k.Ok bit) (a : k.fam.idx) : ∃ v : W → F2, ∀ x y : W → F2,
    k.fam.op a y x ≠ 0 → ∀ w ∈ k.supp, bit w = true → x w = v w := by
  have hlab : ∀ {D : Finset W} {s : Lab D} {x : W → F2} {w : W}, labOf D x = s → w ∈ D →
      x w = s.val w := by
    rintro D s x w rfl hw
    simp [labOf, hw]
  cases k with
  | idle S => exact ⟨0, fun x y _ w hw hb => absurd hb (by simp [h w hw])⟩
  | hold S => exact ⟨a.val, fun x y hy w hw _ => hlab (labFam_op_ne_zero hy).1 hw⟩
  | cnot p q =>
    refine ⟨0, fun x y _ w hw hb => absurd hb ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · simp [h.2.1]
    · simp [Finset.mem_singleton.1 hw, h.2.2]
  | had p =>
    refine ⟨0, fun x y _ w hw hb => absurd hb ?_⟩
    simp [Finset.mem_singleton.1 hw, show bit p = false from h]
  | prep S ζ => exact ⟨0, fun x y _ w hw hb => absurd hb (by simp [h.1 w hw])⟩
  | reset c =>
    refine ⟨a.val, fun x y hy w hw _ => hlab ?_ hw⟩
    exact (eraseOp_ne_zero (S := {c}) (ζ := fun s => if s.val c = 0 then 1 else 0) hy).2.1
  | copy q c => exact ⟨a.val, fun x y hy w hw _ => hlab (labFam_op_ne_zero hy).1 hw⟩
  | bgate S g => exact ⟨a.val, fun x y hy w hw _ => hlab (labFam_op_ne_zero hy).1 hw⟩
  | cpauli S q f g =>
    refine ⟨a.val, fun x y hy w hw hb => hlab (labFam_op_ne_zero hy).1 ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · simp [h.2] at hb
    · exact hw
  | cphase c q j =>
    refine ⟨a.val, fun x y hy w hw hb => hlab (labFam_op_ne_zero hy).1 ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · simp [h.2] at hb
    · exact hw

/-- **The Kraus operators of a well-typed location are injective on the values of the bits.** -/
theorem cfg_inj (h : k.Ok bit) (a : k.fam.idx) {x y x' y' : W → F2} (hy : k.fam.op a y x ≠ 0)
    (hy' : k.fam.op a y' x' ≠ 0) (hc : bcfg bit y = bcfg bit y') : bcfg bit x = bcfg bit x' := by
  obtain ⟨v, hv⟩ := exists_bits_eq h a
  funext w
  by_cases hb : bit w = true
  · simp only [bcfg, hb, ite_true]
    by_cases hw : w ∈ k.supp
    · rw [hv x y hy w hw hb, hv x' y' hy' w hw hb]
    · rw [← apply_off_supp k a hy hw, ← apply_off_supp k a hy' hw]
      simpa [bcfg, hb] using congrFun hc w
  · simp [bcfg, hb]

/-- **Two labels of a well-typed location with orthogonal ranges lead to different values of
the bits**, for a copy provided its bit holds `0` before. -/
theorem cfg_sep (h : k.Ok bit) {a b : k.fam.idx} (hab : a ≠ b)
    (horth : (k.fam.op a)ᴴ * k.fam.op b = 0) {x y x' y' : W → F2}
    (hx : ∀ q c, k = WLoc.copy q c → x c = 0) (hx' : ∀ q c, k = WLoc.copy q c → x' c = 0)
    (hy : k.fam.op a y x ≠ 0) (hy' : k.fam.op b y' x' ≠ 0) : bcfg bit y ≠ bcfg bit y' := by
  have hsub : ∀ s t : Lab (∅ : Finset W), s = t := fun s t =>
    Subtype.ext (funext fun w => (s.property w (Finset.notMem_empty w)).trans
      (t.property w (Finset.notMem_empty w)).symm)
  cases k with
  | idle S => exact absurd (hsub a b) hab
  | cnot p q => exact absurd (hsub a b) hab
  | had p => exact absurd (hsub a b) hab
  | prep S ζ => exact absurd horth (eraseOp_gram_ne_zero S h.2 a b)
  | reset c =>
    have hζ : ∑ s : Lab ({c} : Finset W), Complex.normSq (if s.val c = 0 then 1 else 0) = 1 := by
      rw [Fintype.sum_eq_single (⟨0, fun _ _ => rfl⟩ : Lab ({c} : Finset W))]
      · simp
      · intro s hs
        rw [ite_eq_right, map_zero]
        intro h0
        refine hs (Subtype.ext (funext fun w => ?_))
        by_cases hw : w = c
        · subst hw
          exact h0
        · exact s.property w (by simpa using hw)
    exact absurd horth (eraseOp_gram_ne_zero {c} hζ a b)
  | hold S =>
    obtain ⟨hxa, hya⟩ := labFam_op_ne_zero hy
    obtain ⟨hxb, hyb⟩ := labFam_op_ne_zero hy'
    obtain ⟨w, hw, hne⟩ := exists_ne_of_labOf_ne (hxa.trans_ne (hab.trans_eq hxb.symm))
    have e : ∀ {σ τ : W → F2}, (1 : Matrix (W → F2) (W → F2) ℂ) σ τ ≠ 0 → σ = τ := by
      intro σ τ hστ
      by_contra hne'
      exact hστ (by simp [hne'])
    obtain rfl := e hya
    obtain rfl := e hyb
    exact bcfg_ne_of (h w hw) hne
  | copy q c =>
    obtain ⟨hxa, hya⟩ := labFam_op_ne_zero hy
    obtain ⟨hxb, hyb⟩ := labFam_op_ne_zero hy'
    have h0 := hx q c rfl
    have h0' := hx' q c rfl
    have hq : x q ≠ x' q := by
      intro hq
      refine hab (hxa.symm.trans (Eq.trans (Subtype.ext (funext fun w => ?_)) hxb))
      simp only [labOf]
      split_ifs with hw
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hq
        · rw [Finset.mem_singleton.1 hw, h0, h0']
      · rfl
    obtain rfl := eq_of_permM_ne_zero hya
    obtain rfl := eq_of_permM_ne_zero hyb
    refine bcfg_ne_of (w := c) h.2 ?_
    simpa [F2.cnotMap, h0, h0'] using hq
  | bgate S g =>
    obtain ⟨hxa, hya⟩ := labFam_op_ne_zero hy
    obtain ⟨hxb, hyb⟩ := labFam_op_ne_zero hy'
    obtain rfl := eq_of_permM_ne_zero hya
    obtain rfl := eq_of_permM_ne_zero hyb
    have hl : ∀ σ, labOf S (bgMap S g σ) = g (labOf S σ) := fun σ =>
      Subtype.ext (funext fun w => by
        by_cases hw : w ∈ S
        · simp [labOf, bgMap, hw]
        · exact (ite_eq_right hw).trans ((g (labOf S σ)).property w hw).symm)
    have hne : labOf S (bgMap S g x) ≠ labOf S (bgMap S g x') := by
      rw [hl, hl, hxa, hxb]
      exact g.injective.ne hab
    obtain ⟨w, hw, hne⟩ := exists_ne_of_labOf_ne hne
    exact bcfg_ne_of (h w hw) hne
  | cpauli S q f g =>
    obtain ⟨hxa, hya⟩ := labFam_op_ne_zero hy
    obtain ⟨hxb, hyb⟩ := labFam_op_ne_zero hy'
    obtain ⟨w, hw, hne⟩ := exists_ne_of_labOf_ne (hxa.trans_ne (hab.trans_eq hxb.symm))
    have hb := h.1 w hw
    have hwq : w ≠ q := by
      rintro rfl
      simp [h.2] at hb
    refine bcfg_ne_of hb ?_
    rwa [eq_of_ctl1_ne_zero hya w hwq, eq_of_ctl1_ne_zero hyb w hwq]
  | cphase c q j =>
    obtain ⟨hxa, hya⟩ := labFam_op_ne_zero hy
    obtain ⟨hxb, hyb⟩ := labFam_op_ne_zero hy'
    obtain ⟨w, hw, hne⟩ := exists_ne_of_labOf_ne (hxa.trans_ne (hab.trans_eq hxb.symm))
    have hb := h.1 w hw
    have hwq : w ≠ q := by
      rintro rfl
      simp [h.2] at hb
    refine bcfg_ne_of hb ?_
    rwa [eq_of_ctl1_ne_zero hya w hwq, eq_of_ctl1_ne_zero hyb w hwq]

/-- Bits that wait keep their values. -/
theorem hold_out (S : Finset W) (a : (WLoc.hold S).fam.idx) {x y : W → F2}
    (h : (WLoc.hold S).fam.op a y x ≠ 0) : y = x := by
  by_contra hne
  exact (labFam_op_ne_zero h).2 (Matrix.one_apply_ne hne)

/-- A reset leaves its bit in `0`. -/
theorem reset_out (c : W) (a : (WLoc.reset c).fam.idx) {x y : W → F2}
    (h : (WLoc.reset c).fam.op a y x ≠ 0) : y c = 0 := by
  have h2 := (eraseOp_ne_zero (S := {c}) (ζ := fun s => if s.val c = 0 then 1 else 0) h).2.2
  by_contra hy
  exact h2 (by simp [labOf, hy])

end WLoc

/-- **A circuit with classical wires** (Gottesman, Section 15.3.1): wires `W`, each a qubit or a
bit; `n + 2` well-typed locations in time order, every copy onto a fresh bit; an input state;
the final readout of all wires followed by a classical map. -/
structure WSpec (W : Type) [Fintype W] [DecidableEq W] (n : ℕ) (Out : Type) where
  /-- The wires that are bits. -/
  bit : W → Bool
  /-- The locations. -/
  kind : Fin (n + 2) → WLoc W
  /-- The locations are well typed. -/
  ok : ∀ j, (kind j).Ok bit
  /-- Every copy writes onto a fresh bit. -/
  fresh : ∀ j q c, kind j = WLoc.copy q c → FreshAt kind j.val c
  /-- The input state. -/
  input : (W → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final readout. -/
  read : (W → F2) → Out

namespace WSpec

variable {n : ℕ} {Out : Type} (Ws : WSpec W n Out)

/-- **The channel circuit of a circuit with classical wires.** -/
noncomputable def circuit : ChCircuit n (W → F2) Out where
  gate j := (Ws.kind j).fam
  gate_proj j := WLoc.isProj_fam (Ws.ok j)
  input := Ws.input
  input_norm := Ws.input_norm
  read := Ws.read

/-- **The wires of each location.** -/
def supp (j : Fin (n + 2)) : Finset W :=
  (Ws.kind j).supp

/-- The values of the bits that can occur before the location `m`: the fresh bits hold `0`. -/
def inv (m : ℕ) (t : W → F2) : Prop :=
  ∀ c, FreshAt Ws.kind m c → t c = 0

/-- **The ideal channels act on the wires of their locations.** -/
theorem gateLocal : Ws.circuit.GateLocal Ws.supp :=
  fun j a => (Ws.kind j).fam_local a

/-- Fresh bits hold `0`: the invariant is preserved by every location. -/
theorem inv_step (j : Fin (n + 2)) (a : (Ws.kind j).fam.idx) {x y : W → F2}
    (hx : Ws.inv j (bcfg Ws.bit x)) (h : (Ws.kind j).fam.op a y x ≠ 0) :
    Ws.inv (j + 1) (bcfg Ws.bit y) := by
  intro c hc
  obtain ⟨i, hi, hk, hl⟩ := hc
  simp only [bcfg]
  split_ifs with hb
  · rcases lt_or_eq_of_le (Nat.lt_add_one_iff.1 hi) with hij | hij
    · have hyx : y c = x c := by
        by_cases hcs : c ∈ (Ws.kind j).supp
        · obtain ⟨S, hS⟩ := hl j hij (Nat.lt_add_one _) hcs
          have key : ∀ (k : WLoc W) (a : k.fam.idx), k = WLoc.hold S → k.fam.op a y x ≠ 0 →
              y = x := by
            rintro k a rfl h
            exact WLoc.hold_out S a h
          rw [key _ a hS h]
        · exact WLoc.apply_off_supp (Ws.kind j) a h hcs
      rw [hyx]
      have := hx c ⟨i, hij, hk, fun l h1 h2 => hl l h1 (h2.trans (Nat.lt_add_one _))⟩
      simpa [bcfg, hb] using this
    · obtain rfl : i = j := Fin.ext hij
      have key : ∀ (k : WLoc W) (a : k.fam.idx), k = WLoc.reset c → k.fam.op a y x ≠ 0 →
          y c = 0 := by
        rintro k a rfl h
        exact WLoc.reset_out c a h
      exact key _ a hk h
  · rfl

/-- **The values of the bits are a classical record of a circuit with classical wires.** -/
theorem isClassical : Ws.circuit.IsClassical (bcfg Ws.bit) Ws.inv where
  inv_input x _ c hc := by
    obtain ⟨i, hi, -⟩ := hc
    exact absurd hi (Nat.not_lt_zero _)
  inv_step j a x y hx h := Ws.inv_step j a hx h
  inj j a x y x' y' hy hy' hc := WLoc.cfg_inj (Ws.ok j) a hy hy' hc
  sep j a b hab horth x y x' y' hx hx' hy hy' := by
    have key : ∀ z : W → F2, Ws.inv j (bcfg Ws.bit z) →
        ∀ q c, Ws.kind j = WLoc.copy q c → z c = 0 := by
      intro z hz q c hk
      have hb : Ws.bit c = true := by
        have := Ws.ok j
        rw [hk] at this
        exact this.2
      have h0 := hz c (Ws.fresh j q c hk)
      simpa [bcfg, hb] using h0
    exact WLoc.cfg_sep (Ws.ok j) hab horth (key x hx) (key x' hx') hy hy'

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with classical wires** (Gottesman, Section 15.3.1): block-local faults,
every location outside the fault path the ideal gate up to operators diagonal in the bits it
reads, with environments of any type. Without faults the outcome distribution is the ideal
one. -/
noncomputable def noisy : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  Ws.circuit.noisyCoh Ws.supp Ws.isClassical

/-- **The noise class is not empty**: the ideal circuit is a realization without faults. -/
theorem nonempty_real : Nonempty (Ws.noisy.Real ∅) :=
  let r := (ChCircuit.trivialLocalRealization Ws.gateLocal Unit fun _ => ()).toAny.toView
  ⟨(Ws.circuit.noisyViewAny_realizedIn_noisyCoh Ws.supp Ws.isClassical r).choose⟩

end WSpec

end HilbertMB
