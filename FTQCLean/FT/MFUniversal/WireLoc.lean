/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneFTECProj
import FTQCLean.FT.MFUniversal.WireCoherent
/-!
# Locations of circuits with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1: the classical processing of a fault-tolerant protocol becomes a
circuit without measurement acting on classical data. This file lists the locations of such
circuits on wires `W`, each a qubit or a bit, with their ideal channels on the register
`W → F2`:

* `idle S`, `cnot a b`, `had a`, `prep S ζ` on qubits (waiting, `CNOT`, Hadamard gate,
  preparation of the qubits `S` in the state `ζ`);
* `hold S`, `reset c`, `bgate S g` on bits (waiting, reset to `0`, a reversible gate);
* `copy q c` (the `CNOT` from the qubit `q` onto the bit `c`) and `cpauli S q a b` (the Pauli
  `X^{a s} Z^{b s}` on the qubit `q` for the value `s` of the bits `S`);
* `cphase c q j` (the power `S^j` of the phase gate on the qubit `q`, applied when the bit `c`,
  if there is one, has the value `1`).

The ideal channel of a location has one Kraus operator for every value of the data it reads:
`U P_s` for the gates, `P_s` the projector on the value `s` of the bits of the location (and of
the copied qubit), and `|ζ⟩⟨x|` for the preparations and resets. A location that is coherently
ideal for this channel (`KFam.CohIdealOn`) is the gate `U` up to operators diagonal in these
values; nothing is dephased.

## Main definitions

* `Wire.Lab`, `Wire.projOn`, `Wire.labFam`, `Wire.eraseFam`: labels and labelled channels.
* `WLoc`, `WLoc.fam`, `WLoc.supp`, `WLoc.Ok`, `WLoc.map`.

## Main statements

* `WLoc.isProj_fam`, `WLoc.fam_local`: the ideal channels are projective instruments acting on
  the wires of their locations.
* `WLoc.spanLE_liftK_map`, `WLoc.supp_map`, `WLoc.ok_map`: locations placed on other wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh

namespace Wire

variable {W W' : Type}

/-- **The values of the wires of `D`**: configurations vanishing outside `D`. -/
abbrev Lab (D : Finset W) : Type := {s : W → F2 // ∀ w, w ∉ D → s w = 0}

/-- The value of the wires of `D` in the configuration `σ`. -/
def labOf (D : Finset W) [DecidablePred (· ∈ D)] (σ : W → F2) : Lab D :=
  ⟨fun w => if w ∈ D then σ w else 0, fun _ hw => by simp only [hw, ↓reduceIte]⟩

/-- The values of the wires `ι '' S` from the values of the wires `S`. -/
noncomputable def labPush (ι : W ↪ W') (S : Finset W) (s : Lab S) : Lab (S.map ι) :=
  ⟨Function.extend ι s.val 0, fun w' hw' => by
    by_cases h : ∃ w, ι w = w'
    · obtain ⟨w, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact s.property w fun hw => hw' (Finset.mem_map_of_mem ι hw)
    · rw [Function.extend_apply' _ _ _ h]
      rfl⟩

/-- The values of the wires `S` from the values of the wires `ι '' S`. -/
def labPull (ι : W ↪ W') (S : Finset W) (s : Lab (S.map ι)) : Lab S :=
  ⟨s.val ∘ ι, fun w hw => s.property (ι w) fun h => hw (by simpa using h)⟩

/-- The values of the wires `S` and of the wires `ι '' S` correspond. -/
noncomputable def labEquiv (ι : W ↪ W') (S : Finset W) : Lab S ≃ Lab (S.map ι) where
  toFun := labPush ι S
  invFun := labPull ι S
  left_inv s := Subtype.ext (funext fun w => ι.injective.extend_apply _ _ _)
  right_inv s := Subtype.ext (funext fun w' => by
    by_cases h : ∃ w, ι w = w'
    · obtain ⟨w, rfl⟩ := h
      exact ι.injective.extend_apply _ _ _
    · refine (Function.extend_apply' _ _ _ h).trans (s.property w' fun hw' => h ?_).symm
      obtain ⟨w, -, hw⟩ := Finset.mem_map.1 hw'
      exact ⟨w, hw⟩)

variable [Fintype W] [DecidableEq W]

/-- **The projector on the value `s` of the wires of `D`.** -/
def projOn (D : Finset W) (s : Lab D) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.diagonal fun σ => if labOf D σ = s then 1 else 0

/-- The projection on the values of no wire is the identity. -/
theorem projOn_empty (s : Lab (∅ : Finset W)) :
    projOn ∅ s = 1 := by
  rw [projOn, ← diagonal_one]
  refine congrArg diagonal (funext fun σ => ite_eq_left ?_)
  exact Subtype.ext (funext fun w => by simp [labOf, s.property w (Finset.notMem_empty w)])

/-- **The gate `U` reading the wires of `D`**: the Kraus operators `U P_s`, one for every value
`s` of the wires of `D`. -/
def labFam (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) : KFam (W → F2) :=
  ⟨Lab D, fun s => U * projOn D s⟩

/-- The Kraus operator `|ζ⟩⟨x|` on the wires of `S`. -/
def eraseOp (S : Finset W) (ζ : Lab S → ℂ) (x : Lab S) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if (∀ w, w ∉ S → σ w = τ w) ∧ labOf S τ = x then ζ (labOf S σ) else 0

/-- **The preparation of the wires of `S` in the state `ζ`**: the Kraus operators `|ζ⟩⟨x|`. -/
def eraseFam (S : Finset W) (ζ : Lab S → ℂ) : KFam (W → F2) :=
  ⟨Lab S, eraseOp S ζ⟩

/-- The single-qubit operator `e` on the wire `q`. -/
def on1 (q : W) (e : Matrix F2 F2 ℂ) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if ∀ w, w ≠ q → σ w = τ w then e (σ q) (τ q) else 0

/-- The Pauli matrix `X^a Z^b`. -/
def pauli1 (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun x y => if x = y + a then (if b = 1 ∧ y = 1 then -1 else 1) else 0

/-- The power `S^j = diag(1, i^j)` of the phase gate. -/
def phaseM (j : ZMod 4) : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun x => if x = 1 then Complex.I ^ j.val else 1

/-- The operator `P s` on the wire `q` for the value `s` of the wires of `S`. -/
def ctl1 (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if ∀ w, w ≠ q → σ w = τ w then P (labOf S τ) (σ q) (τ q) else 0

/-- The basis-state map of the `CNOT` from the wire `a` onto the wire `b`. -/
def cnotMap (a b : W) (σ : W → F2) : W → F2 :=
  Function.update σ b (σ b + σ a)

/-- The basis-state map of the gate `g` on the wires of `S`. -/
def bgMap (S : Finset W) (g : Equiv.Perm (Lab S)) (σ : W → F2) : W → F2 :=
  fun w => if w ∈ S then (g (labOf S σ)).val w else σ w

/-! ### Values of wires -/

omit [Fintype W] in
/-- The value of the wires of `D` in `σ` is `s` exactly when `σ` agrees with `s` on `D`. -/
theorem labOf_eq_iff {D : Finset W} {σ : W → F2} {s : Lab D} :
    labOf D σ = s ↔ ∀ w ∈ D, σ w = s.val w := by
  refine ⟨fun h w hw => ?_, fun h => Subtype.ext (funext fun w => ?_)⟩
  · rw [← h]
    exact (ite_eq_left hw).symm
  · by_cases hw : w ∈ D
    · exact (ite_eq_left hw).trans (h w hw)
    · exact (ite_eq_right hw).trans (s.property w hw).symm

omit [Fintype W] in
/-- The value of the wires of `D` in a value `s` of these wires is `s`. -/
theorem labOf_val (D : Finset W) (s : Lab D) : labOf D s.val = s :=
  labOf_eq_iff.2 fun _ _ => rfl

omit [Fintype W] in
/-- Two configurations have the same value on the wires of `D` exactly when they agree on `D`. -/
theorem labOf_eq_labOf_iff {D : Finset W} {σ τ : W → F2} :
    labOf D σ = labOf D τ ↔ ∀ w ∈ D, σ w = τ w := by
  rw [labOf_eq_iff]
  exact forall₂_congr fun w hw => by rw [show (labOf D τ).val w = τ w from ite_eq_left hw]

/-! ### Projectors on values of wires -/

/-- The projector on a value of the wires of `D` is self-adjoint. -/
theorem conjTranspose_projOn (D : Finset W) (s : Lab D) : (projOn D s)ᴴ = projOn D s := by
  rw [projOn, diagonal_conjTranspose]
  congr 1
  funext σ
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The projectors on two values of the wires of `D` are orthogonal. -/
theorem projOn_mul_projOn (D : Finset W) (s s' : Lab D) :
    projOn D s * projOn D s' = if s = s' then projOn D s else 0 := by
  rw [projOn, projOn, diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext σ
    split_ifs <;> simp
  · rw [← diagonal_zero]
    congr 1
    funext σ
    split_ifs with h1 h2 <;> simp_all

/-- The projectors on the values of the wires of `D` sum to the identity. -/
theorem sum_projOn (D : Finset W) : ∑ s, projOn D s = 1 := by
  ext σ τ
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [projOn, diagonal_apply]
  split_ifs <;> simp

/-- The projector on a value of the wires of `D` is nonzero. -/
theorem projOn_ne_zero (D : Finset W) (s : Lab D) : projOn D s ≠ 0 := fun h => by
  have := congrFun (congrFun h s.val) s.val
  rw [projOn, diagonal_apply_eq, labOf_val, ite_eq_left rfl] at this
  exact one_ne_zero this

/-- **A family whose initial projections are the projectors on the values of wires is a
projective instrument**: here the initial projection of the Kraus operator `a` is `P_{e a}`, for
a relabelling `e` of the values of the wires of `D`. -/
theorem isProj_of_gram {G : KFam (W → F2)} (D : Finset W) (e : G.idx ≃ Lab D)
    (h : ∀ a, (G.op a)ᴴ * G.op a = projOn D (e a)) : G.IsProj where
  tp := by
    rw [KFam.IsTP]
    simp only [h]
    rw [e.sum_comp (projOn D), sum_projOn]
  ne a h0 := projOn_ne_zero D (e a) (by rw [← h a, h0, Matrix.mul_zero])
  orth a b hab := by
    rw [h, h, projOn_mul_projOn, ite_eq_right (e.injective.ne hab)]

/-- **A unitary gate reading wires is a projective instrument.** -/
theorem isProj_labFam {U : Matrix (W → F2) (W → F2) ℂ} (hU : Uᴴ * U = 1) (D : Finset W) :
    (labFam U D).IsProj :=
  isProj_of_gram D (Equiv.refl _) fun (s : Lab D) => by
    change (U * projOn D s)ᴴ * (U * projOn D s) = projOn D s
    rw [conjTranspose_mul, conjTranspose_projOn, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, projOn_mul_projOn, ite_eq_left rfl]

/-- A sum over the configurations agreeing with `τ` outside `S` is a sum over the values of the
wires of `S`. -/
theorem sum_agreeOff (S : Finset W) (τ : W → F2) (f : Lab S → ℂ) :
    ∑ σ, (if ∀ w, w ∉ S → σ w = τ w then f (labOf S σ) else 0) = ∑ s, f s := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (labOf S) (fun s w => if w ∈ S then s.val w else τ w) (by simp)
    (fun s _ => ?_) (fun σ hσ => ?_) (fun s _ => labOf_eq_iff.2 fun w hw => ite_eq_left hw)
    fun _ _ => rfl
  · simp only [mem_filter, mem_univ, true_and]
    intro w hw
    rw [ite_eq_right hw]
  · simp only [mem_filter, mem_univ, true_and] at hσ
    funext w
    by_cases hw : w ∈ S
    · exact (ite_eq_left hw).trans (ite_eq_left hw)
    · exact (ite_eq_right hw).trans (hσ w hw).symm

/-- **The initial projection of the Kraus operator `|ζ⟩⟨x|`** is the projector on the value `x`
of the wires of `S`, for a normalized state `ζ`. -/
theorem conjTranspose_eraseOp_mul_self (S : Finset W) {ζ : Lab S → ℂ}
    (hζ : ∑ s, Complex.normSq (ζ s) = 1) (x : Lab S) :
    (eraseOp S ζ x)ᴴ * eraseOp S ζ x = projOn S x := by
  ext τ τ'
  simp only [Matrix.mul_apply, conjTranspose_apply, eraseOp, of_apply, projOn, diagonal_apply]
  have key : ∀ σ : W → F2,
      star (if (∀ w, w ∉ S → σ w = τ w) ∧ labOf S τ = x then ζ (labOf S σ) else 0) *
        (if (∀ w, w ∉ S → σ w = τ' w) ∧ labOf S τ' = x then ζ (labOf S σ) else 0) =
      if ∀ w, w ∉ S → σ w = τ w then
        (if τ = τ' ∧ labOf S τ = x then (Complex.normSq (ζ (labOf S σ)) : ℂ) else 0) else 0 := by
    intro σ
    by_cases h1 : ∀ w, w ∉ S → σ w = τ w
    · rw [ite_eq_left h1]
      by_cases h2 : τ = τ' ∧ labOf S τ = x
      · obtain ⟨rfl, hx⟩ := h2
        rw [ite_eq_left (show (∀ w, w ∉ S → σ w = τ w) ∧ labOf S τ = x from ⟨h1, hx⟩),
          ite_eq_left (show τ = τ ∧ labOf S τ = x from ⟨rfl, hx⟩),
          Complex.normSq_eq_conj_mul_self]
        rfl
      · rw [ite_eq_right h2]
        by_cases hx : labOf S τ = x
        · have hτ' : ¬((∀ w, w ∉ S → σ w = τ' w) ∧ labOf S τ' = x) := fun ⟨h3, hx'⟩ =>
            h2 ⟨funext fun w => by
              by_cases hw : w ∈ S
              · exact labOf_eq_labOf_iff.1 (hx.trans hx'.symm) w hw
              · exact (h1 w hw).symm.trans (h3 w hw), hx⟩
          rw [ite_eq_right hτ', mul_zero]
        · rw [ite_eq_right fun h => hx h.2, star_zero, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1, star_zero, zero_mul]
  rw [Finset.sum_congr rfl fun σ _ => key σ, sum_agreeOff S τ fun s =>
    if τ = τ' ∧ labOf S τ = x then (Complex.normSq (ζ s) : ℂ) else 0, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]
  have h1 : ∑ s, (Complex.normSq (ζ s) : ℂ) = 1 := by exact_mod_cast hζ
  rw [h1]

/-- **The preparation of wires in a normalized state is a projective instrument.** -/
theorem isProj_eraseFam (S : Finset W) {ζ : Lab S → ℂ} (hζ : ∑ s, Complex.normSq (ζ s) = 1) :
    (eraseFam S ζ).IsProj :=
  isProj_of_gram S (Equiv.refl _) (conjTranspose_eraseOp_mul_self S hζ)

/-! ### Unitarity of the gates -/

omit [Fintype W] in
/-- The `CNOT` between two different wires is an involution of the basis states. -/
theorem cnotMap_involutive {a b : W} (h : a ≠ b) : Function.Involutive (cnotMap a b) := by
  intro σ
  funext w
  by_cases hw : w = b
  · subst hw
    simp only [cnotMap, Function.update_self, Function.update_of_ne h]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [cnotMap, Function.update_of_ne hw]

omit [Fintype W] in
/-- The gate `g` on the wires of `S` changes their value by `g`. -/
theorem labOf_bgMap (S : Finset W) (g : Equiv.Perm (Lab S)) (σ : W → F2) :
    labOf S (bgMap S g σ) = g (labOf S σ) :=
  labOf_eq_iff.2 fun _ hw => ite_eq_left hw

omit [Fintype W] in
/-- The basis-state map of a reversible gate on wires is injective. -/
theorem bgMap_injective (S : Finset W) (g : Equiv.Perm (Lab S)) :
    Function.Injective (bgMap S g) := by
  intro σ σ' h
  have h1 : labOf S σ = labOf S σ' := g.injective (by rw [← labOf_bgMap, ← labOf_bgMap, h])
  funext w
  by_cases hw : w ∈ S
  · exact labOf_eq_labOf_iff.1 h1 w hw
  · simpa [bgMap, hw] using congrFun h w

/-- The basis-state matrix of an injective map is an isometry. -/
theorem conjTranspose_permM_mul_self {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Injective f) : (DepthOne.permM f)ᴴ * DepthOne.permM f = 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, DepthOne.permM_apply, Matrix.one_apply]
  simp [hf.eq_iff, eq_comm]

/-- A sum over the configurations agreeing with `τ` outside the wire `q` is a sum over the value
of the wire `q`. -/
theorem sum_agreeOff_one (q : W) (τ : W → F2) (f : (W → F2) → ℂ) :
    ∑ σ, (if ∀ w, w ≠ q → σ w = τ w then f σ else 0) = ∑ x, f (Function.update τ q x) := by
  rw [← Finset.sum_filter]
  have hu : ∀ σ ∈ univ.filter fun σ : W → F2 => ∀ w, w ≠ q → σ w = τ w,
      Function.update τ q (σ q) = σ := fun σ hσ =>
    (Function.eq_update_iff.2 ⟨rfl, (mem_filter.1 hσ).2⟩).symm
  refine Finset.sum_nbij' (fun σ => σ q) (Function.update τ q) (by simp) (fun x _ => ?_) hu
    (fun x _ => Function.update_self ..) fun σ hσ => by rw [hu σ hσ]
  simp only [mem_filter, mem_univ, true_and]
  exact fun w hw => Function.update_of_ne hw _ _

/-- **Products of controlled single-wire operators**: `(P_s)† Q_s` on the wire `q`, for the
value `s` of the wires of `S` not containing `q`. -/
theorem conjTranspose_ctl1_mul {S : Finset W} {q : W} (hq : q ∉ S)
    (P Q : Lab S → Matrix F2 F2 ℂ) :
    (ctl1 S q P)ᴴ * ctl1 S q Q = ctl1 S q fun s => (P s)ᴴ * Q s := by
  ext τ τ'
  simp only [Matrix.mul_apply, conjTranspose_apply, ctl1, of_apply]
  rw [Finset.sum_congr rfl fun σ _ => by rw [apply_ite star, star_zero, ite_mul, zero_mul],
    sum_agreeOff_one]
  by_cases h : ∀ w, w ≠ q → τ w = τ' w
  · have hl : labOf S τ = labOf S τ' :=
      labOf_eq_labOf_iff.2 fun w hw => h w fun e => hq (e ▸ hw)
    rw [ite_eq_left h, hl]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_eq_left fun w hw => (Function.update_of_ne hw _ _).trans (h w hw),
      Function.update_self]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right fun h' => h fun w hw => (Function.update_of_ne hw x τ).symm.trans (h' w hw),
      mul_zero]

/-- The operator `e` on the wire `q` is the operator `e` controlled by no wire. -/
theorem on1_eq_ctl1 (q : W) (e : Matrix F2 F2 ℂ) : on1 q e = ctl1 ∅ q fun _ => e :=
  rfl

/-- The identity on the wire `q`, for every value of the wires of `S`, is the identity. -/
theorem ctl1_one (S : Finset W) (q : W) : ctl1 S q (fun _ => 1) = 1 := by
  ext σ τ
  simp only [ctl1, of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h' hq
    · exact absurd (funext fun w => if hw : w = q then hw ▸ hq else h' w hw) h
    · rfl
    · rfl

/-- **A controlled unitary on a wire is unitary**, when the wire is not one of the controls. -/
theorem conjTranspose_ctl1_mul_self {S : Finset W} {q : W} (hq : q ∉ S)
    {P : Lab S → Matrix F2 F2 ℂ} (hP : ∀ s, (P s)ᴴ * P s = 1) :
    (ctl1 S q P)ᴴ * ctl1 S q P = 1 := by
  rw [conjTranspose_ctl1_mul hq]
  simp only [hP]
  exact ctl1_one S q

/-- The Pauli matrices are unitary. -/
theorem conjTranspose_pauli1_mul_self (a b : F2) : (pauli1 a b)ᴴ * pauli1 a b = 1 := by
  ext x y
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl
      <;>
    simp [pauli1, Matrix.mul_apply]

/-- The powers of the phase gate are unitary. -/
theorem conjTranspose_phaseM_mul_self (j : ZMod 4) : (phaseM j)ᴴ * phaseM j = 1 := by
  rw [phaseM, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs
  · rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I,
      neg_neg, one_pow]
  · simp

/-- The square of the phase gate is the Pauli matrix `Z`. -/
theorem phaseM_two : phaseM 2 = pauli1 0 1 := by
  ext x y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [phaseM, pauli1, show (2 : ZMod 4).val = 2 from rfl]

/-- The state `|0⟩` of a bit is normalized. -/
theorem sum_normSq_reset (c : W) :
    ∑ s : Lab ({c} : Finset W), Complex.normSq (if s.val c = 0 then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (labOf {c} 0) (fun s _ hs => ?_) fun h => absurd (mem_univ _) h]
  · simp [labOf]
  · rw [ite_eq_right fun h0 => hs (labOf_eq_iff.2 fun w hw => by
      rw [Finset.mem_singleton.1 hw, h0]; rfl).symm, Complex.normSq_zero]

/-! ### Supports of the gates -/

/-- The projector on a value of the wires of `D` acts on the wires of `D`. -/
theorem isSupportedOn_projOn (D : Finset W) (s : Lab D) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (projOn D s) D := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ => diagonal_apply_ne _ fun h => hne (congrFun h v),
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  have key : ∀ {σ τ : W → F2}, (∀ v, v ∉ D → σ v = τ v) → (σ = τ ↔ ∀ v ∈ D, σ v = τ v) :=
    fun hoff => ⟨fun h v _ => congrFun h v,
      fun h => funext fun v => if hv : v ∈ D then h v hv else hoff v hv⟩
  have e : σ = τ ↔ σ' = τ' := by
    rw [key h3, key h4]
    exact forall₂_congr fun v hv => by rw [h1 v hv, h2 v hv]
  simp only [projOn, diagonal_apply, labOf_eq_labOf_iff.2 h1]
  by_cases h : σ = τ
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.2 h)]

/-- The Kraus operator `|ζ⟩⟨x|` on the wires of `S` acts on the wires of `S`. -/
theorem isSupportedOn_eraseOp (S : Finset W) (ζ : Lab S → ℂ) (x : Lab S) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (eraseOp S ζ x) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ite_eq_right fun h => hne (h.1 v hv),
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  simp only [eraseOp, of_apply, labOf_eq_labOf_iff.2 h1, labOf_eq_labOf_iff.2 h2,
    and_iff_right h3, and_iff_right h4]

/-- The operator `P s` on the wire `q`, controlled by the wires of `S`, acts on every set of
wires containing `q` and `S`. -/
theorem isSupportedOn_ctl1 {S T : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ} (hq : q ∈ T)
    (hS : S ⊆ T) : Matrix.IsSupportedOn (X := fun _ : W => F2) (ctl1 S q P) T := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ite_eq_right fun h => hne (h v fun e => hv (e ▸ hq)),
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  have hc : (∀ w, w ≠ q → σ w = τ w) ↔ ∀ w, w ≠ q → σ' w = τ' w :=
    forall_congr' fun w => imp_congr_right fun _ =>
      if hw : w ∈ T then by rw [h1 w hw, h2 w hw] else iff_of_true (h3 w hw) (h4 w hw)
  simp only [ctl1, of_apply, labOf_eq_labOf_iff.2 fun w hw => h2 w (hS hw), h1 q hq, h2 q hq]
  by_cases h : ∀ w, w ≠ q → σ w = τ w
  · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hc.2 h)]

/-- The `CNOT` from `a` to `b` acts on every set of wires containing `a` and `b`. -/
theorem isSupportedOn_cnotMap {a b : W} {T : Finset W} (ha : a ∈ T) (hb : b ∈ T) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (DepthOne.permM (cnotMap a b)) T := by
  refine isSupportedOn_permM _ _
    (fun τ q hq => Function.update_of_ne (by rintro rfl; exact hq hb) _ _) fun τ τ' h q hq => ?_
  by_cases hqb : q = b
  · subst hqb
    simp only [cnotMap, Function.update_self, h q hq, h a ha]
  · simp only [cnotMap, Function.update_of_ne hqb, h q hq]

/-- The reversible gate `g` on the wires of `S` acts on the wires of `S`. -/
theorem isSupportedOn_bgMap (S : Finset W) (g : Equiv.Perm (Lab S)) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (DepthOne.permM (bgMap S g)) S :=
  isSupportedOn_permM _ _ (fun _ _ hq => ite_eq_right hq) fun τ τ' h q hq => by
    simp only [bgMap, ite_eq_left hq, labOf_eq_labOf_iff.2 h]

/-! ### Gates placed on other wires -/

omit [Fintype W] [DecidableEq W] in
/-- Two configurations agreeing off the image of `ι` and on it are equal. -/
theorem eq_of_offImg {ι : W → W'} {σ τ : W' → F2} (h : OffImg ι σ τ) (h' : σ ∘ ι = τ ∘ ι) :
    σ = τ := by
  funext b
  by_cases hb : ∃ a, ι a = b
  · obtain ⟨a, rfl⟩ := hb
    exact congrFun h' a
  · exact h b fun a ha => hb ⟨a, ha⟩

omit [Fintype W] [DecidableEq W] in
/-- The set of the placed optional wire is the placed set of the optional wire. -/
theorem toFinset_optionMap (ι : W ↪ W') (c : Option W) :
    (c.map ι).toFinset = c.toFinset.map ι := by
  cases c <;> simp

variable [DecidableEq W']

omit [Fintype W] in
/-- The placed optional wire has the value `1` exactly when the optional wire has the value `1`
in the configuration read along `ι`. -/
theorem forall_toFinset_optionMap_iff (ι : W ↪ W') (c : Option W) (σ : W' → F2) :
    (∀ w ∈ (c.map ι).toFinset, (labOf (c.map ι).toFinset σ).val w = 1) ↔
      ∀ w ∈ c.toFinset, (labOf c.toFinset (σ ∘ ι)).val w = 1 := by
  cases c <;> simp [labOf]

omit [Fintype W] in
/-- The value of the wires `ι '' D` is the value of the wires `D` pushed along `ι`. -/
theorem labOf_map (ι : W ↪ W') (D : Finset W) (σ : W' → F2) :
    labOf (D.map ι) σ = labPush ι D (labOf D (σ ∘ ι)) := by
  refine Subtype.ext (funext fun w' => ?_)
  by_cases h : ∃ w, ι w = w'
  · obtain ⟨w, rfl⟩ := h
    change (if ι w ∈ D.map ι then σ (ι w) else 0) =
      Function.extend ι (labOf D (σ ∘ ι)).val 0 (ι w)
    rw [ι.injective.extend_apply]
    by_cases hw : w ∈ D
    · rw [ite_eq_left ((Finset.mem_map' ι).2 hw)]
      exact (ite_eq_left hw).symm
    · rw [ite_eq_right (mt (Finset.mem_map' ι).1 hw)]
      exact (ite_eq_right hw).symm
  · change (if w' ∈ D.map ι then σ w' else 0) = Function.extend ι _ 0 w'
    rw [Function.extend_apply' _ _ _ h, ite_eq_right fun hw => ?_]
    · rfl
    · obtain ⟨w, -, hw⟩ := Finset.mem_map.1 hw
      exact h ⟨w, hw⟩

omit [Fintype W] in
/-- The value of the wires `D` read off the wires `ι '' D`. -/
theorem labPull_labOf_map (ι : W ↪ W') (D : Finset W) (σ : W' → F2) :
    labPull ι D (labOf (D.map ι) σ) = labOf D (σ ∘ ι) := by
  rw [labOf_map]
  exact (labEquiv ι D).left_inv _

omit [Fintype W] in
/-- The wires `ι '' D` have the value pushed from `s` exactly when the wires `D` have the value
`s` in the configuration read along `ι`. -/
theorem labOf_map_eq_labPush_iff (ι : W ↪ W') (D : Finset W) (σ : W' → F2) (s : Lab D) :
    labOf (D.map ι) σ = labPush ι D s ↔ labOf D (σ ∘ ι) = s := by
  rw [labOf_map]
  exact (labEquiv ι D).injective.eq_iff

variable [Fintype W']

/-- **The projector on a value of wires, placed on other wires.** -/
theorem liftI_projOn (ι : W ↪ W') (D : Finset W) (s : Lab D) :
    liftI ι (projOn D s) = projOn (D.map ι) (labPush ι D s) := by
  ext σ τ
  simp only [liftI, projOn, of_apply, diagonal_apply, labOf_map_eq_labPush_iff]
  by_cases h : σ = τ
  · subst h
    have ho : OffImg ι σ σ := fun _ _ => rfl
    rw [ite_eq_left ho, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (eq_of_offImg h1 h2) h

/-- **A gate reading wires, placed on other wires**, is the placed gate reading the placed
wires. -/
theorem liftI_mul_projOn (ι : W ↪ W') {U : Matrix (W → F2) (W → F2) ℂ}
    {U' : Matrix (W' → F2) (W' → F2) ℂ} (hU : liftI ι U = U') {D : Finset W} {D' : Finset W'}
    (hD : D.map ι = D') (s : Lab D) :
    liftI ι (U * projOn D s) = U' * projOn D' (labOf D' (Function.extend ι s.val 0)) := by
  subst hU hD
  rw [liftI_mul ι.injective, liftI_projOn]
  exact congrArg (liftI ι U * projOn (D.map ι) ·) (labOf_val _ (labPush ι D s)).symm

omit [DecidableEq W] in
/-- **A basis-state permutation placed on other wires** is the basis-state permutation that
acts as `f` on the wires `ι w` and leaves the other wires unchanged. -/
theorem liftI_permM (ι : W ↪ W') {f : (W → F2) → W → F2} {g : (W' → F2) → W' → F2}
    (h1 : ∀ σ, g σ ∘ ι = f (σ ∘ ι)) (h2 : ∀ σ, OffImg ι (g σ) σ) :
    liftI ι (DepthOne.permM f) = DepthOne.permM g := by
  ext σ τ
  simp only [liftI, DepthOne.permM_apply, of_apply]
  by_cases h : σ = g τ
  · subst h
    rw [ite_eq_left (h2 τ), ite_eq_left (h1 τ), ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with h3 h4
    · exact absurd (eq_of_offImg (offImg_trans h3 (offImg_symm (h2 τ)))
        (h4.trans (h1 τ).symm)) h
    · rfl
    · rfl

/-- **A controlled single-wire operator placed on other wires.** -/
theorem liftI_ctl1 (ι : W ↪ W') {S : Finset W} {S' : Finset W'} (hS : S.map ι = S') (q : W)
    {P : Lab S → Matrix F2 F2 ℂ} {P' : Lab S' → Matrix F2 F2 ℂ}
    (hP : ∀ σ, P' (labOf S' σ) = P (labOf S (σ ∘ ι))) :
    liftI ι (ctl1 S q P) = ctl1 S' (ι q) P' := by
  subst hS
  ext σ τ
  simp only [liftI, ctl1, of_apply, Function.comp_apply, hP]
  have hc : (OffImg ι σ τ ∧ ∀ w, w ≠ q → σ (ι w) = τ (ι w)) ↔
      ∀ w', w' ≠ ι q → σ w' = τ w' := by
    refine ⟨fun ⟨ho, hw⟩ w' hw' => ?_, fun h =>
      ⟨fun b hb => h b fun e => hb q e.symm, fun w hw => h (ι w) (ι.injective.ne hw)⟩⟩
    by_cases hb : ∃ w, ι w = w'
    · obtain ⟨w, rfl⟩ := hb
      exact hw w fun e => hw' (congrArg ι e)
    · exact ho w' fun a ha => hb ⟨a, ha⟩
  by_cases h : ∀ w', w' ≠ ι q → σ w' = τ w'
  · rw [ite_eq_left (hc.2 h).1, ite_eq_left (hc.2 h).2, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with h3 h4
    · exact absurd (hc.1 ⟨h3, h4⟩) h
    · rfl
    · rfl

/-- **The Kraus operator `|ζ⟩⟨x|` placed on other wires.** -/
theorem liftI_eraseOp (ι : W ↪ W') {S : Finset W} {S' : Finset W'} (hS : S.map ι = S')
    {ζ : Lab S → ℂ} {ζ' : Lab S' → ℂ} (hζ : ∀ σ, ζ' (labOf S' σ) = ζ (labOf S (σ ∘ ι)))
    (x : Lab S) :
    liftI ι (eraseOp S ζ x) = eraseOp S' ζ' (labOf S' (Function.extend ι x.val 0)) := by
  subst hS
  rw [show labOf (S.map ι) (Function.extend ι x.val 0) = labPush ι S x from
    labOf_val (S.map ι) (labPush ι S x)]
  ext σ τ
  simp only [liftI, eraseOp, of_apply, Function.comp_apply, hζ, labOf_map_eq_labPush_iff]
  have hc : (∀ w', w' ∉ S.map ι → σ w' = τ w') ↔
      OffImg ι σ τ ∧ ∀ w, w ∉ S → σ (ι w) = τ (ι w) := by
    refine ⟨fun h => ⟨fun b hb => h b fun hm => ?_, fun w hw => h (ι w) fun hm =>
      hw ((Finset.mem_map' ι).1 hm)⟩, fun ⟨ho, hS⟩ w' hw' => ?_⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hm
      exact hb w rfl
    · by_cases hb : ∃ w, ι w = w'
      · obtain ⟨w, rfl⟩ := hb
        exact hS w fun hw => hw' (Finset.mem_map_of_mem ι hw)
      · exact ho w' fun a ha => hb ⟨a, ha⟩
  by_cases h : (∀ w', w' ∉ S.map ι → σ w' = τ w') ∧ labOf S (τ ∘ ι) = x
  · rw [ite_eq_left h, ite_eq_left (hc.1 h.1).1, ite_eq_left ⟨(hc.1 h.1).2, h.2⟩]
  · rw [ite_eq_right h]
    split_ifs with h3 h4
    · exact absurd ⟨hc.2 ⟨h3, h4.1⟩, h4.2⟩ h
    · rfl
    · rfl

omit [Fintype W] [Fintype W'] in
/-- The `CNOT` between placed wires, read on the placed wires. -/
theorem cnotMap_comp (ι : W ↪ W') (a b : W) (σ : W' → F2) :
    cnotMap (ι a) (ι b) σ ∘ ι = cnotMap a b (σ ∘ ι) :=
  Function.update_comp_eq_of_injective σ ι.injective b _

omit [Fintype W] [DecidableEq W] [Fintype W'] in
/-- The `CNOT` between placed wires leaves the other wires unchanged. -/
theorem offImg_cnotMap (ι : W ↪ W') (a b : W) (σ : W' → F2) :
    OffImg ι (cnotMap (ι a) (ι b) σ) σ :=
  fun _ hw => Function.update_of_ne (fun e => hw b e.symm) _ _

omit [Fintype W] [Fintype W'] in
/-- The placed reversible gate, read on the placed wires. -/
theorem bgMap_comp (ι : W ↪ W') (S : Finset W) (g : Equiv.Perm (Lab S)) (σ : W' → F2) :
    bgMap (S.map ι) ((labEquiv ι S).permCongr g) σ ∘ ι = bgMap S g (σ ∘ ι) := by
  funext w
  simp only [Function.comp_apply, bgMap, Finset.mem_map', Equiv.permCongr_apply]
  split_ifs with hw
  · change (labPush ι S (g (labPull ι S (labOf (S.map ι) σ)))).val (ι w) = _
    rw [labPull_labOf_map]
    exact ι.injective.extend_apply _ _ _
  · rfl

omit [Fintype W] [DecidableEq W] [Fintype W'] in
/-- The placed reversible gate leaves the other wires unchanged. -/
theorem offImg_bgMap (ι : W ↪ W') (S : Finset W) (g : Equiv.Perm (Lab (S.map ι)))
    (σ : W' → F2) : OffImg ι (bgMap (S.map ι) g σ) σ := fun _ hw =>
  ite_eq_right fun hm => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hm
    exact hw w rfl

end Wire

open Wire

/-- **The locations of a circuit with classical wires** (Gottesman, Section 15.3.1), on wires
`W` each of which is a qubit or a bit (`WLoc.Ok`). -/
inductive WLoc (W : Type)
  /-- The qubits of `S` wait. -/
  | idle (S : Finset W)
  /-- The bits of `S` wait. -/
  | hold (S : Finset W)
  /-- The `CNOT` from the qubit `a` to the qubit `b`. -/
  | cnot (a b : W)
  /-- The Hadamard gate on the qubit `a`. -/
  | had (a : W)
  /-- The preparation of the qubits of `S` in the state `ζ`. -/
  | prep (S : Finset W) (ζ : Lab S → ℂ)
  /-- The reset of the bit `c` to `0`. -/
  | reset (c : W)
  /-- The `CNOT` from the qubit `q` onto the bit `c`. -/
  | copy (q c : W)
  /-- The reversible gate `g` on the bits of `S`. -/
  | bgate (S : Finset W) (g : Equiv.Perm (Lab S))
  /-- The Pauli `X^{a s} Z^{b s}` on the qubit `q` for the value `s` of the bits of `S`. -/
  | cpauli (S : Finset W) (q : W) (a b : Lab S → F2)
  /-- The power `S^j` of the phase gate on the qubit `q`, applied when the bit `c`, if there is
  one, has the value `1`. -/
  | cphase (c : Option W) (q : W) (j : ZMod 4)

namespace WLoc

variable {W W' : Type}

/-- **The wires of a location.** -/
def supp [DecidableEq W] : WLoc W → Finset W
  | idle S => S
  | hold S => S
  | cnot a b => {a, b}
  | had a => {a}
  | prep S _ => S
  | reset c => {c}
  | copy q c => {q, c}
  | bgate S _ => S
  | cpauli S q _ _ => insert q S
  | cphase c q _ => insert q c.toFinset

/-- **The location is well typed** for the set `bit` of bits: quantum gates act on qubits,
classical gates on bits, a copy goes from a qubit onto a bit, a controlled Pauli or phase gate
is controlled by bits and acts on a qubit; the two qubits of a `CNOT` differ and a prepared state is
normalized. -/
def Ok [Fintype W] [DecidableEq W] (bit : W → Bool) : WLoc W → Prop
  | idle S => ∀ w ∈ S, bit w = false
  | hold S => ∀ w ∈ S, bit w = true
  | cnot a b => a ≠ b ∧ bit a = false ∧ bit b = false
  | had a => bit a = false
  | prep S ζ => (∀ w ∈ S, bit w = false) ∧ ∑ s, Complex.normSq (ζ s) = 1
  | reset c => bit c = true
  | copy q c => bit q = false ∧ bit c = true
  | bgate S _ => ∀ w ∈ S, bit w = true
  | cpauli S q _ _ => (∀ w ∈ S, bit w = true) ∧ bit q = false
  | cphase c q _ => (∀ w ∈ c.toFinset, bit w = true) ∧ bit q = false

/-- **The ideal channel of a location**, with one Kraus operator for every value of the data it
reads: the bits of the location, and the qubit of a copy. -/
noncomputable def fam [Fintype W] [DecidableEq W] : WLoc W → KFam (W → F2)
  | idle _ => labFam 1 ∅
  | hold S => labFam 1 S
  | cnot a b => labFam (DepthOne.permM (cnotMap a b)) ∅
  | had a => labFam (on1 a hadM) ∅
  | prep S ζ => eraseFam S ζ
  | reset c => eraseFam {c} fun s => if s.val c = 0 then 1 else 0
  | copy q c => labFam (DepthOne.permM (cnotMap q c)) {q, c}
  | bgate S g => labFam (DepthOne.permM (bgMap S g)) S
  | cpauli S q a b => labFam (ctl1 S q fun s => pauli1 (a s) (b s)) S
  | cphase c q j =>
    labFam (ctl1 c.toFinset q fun s => phaseM (if ∀ w ∈ c.toFinset, s.val w = 1 then j else 0))
      c.toFinset

/-- **The location placed on the wires `ι w`.** -/
noncomputable def map (ι : W ↪ W') : WLoc W → WLoc W'
  | idle S => idle (S.map ι)
  | hold S => hold (S.map ι)
  | cnot a b => cnot (ι a) (ι b)
  | had a => had (ι a)
  | prep S ζ => prep (S.map ι) fun s => ζ (labPull ι S s)
  | reset c => reset (ι c)
  | copy q c => copy (ι q) (ι c)
  | bgate S g => bgate (S.map ι) ((labEquiv ι S).permCongr g)
  | cpauli S q a b => cpauli (S.map ι) (ι q) (fun s => a (labPull ι S s))
      fun s => b (labPull ι S s)
  | cphase c q j => cphase (c.map ι) (ι q) j

variable [Fintype W] [DecidableEq W]

/-- **The ideal channel of a well-typed location is a projective instrument.** -/
theorem isProj_fam {bit : W → Bool} {k : WLoc W} (h : k.Ok bit) : k.fam.IsProj := by
  cases k with
  | idle S => exact isProj_labFam (by rw [conjTranspose_one, Matrix.one_mul]) ∅
  | hold S => exact isProj_labFam (by rw [conjTranspose_one, Matrix.one_mul]) S
  | cnot a b =>
    exact isProj_labFam (conjTranspose_permM_mul_self (cnotMap_involutive h.1).injective) ∅
  | had a =>
    refine isProj_labFam ?_ ∅
    rw [on1_eq_ctl1]
    exact conjTranspose_ctl1_mul_self (Finset.notMem_empty a) fun _ => by
      rw [hadM_conjTranspose, hadM_mul_self]
  | prep S ζ => exact isProj_eraseFam S h.2
  | reset c => exact isProj_eraseFam {c} (sum_normSq_reset c)
  | copy q c =>
    have hqc : q ≠ c := fun e => by
      subst e
      exact Bool.false_ne_true (h.1.symm.trans h.2)
    exact isProj_labFam (conjTranspose_permM_mul_self (cnotMap_involutive hqc).injective) _
  | bgate S g => exact isProj_labFam (conjTranspose_permM_mul_self (bgMap_injective S g)) S
  | cpauli S q a b =>
    exact isProj_labFam (conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_pauli1_mul_self _ _) S
  | cphase c q j =>
    exact isProj_labFam (conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_phaseM_mul_self _) _

/-- **The Kraus operators of the ideal channel of a location act on its wires.** -/
theorem fam_local (k : WLoc W) (a : k.fam.idx) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (k.fam.op a) k.supp := by
  cases k with
  | idle S =>
    exact (isSupportedOn_one S).mul ((isSupportedOn_projOn ∅ a).mono (Finset.empty_subset S))
  | hold S => exact (isSupportedOn_one S).mul (isSupportedOn_projOn S a)
  | cnot x y =>
    exact (isSupportedOn_cnotMap (Finset.mem_insert_self x {y})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).mul
      ((isSupportedOn_projOn ∅ a).mono (Finset.empty_subset _))
  | had x =>
    have h := isSupportedOn_ctl1 (S := ∅) (P := fun _ => hadM) (Finset.mem_singleton_self x)
      (Finset.empty_subset _)
    rw [← on1_eq_ctl1] at h
    exact h.mul ((isSupportedOn_projOn ∅ a).mono (Finset.empty_subset _))
  | prep S ζ => exact isSupportedOn_eraseOp S ζ a
  | reset c => exact isSupportedOn_eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) a
  | copy q c =>
    exact (isSupportedOn_cnotMap (Finset.mem_insert_self q {c})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).mul (isSupportedOn_projOn _ a)
  | bgate S g => exact (isSupportedOn_bgMap S g).mul (isSupportedOn_projOn S a)
  | cpauli S q x y =>
    exact (isSupportedOn_ctl1 (Finset.mem_insert_self q S) (Finset.subset_insert q S)).mul
      ((isSupportedOn_projOn S a).mono (Finset.subset_insert q S))
  | cphase c q j =>
    exact (isSupportedOn_ctl1 (Finset.mem_insert_self q _) (Finset.subset_insert q _)).mul
      ((isSupportedOn_projOn _ a).mono (Finset.subset_insert q _))

/-- A transition of a Kraus operator of a location changes only wires of the location. -/
theorem apply_off_supp (k : WLoc W) (a : k.fam.idx) {x y : W → F2} (h : k.fam.op a y x ≠ 0)
    {w : W} (hw : w ∉ k.supp) : y w = x w := by
  by_contra hne
  exact h ((k.fam_local a).1 y x ⟨w, hw, hne⟩)

omit [Fintype W] in
/-- The wires of a location placed on other wires are the placed wires of the location. -/
theorem supp_map [DecidableEq W'] (ι : W ↪ W') (k : WLoc W) :
    (k.map ι).supp = k.supp.map ι := by
  cases k <;> simp [map, supp, Finset.map_insert, toFinset_optionMap]

variable [Fintype W'] [DecidableEq W']

/-- A well-typed location placed on other wires is well typed, if `ι` maps qubits to qubits
and bits to bits. -/
theorem ok_map (ι : W ↪ W') {bit : W → Bool} {bit' : W' → Bool} (hb : ∀ w, bit' (ι w) = bit w)
    {k : WLoc W} (h : k.Ok bit) : (k.map ι).Ok bit' := by
  have hS : ∀ {S : Finset W} {v : Bool}, (∀ w ∈ S, bit w = v) → ∀ w ∈ S.map ι, bit' w = v := by
    intro S v h w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rw [hb]
    exact h u hu
  cases k with
  | idle S => exact hS h
  | hold S => exact hS h
  | cnot a b => exact ⟨ι.injective.ne h.1, (hb a).trans h.2.1, (hb b).trans h.2.2⟩
  | had a => exact (hb a).trans h
  | prep S ζ =>
    exact ⟨hS h.1, ((labEquiv ι S).symm.sum_comp fun s => Complex.normSq (ζ s)).trans h.2⟩
  | reset c => exact (hb c).trans h
  | copy q c => exact ⟨(hb q).trans h.1, (hb c).trans h.2⟩
  | bgate S g => exact hS h
  | cpauli S q a b => exact ⟨hS h.1, (hb q).trans h.2⟩
  | cphase c q j => exact ⟨by rw [toFinset_optionMap]; exact hS h.1, (hb q).trans h.2⟩

/-- **The ideal channel of a location placed on other wires**: every Kraus operator of the
channel of the location, placed on the wires `ι w`, is a Kraus operator of the channel of the
placed location. -/
theorem spanLE_liftK_map (ι : W ↪ W') (k : WLoc W) :
    KFam.SpanLE (liftK ι k.fam) (k.map ι).fam := by
  suffices h : ∀ a, ∃ b, (k.map ι).fam.op b = liftI ι (k.fam.op a) from fun a => by
    obtain ⟨b, hb⟩ := h a
    change liftI ι (k.fam.op a) ∈ _
    rw [← hb]
    exact Submodule.subset_span ⟨b, rfl⟩
  cases k with
  | idle S => exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_one _) (Finset.map_empty ι) s).symm⟩
  | hold S => exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_one _) rfl s).symm⟩
  | cnot x y =>
    exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι x y)
      (offImg_cnotMap ι x y)) (Finset.map_empty ι) s).symm⟩
  | had x =>
    have hU : liftI ι (on1 x hadM) = on1 (ι x) hadM := by
      rw [on1_eq_ctl1, on1_eq_ctl1]
      exact liftI_ctl1 ι (Finset.map_empty ι) x fun _ => rfl
    exact fun s => ⟨_, (liftI_mul_projOn ι hU (Finset.map_empty ι) s).symm⟩
  | prep S ζ =>
    exact fun x => ⟨_, (liftI_eraseOp ι rfl (ζ := ζ) (ζ' := fun s => ζ (labPull ι S s))
      (fun σ => by simp only [labPull_labOf_map]) x).symm⟩
  | reset c =>
    exact fun x => ⟨_, (liftI_eraseOp ι (Finset.map_singleton ι c)
      (ζ := fun s => if s.val c = 0 then 1 else 0)
      (ζ' := fun s => if s.val (ι c) = 0 then 1 else 0) (fun σ => by simp [labOf]) x).symm⟩
  | copy q c =>
    exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι q c)
      (offImg_cnotMap ι q c)) (by rw [Finset.map_insert, Finset.map_singleton]) s).symm⟩
  | bgate S g =>
    exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_permM ι (bgMap_comp ι S g)
      (offImg_bgMap ι S _)) rfl s).symm⟩
  | cpauli S q x y =>
    exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_ctl1 ι rfl q fun σ => by
      simp only [labPull_labOf_map]) rfl s).symm⟩
  | cphase c q j =>
    exact fun s => ⟨_, (liftI_mul_projOn ι (liftI_ctl1 ι (toFinset_optionMap ι c).symm q
      fun σ => by simp only [forall_toFinset_optionMap_iff]) (toFinset_optionMap ι c).symm
      s).symm⟩

end WLoc

end HilbertMB
