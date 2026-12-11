/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricExtraction
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Outcome-resolved ideal toric syndrome extraction

Ancilla inputs and outputs are one-dimensional. The preparation creates fresh
star `|+⟩` and face `|0⟩` states. The final onsite layer destructively reads stars
in the X basis and faces in the Z basis, leaving the data wires intact.
-/

open Finset Matrix ManyBody QuantumCircuit
open scoped BigOperators

namespace Toric.Extraction

variable {L : ℕ}

/-- Only the data wires carry quantum state before preparation and after readout. -/
def DataSystem (L : ℕ) : Wire L → Type := Sum.elim (fun _ => Unit) (fun _ => F2)

instance (w : Wire L) : Fintype (DataSystem L w) := by
  cases w <;> dsimp [DataSystem] <;> infer_instance

instance (w : Wire L) : DecidableEq (DataSystem L w) := by
  cases w <;> dsimp [DataSystem] <;> infer_instance

def dataConfig (x : Edge L → F2) : Config (DataSystem L)
  | .inl _ => ()
  | .inr e => x e

private noncomputable abbrev hAmp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem hAmp_sq : hAmp * hAmp = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def prepSite : (w : Wire L) → KrausFamily (DataSystem L w) F2
  | .inl (.inl _) => .single fun _ _ => hAmp
  | .inl (.inr _) => .single fun b _ => if b = 0 then 1 else 0
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

private noncomputable def readSite : (w : Wire L) → KrausFamily F2 (DataSystem L w)
  | .inl (.inl _) => ⟨F2, fun r _ b => Qubit.hadamard r b⟩
  | .inl (.inr _) => ⟨F2, fun r _ b => if b = r then 1 else 0⟩
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

noncomputable def prepare (L : ℕ) : Layer (geometry L) KrausGate (DataSystem L) (System L) :=
  .ofOnsite prepSite

noncomputable def readout (L : ℕ) : Layer (geometry L) KrausGate (System L) (DataSystem L) :=
  .ofOnsite readSite

/-- The actual X- or Z-basis outcome stored at one measured ancilla. -/
def outcome (p : (readout L).Index) (a : Anc L) : F2 := by
  cases a with
  | inl v => exact p.2 ⟨.inl (.inl v), by simp [readout, Layer.ofOnsite]⟩
  | inr v => exact p.2 ⟨.inl (.inr v), by simp [readout, Layer.ofOnsite]⟩

theorem prod_delta {α : Type} [Fintype α] (x y : α → F2) :
    (∏ v, if x v = y v then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

/-- Sign furnished by the X readout bra on star-control basis string `a`. -/
def character (r a : Site L → F2) : ℂ :=
  ∏ v, (-1 : ℂ) ^ ((r v).val * (a v).val)

private theorem prepare_apply (p : (prepare L).Index) (s f : Site L → F2)
    (d x : Edge L → F2) :
    (prepare L).kraus KrausGate.ev p (pack s f d) (dataConfig x) =
      (hAmp ^ Fintype.card (Site L)) *
      (if f = 0 then 1 else 0) * (if d = x then 1 else 0) := by
  erw [Layer.kraus_ofOnsite (Γ := geometry L) (G := KrausGate) KrausGate.ev prepSite p]
  rw [piKronecker_apply, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  change ((∏ _ : Site L, hAmp) *
    (∏ v, if f v = (0 : Site L → F2) v then (1 : ℂ) else 0)) *
    (∏ e, (1 : Matrix F2 F2 ℂ) (d e) (x e)) = _
  simp only [Matrix.one_apply, prod_delta, prod_const, card_univ]

private theorem readout_apply (p : (readout L).Index) (s f : Site L → F2)
    (d y : Edge L → F2) :
    (readout L).kraus KrausGate.ev p (dataConfig y) (pack s f d) =
      (hAmp ^ Fintype.card (Site L) * character (outcome p ∘ Sum.inl) s) *
      (if f = outcome p ∘ Sum.inr then 1 else 0) * (if y = d then 1 else 0) := by
  erw [Layer.kraus_ofOnsite (Γ := geometry L) (G := KrausGate) KrausGate.ev readSite p]
  rw [piKronecker_apply, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  change ((∏ v, Qubit.hadamard (outcome p (.inl v)) (s v)) *
    (∏ v, if f v = (outcome p ∘ Sum.inr) v then (1 : ℂ) else 0)) *
    (∏ e, (1 : Matrix F2 F2 ℂ) (y e) (d e)) = _
  simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, prod_mul_distrib,
    Matrix.one_apply, prod_delta, prod_const, card_univ]
  rfl

private def registers (L : ℕ) :
    ((Site L → F2) × (Site L → F2) × (Edge L → F2)) ≃ Bits L where
  toFun t := pack t.1 t.2.1 t.2.2
  invFun x := (fun v => x (.inl (.inl v)), fun v => x (.inl (.inr v)), fun e => x (.inr e))
  left_inv _ := rfl
  right_inv x := by funext w; rcases w with (a | b) | e <;> rfl

private theorem sum_registers (F : Bits L → ℂ) :
    ∑ w, F w = ∑ a, ∑ b, ∑ d, F (pack a b d) := by
  rw [← (registers L).sum_comp F, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- Fresh ancillas, the four parallel CNOT layers, and the two destructive readout bases. -/
noncomputable def round (L : ℕ) : Circuit (geometry L) KrausGate (DataSystem L) (DataSystem L) :=
  (Circuit.ofLayer (prepare L)).comp ((interactions L).comp (Circuit.ofLayer (readout L)))

private noncomputable def branches (p : (round L).Index) :=
  (Circuit.ofLayer (prepare L)).compIndexEquiv
    ((interactions L).comp (Circuit.ofLayer (readout L))) p

private noncomputable def lastBranches (p : (round L).Index) :=
  (interactions L).compIndexEquiv (Circuit.ofLayer (readout L)) (branches p).2

/-- The pair of binary records carried by a branch of the complete physical circuit. -/
noncomputable def record (p : (round L).Index) : Anc L → F2 := outcome (lastBranches p).2.1

private abbrev prepUnique (w : Wire L) : Unique (prepSite w).Index := by
  rcases w with (v | u) | e <;> exact inferInstanceAs (Unique Unit)

private noncomputable def prepIndex : (prepare L).Index :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun w => (prepUnique w.val).default⟩

private theorem prepIndex_unique (p : (prepare L).Index) : p = prepIndex := by
  apply Prod.ext
  · exact funext fun b => False.elim (Finset.notMem_empty _ b.property)
  · exact funext fun w => (prepUnique w.val).uniq _

private def layerIndex (d : Direction) : (layer L d).Index := ⟨fun _ => (), fun _ => ()⟩

private theorem layerIndex_unique (d : Direction) (p : (layer L d).Index) :
    p = layerIndex d := by
  exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

private noncomputable def readIndex (r : Anc L → F2) : (readout L).Index :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun w => by
    obtain ⟨(a | e), hw⟩ := w
    · cases a with
      | inl v => exact r (.inl v)
      | inr v => exact r (.inr v)
    · exact ()⟩

private theorem readIndex_outcome (p : (readout L).Index) : readIndex (outcome p) = p := by
  apply Prod.ext
  · exact funext fun b => False.elim (Finset.notMem_empty _ b.property)
  · funext ⟨w, hw⟩
    rcases w with (v | u) | e <;> rfl

private theorem interactionIndex_unique (p : (interactions L).Index) :
    (⟨layerIndex .east, layerIndex .north, layerIndex .south, layerIndex .west, ()⟩ :
      (interactions L).Index) = p := by
  obtain ⟨a,b,c,d,u⟩ := p
  rw [layerIndex_unique _ a, layerIndex_unique _ b, layerIndex_unique _ c, layerIndex_unique _ d]
  rfl

/-- Branches of the physical circuit are in bijection with all binary readout strings.
A string ruled out by a redundant check has a zero operator, without any extra multiplicity. -/
noncomputable def recordEquiv (L : ℕ) : (round L).Index ≃ (Anc L → F2) where
  toFun := record
  invFun r :=
    ((Circuit.ofLayer (prepare L)).compIndexEquiv _).symm
      (⟨prepIndex, ()⟩, ((interactions L).compIndexEquiv (Circuit.ofLayer (readout L))).symm
        (⟨layerIndex .east, layerIndex .north, layerIndex .south, layerIndex .west, ()⟩,
          ⟨readIndex r, ()⟩))
  left_inv p := by
    apply ((Circuit.ofLayer (prepare L)).compIndexEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact Sigma.ext (prepIndex_unique _).symm (by exact heq_of_eq rfl)
    · apply ((interactions L).compIndexEquiv (Circuit.ofLayer (readout L))).injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · exact interactionIndex_unique _
      · exact Sigma.ext (readIndex_outcome _) (by exact heq_of_eq rfl)
  right_inv r := by
    simp only [record, lastBranches, branches, Equiv.apply_symm_apply]
    funext a
    cases a <;> rfl

/-- For each pair of outcomes the data operator is the Fourier average of star
translations restricted to the observed plaquette parity. The normalization counts all
star selections, including the redundant product of all stars on the torus. -/
noncomputable def syndromeProjector (r z : Site L → F2) :
    Matrix (Edge L → F2) (Edge L → F2) ℂ := fun y x =>
  if plaquetteBoundary x = z then
    (2 : ℂ)⁻¹ ^ Fintype.card (Site L) *
      ∑ a, character r a * (if y = x + starShift a then 1 else 0)
  else 0

private theorem read_interactions (pr : (readout L).Index) (pi : (interactions L).Index)
    (y : Edge L → F2) (a b : Site L → F2) (d : Edge L → F2) :
    ((readout L).kraus KrausGate.ev pr * (interactions L).kraus KrausGate.ev pi)
      (dataConfig y) (pack a b d) =
    (readout L).kraus KrausGate.ev pr (dataConfig y)
      (pack a (b + plaquetteBoundary d) (d + starShift a)) := by
  simp [Matrix.mul_apply, interactions_kraus, mul_ite]

/-- Actual Kraus operator of an arbitrary physical circuit branch on arbitrary data
basis entries, including its normalization and its postmeasurement action. -/
theorem round_kraus (p : (round L).Index) (y x : Edge L → F2) :
    (round L).kraus KrausGate.ev p (dataConfig y) (dataConfig x) =
    syndromeProjector (record p ∘ Sum.inl) (record p ∘ Sum.inr) y x := by
  erw [Circuit.kraus_comp KrausGate.ev (Circuit.ofLayer (prepare L))
    ((interactions L).comp (Circuit.ofLayer (readout L))) p,
    Circuit.kraus_comp KrausGate.ev (interactions L) (Circuit.ofLayer (readout L)) _,
    Circuit.kraus_ofLayer KrausGate.ev (readout L), Circuit.kraus_ofLayer KrausGate.ev (prepare L)]
  let pr := (lastBranches p).2.1
  let pi := (lastBranches p).1
  let pp := (branches p).1.1
  change (((readout L).kraus KrausGate.ev pr * (interactions L).kraus KrausGate.ev pi) *
    (prepare L).kraus KrausGate.ev pp) (dataConfig y) (dataConfig x) = _
  rw [Matrix.mul_apply, sum_registers]
  simp only [read_interactions, readout_apply, prepare_apply, mul_ite, mul_one, mul_zero]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, zero_add]
  unfold syndromeProjector
  change _ = if plaquetteBoundary x = outcome pr ∘ Sum.inr then
    (2 : ℂ)⁻¹ ^ Fintype.card (Site L) *
      ∑ a, character (outcome pr ∘ Sum.inl) a * (if y = x + starShift a then 1 else 0) else 0
  split_ifs with h
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    have hn (n : ℕ) : hAmp ^ n * hAmp ^ n = (2 : ℂ)⁻¹ ^ n := by rw [← mul_pow, hAmp_sq]
    split_ifs <;> simp only [mul_one, mul_zero]
    rw [← hn]
    ring
  · simp

private theorem sum_characters (r t : Site L → F2) :
    ∑ a, character r a * character t a =
      if r = t then (2 : ℂ) ^ Fintype.card (Site L) else 0 := by
  classical
  let factor (v : Site L) (b : F2) : ℂ :=
    (-1 : ℂ) ^ ((r v).val * b.val) * (-1 : ℂ) ^ ((t v).val * b.val)
  have he : ∑ a, character r a * character t a = ∏ v, ∑ b, factor v b := by
    rw [Fintype.prod_sum]
    simp only [character, factor, prod_mul_distrib]
  rw [he]
  unfold factor
  have pair (i j : F2) :
      ∑ b : F2, (-1 : ℂ) ^ (i.val * b.val) * (-1 : ℂ) ^ (j.val * b.val) =
        if i = j then 2 else 0 := by
    rw [show ∀ f : F2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      norm_num [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
  simp_rw [pair]
  by_cases h : r = t
  · simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

private theorem parity_shift (hL : 2 ≤ L) (y : Edge L → F2) (a : Site L → F2) :
    plaquetteBoundary (y + starShift a) = plaquetteBoundary y := by
  let H := ringRepCheck L hL
  have h : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
    simpa using congrArg Matrix.transpose (hgpHX_mul_hgpHZ_transpose H H)
  simp only [← zChecks_mulVec_eq_plaquetteBoundary hL, starShift_eq_checks hL,
    Matrix.mulVec_add, Matrix.mulVec_vecMul]
  rw [h, Matrix.zero_mulVec, add_zero]

private theorem projector_mulVec (hL : 2 ≤ L) (r z : Site L → F2)
    (ψ : (Edge L → F2) → ℂ) (y : Edge L → F2) :
    (syndromeProjector r z *ᵥ ψ) y =
      if plaquetteBoundary y = z then (2 : ℂ)⁻¹ ^ Fintype.card (Site L) *
        ∑ a, character r a * ψ (y + starShift a) else 0 := by
  classical
  have eq_shift (x k : Edge L → F2) : y = x + k ↔ x = y + k := by
    constructor <;> rintro rfl <;> rw [add_assoc, F2.vec_add_self, add_zero]
  have term (x : Edge L → F2) : syndromeProjector r z y x * ψ x =
      (2 : ℂ)⁻¹ ^ Fintype.card (Site L) * ∑ a, if x = y + starShift a then
        (if plaquetteBoundary x = z then character r a * ψ x else 0) else 0 := by
    by_cases h : plaquetteBoundary x = z
    · simp only [syndromeProjector, h, ite_true, mul_assoc, Finset.sum_mul, eq_shift]
      congr 1
      apply sum_congr rfl
      intro a _
      split_ifs <;> simp
    · simp [syndromeProjector, h]
  simp only [Matrix.mulVec, dotProduct, term, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true, parity_shift hL]
  split_ifs <;> simp

/-- On a joint check eigenspace, the correct branch fixes the entire data state and
every different syndrome gives zero. The two hypotheses are the computational-basis
forms of the plaquette eigenvalue and the translation eigenvalue for products of stars. -/
theorem syndromeProjector_on_eigenspace (hL : 2 ≤ L) (r z r₀ z₀ : Site L → F2)
    (ψ : (Edge L → F2) → ℂ)
    (hZ : ∀ y, plaquetteBoundary y ≠ z₀ → ψ y = 0)
    (hX : ∀ y a, ψ (y + starShift a) = character r₀ a * ψ y) :
    syndromeProjector r z *ᵥ ψ = if r = r₀ ∧ z = z₀ then ψ else 0 := by
  classical
  funext y
  rw [projector_mulVec hL]
  simp only [hX, ← mul_assoc, ← Finset.sum_mul, sum_characters]
  by_cases hr : r = r₀ <;> by_cases hz : z = z₀ <;>
    by_cases hy : plaquetteBoundary y = z <;>
    simp_all

private theorem x_shift (k : Edge L → F2) (ψ : (Edge L → F2) → ℂ) (y : Edge L → F2) :
    (Pauli.toMatrix (Pauli.ofX k) *ᵥ ψ) y = ψ (y + k) := by
  have eq_shift (x : Edge L → F2) : y = x + k ↔ x = y + k := by
    constructor <;> rintro rfl <;> rw [add_assoc, F2.vec_add_self, add_zero]
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, eq_shift, ite_mul]

private theorem z_sign (k : Edge L → F2) (ψ : (Edge L → F2) → ℂ) (y : Edge L → F2) :
    (Pauli.toMatrix (Pauli.ofZ k) *ᵥ ψ) y = (-1 : ℂ) ^ (k ⬝ᵥ y).val * ψ y := by
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, ite_mul]

private theorem sign_injective : Function.Injective (fun b : F2 => (-1 : ℂ) ^ b.val) := by
  rintro a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    norm_num [show (1 : F2).val = 1 from rfl]

private theorem shift_sum (ψ : (Edge L → F2) → ℂ) (k : Site L → Edge L → F2)
    (c : Site L → ℂ) (hs : ∀ i y, ψ (y + k i) = c i * ψ y)
    (S : Finset (Site L)) (y : Edge L → F2) :
    ψ (y + ∑ i ∈ S, k i) = (∏ i ∈ S, c i) * ψ y := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi, ← add_assoc, ih, hs]
    ring

/-- The actual branch Kraus matrix on the data register alone. -/
noncomputable def dataOperator (p : (round L).Index) : Matrix (Edge L → F2) (Edge L → F2) ℂ :=
  ((round L).kraus KrausGate.ev p).submatrix dataConfig dataConfig

/-- The physical instrument is the ideal joint measurement of the HGP star and
plaquette Pauli generators, preserving every vector in the reported syndrome space. -/
theorem dataOperator_on_syndromeSpace (hL : 2 ≤ L) (p : (round L).Index) (t : Anc L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ Pauli.syndromeSpace (checks hL) t) :
    dataOperator p *ᵥ ψ = if record p = t then ψ else 0 := by
  let H := ringRepCheck L hL
  have eig := Pauli.mem_syndromeSpace.mp hψ
  have hX (v : Site L) (y : Edge L → F2) :
      ψ (y + (hgpHX H H).row v) = (-1 : ℂ) ^ (t (.inl v)).val * ψ y :=
    (x_shift _ _ _).symm.trans (congrFun (eig (.inl v)) y)
  have hZ (u : Site L) (y : Edge L → F2) :
      (-1 : ℂ) ^ (plaquetteBoundary y u).val * ψ y =
        (-1 : ℂ) ^ (t (.inr u)).val * ψ y := by
    rw [← zChecks_mulVec_eq_plaquetteBoundary hL]
    exact (z_sign _ _ _).symm.trans (congrFun (eig (.inr u)) y)
  have hmat : dataOperator p = syndromeProjector (record p ∘ Sum.inl) (record p ∘ Sum.inr) :=
    Matrix.ext (round_kraus p)
  have heq : record p ∘ Sum.inl = t ∘ Sum.inl ∧ record p ∘ Sum.inr = t ∘ Sum.inr ↔
      record p = t := by
    constructor
    · rintro ⟨h₁,h₂⟩
      funext a
      cases a with
      | inl v => exact congrFun h₁ v
      | inr u => exact congrFun h₂ u
    · rintro h; simp [h]
  rw [hmat, syndromeProjector_on_eigenspace hL _ _ (t ∘ Sum.inl) (t ∘ Sum.inr)]
  · simp only [heq]
  · intro y hy
    by_contra hn
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
    have h := mul_right_cancel₀ hn (hZ v y)
    exact hv (sign_injective h)
  · intro y a
    rw [starShift_eq_checks hL, Matrix.vecMul_eq_sum]
    apply shift_sum
    intro i y
    rcases F2.eq_zero_or_eq_one (a i) with ha | ha
    · simp [ha]
    · simpa [ha, H, Matrix.row, show (1 : F2).val = 1 from rfl] using hX i y

/-- A Pauli error on any encoded vector is measured nondestructively with its actual
commutation syndrome. This is an input error before an ideal extraction round. -/
theorem dataOperator_on_input_error (hL : 2 ≤ L) (p : (round L).Index) (E : Pauli (Edge L))
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    dataOperator p *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
      if record p = Pauli.syndrome (checks hL) E then Pauli.toMatrix E *ᵥ ψ else 0 := by
  apply dataOperator_on_syndromeSpace hL
  rw [← (checks_generate hL).syndromeSpace_zero] at hψ
  simpa using Pauli.toMatrix_mulVec_mem_syndromeSpace E hψ

/-- Preparation, with only data coordinates on its one-dimensional ancilla input. -/
noncomputable def prepK (L : ℕ) : Matrix (Bits L) (Edge L → F2) ℂ :=
  ((prepare L).kraus KrausGate.ev prepIndex).submatrix id dataConfig

/-- The destructive joint readout at a specified classical bit string. -/
noncomputable def readK (r : Anc L → F2) : Matrix (Edge L → F2) (Bits L) ℂ :=
  ((readout L).kraus KrausGate.ev (readIndex r)).submatrix dataConfig id

theorem readK_apply (r : Anc L → F2) (s f : Site L → F2) (d y : Edge L → F2) :
    readK r y (pack s f d) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card (Site L) * character (r ∘ Sum.inl) s) *
      (if f = r ∘ Sum.inr then 1 else 0) * (if y = d then 1 else 0) := by
  exact readout_apply (readIndex r) s f d y |>.trans (by
    have h : outcome (readIndex r) = r := by funext a; cases a <;> rfl
    rw [h])

/-- The actual, single-branch matrix for one time slice of CNOTs. -/
noncomputable def matchK (L : ℕ) (d : Direction) : Matrix (Bits L) (Bits L) ℂ :=
  (layer L d).kraus KrausGate.ev (layerIndex d)

/-- Physical factors of a branch in temporal order, with sites exposed for fault insertion. -/
theorem dataOperator_factor (p : (round L).Index) :
    dataOperator p = readK (record p) * (matchK L .west * matchK L .south *
      matchK L .north * matchK L .east) * prepK L := by
  ext y x
  change (round L).kraus KrausGate.ev p (dataConfig y) (dataConfig x) = _
  erw [Circuit.kraus_comp KrausGate.ev (Circuit.ofLayer (prepare L))
    ((interactions L).comp (Circuit.ofLayer (readout L))) p,
    Circuit.kraus_comp KrausGate.ev (interactions L) (Circuit.ofLayer (readout L)) _,
    Circuit.kraus_ofLayer KrausGate.ev (readout L), Circuit.kraus_ofLayer KrausGate.ev (prepare L)]
  let pr := (lastBranches p).2.1
  let pi := (lastBranches p).1
  let pp := (branches p).1.1
  change (((readout L).kraus KrausGate.ev pr * (interactions L).kraus KrausGate.ev pi) *
    (prepare L).kraus KrausGate.ev pp) (dataConfig y) (dataConfig x) = _
  rw [prepIndex_unique pp, ← interactionIndex_unique pi, ← readIndex_outcome pr]
  change (((readout L).kraus KrausGate.ev (readIndex (record p)) *
    ((1 : Matrix (Bits L) (Bits L) ℂ) * matchK L .west * matchK L .south * matchK L .north *
      matchK L .east)) *
    (prepare L).kraus KrausGate.ev prepIndex) (dataConfig y) (dataConfig x) = _
  rw [Matrix.one_mul]
  rfl

end Toric.Extraction
