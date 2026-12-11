/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotation
import FTQCLean.Codes.Quantum.SurfaceSeamOutgoing
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import FTQCLean.FT.Universality

/-!
# The surface-code gate set: CSS circuits, grown magic patches, long computations

The end of §17.3.4 completes the universal fault-tolerant protocol for surface codes: magic
states are made by growing a small noisy patch by merges, the `|0⟩ + i|1⟩` states are distilled
with the 7-qubit code, and "encoding or decoding the 7-qubit code or measuring its error
syndrome can be done with only CNOT gates plus `|0⟩` and `|+⟩` preparation and `X` and `Z`
basis measurements". §17.3.5 then asserts a threshold for arbitrarily long computations.

## Main results

* `SurfaceGateSet.encoder_mulVec_ket_of_support`, `SurfaceGateSet.encoder_mulVec_sum`: **CSS
  encoding with `CNOT`s.** A list of fan-outs `(c, v)` (`CNOT`s from `c` to the rest of the
  support of `v`), in which no fan-out touches a later control, maps `|x⟩` to `|∑ x(c) v⟩` for
  every `x` supported on the controls. With logical `X̄` representatives fanned out from the
  input qubits and generators of `C_X` fanned out from pivots prepared in `|+⟩` (all other
  qubits in `|0⟩`), the output is the encoded state in the coset form of eq. (5.5).
  `SurfaceGateSet.decoder_mul_encoder`: decoding is the same circuit run backwards.
* `SurfaceGateSet.steane_encoder`, `SurfaceGateSet.steaneList_code`: the 7-qubit code is
  encoded with ten `CNOT`s from `ψ ⊗ |0⟩^3 ⊗ |+⟩^3`.
* `SurfaceGateSet.xCheck_measurement`: an `X` check is measured with an ancilla in `|+⟩`,
  `CNOT`s from it, and an `X` readout (with `AncillaMeas.cnotList_mulVec_joint_eq_extract` for
  `Z` checks, every CSS syndrome uses only the allowed operations).
* `SurfaceGateSet.growth_error_le`, `SurfaceGateSet.grown_patch_error` (with
  `SurfaceGateSet.schedule_example`): **a grown magic patch has logical error `O(p)`**: with the
  library's merge failure bound for each growth stage, the total failure probability is at
  most `(N₀ + 3 V (2e · 10)² / (e · 10)) p` for any number of stages.
* `SurfaceGateSet.long_computation`: polynomially many merge gadgets on growing codes fail with
  vanishing probability below the merge threshold.

The universality of the gate set is assembled from existing results: logical `CNOT`
(`LatticeSurgery.surfaceCode_latticeSurgeryCNOT`), Hadamard (`PatchRotation.hadamard`), `S`
(`LatticeSurgery.protocol_17_7`) and `T` (`LatticeSurgery.surfaceCode_latticeSurgeryT`), with
`Universality.cliffordT_dense_specialUnitaryGroup` for `{H, T, CNOT}`.

## Left out

The whole-computation threshold for surface codes (memory between gadgets, injection and
distillation inside one fault model); `long_computation` covers sequences of merges only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Magic State Injection", Protocol 17.7 and the paragraph after it), §17.3.5.
-/

open Matrix Finset Filter

namespace SurfaceGateSet

/-! ### Encoding CSS codes with `CNOT`, `|0⟩` and `|+⟩` -/

section Encoder

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The computational basis state `|x⟩`. -/
noncomputable def ket (x : κ → F2) : (κ → F2) → ℂ := Pi.single x 1

theorem cnot_mulVec_ket {c t : κ} (h : c ≠ t) (x : κ → F2) :
    Clifford.cnot c t *ᵥ ket x = ket (x + Pi.single t (x c)) := by
  funext s
  rw [AncillaMeas.cnot_mulVec_apply h]
  have key : s + Pi.single t (s c) = x ↔ s = x + Pi.single t (x c) := by
    have hc (y : κ → F2) (a : F2) : (y + Pi.single t a : κ → F2) c = y c := by
      simp [Pi.single_eq_of_ne h]
    constructor
    · rintro rfl
      rw [hc, add_assoc, F2.vec_add_self, add_zero]
    · rintro rfl
      rw [hc, add_assoc, F2.vec_add_self, add_zero]
  simp only [ket, Pi.single_apply, key]

/-- The indicator vector of a list of qubits. -/
def ind (S : List κ) : κ → F2 := fun q => if q ∈ S then 1 else 0

/-- A fan-out: `CNOT` gates from the control `c` to every qubit of `S`. -/
noncomputable def fanOut (c : κ) : List κ → Matrix (κ → F2) (κ → F2) ℂ
  | [] => 1
  | t :: S => Clifford.cnot c t * fanOut c S

theorem fanOut_mulVec_ket (c : κ) : ∀ (S : List κ), c ∉ S → S.Nodup → ∀ x : κ → F2,
    fanOut c S *ᵥ ket x = ket (x + x c • ind S)
  | [], _, _, x => by
      rw [fanOut, Matrix.one_mulVec]
      congr 1
      funext q
      simp [ind]
  | t :: S, hc, hnd, x => by
      have hct : c ≠ t := fun e => hc (e ▸ List.mem_cons_self)
      have hcS : c ∉ S := fun h => hc (List.mem_cons_of_mem _ h)
      rw [fanOut, ← Matrix.mulVec_mulVec, fanOut_mulVec_ket c S hcS (List.nodup_cons.1 hnd).2 x,
        cnot_mulVec_ket hct]
      congr 1
      have hxc : (x + x c • ind S) c = x c := by simp [ind, hcS]
      rw [hxc, add_assoc]
      congr 1
      funext q
      have htS : t ∉ S := (List.nodup_cons.1 hnd).1
      by_cases hq : q = t
      · subst hq; simp [ind, htS]
      · simp [ind, hq]

/-- The qubits other than `c` in the support of `v`. -/
noncomputable def targets (v : κ → F2) (c : κ) : List κ :=
  (Finset.univ.filter fun q => v q = 1 ∧ q ≠ c).toList

theorem ind_targets (v : κ → F2) (c : κ) (hv : v c = 1) :
    ind (targets v c) = v + Pi.single c 1 := by
  funext q
  simp only [ind, targets, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.add_apply]
  by_cases hq : q = c
  · subst hq; simp [hv, show (1 : F2) + 1 = 0 from rfl]
  · rw [Pi.single_eq_of_ne hq, add_zero]
    rcases F2.eq_zero_or_eq_one (v q) with h | h <;> simp [h, hq]

theorem nodup_targets (v : κ → F2) (c : κ) : (targets v c).Nodup := Finset.nodup_toList _

theorem not_mem_targets (v : κ → F2) (c : κ) : c ∉ targets v c := by simp [targets]

/-- **The CSS encoder.** For each pair `(c, v)` of the list, a fan-out from the control `c` to
the rest of the support of `v`; the first pair acts first. -/
noncomputable def encoder : List (κ × (κ → F2)) → Matrix (κ → F2) (κ → F2) ℂ
  | [] => 1
  | p :: l => encoder l * fanOut p.1 (targets p.2 p.1)

/-- The basis-state action of the encoder: when each `v` contains its control and no earlier
fan-out touches a later control, every control is read before it changes, and the circuit adds
`x(c) (v + e_c)` for each pair. -/
theorem encoder_mulVec_ket : ∀ (l : List (κ × (κ → F2))), (∀ p ∈ l, p.2 p.1 = 1) →
    l.Pairwise (fun p q => p.2 q.1 = 0) → ∀ x : κ → F2,
      encoder l *ᵥ ket x = ket (x + (l.map fun p => x p.1 • (p.2 + Pi.single p.1 1)).sum)
  | [], _, _, x => by simp [encoder]
  | p :: l, hctrl, hpw, x => by
      have hp := hctrl p List.mem_cons_self
      have hl : ∀ q ∈ l, q.2 q.1 = 1 := fun q hq => hctrl q (List.mem_cons_of_mem _ hq)
      obtain ⟨hpl, hpwl⟩ := List.pairwise_cons.1 hpw
      rw [encoder, ← Matrix.mulVec_mulVec,
        fanOut_mulVec_ket p.1 _ (not_mem_targets _ _) (nodup_targets _ _) x, ind_targets _ _ hp,
        encoder_mulVec_ket l hl hpwl]
      congr 1
      set y := x + x p.1 • (p.2 + Pi.single p.1 1)
      have hy : ∀ q ∈ l, y q.1 = x q.1 := by
        intro q hq
        have h1 : p.2 q.1 = 0 := hpl q hq
        have hne : q.1 ≠ p.1 := fun e => by rw [e, hp] at h1; exact one_ne_zero h1
        simp [y, h1, Pi.single_eq_of_ne hne]
      have hmap : (l.map fun q => y q.1 • (q.2 + Pi.single q.1 1)) =
          l.map fun q => x q.1 • (q.2 + Pi.single q.1 1) :=
        List.map_congr_left fun q hq => by rw [hy q hq]
      rw [hmap, List.map_cons, List.sum_cons]
      simp only [y]
      abel

omit [Fintype κ] in
theorem sum_single_controls (x : κ → F2) : ∀ (l : List (κ × (κ → F2))),
    (l.map Prod.fst).Nodup → ∀ q : κ,
      (l.map fun p => x p.1 • Pi.single p.1 (1 : F2)).sum q =
        if q ∈ l.map Prod.fst then x q else 0
  | [], _, q => by simp
  | p :: l, hnd, q => by
      rw [List.map_cons, List.sum_cons, Pi.add_apply,
        sum_single_controls x l (List.nodup_cons.1 hnd).2 q]
      by_cases hq : q = p.1
      · subst hq
        have : p.1 ∉ l.map Prod.fst := (List.nodup_cons.1 hnd).1
        simp [this]
      · have hmem : q ∈ (p :: l).map Prod.fst ↔ q ∈ l.map Prod.fst := by
          simp [hq]
        simp only [hmem]
        simp [hq]

/-- **Encoding with `CNOT`s.** If `x` vanishes off the controls, the encoder maps `|x⟩` to
`|∑ x(c) v⟩`. -/
theorem encoder_mulVec_ket_of_support (l : List (κ × (κ → F2))) (hctrl : ∀ p ∈ l, p.2 p.1 = 1)
    (hpw : l.Pairwise (fun p q => p.2 q.1 = 0)) (x : κ → F2)
    (hx : ∀ q, (∀ p ∈ l, q ≠ p.1) → x q = 0) :
    encoder l *ᵥ ket x = ket (l.map fun p => x p.1 • p.2).sum := by
  rw [encoder_mulVec_ket l hctrl hpw x]
  congr 1
  have hsplit : (l.map fun p => x p.1 • (p.2 + Pi.single p.1 1)).sum =
      (l.map fun p => x p.1 • p.2).sum + (l.map fun p => x p.1 • Pi.single p.1 (1 : F2)).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun p _ => smul_add _ _ _)
  have hnd : (l.map Prod.fst).Nodup := by
    refine List.pairwise_map.2 (hpw.imp_of_mem fun {p q} hp _ h e => ?_)
    rw [← e, hctrl p hp] at h
    exact one_ne_zero h
  have hctrlsum : (l.map fun p => x p.1 • Pi.single p.1 (1 : F2)).sum = x := by
    funext q
    rw [sum_single_controls x l hnd q]
    split_ifs with hq
    · rfl
    · refine (hx q fun p hp e => hq ?_).symm
      exact List.mem_map.2 ⟨p, hp, e.symm⟩
  rw [hsplit, hctrlsum, add_comm _ x, ← add_assoc, F2.vec_add_self, zero_add]

/-- **Encoding of a superposition.** By linearity, the encoder maps every superposition of
control-supported basis states `∑_x a(x) |x⟩` to `∑_x a(x) |∑ x(c) v⟩`. -/
theorem encoder_mulVec_sum (l : List (κ × (κ → F2))) (hctrl : ∀ p ∈ l, p.2 p.1 = 1)
    (hpw : l.Pairwise (fun p q => p.2 q.1 = 0)) (X : Finset (κ → F2))
    (hX : ∀ x ∈ X, ∀ q, (∀ p ∈ l, q ≠ p.1) → x q = 0) (a : (κ → F2) → ℂ) :
    encoder l *ᵥ (∑ x ∈ X, a x • ket x) = ∑ x ∈ X, a x • ket (l.map fun p => x p.1 • p.2).sum := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Matrix.mulVec_smul, encoder_mulVec_ket_of_support l hctrl hpw x (hX x hx)]

/-- The encoder is undone by the reversed circuit: every `CNOT` is an involution. -/
theorem cnot_mul_self {c t : κ} (h : c ≠ t) : Clifford.cnot c t * Clifford.cnot c t = 1 := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun Φ => ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext s
  rw [AncillaMeas.cnot_mulVec_apply h, AncillaMeas.cnot_mulVec_apply h]
  congr 1
  have : (s + Pi.single t (s c) : κ → F2) c = s c := by simp [Pi.single_eq_of_ne h]
  rw [this, add_assoc, F2.vec_add_self, add_zero]

theorem matrix_eq_of_ket {M N : Matrix (κ → F2) (κ → F2) ℂ}
    (h : ∀ x, M *ᵥ ket x = N *ᵥ ket x) : M = N := by
  ext i x
  have := congrFun (h x) i
  simpa [ket, Matrix.mulVec_single_one] using this

theorem fanOut_mul_self (c : κ) (S : List κ) (hc : c ∉ S) (hnd : S.Nodup) :
    fanOut c S * fanOut c S = 1 := by
  refine matrix_eq_of_ket fun x => ?_
  rw [← Matrix.mulVec_mulVec, fanOut_mulVec_ket c S hc hnd, fanOut_mulVec_ket c S hc hnd,
    Matrix.one_mulVec]
  have : (x + x c • ind S) c = x c := by simp [ind, hc]
  rw [this, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- The decoder: the fan-outs of the encoder in reverse order. -/
noncomputable def decoder : List (κ × (κ → F2)) → Matrix (κ → F2) (κ → F2) ℂ
  | [] => 1
  | p :: l => fanOut p.1 (targets p.2 p.1) * decoder l

/-- **Decoding is the encoder run backwards**: `decoder l * encoder l = 1`. Applied to an
encoded state it returns the input qubits together with the `|0⟩` and `|+⟩` ancillas, which
are then measured in `Z` and in `X`. -/
theorem decoder_mul_encoder : ∀ l : List (κ × (κ → F2)), decoder l * encoder l = 1
  | [] => by simp [decoder, encoder]
  | p :: l => by
      rw [decoder, encoder, Matrix.mul_assoc, ← Matrix.mul_assoc (decoder l),
        decoder_mul_encoder l, Matrix.one_mul,
        fanOut_mul_self _ _ (not_mem_targets _ _) (nodup_targets _ _)]

/-! #### The 7-qubit code -/

/-- The Steane encoder: the input qubit is `4`; the logical `X̄ = X₁X₂X₄` (the weight-three
word `0000111` of `Hamming743` times two stabilizers) fans out from it; then each of the three
rows of the parity-check matrix (4.6), the generators of `C_X`, fans out from its pivot
`3`, `5`, `6`, prepared in `|+⟩`. -/
def steaneList : List (Fin 7 × (Fin 7 → F2)) :=
  [(4, ![0, 1, 1, 0, 1, 0, 0]), (3, ![1, 1, 1, 1, 0, 0, 0]), (5, ![1, 1, 0, 0, 1, 1, 0]),
    (6, ![1, 0, 1, 0, 1, 0, 1])]

theorem steaneList_ctrl : ∀ p ∈ steaneList, p.2 p.1 = 1 := by
  intro p hp
  simp only [steaneList, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem steaneList_pairwise : steaneList.Pairwise (fun p q => p.2 q.1 = 0) := by
  decide +kernel

/-- The input basis state of the Steane encoder. -/
def steaneIn (a : F2) (b : Fin 3 → F2) : Fin 7 → F2 :=
  a • Pi.single 4 1 + b 0 • Pi.single 3 1 + b 1 • Pi.single 5 1 + b 2 • Pi.single 6 1

theorem steane_out (a : F2) (b : Fin 3 → F2) :
    (steaneList.map fun p => steaneIn a b p.1 • p.2).sum = a • ![0, 1, 1, 0, 1, 0, 0] +
      b 0 • Hamming743.checkMatrix 0 + b 1 • Hamming743.checkMatrix 1 +
        b 2 • Hamming743.checkMatrix 2 := by
  revert a b
  decide +kernel

theorem steane_in_support (a : F2) (b : Fin 3 → F2) :
    ∀ q, (∀ p ∈ steaneList, q ≠ p.1) → steaneIn a b q = 0 := by
  revert a b
  decide +kernel

/-- The vectors of the Steane encoder: three generators of `C_X` (the rows of the Hamming check
matrix) and a logical `X̄` (in the Hamming code, not in its dual). -/
theorem steaneList_code :
    (∀ i : Fin 3, Hamming743.checkMatrix i ∈ Steane713.css.C_X) ∧
      steaneList.tail.map Prod.snd = List.ofFn (fun i : Fin 3 => Hamming743.checkMatrix i) ∧
      (![0, 1, 1, 0, 1, 0, 0] : Fin 7 → F2) ∈ Steane713.css.C_Z.dual ∧
      (![0, 1, 1, 0, 1, 0, 0] : Fin 7 → F2) ∉ Steane713.css.C_X := by
  have hX : Steane713.css.C_X = LinearCode.ofGenerator Hamming743.checkMatrix := by
    rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_X, Hamming743.code, LinearCode.dual_ofCheck]
  have hZ : Steane713.css.C_Z.dual = Hamming743.code := by
    rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual]
  refine ⟨fun i => hX ▸ LinearCode.row_mem_ofGenerator _ i, by decide, ?_, ?_⟩
  · rw [hZ, Hamming743.code, LinearCode.mem_ofCheck]; decide
  · intro h
    apply Steane713.lightWord_notMem_dual
    have hrow (i : Fin 3) : Hamming743.checkMatrix i ∈ Hamming743.code.dual := by
      rw [Hamming743.code, LinearCode.dual_ofCheck]; exact LinearCode.row_mem_ofGenerator _ i
    have hx : (![0, 1, 1, 0, 1, 0, 0] : Fin 7 → F2) ∈ Hamming743.code.dual := by
      rwa [Steane713.css, CSSCode.ofWeaklySelfDual_C_X] at h
    have : Hamming743.lightWord = ![0, 1, 1, 0, 1, 0, 0] + Hamming743.checkMatrix 1 +
        Hamming743.checkMatrix 2 := by decide
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ hx (hrow 1)) (hrow 2)

/-- **Encoding the 7-qubit code with `CNOT`, `|0⟩` and `|+⟩` (§17.3.4).** The input qubit `4`
carries `ψ`, qubits `3, 5, 6` start in `|+⟩` (unnormalized: the sum over `b`) and qubits
`0, 1, 2` in `|0⟩`. Ten `CNOT`s produce `∑_a ψ(a) ∑_b |a X̄ + b₀ g₀ + b₁ g₁ + b₂ g₂⟩`, the
encoded state `ψ(0)|0̄⟩ + ψ(1)|1̄⟩` (in the unnormalized coset form `|ā⟩ = ∑_{s ∈ C_X} |a X̄ + s⟩`
of eq. (5.5), the `b`-sum running over `C_X = span(g₀, g₁, g₂)`). -/
theorem steane_encoder (ψ : F2 → ℂ) :
    encoder steaneList *ᵥ (∑ a : F2, ∑ b : Fin 3 → F2, ψ a • ket (steaneIn a b)) =
      ∑ a : F2, ∑ b : Fin 3 → F2, ψ a • ket (a • ![0, 1, 1, 0, 1, 0, 0] +
        b 0 • Hamming743.checkMatrix 0 + b 1 • Hamming743.checkMatrix 1 +
          b 2 • Hamming743.checkMatrix 2) := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [encoder_mulVec_ket_of_support steaneList steaneList_ctrl steaneList_pairwise _
    (steane_in_support a b), steane_out]

end Encoder

/-! ### Measuring `X` checks with `|+⟩`, `CNOT` and an `X` readout -/

section XCheck

open AncillaMeas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The controlled-`X_j` gate with the ancilla as control is the `CNOT` from the ancilla to
`j`. -/
theorem ctrlPauli_X (j : ι) :
    ctrlPauli (Pauli.X j : Pauli ι) = Clifford.cnot anc (Sum.inl j) := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun Φ => ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← branch_ancBranch Φ, ctrlPauli_mulVec_branch]
  funext s
  have hne : (anc : ι ⊕ Unit) ≠ Sum.inl j := by simp [anc]
  rw [cnot_mulVec_apply hne]
  have hanc : (s + Pi.single (Sum.inl j) (s anc) : ι ⊕ Unit → F2) anc = s anc := by
    simp
  simp only [branch, hanc]
  split_ifs with h0
  · rw [h0]; simp
  · have h1 : s anc = 1 := (F2.eq_zero_or_eq_one _).resolve_left h0
    rw [h1, GenPauli.X_def]
    refine (LatticeSurgery.Seam.Time.shift_apply _ _ _).trans ?_
    congr 1
    funext i
    simp [Pi.single_apply]

/-- The controlled-`X^{ind L}` gate is the product of the `CNOT`s from the ancilla to the qubits
of `L`. -/
theorem ctrlPauli_ofX_ind : ∀ L : List ι, L.Nodup →
    ctrlPauli (Pauli.ofX (ind L)) = (L.map fun j => Clifford.cnot anc (Sum.inl j)).prod
  | [], _ => by
      have : ind ([] : List ι) = 0 := funext fun _ => by simp [ind]
      rw [this, GenPauli.ofX_zero, List.map_nil, List.prod_nil]
      refine Matrix.mulVecLin_injective (LinearMap.ext fun Φ => ?_)
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.one_mulVec, ← branch_ancBranch Φ,
        ctrlPauli_mulVec_branch, map_one, Matrix.one_mulVec]
  | j :: L, hnd => by
      have hsplit : ind (j :: L) = Pi.single j 1 + ind L := by
        funext q
        have hjL : j ∉ L := (List.nodup_cons.1 hnd).1
        by_cases hq : q = j
        · subst hq; simp [ind, hjL]
        · simp [ind, hq]
      rw [hsplit, GenPauli.ofX_add, ctrlPauli_mul, ← GenPauli.X_def, ctrlPauli_X,
        ctrlPauli_ofX_ind L (List.nodup_cons.1 hnd).2, List.map_cons, List.prod_cons]

/-- **`X`-check measurement with the allowed operations.** Prepare the ancilla in `|+⟩` (a
Hadamard on `|0⟩`), apply `CNOT`s from it to the qubits of the check, and read it in the `X`
basis (a Hadamard followed by a `Z` readout). The outcome `b` leaves `(1 + (-1)^b X^g) ψ / 2`:
the circuit measures the `X` check. With the `Z`-check circuit of `CNOT`s into `|0⟩` ancillas
(`AncillaMeas.cnotList_mulVec_joint_eq_extract`) this measures the full syndrome of any CSS code
with `CNOT`, `|0⟩`, `|+⟩` and `X`/`Z` readout. -/
theorem xCheck_measurement (L : List ι) (hL : L.Nodup) (ψ : (ι → F2) → ℂ) (b : F2) :
    ancBranch b ((Clifford.hadamard anc * (L.map fun j => Clifford.cnot anc (Sum.inl j)).prod *
        Clifford.hadamard anc) *ᵥ joint ψ (ancKet fun _ => 0)) =
      Pauli.measProj (Pauli.ofX (ind L)) b *ᵥ ψ := by
  rw [← ctrlPauli_ofX_ind L hL]
  exact ancBranch_pauliMeasCircuit _ ψ b

end XCheck

/-! ### A grown magic patch has logical error `O(p)` -/

section Growth

open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

/-- **Growth accounting.** Suppose the small patch is encoded by a non-fault-tolerant circuit
that fails with probability at most `N₀ p`, and stage `k` of the growth is a merge whose
failure probability has the exponential form of the surface-code merge bound
`vol_k / (e · 10) · r^{d_k} / (1 - r)`, `r = 2 e · 10 · √p`, with volume `vol_k ≤ V 2^k` and
distance `d_k ≥ k + 2`. Then for `r ≤ 1/4` the total failure probability over any number of
stages is at most `(N₀ + 3 V (2e · 10)² / (e · 10)) p`: a constant times `p`, independent of
the final size. -/
theorem growth_error_le (K : ℕ) {N₀ V p : ℝ} (q vol : ℕ → ℝ) (d : ℕ → ℕ) (hp : 0 ≤ p)
    (hV0 : 0 ≤ V) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (hV : ∀ k, vol k ≤ V * 2 ^ k) (hd : ∀ k, k + 2 ≤ d k)
    (hq : ∀ k, q k ≤ vol k / (Real.exp 1 * 10) * (2 * Real.exp 1 * 10 * Real.sqrt p) ^ d k /
      (1 - 2 * Real.exp 1 * 10 * Real.sqrt p)) :
    N₀ * p + ∑ k ∈ Finset.range K, q k ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p := by
  set r := 2 * Real.exp 1 * 10 * Real.sqrt p with hrdef
  have hr0 : 0 ≤ r := by positivity
  have he : 0 < Real.exp 1 * 10 := by positivity
  have hr2 : r ^ 2 = (2 * Real.exp 1 * 10) ^ 2 * p := by
    rw [hrdef, mul_pow, Real.sq_sqrt hp]
  have hinv : (1 - r)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound (k : ℕ) : q k ≤ 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * (2 * r) ^ k := by
    have hdk : r ^ d k ≤ r ^ (k + 2) := pow_le_pow_of_le_one hr0 (by linarith) (hd k)
    calc q k ≤ vol k / (Real.exp 1 * 10) * r ^ d k / (1 - r) := hq k
      _ ≤ V * 2 ^ k / (Real.exp 1 * 10) * r ^ (k + 2) / (1 - r) := by
          have h1r : 0 < 1 - r := by linarith
          gcongr
          exact hV k
      _ = V * 2 ^ k / (Real.exp 1 * 10) * r ^ (k + 2) * (1 - r)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ V * 2 ^ k / (Real.exp 1 * 10) * r ^ (k + 2) * (4 / 3) := by gcongr
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * (2 * r) ^ k := by ring_nf
  have hgeom : ∑ k ∈ Finset.range K, (2 * r) ^ k ≤ 2 := by
    calc ∑ k ∈ Finset.range K, (2 * r) ^ k ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 := sum_geometric_two_le K
  have hsum : ∑ k ∈ Finset.range K, q k ≤ 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * 2 := by
    calc ∑ k ∈ Finset.range K, q k
        ≤ ∑ k ∈ Finset.range K, 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * (2 * r) ^ k :=
          Finset.sum_le_sum fun k _ => hbound k
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * ∑ k ∈ Finset.range K, (2 * r) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hfin : 4 / 3 * (V * r ^ 2 / (Real.exp 1 * 10)) * 2 ≤
      3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10) * p := by
    rw [hr2]
    have : 0 ≤ V * ((2 * Real.exp 1 * 10) ^ 2 * p) / (Real.exp 1 * 10) := by positivity
    have e : 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10) * p =
        3 * (V * ((2 * Real.exp 1 * 10) ^ 2 * p) / (Real.exp 1 * 10)) := by ring
    rw [e]
    nlinarith
  nlinarith

open scoped Classical in
/-- **A grown magic patch has logical error `O(p)` (§17.3.4, "Magic State Injection").** The
growth schedule merges with patches of sizes `m k` over `T k` noisy rounds, with volumes at
most `V 2^k` and distances at least `k + 2`; under local stochastic noise of strength `p` below
`1/(4 · 2e · 10)²`, the probability that the non-fault-tolerant encoding of the small patch or
the decoded parity of any of the growth merges fails (`Detector.failureMass`, the bound of the
library's merge threshold) is at most a constant times `p`, uniformly in the number of
stages. Below the decoding radius each merge returns the ideal post-measurement state
(`LatticeSurgery.Seam.Time.rough_ideal_decoded`) and the noiseless growth step keeps the magic
state (`LatticeSurgery.grow_by_merge`). -/
theorem grown_patch_error (alg : Selection) (K : ℕ) {N₀ V p : ℝ} (m T : ℕ → ℕ)
    (w : (k : ℕ) → Finset (LatticeSurgery.Seam.Time.Detector.Slot (m k) (T k)) → ℝ)
    (noise : ∀ k, IsLocalStochastic (w k) (fun _ => p)) (hp : 0 ≤ p) (hV0 : 0 ≤ V)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (hcard : ∀ k, (Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot (m k) (T k)) : ℝ) ≤
      V * 2 ^ k)
    (hd : ∀ k, k + 2 ≤ distance (m k) (T k)) :
    N₀ * p + ∑ k ∈ Finset.range K, failureMass alg (w k) ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p :=
  growth_error_le K _ _ (fun k => distance (m k) (T k)) hp hV0 hr hcard hd
    fun k => failureMass_le alg (noise k) (by linarith)

/-- The schedule `m k = T k = k + 1` satisfies the hypotheses of `grown_patch_error` with
`V = 192`. -/
theorem schedule_example (k : ℕ) :
    k + 2 ≤ distance (k + 1) (k + 1) ∧
      (Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot (k + 1) (k + 1)) : ℝ) ≤
        192 * 2 ^ k := by
  refine ⟨by simp [distance], ?_⟩
  have hcube : ∀ k : ℕ, (k + 2) ^ 3 ≤ 16 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases Nat.lt_or_ge n 3 with h | h
      · interval_cases n <;> norm_num
      · have : (n + 3) ^ 3 ≤ 2 * (n + 2) ^ 3 := by
          obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
          ring_nf
          nlinarith [Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 2), Nat.zero_le t]
        calc (n + 1 + 2) ^ 3 = (n + 3) ^ 3 := by ring
          _ ≤ 2 * (n + 2) ^ 3 := this
          _ ≤ 2 * (16 * 2 ^ n) := by omega
          _ = 16 * 2 ^ (n + 1) := by ring
  have h1 := card_slots_le (k + 1) (k + 1)
  have h2 := hcube k
  have h3 : Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot (k + 1) (k + 1)) ≤
      192 * 2 ^ k := by
    calc _ ≤ 12 * (k + 1 + 1) * (k + 1 + 1) ^ 2 := h1
      _ = 12 * (k + 2) ^ 3 := by ring
      _ ≤ 12 * (16 * 2 ^ k) := by omega
      _ = 192 * 2 ^ k := by ring
  exact_mod_cast h3

open scoped Classical in
/-- **Arbitrarily long computations (merge gadgets).** Let the code size `n` grow, with at least
`n` and polynomially many noisy rounds per merge, and let the computation use polynomially
many merge gadgets `G n ≤ c' (n + 1)^{d'}`. Below the threshold of the merge readout, the
union bound `G n · failureMass` on the probability that some merge returns a wrong decoded
parity tends to zero. Since every merge below its decoding radius returns the ideal
post-measurement state (`LatticeSurgery.Seam.Time.ideal_decoded`,
`LatticeSurgery.Seam.Time.rough_ideal_decoded`), polynomially long sequences of surface-code
merges become reliable as the code grows. -/
theorem long_computation (alg : Selection) {roundIndex : ℕ → ℕ}
    (w : (n : ℕ) → Finset (LatticeSurgery.Seam.Time.Detector.Slot n (roundIndex n)) → ℝ)
    {p c c' : ℝ} {d d' : ℕ} (hp : 0 ≤ p) (noise : ∀ n, IsLocalStochastic (w n) (fun _ => p))
    (small : p < ((2 * Real.exp 1 * 10) ^ 2)⁻¹) (long : ∀ n, n ≤ roundIndex n)
    (time : ∀ n, ((roundIndex n + 1 : ℕ) : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) ^ d) (G : ℕ → ℕ)
    (hG : ∀ n, (G n : ℝ) ≤ c' * ((n + 1 : ℕ) : ℝ) ^ d') :
    Tendsto (fun n => (G n : ℝ) * failureMass alg (w n)) atTop (nhds 0) := by
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 10) (by decide) hp small
  have hc' : 0 ≤ c' := by
    have := hG 0
    have h0 : (0 : ℝ) ≤ G 0 := Nat.cast_nonneg _
    have h1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ d' := by positivity
    nlinarith
  have hc : 0 ≤ c := by
    have := time 0
    have h0 : (0 : ℝ) < ((roundIndex 0 + 1 : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ d := by positivity
    nlinarith
  have dist (n : ℕ) : distance n (roundIndex n) = n + 1 :=
    min_eq_left (by have := long n; omega)
  have hlim := AFT.tendsto_zero_of_poly_in_dist (Δ := 10) (A := 12 * c * c') (a := d + d' + 2)
    (V := fun n => (G n : ℝ) * Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot n
      (roundIndex n))) (d_eff := fun n => n + 1)
    (by decide) (by positivity) hr (fun _ => by positivity) (fun n => by
      have hcard : (Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot n (roundIndex n)) : ℝ)
          ≤ 12 * ((roundIndex n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast card_slots_le n (roundIndex n)
      calc (G n : ℝ) * Fintype.card (LatticeSurgery.Seam.Time.Detector.Slot n (roundIndex n))
          ≤ (c' * ((n + 1 : ℕ) : ℝ) ^ d') *
              (12 * (c * ((n + 1 : ℕ) : ℝ) ^ d) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr
            · exact hG n
            · exact hcard.trans (by gcongr; exact time n)
        _ = 12 * c * c' * ((n + 1 : ℕ) : ℝ) ^ (d + d' + 2) := by
            rw [pow_add, pow_add]; ring)
    (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun Φ _ => (noise n).nonneg Φ))
    (fun n => mul_le_mul_of_nonneg_left (failureMass_le alg (noise n) hr) (Nat.cast_nonneg _))
  convert hlim using 2 with n
  simp only [dist]
  ring

end Growth

end SurfaceGateSet
