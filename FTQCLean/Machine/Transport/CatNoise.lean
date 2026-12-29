/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatCircuit
import FTQCLean.Quantum.Register.Support

/-!
# Fault distance of the measured atom-array cat

Insert arbitrary supported complex matrices after Bell initialization and after
each routed matching, before the flags are read out. A single output CNOT fault
can jointly damage the two atoms of its gate. Each reference location allows a
fault at initialization and damage to *all* its flags and its reference at *all*
subsequent times. No Pauli or independence hypothesis enters the support bound.

The theorem controls computational-basis support modulo a global complement.
Phase errors, including a logical phase of the cat, may corrupt the check result.
This is a circuit location model. Motion errors must be assigned to locations,
and no probability per unit time is asserted here.
-/

open Finset Matrix Equiv PermutationCat

namespace AtomArray.Transport.Cat

noncomputable section

section Cascade

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- One arbitrary Kraus operator after each unitary layer. -/
def cascade (L : Fin n → FlatCircuit A)
    (E : Fin n → Matrix (A → F2) (A → F2) ℂ) (ψ : (A → F2) → ℂ) :=
  (List.ofFn (fun j : Fin n => j)).foldl (fun v j => E j *ᵥ (zeroOp (L j) *ᵥ v)) ψ

private theorem cascade_succ (L : Fin (n + 1) → FlatCircuit A)
    (E : Fin (n + 1) → Matrix (A → F2) (A → F2) ℂ) (ψ : (A → F2) → ℂ) :
    cascade L E ψ = cascade (fun j : Fin n => L j.succ) (fun j => E j.succ)
      (E 0 *ᵥ (zeroOp (L 0) *ᵥ ψ)) := by
  rw [cascade, List.ofFn_succ, List.foldl_cons, cascade,
    show (List.ofFn (fun i : Fin n => i.succ)) =
        (List.ofFn (fun i : Fin n => i)).map Fin.succ by rw [List.map_ofFn]; rfl,
    List.foldl_map]

private theorem cascade_id (L : Fin n → FlatCircuit A) (ψ : (A → F2) → ℂ) :
    cascade L (fun _ => 1) ψ = zeroOp (layers L) *ᵥ ψ := by
  induction n generalizing ψ with
  | zero => exact (Matrix.one_mulVec ψ).symm
  | succ n ih =>
    rw [cascade_succ, Matrix.one_mulVec, ih, layers_succ, zeroOp_append, mulVec_mulVec]

/-- A nonzero output amplitude needs some nonzero input amplitude differing
only on the sites of the fault. Interference cannot enlarge this support. -/
theorem supported_input {E : Matrix (A → F2) (A → F2) ℂ} {S : Finset A}
    (hE : E.IsSupportedOn S) {ψ : (A → F2) → ℂ} {x : A → F2} (hx : (E *ᵥ ψ) x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ ∀ w ∉ S, x w = y w := by
  by_contra! hn
  apply hx
  refine sum_eq_zero fun y _ => ?_
  by_cases h : ψ y = 0
  · exact mul_eq_zero_of_right _ h
  obtain ⟨w, hw, hw'⟩ := hn y h
  exact mul_eq_zero_of_left (hE.apply_eq_zero hw hw') _

private theorem cascade_path (L : Fin n → FlatCircuit A)
    (E : Fin n → Matrix (A → F2) (A → F2) ℂ) (S : Fin n → Finset A)
    (hE : ∀ j, (E j).IsSupportedOn (S j))
    (f : Fin n → (A → F2) → A → F2) (hf : ∀ j, Function.Involutive (f j))
    (hL : ∀ j (v : (A → F2) → ℂ) y, (zeroOp (L j) *ᵥ v) y = v (f j y))
    (ψ : (A → F2) → ℂ) (x : A → F2) (hx : cascade L E ψ x ≠ 0) :
    ∃ X : Fin (n + 1) → A → F2, ψ (X 0) ≠ 0 ∧ X (Fin.last n) = x ∧
      ∀ j w, w ∉ S j → X j.succ w = f j (X j.castSucc) w := by
  induction n generalizing ψ with
  | zero => exact ⟨fun _ => x, hx, rfl, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [cascade_succ] at hx
    obtain ⟨Y, hY, hlast, he⟩ := ih _ _ (fun j => S j.succ) (fun j => hE j.succ)
      (fun j => f j.succ) (fun j => hf j.succ) (fun j => hL j.succ) _ hx
    obtain ⟨y, hy, hy'⟩ := supported_input (hE 0) hY
    rw [hL] at hy
    refine ⟨Fin.cons (α := fun _ => A → F2) (f 0 y) Y, ?_, ?_, ?_⟩
    · simpa only [Fin.cons_zero] using hy
    · rw [← Fin.succ_last, Fin.cons_succ, hlast]
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, Fin.cons_succ, Fin.cons_zero, hf 0 y] using hy'
      | succ j => simpa only [Fin.castSucc_succ, Fin.cons_succ] using he j

omit [DecidableEq A] in
private theorem scalar_empty {E : Matrix (A → F2) (A → F2) ℂ} (hE : E.IsSupportedOn ∅) :
    ∃ c : ℂ, E = c • 1 := by
  classical
  exact Matrix.opSupport_eq_empty_iff.mp (Finset.subset_empty.mp (opSupport_subset_iff.mpr hE))

private theorem cascade_empty (L : Fin n → FlatCircuit A)
    (E : Fin n → Matrix (A → F2) (A → F2) ℂ) (hE : ∀ j, (E j).IsSupportedOn ∅)
    (ψ : (A → F2) → ℂ) :
    ∃ c : ℂ, cascade L E ψ = c • (zeroOp (layers L) *ᵥ ψ) := by
  induction n generalizing ψ with
  | zero => exact ⟨1, by rw [one_smul]; exact (Matrix.one_mulVec ψ).symm⟩
  | succ n ih =>
    rw [cascade_succ]
    obtain ⟨c, hc⟩ := scalar_empty (hE 0)
    obtain ⟨b, hb⟩ := ih (fun j => L j.succ) (fun j => E j.succ) (fun j => hE j.succ)
      (E 0 *ᵥ (zeroOp (L 0) *ᵥ ψ))
    exact ⟨b * c, by rw [hb, hc, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      smul_smul, layers_succ, zeroOp_append, mulVec_mulVec]⟩

/-- Invariance under flipping a set of computational bits. -/
def SymmetricAt (ψ : (A → F2) → ℂ) (u : A → F2) : Prop := ∀ x, ψ (x + u) = ψ x

theorem SymmetricAt.mulVec {ψ : (A → F2) → ℂ} {u : A → F2} (h : SymmetricAt ψ u)
    {S : Finset A} {E : Matrix (A → F2) (A → F2) ℂ} (hE : E.IsSupportedOn S)
    (hu : ∀ i ∈ S, u i = 0) : SymmetricAt (E *ᵥ ψ) u := by
  intro x
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Equiv.sum_comp (Equiv.addRight u)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, h y]
  congr 1
  exact hE.apply_eq (fun i hi => by simp [hu i hi]) (fun i hi => by simp [hu i hi])
    (fun i _ => by simp)

/-- A flip symmetry supported in an isolated clean block survives
arbitrary joint faults elsewhere. The allowed flips need only be closed
under propagating backwards through the ideal pulses. -/
theorem cascade_symmetry (L : Fin n → FlatCircuit A)
    (E : Fin n → Matrix (A → F2) (A → F2) ℂ) (S : Fin n → Finset A)
    (hE : ∀ j, (E j).IsSupportedOn (S j))
    (f : Fin n → (A → F2) → A → F2) (hf : ∀ j, Function.Involutive (f j))
    (hadd : ∀ j x y, f j (x + y) = f j x + f j y)
    (hL : ∀ j (v : (A → F2) → ℂ) y, (zeroOp (L j) *ᵥ v) y = v (f j y))
    (D : (A → F2) → Prop)
    (hD : ∀ j u, D u → D (f j u)) (hs : ∀ j u, D u → ∀ i ∈ S j, u i = 0)
    (ψ φ : (A → F2) → ℂ) (hφ : ∀ u, D u → SymmetricAt ψ u → SymmetricAt φ u)
    (u : A → F2) (hu : D u) (h : SymmetricAt (cascade L (fun _ => 1) ψ) u) :
    SymmetricAt (cascade L E φ) u := by
  induction n generalizing ψ φ with
  | zero => exact hφ u hu h
  | succ n ih =>
    rw [cascade_succ, Matrix.one_mulVec] at h
    rw [cascade_succ]
    refine ih _ _ (fun j => S j.succ) (fun j => hE j.succ) (fun j => f j.succ)
      (fun j => hf j.succ) (fun j => hadd j.succ) (fun j => hL j.succ)
      (fun j => hD j.succ) (fun j => hs j.succ) _ _ ?_ h
    intro v hv hv'
    have h0 : SymmetricAt ψ (f 0 v) := by
      intro x
      simpa only [hL, hadd, hf 0 x] using hv' (f 0 x)
    apply SymmetricAt.mulVec _ (hE 0) (hs 0 v hv)
    intro x
    rw [hL, hL, hadd, hφ _ (hD 0 v hv) h0]

end Cascade

variable {V : Type} {s : ℕ}

/-- Error operators, which may act jointly on the faulty sites at a layer cut. -/
structure Faults (V : Type) (s : ℕ) where
  init : Matrix (W V s → F2) (W V s → F2) ℂ
  step : Fin (s + 1) → Matrix (W V s → F2) (W V s → F2) ℂ

variable (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s))

/-- The ideal permutation on basis words, also its own inverse. -/
def pull : Fin (s + 1) → (W V s → F2) → W V s → F2 :=
  Fin.snoc (α := fun _ => (W V s → F2) → W V s → F2)
    (fun j x =>
      let d := fun i => x (.inl i)
      let a := fun i => x (.inr (.inl i))
      let b := fun k => x (.inr (.inr k))
      wires d a (b + delta p τ j d a))
    (fun x =>
      let d := fun i => x (.inl i)
      let a := fun i => x (.inr (.inl i))
      let b := fun k => x (.inr (.inr k))
      wires d (a + d ∘ p (Fin.last s)) b)

theorem pull_involutive (j : Fin (s + 1)) : Function.Involutive (pull p τ j) := by
  intro x
  obtain ⟨d, a, b, rfl⟩ := wires_cases x
  funext w
  cases j using Fin.lastCases <;> rcases w with i | i | k <;>
    simp [pull, wires, add_assoc, F2.add_self]

theorem pull_output (j : Fin (s + 1)) (x : W V s → F2) (i : V) :
    pull p τ j x (.inl i) = x (.inl i) := by
  cases j using Fin.lastCases <;> simp [pull, wires]

theorem pull_add (j : Fin (s + 1)) (x y : W V s → F2) :
    pull p τ j (x + y) = pull p τ j x + pull p τ j y := by
  funext w
  cases j using Fin.lastCases <;> rcases w with i | i | ⟨k, i⟩ <;>
    simp [pull, wires, delta]
  all_goals try split_ifs
  all_goals abel

variable [Fintype V] [DecidableEq V]

/-- The comparison matchings in temporal order. -/
def pulse : Fin (s + 1) → FlatCircuit (W V s) :=
  Fin.snoc (α := fun _ => FlatCircuit (W V s)) (fun j => controlled (comparePairs p τ j))
    (controlled (closePairs p))

theorem pulse_apply (hτ : ∀ j, τ j ≠ j) (j : Fin (s + 1))
    (ψ : (W V s → F2) → ℂ) (x : W V s → F2) :
    (zeroOp (pulse p τ j) *ᵥ ψ) x = ψ (pull p τ j x) := by
  obtain ⟨d, a, b, rfl⟩ := wires_cases x
  cases j using Fin.lastCases with
  | cast j =>
    simp only [pulse, pull, Fin.snoc_castSucc]
    exact compare_apply p τ hτ j ψ d a b
  | last =>
    simp only [pulse, pull, Fin.snoc_last]
    exact close_apply p ψ d a b

theorem body_eq : body p τ = start ++ layers (pulse p τ) := by
  rw [body, List.append_assoc]
  unfold layers
  rw [List.ofFn_succ' (pulse p τ)]
  simp [pulse, List.concat_eq_append]

/-- Entire Bell sites that may be faulty. -/
def initialSites (F : Finset (Loc V (s + 1))) : Finset (W V s) :=
  univ.filter fun w => .inl (Sum.elim id (Sum.elim id Prod.snd) w) ∈ F

/-- A faulty output-side CNOT exposes both its control and its flag, including
the last reference reused as a flag. Other reference faults may damage all the
flags of that reference, including outside their write pulses. -/
def sites (F : Finset (Loc V (s + 1))) (j : Fin (s + 1)) : Finset (W V s) :=
  open Classical in univ.filter fun w => match w with
    | .inl i => .inr (j, (p j).symm i) ∈ F
    | .inr (.inl i) => .inl i ∈ F ∨ (j = Fin.last s ∧ .inr (j, i) ∈ F)
    | .inr (.inr (k, i)) => .inl i ∈ F ∨ .inr (k.castSucc, i) ∈ F

/-- Fault model at layer cuts. Any number of Kraus branches per pattern is allowed. -/
def Supported (F : Finset (Loc V (s + 1))) (E : Faults V s) : Prop :=
  E.init.IsSupportedOn (initialSites F) ∧ ∀ j, (E.step j).IsSupportedOn (sites p F j)

/-- Unnormalized state, with all measurements resolved. It suffices to retain
the output arms since the flag atoms have measured values `z`. -/
def noisy (E : Faults V s) (z : Record V s → F2) (d : V → F2) : ℂ :=
  cascade (pulse p τ) E.step (E.init *ᵥ (zeroOp start *ᵥ vacuum)) (Sum.elim d z)

/-- Identity noise gives the branch operator of the implemented circuit. -/
theorem noisy_id (z : Record V s → F2) (d : V → F2) :
    noisy p τ ⟨1, fun _ => 1⟩ z d =
      ((circuit p τ).branchOp (outcome p τ z) *ᵥ vacuum) (Sum.elim d z) := by
  let qs := auxiliary V (Record V s)
  change _ = (FlatCircuit.branchOp (body p τ ++ readoutLayer qs)
    ((FlatCircuit.splitRecord _ _).symm (0, bits qs (Sum.elim 0 z))) *ᵥ vacuum) _
  rw [FlatCircuit.branchOp_splitRecord_symm, ← mulVec_mulVec, readoutLayer_mulVec]
  simp only [qs, forall_auxiliary, Sum.elim_inr, implies_true, ite_true]
  change noisy p τ _ _ _ = (zeroOp (body p τ) *ᵥ vacuum) _
  rw [noisy, body_eq, zeroOp_append, ← mulVec_mulVec]
  simp only [Matrix.one_mulVec, cascade_id]

/-- On an empty fault set, even allowing scalar Kraus operators, the branch
is a scalar multiple of the honest one. In particular coherence between the
two complementary words is retained. -/
theorem noisy_empty {E : Faults V s} (hE : Supported p ∅ E) (z : Record V s → F2) :
    ∃ c : ℂ, noisy p τ E z =
      c • fun d => ((circuit p τ).branchOp (outcome p τ z) *ᵥ vacuum) (Sum.elim d z) := by
  have hi : initialSites (V := V) (s := s) ∅ = ∅ := by simp [initialSites]
  have hs (j : Fin (s + 1)) : sites p ∅ j = ∅ := by
    ext w
    rcases w with i | i | ⟨k, i⟩ <;> simp [sites]
  obtain ⟨a, ha⟩ := scalar_empty (hi ▸ hE.1 : E.init.IsSupportedOn ∅)
  obtain ⟨b, hb⟩ := cascade_empty (pulse p τ) E.step
    (fun j => hs j ▸ hE.2 j) (E.init *ᵥ (zeroOp start *ᵥ vacuum))
  refine ⟨b * a, ?_⟩
  funext d
  simp only [Pi.smul_apply, ← noisy_id, noisy, hb]
  simp only [ha, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, cascade_id,
    Pi.smul_apply, mul_smul]

/-- All healthy controls and references start paired and their flags start at zero. -/
private theorem initial_clean {F : Finset (Loc V (s + 1))} {E : Faults V s}
    (hE : Supported p F E) {x : W V s → F2}
    (hx : (E.init *ᵥ (zeroOp start *ᵥ vacuum)) x ≠ 0) (i : V) (hi : .inl i ∉ F) :
    x (.inr (.inl i)) = x (.inl i) ∧ ∀ k, x (.inr (.inr (k, i))) = 0 := by
  obtain ⟨y, hy, he⟩ := supported_input hE.1 hx
  obtain ⟨d, a, b, rfl⟩ := wires_cases y
  rw [start_apply] at hy
  split at hy
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · rw [he (.inr (.inl i)) (by simp [initialSites, hi]),
        he (.inl i) (by simp [initialSites, hi])]
      rfl
    · intro k
      exact he _ (by simp [initialSites, hi])
  · exact (hy rfl).elim

/-- A live branch of a product of supported operators supplies the actual
computational path used by the combinatorial distance theorem. -/
theorem supported_path (hτ : ∀ j, τ j ≠ j) {F : Finset (Loc V (s + 1))}
    {E : Faults V s} (hE : Supported p F E) {z : Record V s → F2} {d : V → F2}
    (hd : noisy p τ E z d ≠ 0) :
    ∃ P : Path V (s + 1), Consistent p (decode z) F P ∧ out P = d := by
  obtain ⟨X, h0, hl, hstep⟩ := cascade_path (pulse p τ) E.step (sites p F) hE.2
    (pull p τ) (pull_involutive p τ) (pulse_apply p τ hτ) _ _ hd
  let P : Path V (s + 1) := fun j i => X j (.inl i)
  refine ⟨P, ?_, ?_⟩
  · have ha (i : V) (hi : .inl i ∉ F) (j : Fin (s + 1)) :
        X j.castSucc (.inr (.inl i)) = P 0 i := by
      induction j using Fin.induction with
      | zero => exact (initial_clean p hE h0 i hi).1
      | succ j ih =>
        rw [Fin.castSucc_succ, hstep j.castSucc _ (by simp [sites, hi])]
        simpa only [pull, Fin.snoc_castSucc, wires, Sum.elim_inr, Sum.elim_inl] using ih
    constructor
    · intro j i hi
      rw [show P j.succ _ = X j.succ (.inl (p j i)) from rfl,
        hstep j _ (by simp [sites, hi]), pull_output]
    · intro j i hi hj
      cases j using Fin.lastCases with
      | last =>
        have he := hstep (Fin.last s) (.inr (.inl i)) (by simp [sites, hi, hj])
        rw [Fin.succ_last, hl] at he
        simp only [pull, Fin.snoc_last, wires, Sum.elim_inr, Sum.elim_inl, Pi.add_apply,
          Function.comp_apply, ha i hi] at he
        rw [decode_last]
        exact he.symm
      | cast k =>
        let w : W V s := .inr (.inr (k, i))
        let Y (j : Fin (s + 1)) := X j.castSucc w
        let D (j : Fin s) := P j.castSucc.castSucc
        have hy0 : Y 0 = 0 := (initial_clean p hE h0 i hi).2 k
        have hy (j : Fin s) : Y j.succ = Y j.castSucc + delta p τ j (D j) (P 0) (k, i) := by
          unfold Y
          rw [Fin.castSucc_succ, hstep j.castSucc _ (by simp [sites, w, hi, hj])]
          simp only [pull, Fin.snoc_castSucc, w, wires, Sum.elim_inr, Pi.add_apply,
            delta, ha i hi]
          rfl
        have he := (Fin.sum_univ_castSucc Y).symm.trans (Fin.sum_univ_succ Y)
        simp_rw [hy] at he
        rw [hy0, zero_add, sum_add_distrib, add_right_inj, sum_delta] at he
        have hf := hstep (Fin.last s) w (by simp [w, sites, hi, hj])
        rw [Fin.succ_last, hl] at hf
        simp only [pull, Fin.snoc_last, wires, w, Sum.elim_inr] at hf
        rw [decode_first]
        exact he.symm.trans hf.symm
  · funext i
    exact congrFun hl (.inl i)

/-- **Distance of the noisy measured preparation.** Take any two nonzero
amplitudes producing the same classical record, even in different noise
branches. Up to complement, the output words differ in at most one position
per location in the union of the two fault sets. -/
theorem noisy_distance (hτ : ∀ j, τ j ≠ j) (hp : PermutationExpansion.Expands p)
    {F G : Finset (Loc V (s + 1))} {E E' : Faults V s}
    (hE : Supported p F E) (hE' : Supported p G E') {z : Record V s → F2}
    {d d' : V → F2} (hd : noisy p τ E z d ≠ 0) (hd' : noisy p τ E' z d' ≠ 0) :
    ∃ b : F2, hammingNorm (d + d' + fun _ => b) ≤ #(F ∪ G) := by
  obtain ⟨P, hP, rfl⟩ := supported_path p τ hτ hE hd
  obtain ⟨Q, hQ, rfl⟩ := supported_path p τ hτ hE' hd'
  exact hP.same_record hQ hp

/-- **All widths, eight Rydberg matchings.** For a specified grid with capacity
for eight atoms per output, there is a choice of seven permutations that gives
both the honest cat branches (`branch_cat`) and full record distance with arbitrary
joint fault operators at the indicated layer cuts. -/
theorem exists_preparation (V : Type) [Fintype V] [DecidableEq V]
    {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : ArraySpec params t u F ticks) (layout : W V 6 ↪ Slot (t + 1))
    (hN : 8 * Fintype.card V ≤ 4 ^ t) :
    ∃ p : Fin 7 → Perm V, PermutationExpansion.Expands p ∧
      Implements params u F (footprint t) (centre layout) (centre layout) (circuit p stagger)
        (8 * (48 * (t + 1) + 5) + 6)
        (8 * layerTime params t ticks + params.tRaman + 2 * ticks 0 +
          2 * ticks (t + 1) + params.tMeasure) ∧
      ∀ {B C : Finset (Loc V 7)} {E E' : Faults V 6}, Supported p B E → Supported p C E' →
        ∀ {z : Record V 6 → F2} {d d' : V → F2},
          noisy p stagger E z d ≠ 0 → noisy p stagger E' z d' ≠ 0 →
            ∃ b : F2, hammingNorm (d + d' + fun _ => b) ≤ #(B ∪ C) := by
  obtain ⟨p, hp, -⟩ := PermutationExpansion.exists_seven V
  refine ⟨p, hp, implements p stagger h layout ?_ stagger_ne, ?_⟩
  · rw [card_wires]
    exact hN
  · intro B C E E' hE hE' z d d' hd hd'
    exact noisy_distance p stagger stagger_ne hp hE hE' hd hd'

end

end AtomArray.Transport.Cat
