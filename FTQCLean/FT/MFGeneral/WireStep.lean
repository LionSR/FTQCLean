/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.WireRun
/-!
# The steps of a run of a circuit with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). For every kind of location, the nonzero blocks of its
Kraus operators: the new value of the bits and the operator on the qubits
(`WRun.bsl_hold`, `WRun.bsl_cnot`, `WRun.bsl_ctl`, …). Runs of gates on bits are treated in
`FTQCLean.FT.MFGeneral.BitLayer`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WRun

variable {V A : Type} {qw : A ↪ V}

section

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

omit [Fintype V] [Fintype A] [DecidableEq A] in
/-- The value of bits in a configuration given by its parts. -/
theorem labOf_ext {D : Finset V} (hD : ∀ a, qw a ∉ D) (q : A → F2) (z : V → F2) :
    labOf D (Function.extend qw q z) = labOf D z :=
  labOf_eq_labOf_iff.2 fun _ hv => ext_off _ _ fun a ha => hD a (ha ▸ hv)

omit [Fintype A] [DecidableEq A] in
/-- **The blocks of a gate reading bits**: a nonzero block is the block of the gate. -/
theorem bsl_labFam {U : Matrix (V → F2) (V → F2) ℂ} {D : Finset V} (hD : ∀ a, qw a ∉ D)
    {z z₁ : V → F2} {g : Lab D} (h : bsl qw z₁ z ((labFam U D).op g) ≠ 0) :
    bsl qw z₁ z ((labFam U D).op g) = bsl qw z₁ z U := by
  have h1 : bsl qw z₁ z ((labFam U D).op g) =
      (if labOf D z = g then (1 : ℂ) else 0) • bsl qw z₁ z U := by
    ext q' q
    change (U * projOn D g) _ _ = _
    rw [projOn, Matrix.mul_diagonal, labOf_ext hD, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  by_cases hg : labOf D z = g
  · rw [h1, ite_eq_left hg, one_smul]
  · exact absurd (by rw [h1, ite_eq_right hg, zero_smul]) h

omit [DecidableEq A] in
/-- **Bits that wait** keep their values. -/
theorem bsl_hold {D : Finset V} (hD : ∀ a, qw a ∉ D) {z z₁ : V → F2} (hz : IsCl qw z)
    (hz₁ : IsCl qw z₁) {g : Lab D} (h : bsl qw z₁ z ((labFam 1 D).op g) ≠ 0) :
    z₁ = z ∧ bsl qw z₁ z ((labFam 1 D).op g) = 1 := by
  have h1 := bsl_labFam hD h
  rw [h1, bsl_one hz₁ hz] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- Two configurations given by their parts agree off the qubit `qw a` exactly when their bits
and their other qubits agree. -/
theorem ext_agree_iff {z z₁ : V → F2} (hz : IsCl qw z) (hz₁ : IsCl qw z₁) (a : A)
    (q' q : A → F2) :
    (∀ w, w ≠ qw a → Function.extend qw q' z₁ w = Function.extend qw q z w) ↔
      z₁ = z ∧ ∀ a', a' ≠ a → q' a' = q a' := by
  constructor
  · refine fun h => ⟨hz₁.ext hz fun v hv => ?_, fun a' ha' => ?_⟩
    · have := h v fun hc => hv a hc.symm
      rwa [ext_off _ _ hv, ext_off _ _ hv] at this
    · have := h (qw a') (qw.injective.ne ha')
      rwa [ext_qw, ext_qw] at this
  · rintro ⟨rfl, h⟩ w hw
    by_cases hv : ∃ a', qw a' = w
    · obtain ⟨a', rfl⟩ := hv
      rw [ext_qw, ext_qw]
      exact h a' fun hc => hw (hc ▸ rfl)
    · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]

/-- **The blocks of a one-qubit operator controlled by bits.** -/
theorem bsl_ctl1 {S : Finset V} (hS : ∀ a, qw a ∉ S) (a : A) (P : Lab S → Matrix F2 F2 ℂ)
    {z z₁ : V → F2} (hz : IsCl qw z) (hz₁ : IsCl qw z₁) :
    bsl qw z₁ z (ctl1 S (qw a) P) =
      (if z₁ = z then (1 : ℂ) else 0) • on1 a (P (labOf S z)) := by
  ext q' q
  simp only [bsl, of_apply, ctl1, on1, Matrix.smul_apply, labOf_ext hS, ext_qw,
    ext_agree_iff hz hz₁]
  by_cases h : z₁ = z <;> simp [h]

/-- **A one-qubit gate controlled by bits** keeps the bits and applies the operator of their
value. -/
theorem bsl_ctl {S : Finset V} (hS : ∀ a, qw a ∉ S) (a : A) (P : Lab S → Matrix F2 F2 ℂ)
    {z z₁ : V → F2} (hz : IsCl qw z) (hz₁ : IsCl qw z₁) {g : Lab S}
    (h : bsl qw z₁ z ((labFam (ctl1 S (qw a) P) S).op g) ≠ 0) :
    z₁ = z ∧ bsl qw z₁ z ((labFam (ctl1 S (qw a) P) S).op g) = on1 a (P (labOf S z)) := by
  have h0 := bsl_labFam hS h
  rw [h0, bsl_ctl1 hS a P hz hz₁] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

/-- **The Hadamard gate** keeps the bits. -/
theorem bsl_had (a : A) {z z₁ : V → F2} (hz : IsCl qw z) (hz₁ : IsCl qw z₁)
    {g : Lab (∅ : Finset V)} (h : bsl qw z₁ z ((labFam (on1 (qw a) hadM) ∅).op g) ≠ 0) :
    z₁ = z ∧ bsl qw z₁ z ((labFam (on1 (qw a) hadM) ∅).op g) = on1 a hadM :=
  bsl_ctl (S := ∅) (fun _ => notMem_empty _) a (fun _ => hadM) hz hz₁ h

/-- **The `CNOT` gate** keeps the bits. -/
theorem bsl_cnot (a b : A) {z z₁ : V → F2} (hz : IsCl qw z) (hz₁ : IsCl qw z₁)
    {g : Lab (∅ : Finset V)}
    (h : bsl qw z₁ z ((labFam (DepthOne.permM (Clifford.cnotMap (qw a) (qw b))) ∅).op g) ≠ 0) :
    z₁ = z ∧ bsl qw z₁ z ((labFam (DepthOne.permM (Clifford.cnotMap (qw a) (qw b))) ∅).op g) =
      DepthOne.permM (Clifford.cnotMap a b) := by
  have h1 : bsl qw z₁ z (DepthOne.permM (Clifford.cnotMap (qw a) (qw b))) =
      (if z₁ = z then (1 : ℂ) else 0) • DepthOne.permM (Clifford.cnotMap a b) := by
    ext q' q
    have h2 : Clifford.cnotMap (qw a) (qw b) (Function.extend qw q z) =
        Function.extend qw (Clifford.cnotMap a b q) z := by
      funext w
      by_cases hv : ∃ a', qw a' = w
      · obtain ⟨a', rfl⟩ := hv
        rw [ext_qw, Clifford.cnotMap, Clifford.cnotMap, ext_qw, ext_qw]
        by_cases hb : a' = b
        · subst hb
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hb, Function.update_of_ne (qw.injective.ne hb), ext_qw]
      · rw [Clifford.cnotMap, Function.update_of_ne fun hc => hv ⟨b, hc.symm⟩,
          Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]
    simp only [bsl, of_apply, DepthOne.permM_apply, h2, ext_eq_iff hz₁ hz, Matrix.smul_apply]
    by_cases h3 : z₁ = z <;> simp [h3]
  have h3 := bsl_labFam (fun _ => notMem_empty _) h
  rw [h3, h1] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

/-- **The copy of the qubit `qw a` onto the bit `c`** finds a value `b` of the qubit, adds it to
the bit and projects the qubit. -/
theorem bsl_copy (a : A) {c : V} (hc : ∀ a, qw a ≠ c) {z z₁ : V → F2} (hz : IsCl qw z)
    (hz₁ : IsCl qw z₁) {g : Lab {qw a, c}}
    (h : bsl qw z₁ z ((labFam (DepthOne.permM (Clifford.cnotMap (qw a) c)) {qw a, c}).op g) ≠ 0) :
    ∃ b, z₁ = Function.update z c (z c + b) ∧
      bsl qw z₁ z ((labFam (DepthOne.permM (Clifford.cnotMap (qw a) c)) {qw a, c}).op g) =
        on1 a (Matrix.single b b 1) := by
  set b := g.val (qw a)
  have hu : IsCl qw (Function.update z c (z c + b)) := fun a' => by
    rw [Function.update_of_ne (hc a')]
    exact hz a'
  have h1 : bsl qw z₁ z ((labFam (DepthOne.permM (Clifford.cnotMap (qw a) c)) {qw a, c}).op g) =
      (if z₁ = Function.update z c (z c + b) ∧ z c = g.val c then (1 : ℂ) else 0) •
        on1 a (Matrix.single b b 1) := by
    ext q' q
    change (DepthOne.permM (Clifford.cnotMap (qw a) c) * projOn {qw a, c} g) _ _ = _
    have hl : labOf {qw a, c} (Function.extend qw q z) = g ↔ q a = b ∧ z c = g.val c := by
      rw [labOf_eq_iff]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ext_qw,
        ext_off _ _ hc]
      rfl
    rw [projOn, Matrix.mul_diagonal, DepthOne.permM_apply]
    simp only [hl, Matrix.smul_apply, smul_eq_mul, on1, of_apply, Matrix.single_apply]
    by_cases hqa : q a = b
    · have h2 : Clifford.cnotMap (qw a) c (Function.extend qw q z) =
          Function.extend qw q (Function.update z c (z c + b)) := by
        funext w
        by_cases hv : ∃ a', qw a' = w
        · obtain ⟨a', rfl⟩ := hv
          rw [ext_qw, Clifford.cnotMap, Function.update_of_ne (hc a'), ext_qw]
        · rw [Function.extend_apply' _ _ _ hv, Clifford.cnotMap, ext_qw, ext_off _ _ hc, hqa]
          by_cases hw : w = c
          · subst hw
            rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hw, Function.update_of_ne hw,
              Function.extend_apply' _ _ _ hv]
      have h3 : q' = q ↔ (∀ w, w ≠ a → q' w = q w) ∧ b = q' a := by
        refine ⟨fun h => ⟨fun _ _ => by rw [h], by rw [h, hqa]⟩, fun ⟨h4, h5⟩ => funext fun w => ?_⟩
        by_cases hw : w = a
        · rw [hw, ← h5, hqa]
        · exact h4 w hw
      simp only [h2, ext_eq_iff hz₁ hu, h3, hqa]
      split_ifs <;> first | rfl | (exfalso; tauto) | simp
    · have h8 : ¬ b = q a := fun hc => hqa hc.symm
      simp [hqa, h8]
  rw [h1] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨b, h2.1, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

omit [DecidableEq A] in
/-- **The reset of the bit `c`.** -/
theorem bsl_reset {c : V} (hc : ∀ a, qw a ≠ c) {z z₁ : V → F2} (hz : IsCl qw z)
    (hz₁ : IsCl qw z₁) {g : Lab {c}}
    (h : bsl qw z₁ z ((WLoc.reset c).fam.op g) ≠ 0) :
    z₁ = Function.update z c 0 ∧ bsl qw z₁ z ((WLoc.reset c).fam.op g) = 1 := by
  have hu : IsCl qw (Function.update z c 0) := fun a' => by
    rw [Function.update_of_ne (hc a')]
    exact hz a'
  have h1 : bsl qw z₁ z ((WLoc.reset c).fam.op g) =
      (if z₁ = Function.update z c 0 ∧ labOf {c} z = g then (1 : ℂ) else 0) • 1 := by
    ext q' q
    change (if (∀ w, w ∉ ({c} : Finset V) → Function.extend qw q' z₁ w =
      Function.extend qw q z w) ∧ labOf {c} (Function.extend qw q z) = g then
      if (labOf {c} (Function.extend qw q' z₁)).val c = 0 then (1 : ℂ) else 0 else 0) = _
    have hcD : ∀ a, qw a ∉ ({c} : Finset V) := fun a ha => hc a (mem_singleton.1 ha)
    rw [labOf_ext hcD, labOf_ext hcD]
    have h2 : (labOf {c} z₁).val c = z₁ c := ite_eq_left (mem_singleton_self c)
    rw [h2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h3 : ((∀ w, w ∉ ({c} : Finset V) → Function.extend qw q' z₁ w =
        Function.extend qw q z w) ∧ z₁ c = 0) ↔ z₁ = Function.update z c 0 ∧ q' = q := by
      rw [← ext_eq_iff hz₁ hu]
      constructor
      · rintro ⟨h4, h5⟩
        funext w
        by_cases hw : w = c
        · subst hw
          rw [ext_off _ _ hc, ext_off _ _ hc, h5, Function.update_self]
        · rw [h4 w (by simpa using hw)]
          by_cases hv : ∃ a', qw a' = w
          · obtain ⟨a', rfl⟩ := hv
            rw [ext_qw, ext_qw]
          · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv,
              Function.update_of_ne hw]
      · refine fun h4 => ⟨fun w hw => ?_, ?_⟩
        · rw [h4]
          by_cases hv : ∃ a', qw a' = w
          · obtain ⟨a', rfl⟩ := hv
            rw [ext_qw, ext_qw]
          · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv,
              Function.update_of_ne (by simpa using hw)]
        · have := congrFun h4 c
          rwa [ext_off _ _ hc, ext_off _ _ hc, Function.update_self] at this
    by_cases h5 : labOf {c} z = g
    · simp only [h5, and_true, ← ite_and, h3]
      by_cases h6 : z₁ = Function.update z c 0 <;> by_cases h7 : q' = q <;> simp [h6, h7]
    · simp [h5]
  rw [h1] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2.1, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

omit [DecidableEq A] in
/-- **A reversible gate on bits.** -/
theorem bsl_bgate {S : Finset V} (hS : ∀ a, qw a ∉ S) (π : Equiv.Perm (Lab S)) {z z₁ : V → F2}
    (hz : IsCl qw z) (hz₁ : IsCl qw z₁) {g : Lab S}
    (h : bsl qw z₁ z ((labFam (DepthOne.permM (bgMap S π)) S).op g) ≠ 0) :
    z₁ = bgMap S π z ∧ bsl qw z₁ z ((labFam (DepthOne.permM (bgMap S π)) S).op g) = 1 := by
  have hu : IsCl qw (bgMap S π z) := fun a' => by
    rw [bgMap, ite_eq_right (hS a')]
    exact hz a'
  have h1 : bsl qw z₁ z (DepthOne.permM (bgMap S π)) =
      (if z₁ = bgMap S π z then (1 : ℂ) else 0) • 1 := by
    ext q' q
    have h2 : bgMap S π (Function.extend qw q z) = Function.extend qw q (bgMap S π z) := by
      funext w
      by_cases hv : ∃ a', qw a' = w
      · obtain ⟨a', rfl⟩ := hv
        rw [ext_qw, bgMap, ite_eq_right (hS a'), ext_qw]
      · rw [Function.extend_apply' _ _ _ hv, bgMap, bgMap, labOf_ext hS,
          Function.extend_apply' _ _ _ hv]
    simp only [bsl, of_apply, DepthOne.permM_apply, h2, ext_eq_iff hz₁ hu, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases h3 : z₁ = bgMap S π z <;> simp [h3]
  have h3 := bsl_labFam hS h
  rw [h3, h1] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2, one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

/-- **The preparation of the qubit `qw a`** keeps the bits and sends the value `x` of the qubit
to the prepared state. -/
theorem bsl_prep (a : A) (ζ : Lab {qw a} → ℂ) {z z₁ : V → F2} (hz : IsCl qw z)
    (hz₁ : IsCl qw z₁) {g : Lab {qw a}}
    (h : bsl qw z₁ z ((WLoc.prep {qw a} ζ).fam.op g) ≠ 0) :
    z₁ = z ∧ ∃ x : F2, bsl qw z₁ z ((WLoc.prep {qw a} ζ).fam.op g) =
      on1 a (Matrix.of fun y y' => if y' = x then ζ (labOf {qw a} fun _ => y) else 0) := by
  have hl : ∀ (q : A → F2) (z : V → F2) (s : Lab {qw a}),
      labOf {qw a} (Function.extend qw q z) = s ↔ q a = s.val (qw a) := by
    intro q z s
    rw [labOf_eq_iff]
    simp only [mem_singleton, forall_eq, ext_qw]
  have h1 : bsl qw z₁ z ((WLoc.prep {qw a} ζ).fam.op g) = (if z₁ = z then (1 : ℂ) else 0) •
      on1 a (Matrix.of fun y y' => if y' = g.val (qw a) then ζ (labOf {qw a} fun _ => y)
        else 0) := by
    ext q' q
    change (if (∀ w, w ∉ ({qw a} : Finset V) → Function.extend qw q' z₁ w =
      Function.extend qw q z w) ∧ labOf {qw a} (Function.extend qw q z) = g then
      ζ (labOf {qw a} (Function.extend qw q' z₁)) else 0) = _
    have h2 : labOf {qw a} (Function.extend qw q' z₁) = labOf {qw a} fun _ => q' a :=
      (hl _ _ _).2 (ite_eq_left (mem_singleton_self (qw a))).symm
    simp only [mem_singleton, h2, hl, ext_agree_iff hz hz₁, Matrix.smul_apply, on1, of_apply,
      smul_eq_mul]
    by_cases h3 : z₁ = z <;> by_cases h4 : ∀ a', a' ≠ a → q' a' = q a' <;>
      by_cases h5 : q a = g.val (qw a) <;> simp [h3, h4, h5]
  rw [h1] at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h2, g.val (qw a), one_smul _ _⟩
  · exact absurd (zero_smul _ _) h

end

end WRun

end HilbertMB
