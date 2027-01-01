/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragGad
/-!
# Runs of a circuit with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): in a gadget without measurement the outcomes are copied
onto bits, which later locations read. The Kraus operators of a location are diagonal in the
bits, or send a value of the bits to one value; so a product of Kraus operators, one for each
location, with arbitrary operators at the faulty locations, is a combination of terms
`|z'⟩⟨z| ⊗ B`, where `z` and `z'` are values of the bits and `B` is an operator on the qubits.
This file describes these terms by the runs of the circuit: the bits have a value at each time,
and each location adds one factor to `B`.

## Main definitions

* `WRun.bsl qw z' z M`: the block of the operator `M` from the value `z` to the value `z'` of
  the bits, an operator on the qubits `qw a`.
* `WRun qw L s z z' B`: a run of the list `L` of locations with `s` faults, from `z` to `z'`,
  with the operator `B` on the qubits.

## Main statements

* `WRun.append`, `WRun.of_append`: runs of a concatenation.
* `WRun.bsl_prodUpTo_mem`: the blocks of a product of allowed operators are combinations of the
  operators of the runs with at most as many faults as faulty locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

namespace WRun

/-! ### Blocks of an operator for the values of the bits -/

/-- **The block of `M` from the value `z` to the value `z'` of the bits**, an operator on the
qubits `qw a`. -/
noncomputable def bsl (qw : A ↪ V) (z' z : V → F2) (M : Matrix (V → F2) (V → F2) ℂ) :
    Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun q' q => M (Function.extend qw q' z') (Function.extend qw q z)

/-- The configurations that vanish on the qubits: the values of the bits. -/
def IsCl (qw : A ↪ V) (z : V → F2) : Prop := ∀ a, z (qw a) = 0

/-- It is decidable whether a configuration vanishes on the qubits. -/
instance (qw : A ↪ V) : DecidablePred (IsCl qw) := fun _ => Fintype.decidableForallFintype

variable {qw : A ↪ V}

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- The value on the qubits of a configuration given by its parts. -/
theorem ext_qw (q : A → F2) (z : V → F2) (a : A) : Function.extend qw q z (qw a) = q a :=
  qw.injective.extend_apply _ _ _

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- The value on a bit of a configuration given by its parts. -/
theorem ext_off (q : A → F2) (z : V → F2) {v : V} (hv : ∀ a, qw a ≠ v) :
    Function.extend qw q z v = z v :=
  Function.extend_apply' _ _ _ fun ⟨a, h⟩ => hv a h

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- Two values of the bits are equal when they agree off the qubits. -/
theorem IsCl.ext {z z' : V → F2} (hz : IsCl qw z) (hz' : IsCl qw z')
    (h : ∀ v, (∀ a, qw a ≠ v) → z v = z' v) : z = z' := by
  funext v
  by_cases hv : ∃ a, qw a = v
  · obtain ⟨a, rfl⟩ := hv
    rw [hz, hz']
  · exact h v fun a ha => hv ⟨a, ha⟩

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- Two configurations given by their parts are equal exactly when their parts are. -/
theorem ext_eq_iff {q q' : A → F2} {z z' : V → F2} (hz : IsCl qw z) (hz' : IsCl qw z') :
    Function.extend qw q z = Function.extend qw q' z' ↔ z = z' ∧ q = q' := by
  refine ⟨fun h => ⟨hz.ext hz' fun v hv => ?_, funext fun a => ?_⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  · have := congrFun h v
    rwa [ext_off _ _ hv, ext_off _ _ hv] at this
  · have := congrFun h (qw a)
    rwa [ext_qw, ext_qw] at this

/-- A sum over the configurations is a sum over the values of the bits and of the qubits. -/
theorem sum_eq_sum_ext (qw : A ↪ V) (f : (V → F2) → ℂ) :
    ∑ y, f y = ∑ z with IsCl qw z, ∑ q, f (Function.extend qw q z) := by
  have hy : ∀ y : V → F2,
      y = Function.extend qw (y ∘ qw) fun v => if ∃ a, qw a = v then 0 else y v := by
    intro y
    funext v
    by_cases hv : ∃ a, qw a = v
    · obtain ⟨a, rfl⟩ := hv
      exact (ext_qw (y ∘ qw) _ a).symm
    · rw [Function.extend_apply' _ _ _ hv, ite_eq_right hv]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun y _ => ⟨fun v => if ∃ a, qw a = v then 0 else y v, y ∘ qw⟩)
    (fun p _ => Function.extend qw p.2 p.1) (fun y _ => ?_) (fun _ _ => mem_univ _)
    (fun y _ => ?_) (fun p hp => ?_) (fun y _ => ?_)
  · have h : IsCl qw fun v => if ∃ a, qw a = v then 0 else y v :=
      fun a => ite_eq_left ⟨a, rfl⟩
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, mem_univ _⟩
  · exact (hy y).symm
  · have hz : IsCl qw p.1 := (mem_filter.1 (mem_sigma.1 hp).1).2
    refine Sigma.ext (funext fun v => ?_) (heq_of_eq (funext fun a => ext_qw _ _ a))
    by_cases hv : ∃ a, qw a = v
    · obtain ⟨a, rfl⟩ := hv
      simp [hz a]
    · change (if ∃ a, qw a = v then 0 else Function.extend qw p.2 p.1 v) = _
      rw [ite_eq_right hv, Function.extend_apply' _ _ _ hv]
  · exact congrArg f (hy y)

/-- **The blocks of a product** are the sums over the intermediate values of the bits of the
products of the blocks. -/
theorem bsl_mul (z'' z : V → F2) (M N : Matrix (V → F2) (V → F2) ℂ) :
    bsl qw z'' z (M * N) = ∑ z' with IsCl qw z', bsl qw z'' z' M * bsl qw z' z N := by
  ext q' q
  simp only [bsl, of_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact sum_eq_sum_ext qw _

omit [DecidableEq V] [DecidableEq A] in
/-- The blocks of the identity. -/
theorem bsl_one {z' z : V → F2} (hz' : IsCl qw z') (hz : IsCl qw z) :
    bsl qw z' z 1 = (if z' = z then (1 : ℂ) else 0) • 1 := by
  ext q' q
  simp only [bsl, of_apply, Matrix.one_apply, ext_eq_iff hz' hz, Matrix.smul_apply]
  by_cases h : z' = z <;> by_cases h' : q' = q <;> simp [h, h']

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- The blocks of a combination. -/
theorem bsl_sum {ι : Type} (s : Finset ι) (z' z : V → F2) (M : ι → Matrix (V → F2) (V → F2) ℂ) :
    bsl qw z' z (∑ i ∈ s, M i) = ∑ i ∈ s, bsl qw z' z (M i) := by
  ext q' q
  simp [bsl, Matrix.sum_apply]

omit [Fintype V] [DecidableEq A] in
/-- **The blocks of an operator on the wires of `T`** vanish between values of the bits that
differ off `T`, and act on the qubits of `T`. -/
theorem bsl_supp {T : Finset V} {M : Matrix (V → F2) (V → F2) ℂ}
    (hM : Matrix.IsSupportedOn (X := fun _ : V => F2) M T) {z' z : V → F2}
    (hz' : IsCl qw z') (hz : IsCl qw z) :
    bsl qw z' z M = 0 ∨ (∀ v, v ∉ T → z' v = z v) ∧
      Matrix.IsSupportedOn (X := fun _ : A => F2) (bsl qw z' z M)
        (univ.filter fun a => qw a ∈ T) := by
  by_cases h : ∀ v, v ∉ T → z' v = z v
  · refine Or.inr ⟨h, fun q' q ⟨a, ha, hne⟩ => ?_, fun q' q r' r h1 h2 h3 h4 => ?_⟩
    · refine hM.1 _ _ ⟨qw a, fun h => ha (by simp [h]), ?_⟩
      rwa [ext_qw, ext_qw]
    · have ho : ∀ (q r : A → F2), (∀ a ∈ univ.filter fun a => qw a ∈ T, q a = r a) →
          ∀ z : V → F2, ∀ v ∈ T, Function.extend qw q z v = Function.extend qw r z v := by
        intro q r hqr z v hv
        by_cases hv' : ∃ a, qw a = v
        · obtain ⟨a, rfl⟩ := hv'
          rw [ext_qw, ext_qw]
          exact hqr a (by simpa using hv)
        · rw [Function.extend_apply' _ _ _ hv', Function.extend_apply' _ _ _ hv']
      have ho' : ∀ (q r : A → F2), (∀ a, a ∉ univ.filter (fun a => qw a ∈ T) → q a = r a) →
          ∀ v ∉ T, Function.extend qw q z' v = Function.extend qw r z v := by
        intro q r hqr v hv
        by_cases hv' : ∃ a, qw a = v
        · obtain ⟨a, rfl⟩ := hv'
          rw [ext_qw, ext_qw]
          exact hqr a (by simpa using hv)
        · rw [Function.extend_apply' _ _ _ hv', Function.extend_apply' _ _ _ hv', h v hv]
      exact hM.2 _ _ _ _ (ho _ _ h1 _) (ho _ _ h2 _) (ho' _ _ h3) (ho' _ _ h4)
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    left
    ext q' q
    refine hM.1 _ _ ⟨v, hv, ?_⟩
    have hv' : ∀ a, qw a ≠ v := by
      rintro a rfl
      exact hne ((hz' a).trans (hz a).symm)
    rwa [ext_off _ _ hv', ext_off _ _ hv']

end WRun

open WRun

/-! ### Runs -/

/-- **A run of a circuit with classical wires** (Gottesman, Section 15.3.1), the qubits being
`qw a`: from the value `z` of the bits to the value `z'`, with `s` faults and the operator `B`
on the qubits. A location without fault contributes a nonzero block of one of its Kraus
operators; a faulty location changes the bits of the location arbitrarily and contributes an
arbitrary operator on its qubits. -/
inductive WRun (qw : A ↪ V) : List (WLoc V) → ℕ → (V → F2) → (V → F2) →
    Matrix (A → F2) (A → F2) ℂ → Prop
  /-- The run of no location. -/
  | nil (z : V → F2) : WRun qw [] 0 z z 1
  /-- A location without fault. -/
  | ok {k : WLoc V} {L : List (WLoc V)} {s : ℕ} {z z₁ z' : V → F2}
      {B : Matrix (A → F2) (A → F2) ℂ} (g : k.fam.idx) (h₁ : IsCl qw z₁)
      (h : bsl qw z₁ z (k.fam.op g) ≠ 0) (hr : WRun qw L s z₁ z' B) :
      WRun qw (k :: L) s z z' (B * bsl qw z₁ z (k.fam.op g))
  /-- A faulty location. -/
  | fault {k : WLoc V} {L : List (WLoc V)} {s : ℕ} {z z₁ z' : V → F2}
      {B B₁ : Matrix (A → F2) (A → F2) ℂ} (h₁ : IsCl qw z₁)
      (h : ∀ v, v ∉ k.supp → z₁ v = z v)
      (hB : Matrix.IsSupportedOn (X := fun _ : A => F2) B₁ (univ.filter fun a => qw a ∈ k.supp))
      (hr : WRun qw L s z₁ z' B) : WRun qw (k :: L) (s + 1) z z' (B * B₁)

namespace WRun

variable {qw : A ↪ V}

/-- The final value of the bits of a run vanishes on the qubits. -/
theorem isCl {L : List (WLoc V)} {s : ℕ} {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ}
    (h : WRun qw L s z z' B) (hz : IsCl qw z) : IsCl qw z' := by
  induction h with
  | nil => exact hz
  | ok g h₁ _ _ ih => exact ih h₁
  | fault h₁ _ _ _ ih => exact ih h₁

/-- **A run followed by a run is a run of the concatenation.** -/
theorem append {L L' : List (WLoc V)} {s s' : ℕ} {z z₁ z' : V → F2}
    {B B' : Matrix (A → F2) (A → F2) ℂ} (h : WRun qw L s z z₁ B) (h' : WRun qw L' s' z₁ z' B') :
    WRun qw (L ++ L') (s + s') z z' (B' * B) := by
  induction h with
  | nil => simpa using h'
  | ok g h₁ hne _ ih =>
    rw [← Matrix.mul_assoc]
    exact .ok g h₁ hne (ih h')
  | @fault k L s _ _ _ _ _ h₁ ho hB _ ih =>
    rw [← Matrix.mul_assoc, Nat.add_right_comm]
    exact .fault h₁ ho hB (ih h')

/-- **A run of a concatenation is a run of the first list followed by one of the second.** -/
theorem of_append {L L' : List (WLoc V)} {s : ℕ} {z z' : V → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (h : WRun qw (L ++ L') s z z' B) :
    ∃ s₁ s₂ z₁ B₁ B₂, s = s₁ + s₂ ∧ WRun qw L s₁ z z₁ B₁ ∧ WRun qw L' s₂ z₁ z' B₂ ∧
      B = B₂ * B₁ := by
  induction L generalizing s z B with
  | nil => exact ⟨0, s, z, 1, B, (Nat.zero_add s).symm, .nil z, h, (Matrix.mul_one B).symm⟩
  | cons k L ih =>
    cases h with
    | ok g h₁ hne hr =>
      obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, hr₁, hr₂, rfl⟩ := ih hr
      exact ⟨s₁, s₂, z₁, _, B₂, rfl, .ok g h₁ hne hr₁, hr₂, Matrix.mul_assoc _ _ _⟩
    | fault h₁ ho hB hr =>
      obtain ⟨s₁, s₂, z₁, B₁, B₂, rfl, hr₁, hr₂, rfl⟩ := ih hr
      exact ⟨s₁ + 1, s₂, z₁, _, B₂, by omega, .fault h₁ ho hB hr₁, hr₂, Matrix.mul_assoc _ _ _⟩

/-- Wires that no location acts on keep their values. -/
theorem frame {L : List (WLoc V)} {s : ℕ} {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ}
    (h : WRun qw L s z z' B) {v : V} (hv : ∀ k ∈ L, v ∉ k.supp) (hq : ∀ a, qw a ≠ v) :
    z' v = z v := by
  induction h with
  | nil => rfl
  | @ok k _ _ z z₁ _ _ g h₁ hne _ ih =>
    rw [ih fun k hk => hv k (List.mem_cons_of_mem _ hk)]
    by_contra hc
    refine hne ?_
    ext q' q
    refine (k.fam_local g).1 _ _ ⟨v, hv k List.mem_cons_self, ?_⟩
    rwa [ext_off _ _ hq, ext_off _ _ hq]
  | fault h₁ ho _ _ ih =>
    rw [ih fun k hk => hv k (List.mem_cons_of_mem _ hk), ho v (hv _ List.mem_cons_self)]

/-- **The operators allowed at the location `l` of a list** for the faulty locations `F`: any
operator on its wires if `l ∈ F`, its Kraus operators otherwise. -/
noncomputable def lset (L : ℕ → WLoc V) (F : Finset ℕ) (l : ℕ) :
    Set (Matrix (V → F2) (V → F2) ℂ) :=
  if l ∈ F then {M | Matrix.IsSupportedOn (X := fun _ : V => F2) M (L l).supp}
  else Set.range (L l).fam.op

/-- **The blocks of a product of allowed operators are combinations of the operators of runs**
with at most as many faults as faulty locations (Gottesman, Section 15.3.1). -/
theorem bsl_prodUpTo_mem (L : List (WLoc V)) (d : WLoc V) (F : Finset ℕ)
    (Y : ℕ → Matrix (V → F2) (V → F2) ℂ) (n : ℕ) (hn : n ≤ L.length)
    (hY : ∀ l < n, Y l ∈ lset (fun l => L.getD l d) F l) {z z' : V → F2} (hz : IsCl qw z)
    (hz' : IsCl qw z') :
    bsl qw z' z (prodUpTo Y n) ∈ Submodule.span ℂ
      {B | ∃ s ≤ (F.filter (· < n)).card, WRun qw (L.take n) s z z' B} := by
  induction n generalizing z' with
  | zero =>
    rw [prodUpTo_zero, bsl_one hz' hz]
    split_ifs with h
    · subst h
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Nat.zero_le _, .nil z'⟩)
    · rw [zero_smul]
      exact Submodule.zero_mem _
  | succ n ih =>
    have hln : n < L.length := hn
    have htk : L.take (n + 1) = L.take n ++ [L[n]] := (List.take_concat_get' L n hln).symm
    have hget : L.getD n d = L[n] := List.getD_eq_getElem _ _ hln
    rw [prodUpTo_succ, bsl_mul]
    refine Submodule.sum_mem _ fun z₁ hz₁ => ?_
    replace hz₁ : IsCl qw z₁ := (mem_filter.1 hz₁).2
    have key : ∀ m, (bsl qw z' z₁ (Y n) = 0 ∨ WRun qw [L[n]] m z₁ z' (bsl qw z' z₁ (Y n))) →
        (F.filter (· < n)).card + m ≤ (F.filter (· < n + 1)).card →
        bsl qw z' z₁ (Y n) * bsl qw z₁ z (prodUpTo Y n) ∈ Submodule.span ℂ
          {B | ∃ s ≤ (F.filter (· < n + 1)).card, WRun qw (L.take (n + 1)) s z z' B} := by
      intro m hm hc
      rcases hm with h0 | hm
      · rw [h0, Matrix.zero_mul]
        exact Submodule.zero_mem _
      · have hB := ih (by omega) (fun l hl => hY l (by omega)) hz₁
        generalize bsl qw z₁ z (prodUpTo Y n) = P at hB ⊢
        induction hB using Submodule.span_induction with
        | mem B hB =>
          obtain ⟨s, hs, hB⟩ := hB
          exact Submodule.subset_span ⟨s + m, by omega, htk ▸ hB.append hm⟩
        | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
    have hYn := hY n (by omega)
    rw [lset, hget] at hYn
    by_cases hF : n ∈ F
    · rw [ite_eq_left hF] at hYn
      refine key 1 ?_ ?_
      · refine (bsl_supp hYn hz' hz₁).imp id fun ⟨h1, h2⟩ => ?_
        simpa using WRun.fault (L := []) hz' h1 h2 (.nil z')
      · rw [← Finset.card_insert_of_notMem (s := F.filter (· < n)) (a := n) (by simp)]
        refine card_le_card fun x hx => ?_
        rcases mem_insert.1 hx with rfl | hx
        · simp [hF]
        · have := mem_filter.1 hx
          exact mem_filter.2 ⟨this.1, by omega⟩
    · rw [ite_eq_right hF] at hYn
      obtain ⟨g, hg⟩ := hYn
      refine key 0 ?_ (card_le_card fun x hx => ?_)
      · by_cases h0 : bsl qw z' z₁ (Y n) = 0
        · exact Or.inl h0
        · rw [← hg] at h0 ⊢
          exact Or.inr (by simpa using WRun.ok (L := []) g hz' h0 (.nil z'))
      · have := mem_filter.1 hx
        exact mem_filter.2 ⟨this.1, by omega⟩

end WRun

end HilbertMB
