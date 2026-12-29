/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Readout
import FTQCLean.Circuit.TimedCore
import FTQCLean.FT.GateTeleportation

/-!
# Physical measurement records and discarded ancillary bits

Readout in list order induces a bijection from strings indexed by the measured block to
records of the complete circuit. On every such record, data and unobserved ancillary bits
are kept separate in the Kraus sum.
-/

open Matrix Finset FTQCLean.Semantics

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Measurement record in the order of the readout pulse. -/
def bits : (qs : List A) → (A → F2) → Fin (readoutLayer qs).numMeas → F2
  | [], _ => Fin.elim0
  | i :: qs, b => Fin.cases (b i) (bits qs b)

omit [Fintype A] in
theorem bits_eq {qs : List A} {b b' : A → F2} :
    bits qs b = bits qs b' ↔ ∀ i ∈ qs, b i = b' i := by
  induction qs with
  | nil => exact ⟨fun _ _ h ↦ (nomatch h), fun _ ↦ rfl⟩
  | cons i qs ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · intro h
      exact ⟨congrFun h ⟨0, Nat.zero_lt_succ _⟩, funext fun j ↦ congrFun h j.succ⟩
    · rintro ⟨hi, hr⟩
      rw [bits, bits, hi, hr]

omit [Fintype A] in
theorem numMeas_readoutLayer (qs : List A) : (readoutLayer qs).numMeas = qs.length := by
  induction qs <;> simp_all [readoutLayer]

theorem readoutLayer_mulVec (qs : List A) (b : A → F2) (ψ : (A → F2) → ℂ) (x : A → F2) :
    ((readoutLayer qs).branchOp (bits qs b) *ᵥ ψ) x =
      if ∀ i ∈ qs, x i = b i then ψ x else 0 := by
  induction qs generalizing ψ with
  | nil =>
    change ((1 : Matrix (A → F2) (A → F2) ℂ) *ᵥ ψ) x = _
    simp
  | cons i qs ih =>
    change (((readoutLayer qs).branchOp (bits qs b) *
      Pauli.measProj (Pauli.Z i) (b i)) *ᵥ ψ) x = _
    rw [← mulVec_mulVec, ih, GateTeleportation.measProj_Z_eq_diagonal, mulVec_diagonal]
    simp only [List.forall_mem_cons]
    split_ifs <;> simp_all

variable {Q B : Type} [Fintype Q] [Fintype B]

/-- An enumeration of the entire second block. -/
noncomputable def auxiliary (Q B : Type) [Fintype B] : List (Q ⊕ B) :=
  (univ : Finset B).toList.map Sum.inr

omit [Fintype Q] in
theorem auxiliary_nodup : (auxiliary Q B).Nodup :=
  (nodup_toList _).map Sum.inr_injective

omit [Fintype Q] in
theorem forall_auxiliary (P : Q ⊕ B → Prop) : (∀ i ∈ auxiliary Q B, P i) ↔ ∀ j, P (.inr j) := by
  simp [auxiliary]

variable [DecidableEq Q] [DecidableEq B]

/-- Bijection between block-labelled outcomes and positional circuit records. -/
noncomputable def record (c : FlatCircuit (Q ⊕ B)) (h0 : c.numMeas = 0) :
    (B → F2) ≃ (Fin (FlatCircuit.numMeas (c ++ readoutLayer (auxiliary Q B))) → F2) :=
  Equiv.ofBijective
    (fun b ↦ (FlatCircuit.splitRecord c (readoutLayer (auxiliary Q B))).symm
      (0, bits (auxiliary Q B) (Sum.elim 0 b))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro b b' he
        have hb : bits (auxiliary Q B) (Sum.elim 0 b) = bits (auxiliary Q B) (Sum.elim 0 b') :=
          congrArg Prod.snd (Equiv.injective _ he)
        apply funext
        exact (forall_auxiliary (fun i : Q ⊕ B ↦
          Sum.elim (0 : Q → F2) b i = Sum.elim (0 : Q → F2) b' i)).mp
          (bits_eq.mp hb)
      · simp [FlatCircuit.numMeas_append, numMeas_readoutLayer, auxiliary, h0])

theorem readoutLayer_init (m s : B → F2) :
    (readoutLayer (auxiliary Q B)).branchOp (bits _ (Sum.elim 0 s)) *
        initAncilla .inl (Sum.elim 0 m) =
      if m = s then initAncilla .inl (Sum.elim 0 m) else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  change ((readoutLayer (auxiliary Q B)).branchOp (bits _ (Sum.elim 0 s)) *ᵥ
    (initAncilla .inl (Sum.elim 0 m)).col y) x = _
  rw [readoutLayer_mulVec]
  have hf (j : B) : fill .inl (Sum.elim (0 : Q → F2) m) y (.inr j) = m j := by
    rw [fill, Function.extend_apply' _ _ _ (by simp)]
    rfl
  by_cases hx : x = fill .inl (Sum.elim (0 : Q → F2) m) y
  · subst x
    have hh : (∀ i ∈ auxiliary Q B,
        fill .inl (Sum.elim 0 m) y i = Sum.elim (0 : Q → F2) s i) ↔ m = s := by
      rw [forall_auxiliary (fun i ↦ fill .inl (Sum.elim 0 m) y i = Sum.elim (0 : Q → F2) s i)]
      simp only [hf, Sum.elim_inr, funext_iff]
    simp only [hh, Matrix.ite_apply]
    split <;> rfl
  · simp [Matrix.col, initAncilla, hx, Matrix.ite_apply]

variable {δ : Type} [Fintype δ] [DecidableEq δ]

omit [Fintype A] [DecidableEq δ] in
private theorem fill_pad_eq (f : δ ↪ A) (b : A → F2) (c : Outside f) (x y : δ → F2) :
    fill f (pad f c) x = fill f b y ↔ x = y ∧ c = fun i ↦ b i.val := by
  constructor
  · intro h
    constructor
    · funext j
      simpa only [fill, f.injective.extend_apply] using congrFun h (f j)
    · funext i
      have hi : ¬∃ j, f j = i.val := by simpa using i.property
      simpa only [fill, Function.extend_apply' _ _ _ hi, pad, i.property,
        not_false_eq_true, dite_true] using congrFun h i.val
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases hi : i ∈ univ.map f
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simp only [fill, f.injective.extend_apply]
    · have hn : ¬∃ j, f j = i := by simpa using hi
      simp [fill, Function.extend_apply' _ _ _ hn, pad, hi]

private theorem resolved {g f : δ ↪ A} {a b : A → F2}
    {K : Matrix (A → F2) (A → F2) ℂ} {P : Matrix (δ → F2) (δ → F2) ℂ}
    (h : K * initAncilla g a = initAncilla f b * P) (c : Outside f) :
    dataOp K g f a (pad f c) = if c = fun i ↦ b i.val then P else 0 := by
  have he : K * initAncilla g a = K.submatrix id (fill g a) := by
    simpa [initAncilla] using
      (Matrix.submatrix_mul K 1 id id (fill g a) Function.bijective_id).symm
  ext x y
  change K.submatrix id (fill g a) (fill f (pad f c) x) y = _
  rw [← he, h]
  simp [initAncilla, Matrix.mul_apply, Matrix.one_apply, fill_pad_eq, ite_and, ite_mul,
    Matrix.ite_apply]

/-- When each Kraus matrix resets the ancillary block to a definite string, tracing
the block out gives exactly the sum of the induced data maps. -/
theorem dataFamily_map_resolved (c : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (b : (Fin c.numMeas → F2) → A → F2)
    (K : (Fin c.numMeas → F2) → Matrix (δ → F2) (δ → F2) ℂ)
    (h : ∀ r, c.branchOp r * initAncilla g a = initAncilla f (b r) * K r)
    (S : Finset (Fin c.numMeas → F2)) (ρ : Matrix (δ → F2) (δ → F2) ℂ) :
    (dataFamily c g f a S).map ρ = ∑ r ∈ S, K r * ρ * (K r)ᴴ := by
  rw [KrausFamily.map_apply, ← sum_attach S]
  let L := fun j : S × Outside f ↦ dataOp (c.branchOp j.1.val) g f a (pad f j.2)
  change (∑ j : S × Outside f, L j * ρ * (L j)ᴴ) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single_of_mem (fun i : {j // j ∉ univ.map f} ↦ b r.val i.val)
    (mem_univ _) (by
      intro d _ hd
      simp [L, resolved (h r.val), hd])]
  simp [L, resolved (h r.val)]

end AtomArray.Transport
