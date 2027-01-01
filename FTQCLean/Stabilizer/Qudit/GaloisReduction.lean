/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.DualBasis
import FTQCLean.Pauli.GaloisQudit
import FTQCLean.Stabilizer.Qudit.EvenField
import FTQCLean.Stabilizer.Qudit.Prime

/-!
# `GF(q)` stabilizers as `GF(p)` stabilizers, additive `GF(q²)` codes, and the naive
distance-two code

Three consequences of the structure of the Pauli group of `GF(q)`, `q = p ^ m`.

* **A `GF(q)` stabilizer is a `GF(p)` stabilizer on `m n` qudits** (Gottesman, text after
  eq. (8.52)): transporting a stabilizer along the dual-basis isomorphism
  `FieldPauli p F ι ≃* QuditPauli p (ι × κ)` of `FTQCLean.Pauli.DualBasis` gives a prime-qudit
  stabilizer (`FieldStabCode.toQudit`), and every prime-qudit stabilizer on `ι × κ` arises in this
  way (`FieldStabCode.equivQudit`). The number of generators, the code space (up to the
  relabelling of the basis states) and its dimension `p ^ (m n - r)` are the same; the
  distances satisfy `d_q ≤ d_p ≤ m d_q`, because the weights do. For even `q` the same holds
  with the qubit Pauli group (`EvenFieldStabCode.toQubit`), so the `GF(2 ^ m)` stabilizers of
  `FTQCLean.Stabilizer.Qudit.EvenField` are qubit stabilizers on `m n` qubits.
* **Qudit stabilizer codes are additive `GF(q²)` codes** (Gottesman, Section 8.3, first
  paragraph): the encoding `(x | z) ↦ x + α z` of eq. (8.40) sends the symplectic image of a
  `GF(q)` stabilizer to an additive code over `GF(q²)` that is isotropic for the
  trace-alternating product `*` of eq. (8.41); conversely, for odd `q`, every `*`-isotropic
  additive code over `GF(q²)` comes from a `GF(q)` stabilizer, and the stabilizer is true
  (Definition 8.7) iff the code is `GF(q)`-linear.
* **The naive prime-power distance-two code fails** (Gottesman, eq. (8.59)): over `GF(p ^ m)`,
  `m ≥ 2`, the stabilizer generated over `GF(p)` by `M₁ = ⊗ X^(a_i)` and `M₂ = ⊗ Z^(b_i)` does not
  have distance two: some `Z^δ` on a single register commutes with `M₁` and `M₂` and lies outside
  the stabilizer. The cure, eqs. (8.60)-(8.62), needs all `GF(q)` multiples `M₁(γ)`, `M₂(γ)`;
  `trace_mul_mul_eq_zero_iff` is eq. (8.62).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.1.2 (eqs. (8.34)-(8.41)), Section 8.2.1 (Definitions 8.6, 8.7 and the
discussion of prime-power dimensions after Theorem 8.6), Section 8.2.2 (eqs. (8.59)-(8.62)),
Section 8.3 (first paragraph).

## Main definitions

* `FieldStabCode.toQudit`, `QuditStabCode.toField`, `FieldStabCode.equivQudit`.
* `EvenFieldStabCode.toQubit`.
* `FieldStabCode.additiveCode`: the additive code over `GF(q²)` of a `GF(q)` stabilizer.
* `FieldStabCode.naiveSubspace`, `FieldStabCode.naiveCode`: the stabilizer generated over
  `GF(p)` by `M₁` and `M₂` (eqs. (8.55), (8.56) over `GF(q)`).

## Main statements

* `FieldStabCode.mem_hat_toQudit`, `mem_dual_hat_toQudit`, `rank_toQudit`, `numLogical_toQudit`.
* `FieldStabCode.distance_le_distance_toQudit`, `distance_toQudit_le`: `d_q ≤ d_p ≤ m d_q`.
* `FieldStabCode.mem_codeSpace_toQudit`, `finrank_codeSpace_toQudit`: the same code.
* `EvenFieldStabCode.rank_toQubit`, `distance_le_distance_toQubit`, `distance_toQubit_le`.
* `FieldStabCode.traceStar_eq_zero_of_mem_additiveCode`, `exists_additiveCode_eq`,
  `isTrue_iff_additiveCode`.
* `FieldStabCode.not_distGE_two_naiveCode`, `trace_mul_mul_eq_zero_iff`.
-/

open Module

/-! ### Infima of weights along a bijection -/

section Infima

variable {α β : Type*}

/-- If `e` maps the set `A` onto the set `B` and does not decrease weights, the least weight
on `A` is at most the least weight on `B`. -/
private theorem iInf_le_iInf_of_equiv {A : Set α} {B : Set β} (e : α ≃ β)
    (hAB : ∀ a, a ∈ A ↔ e a ∈ B) (wα : α → ℕ) (wβ : β → ℕ) (h : ∀ a, wα a ≤ wβ (e a)) :
    ⨅ a : A, (wα a : ℕ∞) ≤ ⨅ b : B, (wβ b : ℕ∞) := by
  refine le_iInf fun b => iInf_le_of_le ⟨e.symm b.val, (hAB _).2 (by simp)⟩ ?_
  have := h (e.symm b.val)
  rw [e.apply_symm_apply] at this
  exact_mod_cast this

/-- If `e` maps the set `A` onto the set `B` and multiplies weights by at most `m ≠ 0`, the
least weight on `B` is at most `m` times the least weight on `A`. -/
private theorem iInf_le_mul_iInf_of_equiv {A : Set α} {B : Set β} (e : α ≃ β)
    (hAB : ∀ a, a ∈ A ↔ e a ∈ B) (wα : α → ℕ) (wβ : β → ℕ) {m : ℕ} (hm : m ≠ 0)
    (h : ∀ a, wβ (e a) ≤ m * wα a) :
    ⨅ b : B, (wβ b : ℕ∞) ≤ m * ⨅ a : A, (wα a : ℕ∞) := by
  rw [ENat.mul_iInf_of_ne (by exact_mod_cast hm)]
  refine le_iInf fun a => iInf_le_of_le ⟨e a.val, (hAB _).1 a.property⟩ ?_
  exact_mod_cast h a.val

end Infima

/-! ### `GF(q)` stabilizers as prime-qudit stabilizers -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ)

/-- **A `GF(q)` stabilizer is a `GF(p)` stabilizer on `m n` qudits** (Gottesman, p. 132:
"a `GF(q)` stabilizer automatically gives a `GF(p)` stabilizer when `q = p ^ m` when we
reinterpret `P_n(q)` as `P_mn(p)`"). -/
noncomputable def toQudit (S : FieldStabCode p F ι) : QuditStabCode p (ι × κ) where
  toSubgroup := S.toSubgroup.map (D.toQudit : FieldPauli p F ι ≃* QuditPauli p (ι × κ)).toMonoidHom
  trivial_scalar a ha := by
    rw [Subgroup.mem_map_equiv, TraceDualBasis.toQudit_symm_scalar] at ha
    exact S.trivial_scalar a ha

theorem mem_toQudit {S : FieldStabCode p F ι} {Q : QuditPauli p (ι × κ)} :
    Q ∈ S.toQudit D ↔ D.toQudit.symm Q ∈ S :=
  Subgroup.mem_map_equiv

/-- The symplectic image of the prime-qudit stabilizer is the image of the symplectic image. -/
theorem mem_hat_toQudit {S : FieldStabCode p F ι} {v : Symp (ι × κ) (ZMod p)} :
    v ∈ (S.toQudit D).hat ↔ D.sympEquiv.symm v ∈ S.hat := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨D.toQudit.symm Q, (mem_toQudit D).1 hQ, ?_⟩
    rw [LinearEquiv.eq_symm_apply, ← TraceDualBasis.toSymp_toQudit, MulEquiv.apply_symm_apply]
  · rintro ⟨P, hP, hPv⟩
    refine ⟨D.toQudit P, (mem_toQudit D).2 (by rwa [MulEquiv.symm_apply_apply]), ?_⟩
    rw [TraceDualBasis.toSymp_toQudit, hPv, LinearEquiv.apply_symm_apply]

theorem hat_toQudit (S : FieldStabCode p F ι) :
    (S.toQudit D).hat =
      S.hat.map (D.sympEquiv (ι := ι) : Symp ι F →ₗ[ZMod p] Symp (ι × κ) (ZMod p)) := by
  ext v
  rw [mem_hat_toQudit, Submodule.mem_map_equiv]

/-- **The normalizer after splitting**: the symplectic dual of the image is the image of the
trace dual (Gottesman, eq. (8.39)). -/
theorem mem_dual_hat_toQudit {S : FieldStabCode p F ι} {v : Symp (ι × κ) (ZMod p)} :
    v ∈ Symp.dual (S.toQudit D).hat ↔ D.sympEquiv.symm v ∈ Symp.traceDual p S.hat := by
  rw [Symp.mem_dual, Symp.mem_traceDual]
  constructor
  · intro h w hw
    have := h (D.sympEquiv w) ((mem_hat_toQudit D).2 (by rwa [LinearEquiv.symm_apply_apply]))
    rwa [← LinearEquiv.apply_symm_apply D.sympEquiv v, TraceDualBasis.form_sympEquiv] at this
  · intro h u hu
    rw [← LinearEquiv.apply_symm_apply D.sympEquiv u, ← LinearEquiv.apply_symm_apply D.sympEquiv v,
      TraceDualBasis.form_sympEquiv]
    exact h _ ((mem_hat_toQudit D).1 hu)

/-- The number of generators is the same over `GF(p)` and over `GF(q)` (Gottesman, p. 133:
"the same stabilizer still has `r` generators and `p ^ r` elements"). -/
theorem rank_toQudit (S : FieldStabCode p F ι) : (S.toQudit D).rank = S.rank := by
  rw [QuditStabCode.rank, hat_toQudit, LinearEquiv.finrank_map_eq, rank]

/-- As a `GF(p)` code on `m n` qudits, a `GF(q)` stabilizer with `r` generators encodes
`m n - r` qudits of dimension `p` (Gottesman, p. 133). -/
theorem numLogical_toQudit (S : FieldStabCode p F ι) :
    (S.toQudit D).numLogical = Fintype.card ι * Fintype.card κ - S.rank := by
  rw [QuditStabCode.numLogical, rank_toQudit, Fintype.card_prod]

theorem finrank_eq_card (D : TraceDualBasis (ZMod p) F κ) :
    finrank (ZMod p) F = Fintype.card κ :=
  finrank_eq_card_basis D.prim

theorem card_index_ne_zero (D : TraceDualBasis (ZMod p) F κ) : Fintype.card κ ≠ 0 := by
  have := D.prim.index_nonempty
  exact Fintype.card_ne_zero

variable [DecidableEq F]

/-- **`d_q ≤ d_p`** (Gottesman, p. 133): the distance of the prime-qudit code is at least the
distance of the `GF(q)` code, since splitting a register does not decrease weights. -/
theorem distance_le_distance_toQudit (S : FieldStabCode p F ι) :
    S.distance ≤ (S.toQudit D).distance := by
  refine iInf_le_iInf_of_equiv (A := {v | v ∈ Symp.traceDual p S.hat ∧ v ∉ S.hat})
    (B := {v | v ∈ Symp.dual (S.toQudit D).hat ∧ v ∉ (S.toQudit D).hat})
    D.sympEquiv.toEquiv (fun v => ?_) _ _ fun v => D.weight_le_weight_sympEquiv v
  simp only [Set.mem_ofPred_eq, LinearEquiv.coe_toEquiv, mem_dual_hat_toQudit, mem_hat_toQudit,
    LinearEquiv.symm_apply_apply]

/-- **`d_p ≤ m d_q`** (Gottesman, p. 133: the `GF(p)` weight "could also be as high as `m` times
the `GF(q)` weight"). -/
theorem distance_toQudit_le (S : FieldStabCode p F ι) :
    (S.toQudit D).distance ≤ Fintype.card κ * S.distance := by
  refine iInf_le_mul_iInf_of_equiv (A := {v | v ∈ Symp.traceDual p S.hat ∧ v ∉ S.hat})
    (B := {v | v ∈ Symp.dual (S.toQudit D).hat ∧ v ∉ (S.toQudit D).hat})
    D.sympEquiv.toEquiv (fun v => ?_) _ _ (card_index_ne_zero D) fun v => D.weight_sympEquiv_le v
  simp only [Set.mem_ofPred_eq, LinearEquiv.coe_toEquiv, mem_dual_hat_toQudit, mem_hat_toQudit,
    LinearEquiv.symm_apply_apply]

/-- A `GF(q)` code of distance at least `d` is a `GF(p)` code of distance at least `d`. -/
theorem DistGE.toQudit {S : FieldStabCode p F ι} {d : ℕ} (h : S.DistGE d) :
    (S.toQudit D).DistGE d :=
  QuditStabCode.le_distance_iff.1 ((le_distance_iff.2 h).trans
    (distance_le_distance_toQudit D S))

section Hilbert

variable [Fintype F] [DecidableEq ι]

/-- **The same code space** (Gottesman, p. 133: "it is, after all, the same code"): relabelling
the basis state `|γ⟩` of the registers by the coordinates of `γ` in the basis `prim`, the code
space of the `GF(q)` stabilizer is the code space of the prime-qudit stabilizer. -/
theorem mem_codeSpace_toQudit {S : FieldStabCode p F ι} {ψ : (ι → F) → ℂ} :
    ψ ∘ (TraceDualBasis.coord D.prim).symm ∈ (S.toQudit D).codeSpace ↔ ψ ∈ S.codeSpace := by
  rw [QuditStabCode.mem_codeSpace, mem_codeSpace]
  constructor
  · intro h P hP
    have h1 := h (D.toQudit P) ((mem_toQudit D).2 (by rwa [MulEquiv.symm_apply_apply]))
    rw [TraceDualBasis.toMatrix_toQudit_mulVec] at h1
    funext s
    have := congrFun h1 (TraceDualBasis.coord D.prim s)
    simpa using this
  · intro h Q hQ
    rw [← MulEquiv.apply_symm_apply D.toQudit Q, TraceDualBasis.toMatrix_toQudit_mulVec,
      h _ ((mem_toQudit D).1 hQ)]

/-- The dimension of the code space is the same (`p ^ (m n - r)`, Gottesman, p. 133). -/
theorem finrank_codeSpace_toQudit (S : FieldStabCode p F ι) :
    finrank ℂ (S.toQudit D).codeSpace = finrank ℂ S.codeSpace := by
  have h := finrank_eq_card D
  rw [QuditStabCode.finrank_codeSpace, (finrank_codeSpace S).2, numLogical_toQudit, h,
    mul_comm]

end Hilbert

end FieldStabCode

namespace QuditStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ)

/-- **A `GF(p)` stabilizer on `m n` qudits is a `GF(q)` stabilizer on `n` registers**
(Gottesman, p. 132: "using the same isomorphism, we can interpret a `GF(p)` stabilizer on `m n`
qudits as a `GF(p ^ m)` stabilizer on `n` qudits"). -/
noncomputable def toField (T : QuditStabCode p (ι × κ)) : FieldStabCode p F ι where
  toSubgroup :=
    T.toSubgroup.comap (D.toQudit : FieldPauli p F ι ≃* QuditPauli p (ι × κ)).toMonoidHom
  trivial_scalar a ha := by
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, TraceDualBasis.toQudit_scalar] at ha
    exact T.trivial_scalar a ha

end QuditStabCode

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ)

/-- **`GF(q)` stabilizers on `n` registers are `GF(p)` stabilizers on `m n` qudits**: the
dual-basis isomorphism induces a bijection (Gottesman, p. 132). -/
noncomputable def equivQudit : FieldStabCode p F ι ≃ QuditStabCode p (ι × κ) where
  toFun S := S.toQudit D
  invFun T := T.toField D
  left_inv S := by
    ext P
    change D.toQudit P ∈ S.toQudit D ↔ P ∈ S
    rw [mem_toQudit, MulEquiv.symm_apply_apply]
  right_inv T := by
    ext Q
    rw [mem_toQudit]
    change D.toQudit (D.toQudit.symm Q) ∈ T ↔ Q ∈ T
    rw [MulEquiv.apply_symm_apply]

end FieldStabCode

/-! ### `GF(2 ^ m)` stabilizers as qubit stabilizers -/

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (D : TraceDualBasis (ZMod 2) F κ)

/-- **A `GF(2 ^ m)` stabilizer is a qubit stabilizer on `m n` qubits** (Gottesman, p. 132, for
even `q`, with the phase `η = i` of eq. (8.32)). -/
noncomputable def toQubit (S : EvenFieldStabCode F ι) : StabCode (ι × κ) where
  toSubgroup := S.toSubgroup.map (D.toQubit : EvenFieldPauli F ι ≃* Pauli (ι × κ)).toMonoidHom
  neg_one_notMem' h := by
    rw [Subgroup.mem_map_equiv, GenPauli.neg_one_eq_scalar,
      TraceDualBasis.toQubit_symm_scalar] at h
    exact absurd (S.trivial_scalar 2 h) (by decide)

theorem mem_toQubit {S : EvenFieldStabCode F ι} {Q : Pauli (ι × κ)} :
    Q ∈ S.toQubit D ↔ D.toQubit.symm Q ∈ S :=
  Subgroup.mem_map_equiv

theorem mem_hat_toQubit {S : EvenFieldStabCode F ι} {v : Symp (ι × κ) F2} :
    v ∈ (S.toQubit D).hat ↔ D.sympEquiv.symm v ∈ S.hat := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨D.toQubit.symm Q, (mem_toQubit D).1 hQ, ?_⟩
    rw [LinearEquiv.eq_symm_apply, ← TraceDualBasis.toSymp_toQubit, MulEquiv.apply_symm_apply]
  · rintro ⟨P, hP, hPv⟩
    refine ⟨D.toQubit P, (mem_toQubit D).2 (by rwa [MulEquiv.symm_apply_apply]), ?_⟩
    rw [TraceDualBasis.toSymp_toQubit, hPv, LinearEquiv.apply_symm_apply]

theorem mem_dual_hat_toQubit {S : EvenFieldStabCode F ι} {v : Symp (ι × κ) F2} :
    v ∈ Symp.dual (S.toQubit D).hat ↔ D.sympEquiv.symm v ∈ Symp.traceDual 2 S.hat := by
  rw [Symp.mem_dual, Symp.mem_traceDual]
  constructor
  · intro h w hw
    have := h (D.sympEquiv w) ((mem_hat_toQubit D).2 (by rwa [LinearEquiv.symm_apply_apply]))
    rwa [← LinearEquiv.apply_symm_apply D.sympEquiv v, TraceDualBasis.form_sympEquiv] at this
  · intro h u hu
    rw [← LinearEquiv.apply_symm_apply D.sympEquiv u, ← LinearEquiv.apply_symm_apply D.sympEquiv v,
      TraceDualBasis.form_sympEquiv]
    exact h _ ((mem_hat_toQubit D).1 hu)

/-- The number of generators is the same over `GF(2)` and over `GF(2 ^ m)`. -/
theorem rank_toQubit (S : EvenFieldStabCode F ι) : (S.toQubit D).rank = S.rank := by
  have : (S.toQubit D).hat =
      S.hat.map (D.sympEquiv (ι := ι) : Symp ι F →ₗ[ZMod 2] Symp (ι × κ) (ZMod 2)) := by
    ext v
    rw [mem_hat_toQubit, Submodule.mem_map_equiv]
  rw [StabCode.rank, this, LinearEquiv.finrank_map_eq, rank]

variable [DecidableEq F]

/-- **`d_q ≤ d_2`** for `q = 2 ^ m`. -/
theorem distance_le_distance_toQubit (S : EvenFieldStabCode F ι) :
    S.distance ≤ (S.toQubit D).distance := by
  refine iInf_le_iInf_of_equiv (A := {v | v ∈ Symp.traceDual 2 S.hat ∧ v ∉ S.hat})
    (B := {v | v ∈ Symp.dual (S.toQubit D).hat ∧ v ∉ (S.toQubit D).hat})
    D.sympEquiv.toEquiv (fun v => ?_) _ _ fun v => D.weight_le_weight_sympEquiv v
  simp only [Set.mem_ofPred_eq, LinearEquiv.coe_toEquiv, mem_dual_hat_toQubit, mem_hat_toQubit,
    LinearEquiv.symm_apply_apply]

/-- **`d_2 ≤ m d_q`** for `q = 2 ^ m`. -/
theorem distance_toQubit_le (S : EvenFieldStabCode F ι) :
    (S.toQubit D).distance ≤ Fintype.card κ * S.distance := by
  have hm : Fintype.card κ ≠ 0 := by
    have := D.prim.index_nonempty
    exact Fintype.card_ne_zero
  refine iInf_le_mul_iInf_of_equiv (A := {v | v ∈ Symp.traceDual 2 S.hat ∧ v ∉ S.hat})
    (B := {v | v ∈ Symp.dual (S.toQubit D).hat ∧ v ∉ (S.toQubit D).hat})
    D.sympEquiv.toEquiv (fun v => ?_) _ _ hm fun v => D.weight_sympEquiv_le v
  simp only [Set.mem_ofPred_eq, LinearEquiv.coe_toEquiv, mem_dual_hat_toQubit, mem_hat_toQubit,
    LinearEquiv.symm_apply_apply]

end EvenFieldStabCode

/-! ### Additive codes over `GF(q²)` (Section 8.3) -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
  {L : Type*} [Field L] [Algebra F L] {ι : Type*} [Fintype ι]

/-- The additive code over `GF(q²)` of a `GF(q)` stabilizer: the encodings `x + α z` of its
symplectic vectors (Gottesman, Section 8.3: "we can map the `q`-dimensional qudit Pauli group
... to vectors over `GF(q²)`. This lets us interpret qudit stabilizer codes as `GF(q²)` additive
codes"). -/
noncomputable def additiveCode (α : L) (S : FieldStabCode p F ι) : AddSubgroup (ι → L) :=
  S.hat.toAddSubgroup.map (Symp.toExt (ι := ι) (F := F) α).toAddMonoidHom

theorem mem_additiveCode {α : L} {S : FieldStabCode p F ι} {a : ι → L} :
    a ∈ S.additiveCode α ↔ ∃ v ∈ S.hat, Symp.toExt α v = a :=
  Iff.rfl

variable [Fintype F]

/-- **The additive code is isotropic for the trace-alternating product** (Gottesman,
Section 8.3 with Theorem 8.3): `a * b = 0` for all `a, b` in the code. -/
theorem traceStar_eq_zero_of_mem_additiveCode {α : L} (hα : α ^ Fintype.card F ≠ α)
    {S : FieldStabCode p F ι} {a b : ι → L} (ha : a ∈ S.additiveCode α)
    (hb : b ∈ S.additiveCode α) : Symp.traceStar p F α a b = 0 := by
  obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
  obtain ⟨w, hw, rfl⟩ := mem_additiveCode.1 hb
  rw [Symp.traceStar_toExt hα]
  exact S.trace_form_eq_zero hv hw

/-- **Every `*`-isotropic additive code over `GF(q²)` is a qudit stabilizer code** (Gottesman,
Section 8.3, for odd `q`): if `GF(q²)` has dimension two over `GF(q)` and `α ^ q ≠ α`, then
every additive code `C` over `GF(q²)` with `a * b = 0` for `a, b ∈ C` is the additive code of a
`GF(q)` stabilizer. -/
theorem exists_additiveCode_eq (hp : Odd p) [FiniteDimensional F L] (hL : finrank F L = 2)
    {α : L} (hα : α ^ Fintype.card F ≠ α) (C : AddSubgroup (ι → L))
    (hC : ∀ a ∈ C, ∀ b ∈ C, Symp.traceStar p F α a b = 0) :
    ∃ S : FieldStabCode p F ι, S.additiveCode α = C := by
  let W : Submodule (ZMod p) (Symp ι F) :=
    AddSubgroup.toZModSubmodule p (C.comap (Symp.toExt (ι := ι) (F := F) α).toAddMonoidHom)
  have hmemW : ∀ v, v ∈ W ↔ Symp.toExt α v ∈ C := fun v => Iff.rfl
  have hW : W ≤ Symp.traceDual p W := by
    intro v hv w hw
    rw [← Symp.traceStar_toExt hα]
    exact hC _ ((hmemW w).1 hw) _ ((hmemW v).1 hv)
  refine ⟨ofIsotropic hp W hW, AddSubgroup.ext fun a => ?_⟩
  rw [mem_additiveCode, hat_ofIsotropic]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hmemW v).1 hv
  · intro ha
    obtain ⟨v, rfl⟩ := (Symp.toExt_bijective hL (Symp.notMem_range_of_pow_card_ne hα)).2 a
    exact ⟨v, (hmemW v).2 ha, rfl⟩

/-- **True stabilizers are the `GF(q)`-linear additive codes** (Gottesman, Definition 8.7 and
Section 8.3): a `GF(q)` stabilizer is true iff its additive code over `GF(q²)` is closed under
multiplication by the scalars of `GF(q)`. -/
theorem isTrue_iff_additiveCode {α : L} (hα : α ^ Fintype.card F ≠ α) (S : FieldStabCode p F ι) :
    S.IsTrue ↔ ∀ c : F, ∀ a ∈ S.additiveCode α, c • a ∈ S.additiveCode α := by
  constructor
  · intro hS c a ha
    obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
    exact mem_additiveCode.2 ⟨c • v, hS v hv c, (Symp.toExt α).map_smul c v⟩
  · intro h v hv c
    obtain ⟨w, hw, hwv⟩ := mem_additiveCode.1 (h c _ (mem_additiveCode.2 ⟨v, hv, rfl⟩))
    have hwv' : Symp.toExt α w = Symp.toExt α (c • v) := by
      rw [hwv]
      exact ((Symp.toExt α).map_smul c v).symm
    rwa [← Symp.toExt_injective (Symp.notMem_range_of_pow_card_ne hα) hwv']

end FieldStabCode

/-! ### The naive distance-two code over `GF(q)` (eqs. (8.59)-(8.62)) -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

/-- **Eq. (8.62)** (Gottesman, p. 134): `tr (δ γ α_i) = 0` for all `γ` exactly when `δ α_i = 0`,
by the nondegeneracy of the trace form. -/
theorem trace_mul_mul_eq_zero_iff [Finite F] (δ c : F) :
    (∀ γ : F, Algebra.trace (ZMod p) F (δ * γ * c) = 0) ↔ δ * c = 0 := by
  constructor
  · intro h
    refine (traceForm_nondegenerate (ZMod p) F).1 _ fun γ => ?_
    rw [Algebra.traceForm_apply, ← h γ]
    ring_nf
  · intro h γ
    rw [mul_right_comm, h, zero_mul, map_zero]

/-- The `GF(p)`-span of the symplectic vectors of `M₁ = ⊗ X^(a_i)` and `M₂ = ⊗ Z^(b_i)`
(Gottesman, eqs. (8.55), (8.56), read over `GF(q)`). -/
def naiveSubspace (a b : ι → F) : Submodule (ZMod p) (Symp ι F) :=
  Submodule.span (ZMod p) {Symp.mk a 0, Symp.mk 0 b}

omit [Fintype ι] in
theorem mem_naiveSubspace {a b : ι → F} {v : Symp ι F} :
    v ∈ naiveSubspace (p := p) a b ↔ ∃ s t : ZMod p, s • Symp.mk a 0 + t • Symp.mk 0 b = v :=
  Submodule.mem_span_pair

/-- `M₁` and `M₂` commute when `tr (∑ a_i b_i) = 0` (Gottesman, p. 134: "`M₁(1)` and `M₂(1)`
commute if `∑ tr (α_i β_i) = 0`"). -/
theorem naiveSubspace_le_traceDual {a b : ι → F}
    (hab : Algebra.trace (ZMod p) F (a ⬝ᵥ b) = 0) :
    naiveSubspace (p := p) a b ≤ Symp.traceDual p (naiveSubspace a b) := by
  intro v hv w hw
  obtain ⟨s, t, rfl⟩ := (mem_naiveSubspace (p := p)).1 hv
  obtain ⟨s', t', rfl⟩ := (mem_naiveSubspace (p := p)).1 hw
  have h1 : Symp.form (Symp.mk a 0) (Symp.mk (0 : ι → F) b) = -(a ⬝ᵥ b) := by
    simp [Symp.form_mk]
  have h2 : Symp.form (Symp.mk (0 : ι → F) b) (Symp.mk a 0) = a ⬝ᵥ b := by
    simp [Symp.form_mk, dotProduct_comm]
  simp only [map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
    Symp.form_self, h1, h2, smul_zero, add_zero, zero_add, map_neg, hab, neg_zero, smul_neg]

/-- **The naive distance-two code** over `GF(q)`, odd `q`: the stabilizer generated over `GF(p)`
by `M₁ = ⊗ X^(a_i)` and `M₂ = ⊗ Z^(b_i)` (Gottesman, eqs. (8.55), (8.56) and (8.59)). -/
noncomputable def naiveCode (hp : Odd p) (a b : ι → F)
    (hab : Algebra.trace (ZMod p) F (a ⬝ᵥ b) = 0) : FieldStabCode p F ι :=
  ofIsotropic hp (naiveSubspace a b) (naiveSubspace_le_traceDual hab)

/-- **The naive code does not have distance two** (Gottesman, eq. (8.59), p. 134: "for prime
power qudits, the above construction does not give a distance 2 code"): when `GF(q)` has
dimension at least two over `GF(p)`, there are at least two registers and all `b_j ≠ 0`, some
`Z^δ` on a single register, with `tr (δ a_i) = 0`, is an undetectable error. -/
theorem not_distGE_two_naiveCode [Finite F] [DecidableEq F] (hp : Odd p)
    {a b : ι → F} (hab : Algebra.trace (ZMod p) F (a ⬝ᵥ b) = 0)
    (hm : 2 ≤ finrank (ZMod p) F) (hb : ∀ j, b j ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    ¬ (naiveCode hp a b hab).DistGE 2 := by
  classical
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  -- A nonzero `δ` with `tr (a_i δ) = 0`.
  let f : F →ₗ[ZMod p] ZMod p :=
    (Algebra.trace (ZMod p) F).comp (LinearMap.mulLeft (ZMod p) (a i))
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_self]
    omega
  obtain ⟨δ, hδ, hδ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hδ' : Algebra.trace (ZMod p) F (a i * δ) = 0 := hδ
  intro hd
  rw [distGE_iff_symp] at hd
  have hv := hd (Symp.mk 0 (Pi.single i δ)) ?_ ?_
  · rw [naiveCode, hat_ofIsotropic, mem_naiveSubspace] at hv
    obtain ⟨s, t, hst⟩ := hv
    have hzj := congrFun hst (Sum.inr j)
    simp only [Pi.add_apply, Pi.smul_apply, Symp.mk_inr, Pi.zero_apply, smul_zero, zero_add,
      Pi.single_eq_of_ne hji] at hzj
    have ht : t = 0 := by
      rcases smul_eq_zero.1 hzj with h | h
      · exact h
      · exact absurd h (hb j)
    have hzi := congrFun hst (Sum.inr i)
    simp only [Pi.add_apply, Pi.smul_apply, Symp.mk_inr, Pi.zero_apply, smul_zero, zero_add,
      Pi.single_eq_same, ht, zero_smul] at hzi
    exact hδ0 hzi.symm
  · rw [naiveCode, hat_ofIsotropic, Symp.mem_traceDual]
    intro w hw
    obtain ⟨s, t, rfl⟩ := (mem_naiveSubspace (p := p)).1 hw
    have h1 : Symp.form (Symp.mk a 0) (Symp.mk (0 : ι → F) (Pi.single i δ)) = -(a i * δ) := by
      simp [Symp.form_mk]
    have h2 : Symp.form (Symp.mk (0 : ι → F) b) (Symp.mk (0 : ι → F) (Pi.single i δ)) = 0 := by
      simp [Symp.form_mk]
    simp only [map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      h1, h2, smul_zero, add_zero, map_neg, hδ', neg_zero]
  · rw [Symp.weight, Symp.support_mk]
    refine lt_of_le_of_lt (Finset.card_le_card (t := {i}) fun k hk => ?_) (by simp)
    rw [Finset.mem_singleton]
    by_contra hki
    simp [hki] at hk

end FieldStabCode
