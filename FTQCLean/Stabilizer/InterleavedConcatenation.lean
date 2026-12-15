/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Concatenation

/-!
# Interleaved concatenation of CSS codes with several logical qubits

Yamasaki and Koashi concatenate quantum codes that encode many logical qubits per block. An
outer `[[n₁, k₁, d₁]]` code and an inner `[[n₂, k₂, d₂]]` code are combined as follows. Take
`k₂` copies of the outer code, giving `k₁ k₂` logical qubits on `n₁ k₂` qubits arranged in an
`n₁ × k₂` grid. Then encode each of the `n₁` rows, a register of `k₂` qubits, into one block of
the inner code. Every physical qubit of an outer block lands in a different inner block, so the
blocks are interleaved. The result is an `[[n₁ n₂, k₁ k₂, ≥ d₁ d₂]]` code, and iterating gives
`[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]`.

For CSS codes everything is linear algebra over `F₂`. The inner code comes with a *logical basis*
`b : B.LogicalBasis κ`: bit strings `lx k` and `lz k` (one pair for each logical qubit `k : κ`)
in `C_Z^⊥` and `C_X^⊥`, with `lx k ⬝ lz k' = δ_{k k'}`, and as many of them as the code has
logical qubits. The encoding of a row `y : κ → F₂` is `∑_k y_k lx k` for the `X` part and
`∑_k y_k lz k` for the `Z` part.

The construction is done in two steps. `CSSCode.concatRows A B b` encodes each row of an
arbitrary CSS code `A` on `ι₁ × κ` into a block of `B`; it is a CSS code with the logical qubits
of `A`. `CSSCode.copies A κ` places `|κ|` copies of a CSS code side by side, and
`CSSCode.interleave A B b = concatRows (A.copies κ) B b` is the interleaved concatenation.

When the inner code has one logical qubit (`κ = Unit`), `interleave` is the usual concatenation
of the outer code with the inner code (`StabCode.concat`): the outer code has one copy and each
of its qubits is encoded into one inner block.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Supplemental Information, Section "Concatenated code
constructed from a sequence of quantum Hamming codes" (eqs. `k_Q_l`, `n_Q_r_l_k_Q_l_1`,
`n_L`, `k_L`, and Theorem `general_rate`, first statement).

**Scope restriction (Yamasaki–Koashi, Theorem `general_rate`):** the construction is stated for
CSS codes, which is the case the source uses (quantum Hamming codes). The theorem is printed for
arbitrary stabilizer codes; this file does not treat non-CSS inner codes with several logical
qubits. Documented in `docs/paper-gaps/yamasaki_koashi_general_rate.tex`.

**Local fix (Yamasaki–Koashi, Theorem `general_rate`):** the source states that the concatenated
code has distance `d^L`. Concatenation only gives the lower bound `≥ d^L` (the source's own
phrase, "the distance of `Q^{(L)}` … is `3^L`", is used as a lower bound in its analysis); the
distance statements here are lower bounds. Documented in
`docs/paper-gaps/yamasaki_koashi_general_rate.tex`.

## Main definitions

* `CSSCode.LogicalBasis C κ`: dot-biorthogonal logical bit strings for the `|κ|` logical qubits;
  `CSSCode.LogicalBasis.ofPairing` builds one from the pairing `lz l ⬝ lx j = δ_{l j}`.
* `CSSCode.encode e`: the linear map `y ↦ (i, j) ↦ ∑_k y (i, k) e k j` encoding rows.
* `CSSCode.concatRows A B b`: rows of `A` encoded in blocks of `B`.
* `CSSCode.copies A κ`: `|κ|` copies of `A`, on `ι₁ × κ`.
* `CSSCode.interleave A B b`: Yamasaki–Koashi's interleaved concatenation.
* `CSSCode.LogicalBasis.interleave`: the induced logical basis, indexed by `μ × κ`.
* `CSSCode.ConcatData`, `CSSCode.ConcatData.iterate`: a CSS code with a logical basis, and the
  iterated interleaved concatenation of a sequence of such codes (YK's `Q^{(L)}`).

## Main statements

* `CSSCode.numLogical_interleave`: `k = k₁ k₂`.
* `CSSCode.distGE_interleave`: distance at least `d₁ d₂`.
* `CSSCode.ConcatData.card_iterate`, `CSSCode.ConcatData.numLogical_iterate`,
  `CSSCode.ConcatData.distGE_iterate`: the iterated code is `[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]`
  (Yamasaki–Koashi, Theorem `general_rate`, first statement, for CSS codes).
-/

open Finset Matrix Module

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-! ### Logical bases -/

/-- A logical basis of a CSS code `C` for the logical qubits `κ`: for each `k : κ`, the bit
string `lx k` of the logical `X̄_k = X^{lx k}` and the bit string `lz k` of the logical
`Z̄_k = Z^{lz k}`, with `lx k ⬝ lz k' = δ_{k k'}`, one pair for each logical qubit
(Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `kth_logical` and `generator_matrix`). -/
structure LogicalBasis (C : CSSCode ι) (κ : Type*) [Fintype κ] where
  /-- The bit string of the logical `X` operator of the logical qubit `k`. -/
  lx : κ → ι → F2
  /-- The bit string of the logical `Z` operator of the logical qubit `k`. -/
  lz : κ → ι → F2
  /-- Logical `X` operators commute with the `Z` stabilizers. -/
  lx_mem : ∀ k, lx k ∈ C.C_Z.dual
  /-- Logical `Z` operators commute with the `X` stabilizers. -/
  lz_mem : ∀ k, lz k ∈ C.C_X.dual
  /-- `X̄_k` and `Z̄_k` anticommute. -/
  dotProduct_self : ∀ k, lx k ⬝ᵥ lz k = 1
  /-- `X̄_k` and `Z̄_{k'}` commute for `k ≠ k'`. -/
  dotProduct_of_ne : ∀ k k', k ≠ k' → lx k ⬝ᵥ lz k' = 0
  /-- There is one pair for each logical qubit. -/
  card_eq : Fintype.card κ = C.toStabCode.numLogical

namespace LogicalBasis

variable {C : CSSCode ι} {κ : Type*} [Fintype κ] (b : C.LogicalBasis κ)

/-- The logical basis of the dual code `C.dual` (the code after transversal Hadamard): the roles
of `lx` and `lz` are exchanged. -/
def dual : C.dual.LogicalBasis κ where
  lx := b.lz
  lz := b.lx
  lx_mem := b.lz_mem
  lz_mem := b.lx_mem
  dotProduct_self k := by rw [dotProduct_comm]; exact b.dotProduct_self k
  dotProduct_of_ne k k' h := by rw [dotProduct_comm]; exact b.dotProduct_of_ne k' k h.symm
  card_eq := by rw [numLogical_dual]; exact b.card_eq

@[simp] theorem dual_lx : b.dual.lx = b.lz := rfl

@[simp] theorem dual_lz : b.dual.lz = b.lx := rfl

/-- The pairing of a logical basis as a Kronecker delta: `lz l ⬝ lx j = δ_{l j}`, the form
`Q_x Q_zᵀ = 1` of arXiv:2601.20927, App. `app:basics/phantom_css`. -/
theorem lz_dotProduct_lx [DecidableEq κ] (l j : κ) :
    b.lz l ⬝ᵥ b.lx j = if l = j then 1 else 0 := by
  rw [dotProduct_comm]
  split_ifs with h
  · exact h ▸ b.dotProduct_self l
  · exact b.dotProduct_of_ne j l (Ne.symm h)

/-- A logical basis from bit strings `lx k ∈ C_Z^⊥`, `lz k ∈ C_X^⊥` with
`lz l ⬝ lx j = δ_{l j}`, one pair for each logical qubit (arXiv:2601.20927,
App. `app:basics/phantom_css`, `Q_x Q_zᵀ = 1`). -/
def ofPairing [DecidableEq κ] (lx lz : κ → ι → F2) (lx_mem : ∀ k, lx k ∈ C.C_Z.dual)
    (lz_mem : ∀ k, lz k ∈ C.C_X.dual) (pairing : ∀ l j, lz l ⬝ᵥ lx j = if l = j then 1 else 0)
    (card_eq : Fintype.card κ = C.toStabCode.numLogical) : C.LogicalBasis κ where
  lx := lx
  lz := lz
  lx_mem := lx_mem
  lz_mem := lz_mem
  dotProduct_self k := by rw [dotProduct_comm, pairing, ite_eq_left rfl]
  dotProduct_of_ne k k' h := by rw [dotProduct_comm, pairing, ite_eq_right (Ne.symm h)]
  card_eq := card_eq

section ofPairing

variable [DecidableEq κ] {lx lz : κ → ι → F2} {hx : ∀ k, lx k ∈ C.C_Z.dual}
  {hz : ∀ k, lz k ∈ C.C_X.dual} {hp : ∀ l j, lz l ⬝ᵥ lx j = if l = j then 1 else 0}
  {hc : Fintype.card κ = C.toStabCode.numLogical}

@[simp] theorem ofPairing_lx : (ofPairing lx lz hx hz hp hc).lx = lx := rfl

@[simp] theorem ofPairing_lz : (ofPairing lx lz hx hz hp hc).lz = lz := rfl

end ofPairing

/-- The coefficient of `lx k` in a combination of the `lx` is read off by `lz k`. -/
theorem sum_smul_dotProduct (c : κ → F2) (k : κ) :
    (∑ k', c k' • b.lx k') ⬝ᵥ b.lz k = c k := by
  classical
  rw [sum_dotProduct, Finset.sum_eq_single k]
  · rw [smul_dotProduct, b.dotProduct_self, smul_eq_mul, mul_one]
  · intro k' _ hk
    rw [smul_dotProduct, b.dotProduct_of_ne k' k hk, smul_zero]
  · simp

theorem dotProduct_lz_eq_zero {x : ι → F2} (hx : x ∈ C.C_X) (k : κ) : x ⬝ᵥ b.lz k = 0 :=
  LinearCode.mem_dual.1 (b.lz_mem k) x hx

theorem dotProduct_lx_eq_zero {z : ι → F2} (hz : z ∈ C.C_Z) (k : κ) : z ⬝ᵥ b.lx k = 0 :=
  LinearCode.mem_dual.1 (b.lx_mem k) z hz

/-- A combination of the `lx` that is an `X` stabilizer is trivial. -/
theorem eq_zero_of_sum_smul_mem {c : κ → F2} (h : ∑ k, c k • b.lx k ∈ C.C_X) : c = 0 := by
  funext k
  rw [← b.sum_smul_dotProduct c k, b.dotProduct_lz_eq_zero h, Pi.zero_apply]

theorem linearIndependent_lx : LinearIndependent F2 b.lx :=
  Fintype.linearIndependent_iff.2 fun _ hc =>
    congrFun (b.eq_zero_of_sum_smul_mem (hc ▸ C.C_X.zero_mem))

/-- The `X` stabilizers and the logical `X` operators span the `X` part of the normalizer:
`C_X + span (lx) = C_Z^⊥`. -/
theorem sup_span_eq : C.C_X ⊔ Submodule.span F2 (Set.range b.lx) = C.C_Z.dual := by
  have hle : C.C_X ⊔ Submodule.span F2 (Set.range b.lx) ≤ C.C_Z.dual :=
    sup_le C.orth (Submodule.span_le.2 (Set.range_subset_iff.2 b.lx_mem))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinf : C.C_X ⊓ Submodule.span F2 (Set.range b.lx) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨hvX, hvS⟩ := Submodule.mem_inf.1 hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hvS
    rw [b.eq_zero_of_sum_smul_mem hvX]
    simp
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 (Set.range b.lx))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card b.linearIndependent_lx] at h1
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have h3 := C.numLogical_toStabCode_add
  have h4 := b.card_eq
  omega

/-- An element of `C_Z^⊥` orthogonal to every `lz` is an `X` stabilizer. -/
theorem mem_C_X_of_forall {v : ι → F2} (hv : v ∈ C.C_Z.dual) (h : ∀ k, v ⬝ᵥ b.lz k = 0) :
    v ∈ C.C_X := by
  rw [← b.sup_span_eq] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hy
  have hc : c = 0 := by
    funext k
    have := h k
    rwa [add_dotProduct, b.dotProduct_lz_eq_zero hx, zero_add, b.sum_smul_dotProduct] at this
  subst hc
  simpa using hx

/-- An element of `C_X^⊥` orthogonal to every `lx` is a `Z` stabilizer. -/
theorem mem_C_Z_of_forall {v : ι → F2} (hv : v ∈ C.C_X.dual) (h : ∀ k, b.lx k ⬝ᵥ v = 0) :
    v ∈ C.C_Z :=
  b.dual.mem_C_X_of_forall hv fun k => by rw [dual_lz, dotProduct_comm]; exact h k

/-- Every element of `C_Z^⊥` is an `X` stabilizer plus its logical part
`∑_k (v ⬝ lz k) lx k`. -/
theorem sub_sum_mem {v : ι → F2} (hv : v ∈ C.C_Z.dual) :
    v - ∑ k, (v ⬝ᵥ b.lz k) • b.lx k ∈ C.C_X := by
  refine b.mem_C_X_of_forall
    (sub_mem hv (sum_mem fun k _ => Submodule.smul_mem _ _ (b.lx_mem k))) fun k => ?_
  rw [sub_dotProduct, b.sum_smul_dotProduct, sub_self]

end LogicalBasis

/-! ### Rows, columns and the encoding map -/

section Rows

variable {ι₁ ι₂ κ : Type*}

/-- The row `i` of a vector on `ι₁ × ι₂`: its restriction to the block `{i} × ι₂`. -/
def row (x : ι₁ × ι₂ → F2) (i : ι₁) : ι₂ → F2 := fun j => x (i, j)

@[simp] theorem row_apply (x : ι₁ × ι₂ → F2) (i : ι₁) (j : ι₂) : row x i j = x (i, j) := rfl

@[simp] theorem row_add (x y : ι₁ × ι₂ → F2) (i : ι₁) : row (x + y) i = row x i + row y i := rfl

@[simp] theorem row_sub (x y : ι₁ × ι₂ → F2) (i : ι₁) : row (x - y) i = row x i - row y i := rfl

@[simp] theorem row_zero (i : ι₁) : row (0 : ι₁ × ι₂ → F2) i = 0 := rfl

variable [Fintype ι₁] [Fintype ι₂] [Fintype κ]

theorem dotProduct_eq_sum_row (x z : ι₁ × ι₂ → F2) :
    x ⬝ᵥ z = ∑ i, row x i ⬝ᵥ row z i := by
  simp only [dotProduct, Fintype.sum_prod_type, row]

theorem hammingNorm_eq_sum_row (x : ι₁ × ι₂ → F2) :
    hammingNorm x = ∑ i, hammingNorm (row x i) := by
  rw [hammingNorm, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [hammingNorm, card_filter]
  rfl

/-- The code on `ι₁ × ι₂` whose every row lies in `D`. -/
def rowCode (ι₁ : Type*) (D : LinearCode F2 ι₂) : LinearCode F2 (ι₁ × ι₂) where
  carrier := {x | ∀ i, row x i ∈ D}
  add_mem' hx hy i := D.add_mem (hx i) (hy i)
  zero_mem' _ := D.zero_mem
  smul_mem' c _ hx i := D.smul_mem c (hx i)

omit [Fintype ι₁] [Fintype ι₂] in
@[simp] theorem mem_rowCode {D : LinearCode F2 ι₂} {x : ι₁ × ι₂ → F2} :
    x ∈ rowCode ι₁ D ↔ ∀ i, row x i ∈ D := Iff.rfl

/-- `rowCode ι₁ D` is isomorphic to `ι₁ → D`. -/
def rowCodeEquiv (D : LinearCode F2 ι₂) : rowCode ι₁ D ≃ₗ[F2] (ι₁ → D) where
  toFun x i := ⟨row x.val i, x.property i⟩
  invFun g := ⟨fun p => (g p.1).val p.2, fun i => (g i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι₂] in
theorem finrank_rowCode [Finite ι₂] (D : LinearCode F2 ι₂) :
    finrank F2 (rowCode ι₁ D) = Fintype.card ι₁ * finrank F2 D := by
  rw [(rowCodeEquiv D).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]

/-- The encoding of the rows of `y : ι₁ × κ → F₂` along the bit strings `e : κ → ι₂ → F₂`: the
row `i` becomes `∑_k y (i, k) e k` (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `k_Q_l` and
`n_Q_r_l_k_Q_l_1`). -/
def encode (e : κ → ι₂ → F2) : (ι₁ × κ → F2) →ₗ[F2] (ι₁ × ι₂ → F2) where
  toFun y p := ∑ k, y (p.1, k) * e k p.2
  map_add' y y' := by
    funext p
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c y := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

omit [Fintype ι₁] [Fintype ι₂] in
theorem row_encode (e : κ → ι₂ → F2) (y : ι₁ × κ → F2) (i : ι₁) :
    row (encode e y) i = ∑ k, y (i, k) • e k := by
  funext j
  simp [row, encode, Finset.sum_apply]

/-- The dot product of a vector with an encoded vector. -/
theorem dotProduct_encode (x : ι₁ × ι₂ → F2) (f : κ → ι₂ → F2) (w : ι₁ × κ → F2) :
    x ⬝ᵥ encode f w = ∑ p : ι₁ × κ, w p * (row x p.1 ⬝ᵥ f p.2) := by
  rw [dotProduct_eq_sum_row, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [row_encode, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

variable {B : CSSCode ι₂} (b : B.LogicalBasis κ)

omit [Fintype ι₁] in
theorem row_encode_dotProduct_lz (y : ι₁ × κ → F2) (i : ι₁) (k : κ) :
    row (encode b.lx y) i ⬝ᵥ b.lz k = y (i, k) := by
  rw [row_encode, b.sum_smul_dotProduct (fun k' => y (i, k'))]

/-- The encoding preserves the dot product: `encode lx y ⬝ encode lz w = y ⬝ w`. -/
theorem encode_dotProduct_encode (y w : ι₁ × κ → F2) :
    encode b.lx y ⬝ᵥ encode b.lz w = y ⬝ᵥ w := by
  rw [dotProduct_encode]
  simp_rw [row_encode_dotProduct_lz]
  exact sum_congr rfl fun p _ => mul_comm _ _

omit [Fintype ι₁] in
theorem encode_injective : Function.Injective (encode (ι₁ := ι₁) b.lx) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  funext p
  rw [← row_encode_dotProduct_lz b y p.1 p.2, hy]
  simp

omit [Fintype ι₁] in
/-- An encoded vector whose rows are `X` stabilizers is zero. -/
theorem encode_eq_zero_of_mem_rowCode {y : ι₁ × κ → F2} (h : encode b.lx y ∈ rowCode ι₁ B.C_X) :
    y = 0 := by
  funext p
  rw [← row_encode_dotProduct_lz b y p.1 p.2, b.dotProduct_lz_eq_zero (h p.1)]
  rfl

end Rows

/-! ### Encoding the rows of a CSS code into blocks -/

section ConcatRows

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]

private theorem dotProduct_eq_zero_concatRows (A : CSSCode (ι₁ × κ)) {B : CSSCode ι₂}
    (b : B.LogicalBasis κ) {x z : ι₁ × ι₂ → F2}
    (hx : x ∈ rowCode ι₁ B.C_X ⊔ A.C_X.map (encode b.lx))
    (hz : z ∈ rowCode ι₁ B.C_Z ⊔ A.C_Z.map (encode b.lz)) : x ⬝ᵥ z = 0 := by
  obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨s, hs, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  have h1 : r ⬝ᵥ s = 0 := by
    rw [dotProduct_eq_sum_row]
    exact sum_eq_zero fun i _ => B.dotProduct_eq_zero (hr i) (hs i)
  have h2 : r ⬝ᵥ encode b.lz w = 0 := by
    rw [dotProduct_encode]
    exact sum_eq_zero fun p _ => by rw [b.dotProduct_lz_eq_zero (hr p.1), mul_zero]
  have h3 : encode b.lx y ⬝ᵥ s = 0 := by
    rw [dotProduct_comm, dotProduct_encode]
    exact sum_eq_zero fun p _ => by rw [b.dotProduct_lx_eq_zero (hs p.1), mul_zero]
  have h4 : encode b.lx y ⬝ᵥ encode b.lz w = 0 := by
    rw [encode_dotProduct_encode]
    exact A.dotProduct_eq_zero hy hw
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, h3, h4, add_zero, add_zero]

/-- The CSS code obtained by encoding every row `{i} × κ` of a CSS code `A` on `ι₁ × κ` into a
block of the CSS code `B` along the logical basis `b`. Its `X` stabilizers are the `X`
stabilizers of `B` on every block plus the encoded `X` stabilizers of `A`, and likewise for `Z`
(Yamasaki–Koashi, arXiv:2207.08826v3, the recursive encoding of a level-`l` register into
`N_{r_l}` level-`(l-1)` registers). -/
def concatRows (A : CSSCode (ι₁ × κ)) (B : CSSCode ι₂) (b : B.LogicalBasis κ) :
    CSSCode (ι₁ × ι₂) where
  C_X := rowCode ι₁ B.C_X ⊔ A.C_X.map (encode b.lx)
  C_Z := rowCode ι₁ B.C_Z ⊔ A.C_Z.map (encode b.lz)
  orth x hx := LinearCode.mem_dual.2 fun z hz => by
    rw [dotProduct_comm]
    exact dotProduct_eq_zero_concatRows A b hx hz

variable (A : CSSCode (ι₁ × κ)) {B : CSSCode ι₂} (b : B.LogicalBasis κ)

theorem concatRows_C_X : (concatRows A B b).C_X = rowCode ι₁ B.C_X ⊔ A.C_X.map (encode b.lx) :=
  rfl

theorem concatRows_C_Z : (concatRows A B b).C_Z = rowCode ι₁ B.C_Z ⊔ A.C_Z.map (encode b.lz) :=
  rfl

/-- Exchanging `X` and `Z` commutes with encoding the rows. -/
theorem dual_concatRows : (concatRows A B b).dual = concatRows A.dual B.dual b.dual := rfl

theorem finrank_concatRows_C_X :
    finrank F2 (concatRows A B b).C_X = Fintype.card ι₁ * finrank F2 B.C_X + finrank F2 A.C_X := by
  have hinf : rowCode ι₁ B.C_X ⊓ A.C_X.map (encode b.lx) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨hv1, y, -, rfl⟩ := Submodule.mem_inf.1 hv
    rw [encode_eq_zero_of_mem_rowCode b hv1, map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rowCode ι₁ B.C_X) (A.C_X.map (encode b.lx))
  rw [hinf, finrank_bot, add_zero, finrank_rowCode,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (encode_injective b) A.C_X).symm]
    at h
  rw [concatRows_C_X, h]

theorem finrank_concatRows_C_Z :
    finrank F2 (concatRows A B b).C_Z = Fintype.card ι₁ * finrank F2 B.C_Z + finrank F2 A.C_Z :=
  finrank_concatRows_C_X A.dual b.dual

/-- Encoding the rows of `A` into blocks of `B` keeps the number of logical qubits of `A`. -/
theorem numLogical_concatRows :
    (concatRows A B b).toStabCode.numLogical = A.toStabCode.numLogical := by
  have h1 := (concatRows A B b).numLogical_toStabCode_add
  have h2 := B.numLogical_toStabCode_add
  have h3 := A.numLogical_toStabCode_add
  rw [finrank_concatRows_C_X, finrank_concatRows_C_Z, Fintype.card_prod] at h1
  rw [Fintype.card_prod, b.card_eq] at h3
  have h4 : Fintype.card ι₁ * Fintype.card ι₂ = Fintype.card ι₁ * B.toStabCode.numLogical +
      Fintype.card ι₁ * finrank F2 B.C_X + Fintype.card ι₁ * finrank F2 B.C_Z := by
    rw [← mul_add, ← mul_add, ← h2, add_assoc]
  zify at h1 h3 h4 ⊢
  linarith

/-- An encoded vector `encode lx y` with `y ∈ A.C_Z^⊥` commutes with the `Z` stabilizers. -/
theorem encode_mem_dual_C_Z {y : ι₁ × κ → F2} (hy : y ∈ A.C_Z.dual) :
    encode b.lx y ∈ (concatRows A B b).C_Z.dual := by
  refine LinearCode.mem_dual.2 fun z hz => ?_
  obtain ⟨s, hs, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  have h1 : s ⬝ᵥ encode b.lx y = 0 := by
    rw [dotProduct_encode]
    exact sum_eq_zero fun p _ => by rw [b.dotProduct_lx_eq_zero (hs p.1), mul_zero]
  have h2 : encode b.lz w ⬝ᵥ encode b.lx y = 0 := by
    rw [dotProduct_comm, encode_dotProduct_encode, dotProduct_comm]
    exact LinearCode.mem_dual.1 hy w hw
  rw [add_dotProduct, h1, h2, add_zero]

/-- The logical basis of `concatRows A B b` induced by a logical basis of `A`:
`X̄_m = X^{encode lx (a.lx m)}`, `Z̄_m = Z^{encode lz (a.lz m)}`. -/
def _root_.CSSCode.LogicalBasis.concatRows {A : CSSCode (ι₁ × κ)} {μ : Type*} [Fintype μ]
    (a : A.LogicalBasis μ) {B : CSSCode ι₂} (b : B.LogicalBasis κ) :
    (concatRows A B b).LogicalBasis μ where
  lx m := encode b.lx (a.lx m)
  lz m := encode b.lz (a.lz m)
  lx_mem m := encode_mem_dual_C_Z A b (a.lx_mem m)
  lz_mem m := encode_mem_dual_C_Z A.dual b.dual (a.lz_mem m)
  dotProduct_self m := by rw [encode_dotProduct_encode, a.dotProduct_self]
  dotProduct_of_ne m m' h := by rw [encode_dotProduct_encode, a.dotProduct_of_ne m m' h]
  card_eq := by rw [numLogical_concatRows, a.card_eq]

end ConcatRows

/-! ### Copies of a code -/

section Copies

variable {ι₁ κ : Type*} [Fintype ι₁] [Fintype κ]

/-- The column `k` of a vector on `ι₁ × κ`. -/
def col (y : ι₁ × κ → F2) (k : κ) : ι₁ → F2 := fun i => y (i, k)

omit [Fintype ι₁] [Fintype κ] in
@[simp] theorem col_apply (y : ι₁ × κ → F2) (k : κ) (i : ι₁) : col y k i = y (i, k) := rfl

theorem dotProduct_eq_sum_col (y w : ι₁ × κ → F2) :
    y ⬝ᵥ w = ∑ k, col y k ⬝ᵥ col w k := by
  simp only [dotProduct, Fintype.sum_prod_type_right, col]

/-- The code on `ι₁ × κ` whose every column lies in `D`. -/
def colCode (κ : Type*) (D : LinearCode F2 ι₁) : LinearCode F2 (ι₁ × κ) where
  carrier := {y | ∀ k, col y k ∈ D}
  add_mem' hx hy k := D.add_mem (hx k) (hy k)
  zero_mem' _ := D.zero_mem
  smul_mem' c _ hx k := D.smul_mem c (hx k)

omit [Fintype ι₁] [Fintype κ] in
@[simp] theorem mem_colCode {D : LinearCode F2 ι₁} {y : ι₁ × κ → F2} :
    y ∈ colCode κ D ↔ ∀ k, col y k ∈ D := Iff.rfl

/-- `colCode κ D` is isomorphic to `κ → D`. -/
def colCodeEquiv (D : LinearCode F2 ι₁) : colCode κ D ≃ₗ[F2] (κ → D) where
  toFun y k := ⟨col y.val k, y.property k⟩
  invFun g := ⟨fun p => (g p.2).val p.1, fun k => (g k).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι₁] in
theorem finrank_colCode [Finite ι₁] (D : LinearCode F2 ι₁) :
    finrank F2 (colCode κ D) = Fintype.card κ * finrank F2 D := by
  rw [(colCodeEquiv D).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]

/-- `|κ|` copies of the CSS code `A`, side by side on `ι₁ × κ`: the copy `k` lives on the column
`ι₁ × {k}`. -/
def copies (A : CSSCode ι₁) (κ : Type*) [Fintype κ] : CSSCode (ι₁ × κ) where
  C_X := colCode κ A.C_X
  C_Z := colCode κ A.C_Z
  orth y hy := LinearCode.mem_dual.2 fun w hw => by
    rw [dotProduct_eq_sum_col]
    exact sum_eq_zero fun k _ => A.dotProduct_eq_zero' (hy k) (hw k)

variable (A : CSSCode ι₁)

theorem dual_copies : (A.copies κ).dual = A.dual.copies κ := rfl

theorem numLogical_copies :
    (A.copies κ).toStabCode.numLogical = Fintype.card κ * A.toStabCode.numLogical := by
  have h1 := (A.copies κ).numLogical_toStabCode_add
  have h2 := A.numLogical_toStabCode_add
  change _ + finrank F2 (colCode κ A.C_X) + finrank F2 (colCode κ A.C_Z) = _ at h1
  rw [finrank_colCode, finrank_colCode, Fintype.card_prod] at h1
  have h3 : Fintype.card ι₁ * Fintype.card κ = Fintype.card κ * A.toStabCode.numLogical +
      Fintype.card κ * finrank F2 A.C_X + Fintype.card κ * finrank F2 A.C_Z := by
    rw [← mul_add, ← mul_add, ← h2, add_assoc, mul_comm]
  zify at h1 h3 ⊢
  linarith

variable [DecidableEq κ]

/-- The vector on `ι₁ × κ` equal to `v` on the column `k` and to zero elsewhere. -/
def place (k : κ) (v : ι₁ → F2) : ι₁ × κ → F2 := fun p => if p.2 = k then v p.1 else 0

omit [Fintype ι₁] [Fintype κ] in
theorem col_place (k k' : κ) (v : ι₁ → F2) : col (place k v) k' = if k' = k then v else 0 := by
  funext i
  by_cases h : k' = k <;> simp [col, place, h]

theorem dotProduct_place (y : ι₁ × κ → F2) (k : κ) (v : ι₁ → F2) :
    y ⬝ᵥ place k v = col y k ⬝ᵥ v := by
  rw [dotProduct_eq_sum_col, sum_eq_single k]
  · rw [col_place, ite_eq_left rfl]
  · intro k' _ hk
    rw [col_place, ite_eq_right hk, dotProduct_zero]
  · simp

omit [Fintype ι₁] [Fintype κ] in
theorem place_mem_colCode {D : LinearCode F2 ι₁} {k : κ} {v : ι₁ → F2} (hv : v ∈ D) :
    place k v ∈ colCode κ D := fun k' => by
  rw [col_place]
  split_ifs
  exacts [hv, D.zero_mem]

theorem place_mem_dual_colCode {D : LinearCode F2 ι₁} {k : κ} {v : ι₁ → F2} (hv : v ∈ D.dual) :
    place k v ∈ (colCode κ D).dual :=
  LinearCode.mem_dual.2 fun w hw => by
    rw [dotProduct_place]
    exact LinearCode.mem_dual.1 hv _ (hw k)

omit [DecidableEq κ] in
theorem col_mem_dual_of_mem_dual {D : LinearCode F2 ι₁} {y : ι₁ × κ → F2}
    (hy : y ∈ (colCode κ D).dual) (k : κ) : col y k ∈ D.dual :=
  LinearCode.mem_dual.2 fun v hv => by
    classical
    rw [dotProduct_comm, ← dotProduct_place, dotProduct_comm]
    exact LinearCode.mem_dual.1 hy _ (place_mem_colCode hv)

/-- The logical basis of `A.copies κ` induced by a logical basis of `A`: the logical qubit
`(m, k)` is the logical qubit `m` of the copy `k`. -/
def _root_.CSSCode.LogicalBasis.copies {A : CSSCode ι₁} {μ : Type*} [Fintype μ]
    (a : A.LogicalBasis μ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    (A.copies κ).LogicalBasis (μ × κ) where
  lx p := place p.2 (a.lx p.1)
  lz p := place p.2 (a.lz p.1)
  lx_mem p := place_mem_dual_colCode (a.lx_mem p.1)
  lz_mem p := place_mem_dual_colCode (a.lz_mem p.1)
  dotProduct_self p := by
    rw [dotProduct_place, col_place, ite_eq_left rfl, a.dotProduct_self]
  dotProduct_of_ne p p' h := by
    rw [dotProduct_place, col_place]
    split_ifs with hk
    · refine a.dotProduct_of_ne p.1 p'.1 fun hm => h ?_
      exact Prod.ext hm hk.symm
    · exact zero_dotProduct _
  card_eq := by rw [numLogical_copies, Fintype.card_prod, a.card_eq, mul_comm]

end Copies

/-! ### Interleaved concatenation -/

section Interleave

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- **The interleaved concatenation** of an outer CSS code `A` on `ι₁` with an inner CSS code `B`
on `ι₂` with logical basis `b` indexed by `κ`: `|κ|` copies of `A` are placed in the columns of
`ι₁ × κ`, and each row `{i} × κ` (a register of `|κ|` qubits) is encoded into one block of `B`.
The qubit `(i, j)` is the qubit `j` of the block `i`; every qubit of a copy of `A` is encoded in a
different block (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `k_Q_l` and `n_Q_r_l_k_Q_l_1`). -/
def interleave (A : CSSCode ι₁) (B : CSSCode ι₂) (b : B.LogicalBasis κ) : CSSCode (ι₁ × ι₂) :=
  concatRows (A.copies κ) B b

variable (A : CSSCode ι₁) {B : CSSCode ι₂} (b : B.LogicalBasis κ)

theorem dual_interleave : (interleave A B b).dual = interleave A.dual B.dual b.dual := rfl

/-- The interleaved concatenation of an `[[n₁, k₁]]` code with an `[[n₂, k₂]]` code encodes
`k₁ k₂` logical qubits (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_L` and Theorem
`general_rate`). -/
theorem numLogical_interleave :
    (interleave A B b).toStabCode.numLogical =
      A.toStabCode.numLogical * B.toStabCode.numLogical := by
  rw [interleave, numLogical_concatRows, numLogical_copies, b.card_eq, mul_comm]

/-- The `X`-distance of the interleaved concatenation is at least the product of the
`X`-distances (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first statement).
A logical `X` operator has a nontrivial logical component in some copy `k` of the outer code, on
at least `d₁` rows; on each such row it acts as a nontrivial logical operator of the inner code,
of weight at least `d₂`. -/
theorem xDistGE_interleave {d₁ d₂ : ℕ} (hA : A.XDistGE d₁) (hB : B.XDistGE d₂) :
    (interleave A B b).XDistGE (d₁ * d₂) := by
  classical
  intro x hx hw
  by_contra hxC
  -- every row of `x` lies in `B.C_Z^⊥`
  have hrow : ∀ i, row x i ∈ B.C_Z.dual := fun i => LinearCode.mem_dual.2 fun z hz => by
    set Z : ι₁ × ι₂ → F2 := fun p => if p.1 = i then z p.2 else 0
    have hZ : ∀ i', row Z i' = if i' = i then z else 0 := fun i' => by
      funext j
      by_cases h : i' = i <;> simp [Z, row, h]
    have hmem : Z ∈ (interleave A B b).C_Z := by
      refine Submodule.mem_sup_left fun i' => ?_
      rw [hZ]
      split_ifs
      exacts [hz, B.C_Z.zero_mem]
    have h0 := LinearCode.mem_dual.1 hx _ hmem
    rw [dotProduct_eq_sum_row, sum_eq_single i] at h0
    · rwa [hZ, ite_eq_left rfl] at h0
    · intro i' _ h
      rw [hZ, ite_eq_right h, zero_dotProduct]
    · simp
  -- the logical content of `x`
  set y : ι₁ × κ → F2 := fun p => row x p.1 ⬝ᵥ b.lz p.2 with hy_def
  have hy : y ∈ (A.copies κ).C_Z.dual := LinearCode.mem_dual.2 fun w hw => by
    have h0 := LinearCode.mem_dual.1 hx (encode b.lz w) (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
    rw [dotProduct_comm, dotProduct_encode] at h0
    rw [← h0]
    rfl
  have hyX : y ∉ (A.copies κ).C_X := by
    intro hyX
    refine hxC ?_
    have hdecomp : x = (x - encode b.lx y) + encode b.lx y := by abel
    rw [hdecomp]
    refine add_mem (Submodule.mem_sup_left fun i => ?_)
      (Submodule.mem_sup_right ⟨y, hyX, rfl⟩)
    rw [row_sub, row_encode]
    exact b.sub_sum_mem (hrow i)
  obtain ⟨k, hk⟩ : ∃ k, col y k ∉ A.C_X := by
    by_contra h
    exact hyX fun k => not_not.1 fun hk => h ⟨k, hk⟩
  have hcol : col y k ∈ A.C_Z.dual := col_mem_dual_of_mem_dual hy k
  have hwA : d₁ ≤ hammingNorm (col y k) := not_lt.1 fun h => hk (hA _ hcol h)
  -- on each row in the support of the column `k`, `x` is a nontrivial inner logical operator
  set T : Finset ι₁ := univ.filter fun i => col y k i ≠ 0
  have hT : ∀ i ∈ T, d₂ ≤ hammingNorm (row x i) := by
    intro i hi
    refine not_lt.1 fun h => ?_
    have hmem := hB _ (hrow i) h
    have : col y k i = 0 := b.dotProduct_lz_eq_zero hmem k
    exact (mem_filter.1 hi).2 this
  have hsum : T.card * d₂ ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_row]
    calc T.card * d₂ = ∑ _i ∈ T, d₂ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ T, hammingNorm (row x i) := sum_le_sum hT
      _ ≤ ∑ i, hammingNorm (row x i) := sum_le_sum_of_subset (subset_univ T)
  have hTcard : T.card = hammingNorm (col y k) := rfl
  rw [hTcard] at hsum
  have := (Nat.mul_le_mul_right d₂ hwA).trans hsum
  omega

theorem zDistGE_interleave {d₁ d₂ : ℕ} (hA : A.ZDistGE d₁) (hB : B.ZDistGE d₂) :
    (interleave A B b).ZDistGE (d₁ * d₂) :=
  xDistGE_interleave A.dual b.dual hA hB

/-- **Distance of the interleaved concatenation**: if the outer code has distance at least `d₁`
and the inner code has distance at least `d₂`, the interleaved concatenation has distance at
least `d₁ d₂` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first statement). -/
theorem distGE_interleave {d₁ d₂ : ℕ} (hA : A.toStabCode.DistGE d₁)
    (hB : B.toStabCode.DistGE d₂) : (interleave A B b).toStabCode.DistGE (d₁ * d₂) := by
  rw [distGE_toStabCode_iff] at hA hB ⊢
  exact ⟨xDistGE_interleave A b hA.1 hB.1, zDistGE_interleave A b hA.2 hB.2⟩

/-- The logical basis of the interleaved concatenation induced by logical bases `a` of the
outer code and `b` of the inner code: the logical qubit `(m, k)` is the logical qubit `m` of the
copy `k` of the outer code (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_Q_l`: the qubit
`k^{(l)} = (k - 1) K^{(l-1)} + k^{(l-1)}` is the logical qubit `k` of the block `k^{(l-1)}`). -/
def _root_.CSSCode.LogicalBasis.interleave {A : CSSCode ι₁} {μ : Type*} [Fintype μ]
    (a : A.LogicalBasis μ) {B : CSSCode ι₂} (b : B.LogicalBasis κ) [DecidableEq κ] :
    (interleave A B b).LogicalBasis (μ × κ) :=
  (a.copies κ).concatRows b

end Interleave

/-! ### Logical frames from logical bases -/

namespace LogicalBasis

variable {C : CSSCode ι} {κ : Type*} [Fintype κ] (b : C.LogicalBasis κ)

/-- The logical frame `X̄_k = X^{lx k}`, `Z̄_k = Z^{lz k}` of the stabilizer code of `C` given by
a logical basis (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `kth_logical`). -/
def toLogicalFrame : C.toStabCode.LogicalFrame κ where
  xbar k := Pauli.ofX (b.lx k)
  zbar k := Pauli.ofZ (b.lz k)
  isHermitian_xbar _ := Pauli.isHermitian_iff_phase.2 (by simp)
  isHermitian_zbar _ := Pauli.isHermitian_iff_phase.2 (by simp)
  xbar_mem k := ofX_mem_normalizer_toStabCode_iff.2 (b.lx_mem k)
  zbar_mem k := ofZ_mem_normalizer_toStabCode_iff.2 (b.lz_mem k)
  isSymplecticFamily :=
    { apply_x_x := fun k k' => by simp [GenPauli.toSymp_ofX]
      apply_z_z := fun k k' => by simp [GenPauli.toSymp_ofZ]
      apply_z_x_self := fun k => by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, dotProduct_comm (b.lz k),
          b.dotProduct_self]
      apply_z_x_of_ne := fun k k' h => by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, dotProduct_comm (b.lz k),
          b.dotProduct_of_ne k' k (Ne.symm h)] }
  card_eq := b.card_eq

@[simp] theorem toLogicalFrame_xbar (k : κ) : b.toLogicalFrame.xbar k = Pauli.ofX (b.lx k) := rfl

@[simp] theorem toLogicalFrame_zbar (k : κ) : b.toLogicalFrame.zbar k = Pauli.ofZ (b.lz k) := rfl

end LogicalBasis

/-! ### One logical qubit: the usual concatenation -/

section Unit

open Pauli

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {B : CSSCode ι₂} (b : B.LogicalBasis Unit)

omit [Fintype ι₁] [Fintype ι₂] in
theorem encode_unit_apply (e : Unit → ι₂ → F2) (y : ι₁ × Unit → F2) (p : ι₁ × ι₂) :
    encode e y p = y (p.1, ()) * e () p.2 := by
  simp [encode]

/-- The logical operator of a one-qubit Pauli operator `X^a Z^c` without phase is
`X^{a lx} Z^{c lz}` without phase. -/
private theorem toHom_mk (a c : F2) :
    b.toLogicalFrame.toHom ⟨fun _ => a, fun _ => c, 0⟩ = ⟨a • b.lx (), c • b.lz (), 0⟩ := by
  have hX : (⟨fun _ => 1, fun _ => 0, 0⟩ : Pauli Unit) = X () := by
    ext1 <;> rfl
  have hZ : (⟨fun _ => 0, fun _ => 1, 0⟩ : Pauli Unit) = Z () := by
    ext1 <;> rfl
  have hXZ : (⟨fun _ => 1, fun _ => 1, 0⟩ : Pauli Unit) = X () * Z () := by
    rw [← hX, ← hZ]
    ext1 <;> rfl
  rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) a with rfl | rfl <;>
  rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) c with rfl | rfl
  · change b.toLogicalFrame.toHom 1 = _
    rw [map_one]
    ext1 <;> simp
  · rw [hZ, StabCode.LogicalFrame.toHom_Z]
    ext1 <;> simp
  · rw [hX, StabCode.LogicalFrame.toHom_X]
    ext1 <;> simp
  · rw [hXZ, map_mul, StabCode.LogicalFrame.toHom_X, StabCode.LogicalFrame.toHom_Z]
    ext1 <;> simp

/-- The encoding of a Pauli operator on the outer qubits by the logical frame of a one-qubit
logical basis, in coordinates. -/
theorem encodeTop_toLogicalFrame (P : Pauli ι₁) :
    b.toLogicalFrame.encodeTop P =
      ⟨encode b.lx (fun q => P.x q.1), encode b.lz (fun q => P.z q.1), P.phase⟩ := by
  change scalar P.phase * blockProd (fun i => b.toLogicalFrame.toHom (site P i)) = _
  have h : ∀ i, b.toLogicalFrame.toHom (site P i) = ⟨P.x i • b.lx (), P.z i • b.lz (), 0⟩ :=
    fun i => toHom_mk b (P.x i) (P.z i)
  simp only [h]
  ext1
  · funext p; simp [encode_unit_apply]
  · funext p; simp [encode_unit_apply]
  · simp

private theorem encode_lz_dotProduct_eq_zero {w : ι₁ × Unit → F2} {r : ι₁ × ι₂ → F2}
    (hr : r ∈ rowCode ι₁ B.C_X) : encode b.lz w ⬝ᵥ r = 0 := by
  rw [dotProduct_comm, dotProduct_encode]
  exact sum_eq_zero fun p _ => by rw [b.dotProduct_lz_eq_zero (hr p.1), mul_zero]

/-- **The interleaved concatenation with a one-qubit inner code is the usual concatenation**:
for an inner CSS code with one logical qubit, `interleave A B b` (on `ι₁ × ι₂`) has the same
stabilizer as the concatenation `StabCode.concat` of the outer stabilizer with the inner
stabilizer along the logical frame `X̄ = X^{lx}`, `Z̄ = Z^{lz}` (Gottesman, Section 9.1,
Definition 9.1; the case `K_{r_l} = 1` of Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_Q_l`). -/
theorem toStabCode_interleave_unit (A : CSSCode ι₁) :
    (A.interleave B b).toStabCode = A.toStabCode.concat B.toStabCode b.toLogicalFrame := by
  ext Q
  rw [StabCode.mem_concat_iff, mem_toStabCode]
  constructor
  · rintro ⟨hx, hz, hph⟩
    obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, hQx⟩ := Submodule.mem_sup.1 hx
    obtain ⟨s, hs, _, ⟨w, hw, rfl⟩, hQz⟩ := Submodule.mem_sup.1 hz
    refine ⟨⟨col y (), col w (), 0⟩, fun i => ⟨row r i, row s i, 0⟩, ⟨hy (), hw (), rfl⟩,
      fun i => ⟨hr i, hs i, rfl⟩, ?_⟩
    rw [encodeTop_toLogicalFrame]
    ext1
    · rw [← hQx, GenPauli.mul_x, add_comm]
      funext p
      simp [encode_unit_apply, row]
    · rw [← hQz, GenPauli.mul_z, add_comm]
      funext p
      simp [encode_unit_apply, row]
    · rw [GenPauli.mul_phase, hph, blockProd_phase]
      have hzx : (encode b.lz fun q => col w () q.1) ⬝ᵥ (blockProd fun i =>
          (⟨row r i, row s i, 0⟩ : Pauli ι₂)).x = 0 := by
        have hr' : (blockProd fun i => (⟨row r i, row s i, 0⟩ : Pauli ι₂)).x = r := rfl
        rw [hr']
        exact encode_lz_dotProduct_eq_zero b hr
      simp only [hzx]
      simp
  · rintro ⟨N, M, hN, hM, rfl⟩
    obtain ⟨hNx, hNz, hNph⟩ := hN
    rw [encodeTop_toLogicalFrame]
    have hrX : (blockProd M).x ∈ rowCode ι₁ B.C_X := fun i => (hM i).1
    have hrZ : (blockProd M).z ∈ rowCode ι₁ B.C_Z := fun i => (hM i).2.1
    refine ⟨add_mem (Submodule.mem_sup_right ⟨fun q => N.x q.1, fun _ => hNx, rfl⟩)
      (Submodule.mem_sup_left hrX), add_mem (Submodule.mem_sup_right
      ⟨fun q => N.z q.1, fun _ => hNz, rfl⟩) (Submodule.mem_sup_left hrZ), ?_⟩
    rw [GenPauli.mul_phase, blockProd_phase]
    simp only [hNph, fun i => (hM i).2.2, sum_const_zero, encode_lz_dotProduct_eq_zero b hrX]
    simp

end Unit

/-! ### Iterated interleaved concatenation -/

/-- The code on one qubit with no stabilizers: one logical qubit, the start of the iteration. -/
def unitCode : CSSCode Unit where
  C_X := ⊥
  C_Z := ⊥
  orth := bot_le

theorem numLogical_unitCode : unitCode.toStabCode.numLogical = 1 := by
  have h := unitCode.numLogical_toStabCode_add
  change _ + finrank F2 (⊥ : LinearCode F2 Unit) + finrank F2 (⊥ : LinearCode F2 Unit) = _ at h
  simpa using h

theorem distGE_unitCode : unitCode.toStabCode.DistGE 1 := by
  rw [distGE_toStabCode_iff]
  refine ⟨fun x _ hx => ?_, fun x _ hx => ?_⟩ <;>
  · rw [Nat.lt_one_iff, hammingNorm_eq_zero] at hx
    rw [hx]
    exact Submodule.zero_mem _

/-- The logical basis `X̄ = X`, `Z̄ = Z` of `unitCode`. -/
def unitBasis : unitCode.LogicalBasis Unit where
  lx _ := 1
  lz _ := 1
  lx_mem _ := LinearCode.mem_dual.2 fun x hx => by
    rw [(Submodule.mem_bot F2).1 hx, zero_dotProduct]
  lz_mem _ := LinearCode.mem_dual.2 fun x hx => by
    rw [(Submodule.mem_bot F2).1 hx, zero_dotProduct]
  dotProduct_self _ := by simp [dotProduct]
  dotProduct_of_ne k k' h := absurd (Subsingleton.elim k k') h
  card_eq := by rw [numLogical_unitCode, Fintype.card_unit]

/-- A CSS code on a finite type of qubits `Q`, with a logical basis indexed by a finite type `K`:
the data needed to use a code as the inner code of an interleaved concatenation. -/
structure ConcatData where
  /-- The qubits. -/
  Q : Type
  /-- The logical qubits. -/
  K : Type
  [instFintypeQ : Fintype Q]
  [instFintypeK : Fintype K]
  [instDecidableEqK : DecidableEq K]
  /-- The code. -/
  code : CSSCode Q
  /-- A logical basis of the code. -/
  basis : code.LogicalBasis K

attribute [instance] ConcatData.instFintypeQ ConcatData.instFintypeK ConcatData.instDecidableEqK

namespace ConcatData

/-- The trivial code on one qubit, with its logical basis. -/
def unit : ConcatData := ⟨Unit, Unit, unitCode, unitBasis⟩

/-- The interleaved concatenation of an outer code `A` with an inner code `B`, with the induced
logical basis. -/
def interleave (A B : ConcatData) : ConcatData where
  Q := A.Q × B.Q
  K := A.K × B.K
  code := A.code.interleave B.code B.basis
  basis := A.basis.interleave B.basis

/-- The iterated interleaved concatenation `Q^{(L)}` of a sequence of codes: the code of level
`l + 1` is `C l`, so that `Q^{(L+1)}` is `C L` interleaved over `Q^{(L)}`, and `Q^{(0)}` is a
single qubit (Yamasaki–Koashi, arXiv:2207.08826v3, the recursive construction of `Q^{(L)}`
for `l = L, L - 1, …, 1`, and eqs. `n_L`, `k_L`). -/
def iterate (C : ℕ → ConcatData) : ℕ → ConcatData
  | 0 => unit
  | L + 1 => (C L).interleave (iterate C L)

variable (C : ℕ → ConcatData)

/-- `Q^{(L)}` has `∏_{l=1}^{L} n_l` qubits, `n_{l+1}` being the length of `C l`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `n_L`). -/
theorem card_iterate (L : ℕ) :
    Fintype.card (iterate C L).Q = ∏ l ∈ range L, Fintype.card (C l).Q := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    exact Fintype.card_prod _ _

/-- `Q^{(L)}` encodes `∏_{l=1}^{L} k_l` logical qubits, `k_{l+1}` being the number of logical
qubits of `C l` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_L`). -/
theorem numLogical_iterate (L : ℕ) :
    (iterate C L).code.toStabCode.numLogical =
      ∏ l ∈ range L, (C l).code.toStabCode.numLogical := by
  induction L with
  | zero => exact numLogical_unitCode
  | succ L ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    exact numLogical_interleave _ _

/-- **`Q^{(L)}` has distance at least `∏_{l=1}^{L} d_l`** when the code `C l` of level `l + 1` has
distance at least `d l` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first
statement, for CSS codes). -/
theorem distGE_iterate {d : ℕ → ℕ} (hd : ∀ l, (C l).code.toStabCode.DistGE (d l))
    (L : ℕ) : (iterate C L).code.toStabCode.DistGE (∏ l ∈ range L, d l) := by
  induction L with
  | zero => exact distGE_unitCode
  | succ L ih =>
    rw [prod_range_succ, mul_comm]
    exact distGE_interleave _ _ (hd L) ih

end ConcatData

end CSSCode
