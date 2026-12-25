/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import FTQCLean.Stabilizer.ConvolutionalEncoding
import FTQCLean.Clifford.LogicalEncoder

/-!
# Quantum convolutional codes in full generality: the constant-distance bound, sparse
errors on the codes of Tables 9.2 and 9.3, and the cost of the Viterbi algorithm

**Definition 9.3 in full generality.** A qubit quantum convolutional code is a family of
`((n_i, 2^{k_i}))` codes `Q_i` with `n_i = n_{i-1} + r`, `k_i = k_{i-1} + s`
(`0 < s ≤ r ≤ t`), whose encoder for `Q_i` is the circuit `V_i (U_i ⋯ U_2) W`: `W` is an
arbitrary unitary on the first `n_1` qubits (inputs: `k_1` logical qubits and `n_1 - k_1`
ancillas in `|0⟩`), and `U_i`, `V_i` are arbitrary `t`-qubit unitaries — step-dependent, not
necessarily Clifford — acting on the last `t` qubits `n_i - t + 1, …, n_i`. The step `U_i` takes
as input the last `t - r` outputs of `U_{i-1}` (the *memory*), `s` new logical qubits and
`r - s` new ancillas in `|0⟩`; its first `r` outputs are never touched again by later `U_j`.
`Encoder` records exactly these data (`Encoder.W`, `Encoder.U`, `Encoder.V` with unitarity).

**The model.** The qubits of `Q_{j+1}` (the code after the `j` steps `U_2, …, U_{j+1}`) are the
sites `Site a r (t - r) j`: the first `a = n_1 - (t - r)` outputs of `W`, then the `j` emitted
blocks of `r` qubits (block `b` is the first `r` outputs of `U_{b+2}`, the qubits
`a + r b + 1, …, a + r b + r`), then the `t - r` memory qubits — in this order they are the
qubits `1, …, n_{j+1}` of the book. The encoded state is computed step by step
(`Encoder.state`): the state after `U_{j+2}` is `U_{j+2}` applied to the last emitted block of
the new site set and the memory, contracted with the previous state on the old memory and with
the new input `|x_{j+1}⟩ ⊗ |0⟩`. The codeword (`Encoder.codeword`) applies `V_{j+1}` to the last
block and the memory (for `Q_1` the encoder is `W` alone). The code `Encoder.code j` is the span
of the codewords: an `((n_{j+1}, 2^{k_{j+1}}))` code (`Encoder.card_site`,
`Encoder.finrank_code`), since the codewords of the basis states are orthonormal
(`Encoder.inner_codeword`).

**Proposition 9.3, derived from Definition 9.3.** Let `ℓ = ⌊2 (t - r) / s⌋ + 1`. For every
`j ≥ ℓ + 1` the code `Q_{j+1}` does not detect some operator supported on the first `ℓ` emitted
blocks (`r ℓ` consecutive qubits): its distance is at most `r ℓ`
(`Encoder.distance_code_le`). The proof is the bottleneck argument of the book, made sharp:
fix all logical inputs except the `s ℓ` logical qubits entering at the steps that emit these
blocks. Reading the erased blocks in a basis state `|β⟩` (`Encoder.projR`), the codewords become
`Σ_{m₁ m₂} W(·, m₁) h_x(m₁, m₂) G(·, m₂)`, where the memory before (`m₁`) and after (`m₂`) the
erased steps carries all dependence on the varying inputs (`Encoder.projR_mulVec_codeword`). So
the `2^{s ℓ}` states `|β⟩⟨β| |x̄⟩`, orthogonal when `E = |β⟩⟨β|` is detectable, lie in a space of
dimension at most `2^{2(t - r)}`; some `β` has `⟨x̄|E|x̄⟩ ≠ 0` because these projectors sum to
the identity. Hence `s ℓ ≤ 2 (t - r)`, a contradiction. Since `r ℓ < r ⌈(3t + r)/s⌉ = c`, this
gives the book's bound `d(Q_j) < c` for all `j ≥ ℓ + 2` (`Encoder.distance_code_lt`).

**Linear-size encoders** (Gottesman, Section 9.2.2, p. 150). For a stabilizer convolutional
code given by an encoder frame (`Convolutional.Frame`, a Clifford window `U` on `m + 1` blocks),
Procedure 6.5 gives a circuit `C` of at most `n (5n + 6)` gates for `U`, `n = (m + 1) |ι|`, and
the `N + 1` copies of `C` relabelled onto the windows `0, …, N` (`Frame.encCirc`) form a circuit
of `(N + 1) |C|` gates that acts on the Paulis of the first `W ≥ N + m + 1` blocks exactly as the
encoding circuit `Frame.enc N` (`Frame.exists_encCirc`): the encoder has size linear in the
number of blocks.

**Sparse errors** (Gottesman, p. 147). After Tables 9.2 and 9.3 the book claims: "if there is
only one error in each block of 5 (for the code of table 9.2) or 6 (for the code of table 9.3),
then the syndrome will uniquely identify the error since it uniquely identifies that part of the
error on each block". We read "one error in each block of `w`" in both possible ways: at most
one error in every window of `w` consecutive qubits (`OneErrorPerWindow`), or at most one error
in each of the aligned blocks of qubits `w h + 1, …, w h + w` (`OneErrorPerAlignedWindow`, implied
by the first reading, `OneErrorPerWindow.aligned`). The syndrome of a Pauli on the infinite chain
is the family of its commutation bits with all shifts of all generators (`infSyndrome`); two
Paulis have the same syndrome exactly when their product is a logical operator
(`infSyndrome_eq_iff`).

* **Table 9.3, sliding windows: true.** Two errors with at most one error in every window of
  `6` consecutive qubits and with the same syndrome are equal (`Table93.eq_of_infSyndrome_eq`).
  The proof looks at the first block where they differ: a nonzero Pauli which is a sum of two
  single-qubit errors and commutes with the halves `M_j[1]` reaching back into the previous
  block must consist of two nonzero single-qubit errors; then the next block of both errors is
  empty, so it also commutes with the halves `M_j[0]`, which no such Pauli does (checked by
  `decide`).
* **Table 9.3, aligned windows: false.** `Z` on qubits `5`, `7` and `Y`, `Z` on qubits `6`, `9`
  (one error in each of the blocks `1–6`, `7–12`) have the same syndrome and differ by a logical
  operator outside the stabilizer (`Table93.not_aligned_identifies`).
* **Table 9.2: false in both readings.** `Z` on qubits `4`, `10` and `X` on qubit `2`, `Z` on
  qubit `7` have at most one error in every window of `5` consecutive qubits (so also in each
  block of `5`), the same syndrome, and differ by a logical operator outside the stabilizer
  (`Table92.not_identifies`).

**The cost of the Viterbi algorithm** (Gottesman, p. 150: "a decoding algorithm running in
`O(n)` time"). `Viterbi.Trellis.tableW` and `Viterbi.Trellis.decodeW` run the memoised Viterbi
algorithm of `FTQCLean.Classical.Viterbi` while counting the candidate extensions it evaluates
(each one evaluation of the local constraint and one addition of costs). They compute exactly
the Viterbi tables and decoder (`tableW_fst`, `decodeW_fst`), and the count is
`n |A|^{m+1} + |A|^m` (`decodeW_snd`): linear in the number `n` of steps, for a fixed alphabet
`A` and memory `m`. For the quantum Viterbi decoder the alphabet is the `4^r` Paulis on a block
(`QConvCode.viterbiDecode_cost`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2.1, Definition 9.3 (p. 146), Figure 9.2, Tables 9.2 and 9.3 and the paragraph after
them (p. 147), Section 9.2.2, Algorithm 9.2 and the discussion before it, the remark on
linear-time encoders of non-stabilizer codes (p. 150), and Proposition 9.3 with its proof
(pp. 151–152).

## Main definitions

* `Convolutional.General.Encoder`: the data of Definition 9.3 (`W`, `U_i`, `V_i`, unitary).
* `Convolutional.General.Site`, `BSite`: the qubits of `Q_{j+1}`; `LIn`: the logical inputs.
* `Encoder.state`, `Encoder.codeword`, `Encoder.code`: the encoder and the codes `Q_{j+1}`.
* `Encoder.transfer`: the transfer amplitude from the memory after `W` to the memory after `j`
  steps.
* `Encoder.projR`: the projector on a basis state of the first `ℓ` emitted blocks.
* `Convolutional.Frame.winEmb`, `Convolutional.Frame.encCirc`: the circuit of the stabilizer
  encoder on `W` blocks.
* `Convolutional.infSyndrome`: the syndrome of a Pauli of the infinite chain.
* `Convolutional.OneErrorPerWindow`, `Convolutional.OneErrorPerAlignedWindow`: sparse errors.
* `Viterbi.Trellis.tableW`, `Viterbi.Trellis.decodeW`: the Viterbi algorithm with its count
  of evaluated candidates.

## Main statements

* `Encoder.inner_state`, `Encoder.inner_codeword`: the encoder is an isometry.
* `Encoder.card_site`, `Encoder.finrank_code`: `Q_{j+1}` is an `((n_1 + r j, 2^{k_1 + s j}))`
  code.
* `Encoder.state_eq_sum_transfer`, `Encoder.transfer_zeroExt`: the bottleneck factorization.
* `Encoder.not_distGE_code`: **Proposition 9.3 (sharp form)**: if `2 (t - r) < s ℓ`, the codes
  `Q_{j+1}`, `j ≥ ℓ + 1`, do not have distance `r ℓ + 1`.
* `Encoder.distance_code_le`, `Encoder.distance_code_lt`: `d(Q_j) ≤ r (⌊2(t - r)/s⌋ + 1)` and
  `d(Q_j) < r ⌈(3t + r)/s⌉` for `j ≥ ⌊2(t - r)/s⌋ + 3`.
* `Convolutional.Frame.toSymp_encCirc`, `Convolutional.Frame.exists_encCirc`: the stabilizer
  encoder is a circuit of `(N + 1) n (5n + 6)` gates.
* `Convolutional.infSyndrome_eq_iff`: equal syndromes iff the product is logical.
* `Convolutional.Table93.eq_of_infSyndrome_eq`: errors with one error per window of `6` are
  identified by the syndrome.
* `Convolutional.Table93.not_aligned_identifies`, `Convolutional.Table92.not_identifies`:
  the counterexamples.
* `Viterbi.Trellis.decodeW_fst`, `Viterbi.Trellis.decodeW_snd`, `Viterbi.Trellis.decodeW_snd_le`:
  the Viterbi decoder evaluates `n |A|^{m+1} + |A|^m ≤ (n + 1) |A|^{m+1}` candidates.

## Book errata

* Proposition 9.3 claims the bound for all `j`; it holds only for `j` large enough, since `Q_1`
  is the arbitrary block code produced by `W` (also recorded in
  `FTQCLean.Stabilizer.ConvolutionalEncoding`). With the erased region chosen as whole emitted
  blocks rather than the qubits `n_i + 1, …, n_{i'}`, the argument gives the sharper bound
  `r (⌊2(t - r)/s⌋ + 1)`, which is strictly smaller than `r ⌈(3t + r)/s⌉`, so the strict
  inequality `d < c` claimed by the book does hold for all large `j`.
* The claim after Tables 9.2 and 9.3 is false for the code of Table 9.2 in either reading of
  "one error in each block of 5" (`Table92.not_identifies`), and for the code of Table 9.3 when
  the blocks of 6 are aligned (`Table93.not_aligned_identifies`); it holds for Table 9.3 with
  one error in every window of 6 consecutive qubits.
-/

open Matrix Finset

noncomputable section

namespace Convolutional.General

/-! ### Registers -/

/-- The basis configurations of `n` qubits. -/
abbrev Qb (n : ℕ) : Type := Fin n → ZMod 2

/-- The sites of `j` emitted blocks of `r` qubits: block `j` is added last. -/
def BSite (r : ℕ) : ℕ → Type
  | 0 => Empty
  | j + 1 => BSite r j ⊕ Fin r

instance instFintypeBSite (r : ℕ) : (j : ℕ) → Fintype (BSite r j)
  | 0 => inferInstanceAs (Fintype Empty)
  | j + 1 => letI := instFintypeBSite r j; inferInstanceAs (Fintype (BSite r j ⊕ Fin r))

instance instDecidableEqBSite (r : ℕ) : (j : ℕ) → DecidableEq (BSite r j)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | j + 1 => letI := instDecidableEqBSite r j; inferInstanceAs (DecidableEq (BSite r j ⊕ Fin r))

theorem card_bSite (r : ℕ) : ∀ j, Fintype.card (BSite r j) = j * r
  | 0 => by
    rw [zero_mul]; have : IsEmpty (BSite r 0) := inferInstanceAs (IsEmpty Empty)
    exact Fintype.card_eq_zero
  | j + 1 => by
    change Fintype.card (BSite r j ⊕ Fin r) = _
    rw [Fintype.card_sum, card_bSite r j, Fintype.card_fin]; ring

/-- The qubits of the code `Q_{j+1}`: the first `a` outputs of `W`, the `j` emitted blocks, and
the `tm = t - r` memory qubits, in the order of the book's qubits `1, …, n_{j+1}`. -/
abbrev Site (a r tm j : ℕ) : Type := Fin a ⊕ (BSite r j ⊕ Fin tm)

/-- The logical inputs of the `j` steps: `s` logical qubits per step. -/
@[reducible] def LIn (s : ℕ) : ℕ → Type
  | 0 => Unit
  | j + 1 => LIn s j × Qb s

instance instFintypeLIn (s : ℕ) : (j : ℕ) → Fintype (LIn s j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => letI := instFintypeLIn s j; inferInstanceAs (Fintype (LIn s j × Qb s))

instance instDecidableEqLIn (s : ℕ) : (j : ℕ) → DecidableEq (LIn s j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j + 1 => letI := instDecidableEqLIn s j; inferInstanceAs (DecidableEq (LIn s j × Qb s))

instance (s : ℕ) : Unique (LIn s 0) := inferInstanceAs (Unique Unit)

/-- The all-zero logical input. -/
def LIn.zero (s : ℕ) : (j : ℕ) → LIn s j
  | 0 => ()
  | j + 1 => (LIn.zero s j, 0)

theorem card_lIn (s : ℕ) : ∀ j, Fintype.card (LIn s j) = 2 ^ (s * j)
  | 0 => by
    rw [mul_zero, pow_zero]; have : Unique (LIn s 0) := inferInstanceAs (Unique Unit)
    exact Fintype.card_unique
  | j + 1 => by
    change Fintype.card (LIn s j × Qb s) = _
    rw [Fintype.card_prod, card_lIn s j, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add]
    ring_nf

/-! #### Splitting configurations -/

section Split

variable {a r tm j : ℕ}

/-- The part of a configuration on the first `a` qubits. -/
def pa (σ : Site a r tm j → ZMod 2) : Qb a := fun q => σ (Sum.inl q)

/-- The part of a configuration on the emitted blocks. -/
def pb (σ : Site a r tm j → ZMod 2) : BSite r j → ZMod 2 := fun b => σ (Sum.inr (Sum.inl b))

/-- The part of a configuration on the memory. -/
def pm (σ : Site a r tm j → ZMod 2) : Qb tm := fun q => σ (Sum.inr (Sum.inr q))

/-- The configuration with the given parts. -/
def cfg (p : Qb a) (β : BSite r j → ZMod 2) (m : Qb tm) : Site a r tm j → ZMod 2 :=
  Sum.elim p (Sum.elim β m)

@[simp] theorem pa_cfg (p : Qb a) (β : BSite r j → ZMod 2) (m : Qb tm) :
    pa (cfg p β m) = p := rfl

@[simp] theorem pb_cfg (p : Qb a) (β : BSite r j → ZMod 2) (m : Qb tm) :
    pb (cfg p β m) = β := rfl

@[simp] theorem pm_cfg (p : Qb a) (β : BSite r j → ZMod 2) (m : Qb tm) :
    pm (cfg p β m) = m := rfl

@[simp] theorem cfg_parts (σ : Site a r tm j → ZMod 2) : cfg (pa σ) (pb σ) (pm σ) = σ := by
  funext v; rcases v with q | b | q <;> rfl

/-- The emitted blocks before the last one. -/
def init (β : BSite r (j + 1) → ZMod 2) : BSite r j → ZMod 2 := fun b => β (Sum.inl b)

/-- The last emitted block. -/
def last (β : BSite r (j + 1) → ZMod 2) : Qb r := fun q => β (Sum.inr q)

/-- Appending a block. -/
def snoc (β : BSite r j → ZMod 2) (o : Qb r) : BSite r (j + 1) → ZMod 2 := Sum.elim β o

@[simp] theorem init_snoc (β : BSite r j → ZMod 2) (o : Qb r) : init (snoc β o) = β := rfl

@[simp] theorem last_snoc (β : BSite r j → ZMod 2) (o : Qb r) : last (snoc β o) = o := rfl

@[simp] theorem snoc_init_last (β : BSite r (j + 1) → ZMod 2) : snoc (init β) (last β) = β := by
  funext b; rcases b with b | q <;> rfl

/-- Sums over the configurations of the sites, part by part. -/
theorem sum_site {M : Type*} [AddCommMonoid M] (f : (Site a r tm j → ZMod 2) → M) :
    ∑ σ, f σ = ∑ p, ∑ β, ∑ m, f (cfg p β m) := by
  let e : (Site a r tm j → ZMod 2) ≃ Qb a × ((BSite r j → ZMod 2) × Qb tm) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Sums over the configurations of `j + 1` blocks, the last block innermost. -/
theorem sum_bSite_succ {M : Type*} [AddCommMonoid M] (f : (BSite r (j + 1) → ZMod 2) → M) :
    ∑ β, f β = ∑ β, ∑ o, f (snoc β o) := by
  let e : (BSite r (j + 1) → ZMod 2) ≃ (BSite r j → ZMod 2) × Qb r :=
    Equiv.sumArrowEquivProdArrow _ _ _
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

end Split

/-! ### Isometries on the last tensor factor -/

section Iso

variable {P₁ P₂ O M C N : Type*} [Fintype P₁] [Fintype P₂] [Fintype O] [Fintype M]

/-- An isometry `K` applied to the last tensor factor preserves inner products. -/
theorem sum_star_sum_mul [Fintype C] [DecidableEq C] (K : Matrix (O × M) C ℂ) (hK : Kᴴ * K = 1)
    (f g : P₁ → P₂ → C → ℂ) :
    ∑ p, ∑ q, ∑ o, ∑ m, star (∑ c, K (o, m) c * f p q c) * (∑ c, K (o, m) c * g p q c) =
      ∑ p, ∑ q, ∑ c, star (f p q c) * g p q c := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have key : star (K *ᵥ f p q) ⬝ᵥ (K *ᵥ g p q) = star (f p q) ⬝ᵥ g p q := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hK, one_mulVec]
  simpa [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply] using key

/-- An isometry `K` with a fixed input `n` on a second input factor, applied to the last tensor
factor: inner products are preserved, and states with different inputs are orthogonal. -/
theorem sum_star_sum_mul_input [Finite N] [DecidableEq M] [DecidableEq N]
    (K : Matrix (O × M) (M × N) ℂ) (hK : Kᴴ * K = 1)
    (f g : P₁ → P₂ → M → ℂ) (n n' : N) :
    ∑ p, ∑ q, ∑ o, ∑ m, star (∑ m', K (o, m) (m', n) * f p q m') *
        (∑ m', K (o, m) (m', n') * g p q m') =
      if n = n' then ∑ p, ∑ q, ∑ m', star (f p q m') * g p q m' else 0 := by
  have := Fintype.ofFinite N
  have h := sum_star_sum_mul K hK (fun p q c => if c.2 = n then f p q c.1 else 0)
    (fun p q c => if c.2 = n' then g p q c.1 else 0)
  have e : ∀ (o : O) (m : M) (n₀ : N) (f₀ : M → ℂ),
      ∑ c : M × N, K (o, m) c * (if c.2 = n₀ then f₀ c.1 else 0) =
        ∑ m', K (o, m) (m', n₀) * f₀ m' :=
    fun o m n₀ f₀ => by simp [Fintype.sum_prod_type, mul_ite]
  simp only [e] at h
  rw [h]
  split_ifs with hn
  · subst hn; simp [Fintype.sum_prod_type]
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun n₀ _ => ?_
    by_cases h1 : n₀ = n
    · subst h1; simp [hn]
    · simp [h1]

end Iso

/-! ### Truncation to the first blocks -/

section Trunc

variable {r s : ℕ} (ℓ : ℕ)

/-- The logical input of `ℓ + i` steps that agrees with `y` on the first `ℓ` steps and is `0`
afterwards. -/
def zeroExt : (i : ℕ) → LIn s ℓ → LIn s (ℓ + i)
  | 0, y => y
  | i + 1, y => (zeroExt i y, 0)

theorem zeroExt_injective : ∀ i, Function.Injective (zeroExt (s := s) ℓ i)
  | 0 => fun _ _ h => h
  | i + 1 => fun _ _ h => zeroExt_injective i (congrArg Prod.fst h)

/-- The configuration of the first `ℓ` of `ℓ + i` emitted blocks. -/
def truncB : (i : ℕ) → (BSite r (ℓ + i) → ZMod 2) → (BSite r ℓ → ZMod 2)
  | 0, β => β
  | i + 1, β => truncB i (init β)

/-- The first `ℓ` of `ℓ + i` emitted blocks. -/
def embB : (i : ℕ) → BSite r ℓ → BSite r (ℓ + i)
  | 0, b => b
  | i + 1, b => Sum.inl (embB i b)

theorem embB_injective : ∀ i, Function.Injective (embB (r := r) ℓ i)
  | 0 => fun _ _ h => h
  | i + 1 => fun _ _ h => embB_injective i (Sum.inl_injective h)

theorem truncB_eq : ∀ (i : ℕ) (β : BSite r (ℓ + i) → ZMod 2), truncB ℓ i β = β ∘ embB ℓ i
  | 0, _ => rfl
  | i + 1, β => by rw [truncB, truncB_eq i]; rfl

end Trunc

/-! ### Linear independence of orthogonal families -/

theorem linearIndependent_of_inner_eq {X n : Type*} [Fintype n] [DecidableEq X] {v : X → n → ℂ}
    {c : ℂ} (hc : c ≠ 0) (h : ∀ x y, star (v x) ⬝ᵥ v y = if x = y then c else 0) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro S g hg i hi
  have := congrArg (fun w => star (v i) ⬝ᵥ w) hg
  simp only [dotProduct_sum, dotProduct_smul, h, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, hi, ↓reduceIte, dotProduct_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hc

/-- A diagonal operator whose entries depend only on the configuration on `S` is supported on
`S`. -/
theorem isSupportedOn_diagonal_of {ι : Type*} [Fintype ι] {S : Finset ι}
    {d : (ι → ZMod 2) → ℂ} (hd : ∀ σ τ, (∀ v ∈ S, σ v = τ v) → d σ = d τ) :
    ManyBody.IsSupportedOn (diagonal d) S := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ => diagonal_apply_ne _ fun h => hne (h ▸ rfl),
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  by_cases hστ : σ = τ
  · subst hστ
    have : σ' = τ' := funext fun v => by
      by_cases hv : v ∈ S
      · rw [← h1 v hv, ← h2 v hv]
      · exact h4 v hv
    subst this
    rw [diagonal_apply_eq, diagonal_apply_eq, hd σ σ' h1]
  · obtain ⟨v, hv⟩ : ∃ v, σ v ≠ τ v := by
      by_contra h; push Not at h; exact hστ (funext h)
    have hvS : v ∈ S := by by_contra hvS; exact hv (h3 v hvS)
    have : σ' ≠ τ' := fun h => hv (by rw [h1 v hvS, h2 v hvS, h])
    rw [diagonal_apply_ne _ hστ, diagonal_apply_ne _ this]

/-! ### Definition 9.3 -/

/-- **A qubit quantum convolutional code** (Gottesman, Definition 9.3, p. 146), given by its
encoding circuit: positive integers `s ≤ r ≤ t`; an `n_1`-qubit unitary `W`, `n_1 = a + (t - r)`,
taking `k` logical qubits and `n_1 - k` ancillas in `|0⟩` to the first `a` qubits and the
`t - r` memory qubits; and for every step `i ≥ 2` a `t`-qubit unitary `U i`, taking the memory,
`s` logical qubits and `r - s` ancillas in `|0⟩` to an emitted block of `r` qubits and the new
memory, and a `t`-qubit unitary `V i` acting on the last emitted block and the memory. The
unitaries are arbitrary (not necessarily Clifford) and may depend on the step. The matrices are
written in the bases of the stated input and output qubits; every `t`-qubit unitary has this
form after relabelling its qubits. -/
structure Encoder (r s t a k : ℕ) where
  /-- `s` is positive. -/
  s_pos : 0 < s
  /-- `s ≤ r`. -/
  s_le_r : s ≤ r
  /-- `r ≤ t`. -/
  r_le_t : r ≤ t
  /-- `k ≤ n_1`. -/
  k_le : k ≤ a + (t - r)
  /-- The starting unitary `W`. -/
  W : Matrix (Qb a × Qb (t - r)) (Qb k × Qb (a + (t - r) - k)) ℂ
  /-- The step unitaries `U_i`. -/
  U : ℕ → Matrix (Qb r × Qb (t - r)) (Qb (t - r) × (Qb s × Qb (r - s))) ℂ
  /-- The terminating unitaries `V_i`. -/
  V : ℕ → Matrix (Qb r × Qb (t - r)) (Qb r × Qb (t - r)) ℂ
  W_unitary : Wᴴ * W = 1
  U_unitary : ∀ i, (U i)ᴴ * U i = 1
  V_unitary : ∀ i, (V i)ᴴ * V i = 1

namespace Encoder

variable {r s t a k : ℕ} (E : Encoder r s t a k)

/-- **The encoded state after `W, U_2, …, U_{j+1}`** for the logical basis state `x` (`k` logical
qubits of `W`, then `s` per step), as an amplitude on the configurations of the qubits of
`Q_{j+1}`. The step `U_{j+2}` acts on the last emitted block and the memory; its inputs are the
previous memory `m'`, the logical block `x_{j+1}` and the ancillas `|0⟩`. -/
def state : (j : ℕ) → Qb k × LIn s j → (Site a r (t - r) j → ZMod 2) → ℂ
  | 0, x, σ => E.W (pa σ, pm σ) (x.1, 0)
  | j + 1, x, σ => ∑ m' : Qb (t - r), E.U (j + 2) (last (pb σ), pm σ) (m', (x.2.2, 0)) *
      state j (x.1, x.2.1) (cfg (pa σ) (init (pb σ)) m')

/-- **The codeword** of the basis state `x` in `Q_{j+1}`: the encoding circuit
`V_{j+1} (U_{j+1} ⋯ U_2) W` (for `Q_1`, the circuit `W`). -/
def codeword : (j : ℕ) → Qb k × LIn s j → (Site a r (t - r) j → ZMod 2) → ℂ
  | 0, x => E.state 0 x
  | j + 1, x => fun σ => ∑ o' : Qb r, ∑ m' : Qb (t - r),
      E.V (j + 2) (last (pb σ), pm σ) (o', m') *
        E.state (j + 1) x (cfg (pa σ) (snoc (init (pb σ)) o') m')

/-- **The code `Q_{j+1}`** of the convolutional code (Definition 9.3): the span of the
codewords. -/
def code (j : ℕ) : QCode (Site a r (t - r) j → ZMod 2) :=
  Submodule.span ℂ (Set.range (E.codeword j))

instance (r : ℕ) : IsEmpty (BSite r 0) := inferInstanceAs (IsEmpty Empty)

/-- **The encoder is an isometry**: the encoded states of the logical basis states are
orthonormal. -/
theorem inner_state : ∀ (j : ℕ) (x y : Qb k × LIn s j),
    star (E.state j x) ⬝ᵥ E.state j y = if x = y then 1 else 0
  | 0, x, y => by
    have h := congrFun (congrFun E.W_unitary (x.1, 0)) (y.1, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true] at h
    have hxy : x = y ↔ x.1 = y.1 := ⟨fun h => h ▸ rfl, fun h => Prod.ext h (Subsingleton.elim
      (α := LIn s 0) _ _)⟩
    simp only [dotProduct, Pi.star_apply, state]
    rw [sum_site]
    simp only [pa_cfg, pm_cfg, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    rw [h]
    simp only [hxy]
  | j + 1, x, y => by
    simp only [dotProduct, Pi.star_apply, state]
    rw [sum_site]
    simp only [sum_bSite_succ, pa_cfg, pb_cfg, pm_cfg, init_snoc, last_snoc]
    rw [sum_star_sum_mul_input (E.U (j + 2)) (E.U_unitary _)
      (fun p q m' => E.state j (x.1, x.2.1) (cfg p q m'))
      (fun p q m' => E.state j (y.1, y.2.1) (cfg p q m'))]
    have ih := inner_state j (x.1, x.2.1) (y.1, y.2.1)
    simp only [dotProduct, Pi.star_apply] at ih
    rw [sum_site] at ih
    rw [ih]
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    simp only [Prod.mk.injEq, and_true]
    by_cases h3 : x3 = y3 <;> by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;>
      simp [h1, h2, h3]

/-- **The codewords are orthonormal.** -/
theorem inner_codeword : ∀ (j : ℕ) (x y : Qb k × LIn s j),
    star (E.codeword j x) ⬝ᵥ E.codeword j y = if x = y then 1 else 0
  | 0, x, y => E.inner_state 0 x y
  | j + 1, x, y => by
    simp only [dotProduct, Pi.star_apply, codeword]
    rw [sum_site]
    simp only [sum_bSite_succ, pa_cfg, pb_cfg, pm_cfg, init_snoc, last_snoc]
    have h := sum_star_sum_mul (E.V (j + 2)) (E.V_unitary _)
      (fun p q c => E.state (j + 1) x (cfg p (snoc q c.1) c.2))
      (fun p q c => E.state (j + 1) y (cfg p (snoc q c.1) c.2))
    simp only [Fintype.sum_prod_type] at h
    rw [h, ← E.inner_state (j + 1) x y]
    simp only [dotProduct, Pi.star_apply]
    rw [sum_site]
    simp only [sum_bSite_succ]

/-- The code `Q_{j+1}` has the `n_{j+1} = n_1 + r j` qubits of Definition 9.3. -/
theorem card_site (j : ℕ) : Fintype.card (Site a r (t - r) j) = a + (t - r) + r * j := by
  rw [Fintype.card_sum, Fintype.card_sum, card_bSite, Fintype.card_fin, Fintype.card_fin]; ring

/-- **The code `Q_{j+1}` encodes `k_{j+1} = k_1 + s j` qubits**: it has dimension
`2^{k + s j}`, so the family is a family of `((n_i, 2^{k_i}))` codes with
`n_i = n_{i-1} + r`, `k_i = k_{i-1} + s` (Definition 9.3, items 1–2). -/
theorem finrank_code (j : ℕ) : Module.finrank ℂ (E.code j) = 2 ^ (k + s * j) := by
  classical
  rw [code, finrank_span_eq_card (linearIndependent_of_inner_eq one_ne_zero (E.inner_codeword j)),
    Fintype.card_prod, card_lIn, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_add]

/-! ### The bottleneck factorization -/

/-- The transfer amplitude of the first `j` steps from the memory `m₁` after `W` to the memory
`m` after `U_{j+1}`, for the logical inputs `x` and the emitted blocks `β`. -/
def transfer : (j : ℕ) → LIn s j → (BSite r j → ZMod 2) → Qb (t - r) → Qb (t - r) → ℂ
  | 0, _, _, m₁, m => if m₁ = m then 1 else 0
  | j + 1, x, β, m₁, m =>
    ∑ m', E.U (j + 2) (last β, m) (m', (x.2, 0)) * transfer j x.1 (init β) m₁ m'

/-- **The encoder factors through the memory after `W`.** -/
theorem state_eq_sum_transfer : ∀ (j : ℕ) (x : Qb k × LIn s j) (σ : Site a r (t - r) j → ZMod 2),
    E.state j x σ = ∑ m₁, E.W (pa σ, m₁) (x.1, 0) * E.transfer j x.2 (pb σ) m₁ (pm σ)
  | 0, x, σ => by simp [state, transfer]
  | j + 1, x, σ => by
    rw [state]
    simp only [state_eq_sum_transfer j, pa_cfg, pb_cfg, pm_cfg, transfer, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m' _ => ?_
    ring

/-- The amplitude of the steps after the first `ℓ` ones, with all their logical inputs `0`. -/
def tail (ℓ : ℕ) : (i : ℕ) → (BSite r (ℓ + i) → ZMod 2) → Qb (t - r) → Qb (t - r) → ℂ
  | 0, _, m₂, m => if m₂ = m then 1 else 0
  | i + 1, β, m₂, m => ∑ m', E.U (ℓ + i + 2) (last β, m) (m', (0, 0)) * tail ℓ i (init β) m₂ m'

/-- **The steps after the varying logical inputs factor through the memory**: when the logical
inputs after the first `ℓ` steps are `0`, the transfer amplitude of `ℓ + i` steps is the
transfer amplitude of the first `ℓ` steps followed by one that does not depend on the inputs. -/
theorem transfer_zeroExt (ℓ : ℕ) : ∀ (i : ℕ) (y : LIn s ℓ) (β : BSite r (ℓ + i) → ZMod 2)
    (m₁ m : Qb (t - r)), E.transfer (ℓ + i) (zeroExt ℓ i y) β m₁ m =
      ∑ m₂, E.transfer ℓ y (truncB ℓ i β) m₁ m₂ * E.tail ℓ i β m₂ m
  | 0, y, β, m₁, m => by simp [tail, zeroExt, truncB]
  | i + 1, y, β, m₁, m => by
    change E.transfer (ℓ + i + 1) (zeroExt ℓ i y, 0) β m₁ m = _
    rw [transfer]
    simp only [transfer_zeroExt ℓ i, truncB, tail, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m' _ => ?_
    ring

/-- The amplitude of the last steps and of `V`, after the memory `m₂` following the first `ℓ`
steps. -/
def gfac (ℓ i : ℕ) (σ : Site a r (t - r) (ℓ + i + 1) → ZMod 2) (m₂ : Qb (t - r)) : ℂ :=
  ∑ o' : Qb r, ∑ m' : Qb (t - r), E.V (ℓ + i + 2) (last (pb σ), pm σ) (o', m') *
    E.tail ℓ (i + 1) (snoc (init (pb σ)) o') m₂ m'

/-- The logical input with the `s ℓ` varying logical qubits `y` of the first `ℓ` steps and all
other logical qubits `0`. -/
def vary (ℓ i : ℕ) (y : LIn s ℓ) : Qb k × LIn s (ℓ + i + 1) := (0, zeroExt ℓ (i + 1) y)

/-- **The bottleneck form of the codewords** (Gottesman, eqs. (9.23)–(9.29)): the codeword of
`Q_{ℓ + i + 2}` with varying logical qubits `y` in the first `ℓ` steps is a sum over the memory
`m₁` after `W` and the memory `m₂` after the first `ℓ` steps, and depends on `y` only through
the transfer amplitude of the first `ℓ` steps. -/
theorem codeword_vary (ℓ i : ℕ) (y : LIn s ℓ) (σ : Site a r (t - r) (ℓ + i + 1) → ZMod 2) :
    E.codeword (ℓ + i + 1) (vary ℓ i y) σ = ∑ m₁, ∑ m₂, E.W (pa σ, m₁) (0, 0) *
      E.transfer ℓ y (truncB ℓ (i + 1) (pb σ)) m₁ m₂ * E.gfac ℓ i σ m₂ := by
  have hT : ∀ (β : BSite r (ℓ + i + 1) → ZMod 2) (m₁ m : Qb (t - r)),
      E.transfer (ℓ + i + 1) (zeroExt ℓ (i + 1) y) β m₁ m =
        ∑ m₂, E.transfer ℓ y (truncB ℓ (i + 1) β) m₁ m₂ * E.tail ℓ (i + 1) β m₂ m :=
    E.transfer_zeroExt ℓ (i + 1) y
  simp only [codeword, vary, state_eq_sum_transfer, hT, pa_cfg, pb_cfg, pm_cfg, gfac]
  simp only [truncB, init_snoc, Finset.mul_sum]
  conv_lhs =>
    enter [2, o']
    rw [Finset.sum_comm]
    enter [2, m₁]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun o' _ =>
    Finset.sum_congr rfl fun m' _ => ?_
  ring

/-! ### Proposition 9.3 -/

/-- The projector on the basis state `|β⟩` of the first `ℓ` emitted blocks of `Q_{ℓ + i + 2}`. -/
def projR (ℓ i : ℕ) (β : BSite r ℓ → ZMod 2) :
    Matrix (Site a r (t - r) (ℓ + i + 1) → ZMod 2) (Site a r (t - r) (ℓ + i + 1) → ZMod 2) ℂ :=
  diagonal fun σ => if truncB ℓ (i + 1) (pb σ) = β then 1 else 0

/-- The sites of the first `ℓ` emitted blocks: `r ℓ` consecutive qubits. -/
def regionR (ℓ i : ℕ) : Finset (Site a r (t - r) (ℓ + i + 1)) :=
  univ.image fun b : BSite r ℓ => Sum.inr (Sum.inl (embB ℓ (i + 1) b))

theorem card_regionR (ℓ i : ℕ) : (regionR (a := a) (r := r) (t := t) ℓ i).card = ℓ * r := by
  rw [regionR, card_image_of_injective _ fun b b' h => embB_injective ℓ (i + 1)
    (Sum.inl_injective (Sum.inr_injective h)), card_univ, card_bSite]

theorem isSupportedOn_projR (ℓ i : ℕ) (β : BSite r ℓ → ZMod 2) :
    ManyBody.IsSupportedOn (projR (a := a) (t := t) ℓ i β) (regionR ℓ i) := by
  refine isSupportedOn_diagonal_of fun σ τ h => ?_
  have : truncB ℓ (i + 1) (pb σ) = truncB ℓ (i + 1) (pb τ) := by
    rw [truncB_eq, truncB_eq]
    funext b
    exact h _ (mem_image.2 ⟨b, mem_univ _, rfl⟩)
  rw [this]

/-- The linear map `h ↦ Σ_{m₁ m₂} W(·, m₁) h(m₁, m₂) G(·, m₂)` restricted to `|β⟩` on the first
`ℓ` emitted blocks. -/
def bottleneck (ℓ i : ℕ) (β : BSite r ℓ → ZMod 2) :
    (Qb (t - r) × Qb (t - r) → ℂ) →ₗ[ℂ] (Site a r (t - r) (ℓ + i + 1) → ZMod 2) → ℂ where
  toFun h σ := if truncB ℓ (i + 1) (pb σ) = β then
    ∑ m₁, ∑ m₂, E.W (pa σ, m₁) (0, 0) * h (m₁, m₂) * E.gfac ℓ i σ m₂ else 0
  map_add' h h' := by
    funext σ
    by_cases hσ : truncB ℓ (i + 1) (pb σ) = β <;>
      simp [hσ, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    funext σ
    by_cases hσ : truncB ℓ (i + 1) (pb σ) = β <;>
      simp [hσ, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem projR_mulVec_codeword (ℓ i : ℕ) (β : BSite r ℓ → ZMod 2) (y : LIn s ℓ) :
    projR ℓ i β *ᵥ E.codeword (ℓ + i + 1) (vary ℓ i y) =
      E.bottleneck ℓ i β (fun q => E.transfer ℓ y β q.1 q.2) := by
  funext σ
  rw [projR, mulVec_diagonal, codeword_vary]
  simp only [bottleneck, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [one_mul, h]
  · rw [zero_mul]

/-- **Proposition 9.3, sharp form, derived from Definition 9.3** (Gottesman, p. 151). For a
quantum convolutional code with arbitrary step-dependent unitaries `W`, `U_i`, `V_i`, if
`2 (t - r) < s ℓ`, then for every `i` the code `Q_{ℓ + i + 2}` does not have distance
`r ℓ + 1`: some operator on the first `ℓ` emitted blocks (`r ℓ` qubits) is not detectable. -/
theorem not_distGE_code (ℓ i : ℕ) (hℓ : 2 * (t - r) < s * ℓ) :
    ¬ QCode.DistGE (E.code (ℓ + i + 1)) (ℓ * r + 1) := by
  classical
  intro hD
  set cw : LIn s ℓ → (Site a r (t - r) (ℓ + i + 1) → ZMod 2) → ℂ :=
    fun y => E.codeword (ℓ + i + 1) (vary ℓ i y) with hcw_def
  have hcw : ∀ y y', star (cw y) ⬝ᵥ cw y' = if y = y' then 1 else 0 := fun y y' => by
    simp only [hcw_def, inner_codeword, vary, Prod.mk.injEq, true_and]
    by_cases h : y = y'
    · simp [h]
    · simp [h, (zeroExt_injective ℓ (i + 1)).ne h]
  have hmem : ∀ y, cw y ∈ E.code (ℓ + i + 1) := fun y => Submodule.subset_span ⟨_, rfl⟩
  have hdet : ∀ β, projR ℓ i β ∈ QCode.detectable (E.code (ℓ + i + 1)) := fun β =>
    hD (regionR ℓ i) (by rw [card_regionR]; omega)
      (ManyBody.mem_supportedOperators_iff.2 (isSupportedOn_projR ℓ i β))
  choose c hc using fun β => QCode.mem_detectable_iff.1 (hdet β)
  have hc' : ∀ β y y', star (cw y) ⬝ᵥ (projR ℓ i β *ᵥ cw y') = if y = y' then c β else 0 :=
    fun β y y' => by
      rw [hc β _ (hmem y) _ (hmem y'), hcw]
      split_ifs <;> simp
  -- the projectors sum to the identity, so some constant is nonzero
  have hsum : ∑ β, c β = 1 := by
    set y0 := LIn.zero s ℓ
    have h1 := hcw y0 y0
    simp only [↓reduceIte] at h1
    calc ∑ β, c β = ∑ β, star (cw y0) ⬝ᵥ (projR ℓ i β *ᵥ cw y0) := by simp [hc']
      _ = star (cw y0) ⬝ᵥ cw y0 := by
        simp only [projR, mulVec_diagonal, dotProduct, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      _ = 1 := h1
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  -- the states `|β⟩⟨β| |ȳ⟩` are orthogonal with the same nonzero norm
  have horth : ∀ y y', star (projR ℓ i β *ᵥ cw y) ⬝ᵥ (projR ℓ i β *ᵥ cw y') =
      if y = y' then c β else 0 := fun y y' => by
    rw [← hc']
    simp only [projR, mulVec_diagonal, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  have hli := linearIndependent_of_inner_eq hβ horth
  have hφ : (fun y => projR ℓ i β *ᵥ cw y) =
      E.bottleneck ℓ i β ∘ fun y q => E.transfer ℓ y β q.1 q.2 := by
    funext y
    exact E.projR_mulVec_codeword ℓ i β y
  rw [hφ] at hli
  have hcard := (LinearIndependent.of_comp _ hli).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, card_lIn, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← pow_add] at hcard
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard
  omega

/-- The bottleneck length `ℓ = ⌊2 (t - r) / s⌋ + 1`. -/
def bLen (r s t : ℕ) : ℕ := 2 * (t - r) / s + 1

theorem lt_mul_bLen (hs : 0 < s) : 2 * (t - r) < s * bLen r s t := by
  have h1 := Nat.div_add_mod (2 * (t - r)) s
  have h2 := Nat.mod_lt (2 * (t - r)) hs
  rw [bLen, mul_add, mul_one]
  omega

/-- **Proposition 9.3** (Gottesman, p. 151): every code `Q_{j+1}` with `j ≥ ℓ + 1`,
`ℓ = ⌊2 (t - r)/s⌋ + 1`, has distance at most `r ℓ`, a constant independent of `j`. -/
theorem distance_code_le {j : ℕ} (hj : bLen r s t + 1 ≤ j) :
    QCode.distance (E.code j) ≤ (bLen r s t * r : ℕ) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = bLen r s t + i + 1 := ⟨j - (bLen r s t + 1), by omega⟩
  by_contra h
  rw [not_le] at h
  have h' : ((bLen r s t * r + 1 : ℕ) : ℕ∞) ≤ QCode.distance (E.code (bLen r s t + i + 1)) := by
    rw [Nat.cast_succ]; exact Order.add_one_le_of_lt h
  exact E.not_distGE_code _ i (lt_mul_bLen E.s_pos) (QCode.le_distance_iff.1 h')

theorem bLen_mul_lt (hs : 0 < s) (hsr : s ≤ r) (hrt : r ≤ t) :
    bLen r s t * r < r * ((3 * t + r + s - 1) / s) := by
  have h1 : 3 * t + r ≤ s * ((3 * t + r + s - 1) / s) := by
    have := Nat.div_add_mod (3 * t + r + s - 1) s
    have := Nat.mod_lt (3 * t + r + s - 1) hs
    generalize s * ((3 * t + r + s - 1) / s) = A at *
    omega
  have h2 : s * bLen r s t ≤ 2 * (t - r) + s := by
    rw [bLen, mul_add, mul_one]; have := Nat.mul_div_le (2 * (t - r)) s; omega
  have h3 : bLen r s t < (3 * t + r + s - 1) / s := by
    by_contra h
    rw [not_lt] at h
    have := Nat.mul_le_mul_left s h
    omega
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h3 (by omega)

/-- **Proposition 9.3 as stated in the book** (Gottesman, p. 151), for all codes `Q_j` with
`j ≥ ⌊2(t - r)/s⌋ + 3`: the distance is less than `c = r ⌈(3t + r)/s⌉`. -/
theorem distance_code_lt {j : ℕ} (hj : bLen r s t + 1 ≤ j) :
    QCode.distance (E.code j) < (r * ((3 * t + r + s - 1) / s) : ℕ) :=
  (E.distance_code_le hj).trans_lt (Nat.cast_lt.2 (bLen_mul_lt E.s_pos E.s_le_r E.r_le_t))

end Encoder

end Convolutional.General

/-! ### Identifying sparse errors on the codes of Tables 9.2 and 9.3 -/

open scoped AddMonoidAlgebra

namespace Convolutional

/-! ### The syndrome on the infinite chain -/

section Syndrome

variable {ι κ : Type*}

theorem neg_symp (v : Symp ι F2[ℤ]) : -v = v := by
  rw [← neg_one_smul F2 v, show (-1 : F2) = 1 from rfl, one_smul]

theorem eq_of_add_eq_zero {v w : Symp ι F2[ℤ]} (h : v + w = 0) : v = w := by
  rw [add_eq_zero_iff_eq_neg, neg_symp] at h; exact h

variable [Fintype ι]

/-- The syndrome of the Pauli `v` of the infinite chain for the code `Q`: its symplectic products
with the shifts `D^k M_j` of all generators. -/
def infSyndrome (Q : QConvCode ι κ) (v : Symp ι F2[ℤ]) : ℤ → κ → F2 :=
  fun k j => pairing v (delay k • Q.gen j)

theorem infSyndrome_eq_coeff (Q : QConvCode ι κ) (v : Symp ι F2[ℤ]) (k : ℤ) (j : κ) :
    infSyndrome Q v k j = (polyForm v (Q.gen j)).coeff k :=
  (coeff_polyForm v (Q.gen j) k).symm

/-- **Two Paulis have the same syndrome exactly when their product is a logical operator.** -/
theorem infSyndrome_eq_iff (Q : QConvCode ι κ) (v w : Symp ι F2[ℤ]) :
    infSyndrome Q v = infSyndrome Q w ↔ Q.IsLogical (v + w) := by
  have key : ∀ j k, (polyForm (v + w) (Q.gen j)).coeff k =
      infSyndrome Q v k j + infSyndrome Q w k j := fun j k => by
    rw [polyForm_add_left, infSyndrome_eq_coeff, infSyndrome_eq_coeff]; rfl
  constructor
  · intro h j
    refine ext_coeff fun k => ?_
    rw [key, h]
    simp [CharTwo.add_self_eq_zero]
  · intro h
    funext k j
    have := key j k
    rw [h j] at this
    have h0 : (0 : F2[ℤ]).coeff k = 0 := by simp
    rw [h0] at this
    exact (CharTwo.add_eq_zero.1 this.symm)

end Syndrome

/-! ### Sparse errors -/

section Sparse

variable {r : ℕ}

/-- **At most one error in every window of `w` consecutive qubits**: two distinct qubits on which
the Pauli `E` of the infinite chain of blocks of `r` qubits acts (the qubit `i` of the block `g`
is at position `r g + i`) are at distance at least `w`. -/
def OneErrorPerWindow (w : ℕ) (E : Symp (Fin r) F2[ℤ]) : Prop :=
  ∀ g g' : ℤ, ∀ i ∈ Symp.support (blk E g), ∀ i' ∈ Symp.support (blk E g'), (g, i) ≠ (g', i') →
    (w : ℤ) ≤ |(r * g + (i : ℕ)) - (r * g' + (i' : ℕ))|

/-- **At most one error in each aligned block of `w` qubits** `w h, …, w h + w - 1`. -/
def OneErrorPerAlignedWindow (w : ℕ) (E : Symp (Fin r) F2[ℤ]) : Prop :=
  ∀ g g' : ℤ, ∀ i ∈ Symp.support (blk E g), ∀ i' ∈ Symp.support (blk E g'), (g, i) ≠ (g', i') →
    (r * g + (i : ℕ)) / (w : ℤ) ≠ (r * g' + (i' : ℕ)) / w

/-- One error per window of `w` consecutive qubits implies one error per aligned block. -/
theorem OneErrorPerWindow.aligned {w : ℕ} {E : Symp (Fin r) F2[ℤ]} (hw : 0 < w)
    (h : OneErrorPerWindow w E) : OneErrorPerAlignedWindow w E := by
  intro g g' i hi i' hi' hne heq
  have hd := h g g' i hi i' hi' hne
  set p : ℤ := r * g + (i : ℕ)
  set p' : ℤ := r * g' + (i' : ℕ)
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  have h1 := Int.mul_ediv_add_emod p w
  have h2 := Int.mul_ediv_add_emod p' w
  have h3 := Int.emod_nonneg p hw'.ne'
  have h4 := Int.emod_nonneg p' hw'.ne'
  have h5 := Int.emod_lt_of_pos p hw'
  have h6 := Int.emod_lt_of_pos p' hw'
  rw [heq] at h1
  generalize (w : ℤ) * (p' / w) = A at h1 h2
  rcases le_abs'.1 hd with hd | hd <;> omega

/-- Under one error per window of `6`, every block of `3` qubits has at most one error. -/
theorem OneErrorPerWindow.weight_le_one {E : Symp (Fin 3) F2[ℤ]} (h : OneErrorPerWindow 6 E)
    (g : ℤ) : Symp.weight (blk E g) ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi i' hi' => ?_
  by_contra hne
  have := h g g i hi i' hi' (by simp [hne])
  have hi3 := i.isLt
  have hi3' := i'.isLt
  rw [le_abs'] at this
  push_cast at this
  omega

/-- Under one error per window of `6`, two consecutive blocks of `3` qubits do not both have an
error. -/
theorem OneErrorPerWindow.blk_eq_zero_or {E : Symp (Fin 3) F2[ℤ]} (h : OneErrorPerWindow 6 E)
    (g : ℤ) : blk E g = 0 ∨ blk E (g + 1) = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have ne : ∀ {e : Symp (Fin 3) F2}, e ≠ 0 → (Symp.support e).Nonempty := fun he => by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    exact he (Symp.weight_eq_zero.1 (by rw [Symp.weight, h0, card_empty]))
  obtain ⟨i, hi⟩ := ne h1
  obtain ⟨i', hi'⟩ := ne h2
  have := h g (g + 1) i hi i' hi' (by simp)
  have hi3 := i.isLt
  have hi3' := i'.isLt
  rw [le_abs'] at this
  push_cast at this
  omega

/-- Checking sparsity on a finite list of error positions. -/
theorem OneErrorPerWindow.of_subset {w : ℕ} {E : Symp (Fin r) F2[ℤ]} (L : Finset (ℤ × Fin r))
    (hL : ∀ g, ∀ i ∈ Symp.support (blk E g), (g, i) ∈ L)
    (hdec : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → (w : ℤ) ≤ |(r * p.1 + (p.2 : ℕ)) - (r * q.1 + (q.2 : ℕ))|) :
    OneErrorPerWindow w E := by
  intro g g' i hi i' hi' hne
  exact hdec (g, i) (hL g i hi) (g', i') (hL g' i' hi') hne

theorem OneErrorPerAlignedWindow.of_subset {w : ℕ} {E : Symp (Fin r) F2[ℤ]}
    (L : Finset (ℤ × Fin r)) (hL : ∀ g, ∀ i ∈ Symp.support (blk E g), (g, i) ∈ L)
    (hdec : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → (r * p.1 + (p.2 : ℕ)) / (w : ℤ) ≠ (r * q.1 + (q.2 : ℕ)) / w) :
    OneErrorPerAlignedWindow w E := by
  intro g g' i hi i' hi' hne
  exact hdec (g, i) (hL g i hi) (g', i') (hL g' i' hi') hne

theorem mem_support_blk_mk {x z : Fin r → F2[ℤ]} {g : ℤ} {i : Fin r} :
    i ∈ Symp.support (blk (Symp.mk x z) g) ↔ (x i).coeff g ≠ 0 ∨ (z i).coeff g ≠ 0 := by
  simp [Symp.mk]

end Sparse

/-! ### Table 9.3 -/

namespace Table93

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
/-- **The local check**: a nonzero sum of two Paulis of weight at most `1` on a block of three
qubits that commutes with the halves `M_j[1]` consists of two nonzero Paulis and anticommutes with
some half `M_j[0]`. -/
theorem local_check : ∀ e f : Symp (Fin 3) F2, Symp.weight e ≤ 1 → Symp.weight f ≤ 1 →
    e + f ≠ 0 → (∀ j, Symp.form (e + f) (half j 1) = 0) →
      e ≠ 0 ∧ f ≠ 0 ∧ ∃ j, Symp.form (e + f) (half j 0) ≠ 0 := by
  decide +kernel

/-- The symplectic product of a Pauli with a shifted generator of Table 9.3, block by block. -/
theorem pairing_delay_gen (v : Symp (Fin 3) F2[ℤ]) (k : ℤ) (j : Fin 2) :
    pairing v (delay k • gen j) =
      Symp.form (blk v k) (half j 0) + Symp.form (blk v (k + 1)) (half j 1) := by
  rw [pairing_delay_eq_sum k {k, k + 1} fun g hg => Or.inr ?_]
  · rw [Finset.sum_pair (by omega), sub_self, add_sub_cancel_left,
      show ((0 : ℤ)) = ((0 : Fin 2) : ℕ) from rfl, show ((1 : ℤ)) = ((1 : Fin 2) : ℕ) from rfl,
      blk_gen, blk_gen]
  · refine blk_eq_zero_of_supportedIn (supportedIn_gen j) fun hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    omega

/-- **The syndrome identifies sparse errors on the code of Table 9.3** (Gottesman, p. 147): two
Paulis with at most one error in every window of `6` consecutive qubits and with the same
syndrome are equal. -/
theorem eq_of_infSyndrome_eq {E E' : Symp (Fin 3) F2[ℤ]} (hE : OneErrorPerWindow 6 E)
    (hE' : OneErrorPerWindow 6 E') (h : infSyndrome code E = infSyndrome code E') : E = E' := by
  classical
  have hlog := (infSyndrome_eq_iff code E E').1 h
  by_contra hne
  set v := E + E' with hv
  have hv0 : v ≠ 0 := fun h0 => hne (eq_of_add_eq_zero h0)
  obtain ⟨g, hg⟩ : ∃ g, blk v g ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (eq_zero_iff_forall_blk.2 hc)
  have hsupp : (supp v).Nonempty := ⟨g, mem_supp.2 hg⟩
  set g0 := (supp v).min' hsupp
  have hg0 : blk v g0 ≠ 0 := mem_supp.1 ((supp v).min'_mem hsupp)
  have hprev : blk v (g0 - 1) = 0 := by
    refine blk_eq_zero_of_notMem_supp fun hm => ?_
    have := (supp v).min'_le _ hm
    omega
  have hsyn : ∀ k j, Symp.form (blk v k) (half j 0) + Symp.form (blk v (k + 1)) (half j 1) = 0 :=
    fun k j => by rw [← pairing_delay_gen]; exact hlog.pairing_eq_zero j k
  have hin : ∀ j, Symp.form (blk v g0) (half j 1) = 0 := fun j => by
    have := hsyn (g0 - 1) j
    rwa [hprev, map_zero, LinearMap.zero_apply, zero_add, sub_add_cancel] at this
  have hsplit : blk v g0 = blk E g0 + blk E' g0 := by rw [hv, blk_add]
  rw [hsplit] at hin hg0
  obtain ⟨hE0, hE'0, hout⟩ := local_check _ _ (hE.weight_le_one g0) (hE'.weight_le_one g0)
    hg0 hin
  have hnext : blk v (g0 + 1) = 0 := by
    rw [hv, blk_add, (hE.blk_eq_zero_or g0).resolve_left hE0,
      (hE'.blk_eq_zero_or g0).resolve_left hE'0, add_zero]
  obtain ⟨j, hj⟩ := hout
  have := hsyn g0 j
  rw [hnext, map_zero, LinearMap.zero_apply, add_zero, hsplit] at this
  exact hj this

/-- The first error of the aligned counterexample: `Z` on qubits `5` and `7` (qubit `1` of block
`1` and qubit `0` of block `2`). -/
def errA : Symp (Fin 3) F2[ℤ] := Symp.mk 0 ![delay 2, delay 1, 0]

/-- The second error of the aligned counterexample: `Y` on qubit `6` and `Z` on qubit `9`. -/
def errB : Symp (Fin 3) F2[ℤ] := Symp.mk ![0, 0, delay 1] ![0, 0, delay 1 + delay 2]

theorem isLogical_errA_add_errB : code.IsLogical (errA + errB) := by
  intro j
  fin_cases j <;>
    simp [errA, errB, code, gen, polyForm, dotBar, Fin.sum_univ_three, Symp.mk, mul_add, add_mul,
      ← delay_add, add_comm, add_left_comm, add_assoc]

theorem polyForm_errA_add_errB : polyForm (errA + errB) (delay (2 : ℤ) • logX) = 1 := by
  rw [polyForm_smul_right]
  simp [errA, errB, logX, polyForm, dotBar, Fin.sum_univ_three, Symp.mk, add_mul,
    ← delay_add, add_comm, add_add_self_left]

theorem support_errA (g : ℤ) : ∀ i ∈ Symp.support (blk errA g), (g, i) ∈
    ({(2, 0), (1, 1)} : Finset (ℤ × Fin 3)) := by
  intro i hi
  rw [errA, mem_support_blk_mk] at hi
  fin_cases i <;> simp [coeff_delay] at hi ⊢ <;> omega

theorem support_errB (g : ℤ) : ∀ i ∈ Symp.support (blk errB g), (g, i) ∈
    ({(1, 2), (2, 2)} : Finset (ℤ × Fin 3)) := by
  intro i hi
  rw [errB, mem_support_blk_mk] at hi
  fin_cases i
  · simp at hi
  · simp at hi
  · rcases eq_or_ne g 1 with rfl | h1
    · decide
    rcases eq_or_ne g 2 with rfl | h2
    · decide
    exfalso
    simp [coeff_delay, Ne.symm h1, Ne.symm h2] at hi

theorem aligned_errA : OneErrorPerAlignedWindow 6 errA :=
  OneErrorPerAlignedWindow.of_subset _ support_errA (by decide)

theorem aligned_errB : OneErrorPerAlignedWindow 6 errB :=
  OneErrorPerAlignedWindow.of_subset _ support_errB (by decide)

/-- **The claim fails for aligned blocks of 6 on the code of Table 9.3** (erratum to p. 147): the
errors `Z₅ Z₇` and `Y₆ Z₉` have at most one error in each of the blocks of qubits `1–6`, `7–12`,
the same syndrome, and differ by a logical operator outside the stabilizer. -/
theorem not_aligned_identifies : ∃ E E' : Symp (Fin 3) F2[ℤ], OneErrorPerAlignedWindow 6 E ∧
    OneErrorPerAlignedWindow 6 E' ∧ infSyndrome code E = infSyndrome code E' ∧
      E + E' ∉ code.stabModule :=
  ⟨errA, errB, aligned_errA, aligned_errB, (infSyndrome_eq_iff _ _ _).2 isLogical_errA_add_errB,
    code.notMem_stabModule_of_polyForm_eq_one (isLogical_logX.delay_smul 2)
      polyForm_errA_add_errB⟩

end Table93

/-! ### Table 9.2 -/

namespace Table92

/-- The first error of the counterexample: `Z` on qubits `4` and `10`. -/
def errA : Symp (Fin 5) F2[ℤ] := Symp.mk 0 ![0, 0, 0, 1, delay 1]

/-- The second error of the counterexample: `X` on qubit `2` and `Z` on qubit `7`. -/
def errB : Symp (Fin 5) F2[ℤ] := Symp.mk ![0, 1, 0, 0, 0] ![0, delay 1, 0, 0, 0]

theorem isLogical_errA_add_errB : code.IsLogical (errA + errB) := by
  intro j
  fin_cases j <;>
    simp [errA, errB, code, gen, polyForm, dotBar, Fin.sum_univ_five, Symp.mk, add_mul,
      ← delay_add, add_comm]

theorem polyForm_errA_add_errB : polyForm (errA + errB) logX = 1 := by
  simp [errA, errB, logX, polyForm, dotBar, Fin.sum_univ_five, Symp.mk, add_mul, add_comm,
    add_add_self_left]

theorem support_errA (g : ℤ) : ∀ i ∈ Symp.support (blk errA g), (g, i) ∈
    ({(0, 3), (1, 4)} : Finset (ℤ × Fin 5)) := by
  intro i hi
  rw [errA, mem_support_blk_mk] at hi
  fin_cases i <;> simp [coeff_delay, coeff_one_int] at hi ⊢ <;> omega

theorem support_errB (g : ℤ) : ∀ i ∈ Symp.support (blk errB g), (g, i) ∈
    ({(0, 1), (1, 1)} : Finset (ℤ × Fin 5)) := by
  intro i hi
  rw [errB, mem_support_blk_mk] at hi
  fin_cases i <;> simp [coeff_delay, coeff_one_int] at hi ⊢
  omega

theorem window_errA : OneErrorPerWindow 5 errA :=
  OneErrorPerWindow.of_subset _ support_errA (by decide)

theorem window_errB : OneErrorPerWindow 5 errB :=
  OneErrorPerWindow.of_subset _ support_errB (by decide)

/-- **The claim fails for the code of Table 9.2** (erratum to p. 147): the errors `Z₄ Z₁₀` and
`X₂ Z₇` have at most one error in every window of `5` consecutive qubits (so also in each block
of `5`), the same syndrome, and differ by a logical operator outside the stabilizer. -/
theorem not_identifies : ∃ E E' : Symp (Fin 5) F2[ℤ], OneErrorPerWindow 5 E ∧
    OneErrorPerWindow 5 E' ∧ OneErrorPerAlignedWindow 5 E ∧ OneErrorPerAlignedWindow 5 E' ∧
      infSyndrome code E = infSyndrome code E' ∧ E + E' ∉ code.stabModule :=
  ⟨errA, errB, window_errA, window_errB, window_errA.aligned (by norm_num),
    window_errB.aligned (by norm_num), (infSyndrome_eq_iff _ _ _).2 isLogical_errA_add_errB,
    code.notMem_stabModule_of_polyForm_eq_one isLogical_logX polyForm_errA_add_errB⟩

end Table92

end Convolutional

/-! ### The cost of the Viterbi algorithm -/

namespace Viterbi.Trellis

variable {A C : Type*} (P : Trellis A C) [AddCommMonoid C] [LinearOrder C]

/-- The candidates of one step of the algorithm (Algorithm 9.2, step 3(a)) for the state `s`:
the extensions of the best paths ending in the `|A|` compatible earlier states. Evaluating a
candidate is one evaluation of the local constraint and one addition of costs. -/
def candidates (alph : List A) (n : ℕ) (T : (Fin P.m → A) → Option (C × (ℕ → A)))
    (s : Fin P.m → A) : List (Option (C × (ℕ → A))) :=
  alph.map fun b => P.extend n (P.push s b) (T (P.older (P.push s b)))

theorem step_eq_best_candidates (alph : List A) (n : ℕ)
    (T : (Fin P.m → A) → Option (C × (ℕ → A))) (s : Fin P.m → A) :
    P.step alph n T s = best (P.candidates alph n T s) :=
  rfl

theorem length_allStates (alph : List A) : ∀ k, (allStates alph k).length = alph.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp [allStates, List.length_flatMap, length_allStates alph k, pow_succ, mul_comm]

variable [DecidableEq A]

/-- **The Viterbi tables with a step counter**: the memoised tables of `Trellis.table`, together
with the number of candidates evaluated to compute them (each table entry of a step is the best
of its candidates, and each entry is computed once). -/
def tableW (alph : List A) : ℕ → ((Fin P.m → A) → Option (C × (ℕ → A))) × ℕ
  | 0 => (P.init, 0)
  | n + 1 =>
    (memo (allStates alph P.m) (P.step alph n (tableW alph n).1),
      (tableW alph n).2 +
        ((allStates alph P.m).map fun s => (P.candidates alph n (tableW alph n).1 s).length).sum)

theorem tableW_fst (alph : List A) : ∀ n, (P.tableW alph n).1 = P.table alph n
  | 0 => rfl
  | n + 1 => by rw [tableW, table, tableW_fst alph n]

/-- **The number of candidates evaluated by the first `n` steps** is `n |A|^{m+1}`. -/
theorem tableW_snd (alph : List A) : ∀ n, (P.tableW alph n).2 = n * alph.length ^ (P.m + 1)
  | 0 => by simp [tableW]
  | n + 1 => by
    simp [tableW, tableW_snd alph n, candidates, length_allStates, pow_succ]
    ring

/-- The Viterbi decoder with its step counter: the tables of `n` steps and a final scan of the
`|A|^m` entries of the last table. -/
def decodeW (alph : List A) (n : ℕ) : Option (C × (ℕ → A)) × ℕ :=
  (best ((allStates alph P.m).map (P.tableW alph n).1),
    (P.tableW alph n).2 + (allStates alph P.m).length)

/-- The counted decoder computes the Viterbi decoder. -/
theorem decodeW_fst (alph : List A) (n : ℕ) : (P.decodeW alph n).1 = P.decode alph n := by
  rw [decodeW, decode, tableW_fst]

/-- **The Viterbi algorithm runs in linear time** (Gottesman, p. 150): decoding `n` steps
evaluates exactly `n |A|^{m+1} + |A|^m` candidates. -/
theorem decodeW_snd (alph : List A) (n : ℕ) :
    (P.decodeW alph n).2 = n * alph.length ^ (P.m + 1) + alph.length ^ P.m := by
  rw [decodeW, tableW_snd, length_allStates]

/-- The cost is at most `(n + 1) |A|^{m+1}`: linear in the length `n` for a fixed alphabet and
memory. -/
theorem decodeW_snd_le (alph : List A) (halph : alph ≠ []) (n : ℕ) :
    (P.decodeW alph n).2 ≤ (n + 1) * alph.length ^ (P.m + 1) := by
  rw [decodeW_snd, add_mul, one_mul, pow_succ]
  have : 1 ≤ alph.length := List.length_pos_iff.2 halph
  nlinarith [Nat.zero_le (alph.length ^ P.m)]

end Viterbi.Trellis

namespace Convolutional.QConvCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (Q : QConvCode ι κ)

/-- **The quantum Viterbi decoder runs in linear time** (Gottesman, Algorithm 9.2 and p. 150):
on the code terminated to `W` blocks of `r` qubits with memory `m`, it evaluates
`W 4^{r (m+1)} + 4^{r m}` candidates (the alphabet is the `4^r` Paulis on a block), and its
output is that of the counted algorithm. -/
theorem viterbiDecode_cost (m W : ℕ) (σ : Q.FitsIn 0 W → F2) :
    ((Q.syndTrellis m W σ).decodeW (Finset.univ : Finset (Symp ι F2)).toList W).2 =
      W * 4 ^ (Fintype.card ι * (m + 1)) + 4 ^ (Fintype.card ι * m) ∧
    Q.viterbiDecode m W σ =
      ((Q.syndTrellis m W σ).decodeW (Finset.univ : Finset (Symp ι F2)).toList W).1.map
        fun p => (p.1, ofSeq W p.2) := by
  refine ⟨?_, by rw [Viterbi.Trellis.decodeW_fst]; rfl⟩
  rw [Viterbi.Trellis.decodeW_snd, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
    Fintype.card_sum, ZMod.card, ← two_mul, pow_mul, pow_mul, pow_mul]
  norm_num

end Convolutional.QConvCode

/-! ### The size of the stabilizer encoding circuit -/

namespace Convolutional.Frame

open CliffordRelabel

variable {ι : Type*} {m : ℕ}

/-- The window of the blocks `o, …, o + m` among `W` blocks. -/
def winEmb {W : ℕ} (o : ℕ) (h : o + m + 1 ≤ W) : Fin (m + 1) × ι ↪ Fin W × ι :=
  ⟨fun p => (⟨o + p.1, by omega⟩, p.2), fun p q hpq => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
    exact Prod.ext (Fin.ext (by omega)) hpq.2⟩

@[simp] theorem winEmb_apply {W : ℕ} (o : ℕ) (h : o + m + 1 ≤ W) (p : Fin (m + 1) × ι) :
    winEmb o h p = (⟨o + p.1, by omega⟩, p.2) := rfl

theorem toSymp_extP_winEmb {W : ℕ} (o : ℕ) (h : o + m + 1 ≤ W)
    (Q : Pauli (Fin (m + 1) × ι)) :
    (extP (winEmb o h) Q).toSymp = windowSymp 0 W (place o Q.toSymp) := by
  refine Symp.ext_block fun t => ?_
  rw [block_windowSymp, zero_add, blk_place]
  split_ifs with ht
  · have hp : ∀ i, ((t, i) : Fin W × ι) = winEmb o h (⟨(t - o : ℤ).toNat, by omega⟩, i) :=
      fun i => Prod.ext (Fin.ext (by simp only [winEmb_apply]; omega)) rfl
    funext u
    rcases u with i | i
    · simp only [Symp.block_apply_inl]
      rw [hp i]
      exact extend_apply_emb _ _ _
    · simp only [Symp.block_apply_inr]
      rw [hp i]
      exact extend_apply_emb _ _ _
  · have hn : ∀ i p, winEmb o h p ≠ ((t, i) : Fin W × ι) := fun i p hp => by
      have := congrArg (fun q => (q.1 : ℕ)) hp
      simp only [winEmb_apply] at this
      omega
    funext u
    rcases u with i | i
    · simp [Symp.block_apply_inl, extP, GenPauli.toSymp, Symp.mk,
        extend_apply_of_not _ (hn i)]
    · simp [Symp.block_apply_inr, extP, GenPauli.toSymp, Symp.mk,
        extend_apply_of_not _ (hn i)]

theorem toSymp_comapP_winEmb {W : ℕ} (o : ℕ) (h : o + m + 1 ≤ W) {P : Pauli (Fin W × ι)}
    {v : Symp ι F2[ℤ]} (hP : P.toSymp = windowSymp 0 W v) :
    (comapP (winEmb o h) P).toSymp = windowSymp o (m + 1) v := by
  funext u
  have hx : ∀ q, P.x q = windowSymp 0 W v (Sum.inl q) := fun q => by rw [← hP]; rfl
  have hz : ∀ q, P.z q = windowSymp 0 W v (Sum.inr q) := fun q => by rw [← hP]; rfl
  rcases u with ⟨b, i⟩ | ⟨b, i⟩
  · change P.x (winEmb o h (b, i)) = _
    rw [hx]
    simp [windowSymp]
  · change P.z (winEmb o h (b, i)) = _
    rw [hz]
    simp [windowSymp]

theorem apply_append_circ {κ : Type*} [Fintype κ] [DecidableEq κ] (C D : CliffordCircuit κ)
    (P : Pauli κ) :
    CliffordCircuit.apply (C ++ D) P = CliffordCircuit.apply D (CliffordCircuit.apply C P) := by
  simp [CliffordCircuit.apply, List.foldl_append]

theorem neg_symp_fin {κ : Type*} (y : Symp κ F2) : -y = y :=
  funext fun u => ZMod.neg_eq_self_mod_two (y u)

/-- The encoding circuit `E_N = U_N ⋯ U_0` on the first `W` blocks, from a circuit `C` for `U`:
`N + 1` copies of `C` placed on the windows `0, 1, …, N`. -/
def encCirc (C : CliffordCircuit (Fin (m + 1) × ι)) {W : ℕ} :
    (N : ℕ) → N + m + 1 ≤ W → CliffordCircuit (Fin W × ι)
  | 0, h => mapCirc (winEmb 0 h) C
  | N + 1, h => encCirc C N (by omega) ++ mapCirc (winEmb (N + 1) h) C

theorem length_encCirc (C : CliffordCircuit (Fin (m + 1) × ι)) {W : ℕ} :
    ∀ (N : ℕ) (h : N + m + 1 ≤ W), (encCirc C N h).length = (N + 1) * C.length
  | 0, h => by simp [encCirc]
  | N + 1, h => by
    rw [encCirc, List.length_append, length_encCirc C N, length_mapCirc]; ring

variable [Fintype ι] [DecidableEq ι] (F : Frame ι m)

/-- **One step of the encoding circuit is a relabelled circuit for `U`**: if the circuit `C`
acts on the Paulis of the window as `U`, then `C` placed on the blocks `o, …, o + m` acts on the
Paulis of the first `W` blocks as the step `U_o` of `Frame.enc`. -/
theorem toSymp_mapCirc_winEmb {C : CliffordCircuit (Fin (m + 1) × ι)}
    (hC : ∀ Q, (CliffordCircuit.apply C Q).toSymp = F.U Q.toSymp) {W : ℕ} (o : ℕ)
    (h : o + m + 1 ≤ W) {P : Pauli (Fin W × ι)} {v : Symp ι F2[ℤ]}
    (hP : P.toSymp = windowSymp 0 W v) :
    (CliffordCircuit.apply (mapCirc (winEmb o h) C) P).toSymp =
      windowSymp 0 W (F.act o v) := by
  rw [toSymp_mapCirc_apply, toSymp_extP_winEmb, toSymp_extP_winEmb, hC,
    toSymp_comapP_winEmb o h hP, hP, act, map_add, place_add, map_add, sub_eq_add_neg,
    neg_symp_fin]
  abel

theorem toSymp_encCirc {C : CliffordCircuit (Fin (m + 1) × ι)}
    (hC : ∀ Q, (CliffordCircuit.apply C Q).toSymp = F.U Q.toSymp) {W : ℕ} :
    ∀ (N : ℕ) (h : N + m + 1 ≤ W) {P : Pauli (Fin W × ι)} {v : Symp ι F2[ℤ]},
      P.toSymp = windowSymp 0 W v →
        (CliffordCircuit.apply (encCirc C N h) P).toSymp = windowSymp 0 W (F.enc N v)
  | 0, h, P, v, hP => F.toSymp_mapCirc_winEmb hC 0 h hP
  | N + 1, h, P, v, hP => by
    rw [encCirc, apply_append_circ]
    exact F.toSymp_mapCirc_winEmb hC (N + 1) h (toSymp_encCirc hC N (by omega) hP)

/-- **The encoding circuit of a stabilizer convolutional code has linear size** (Gottesman,
Section 9.2.2, p. 150: "by definition they have linear-time encoding algorithms"). For an
encoder frame with window `U` on `n = (m + 1) |ι|` qubits there is a circuit `C` of at most
`n (5n + 6)` Hadamard, phase, controlled-NOT and controlled-`Z` gates for `U` (Procedure 6.5), and
for all `N` and `W ≥ N + m + 1` the `N + 1` copies of `C` placed on the windows `0, …, N` form a
circuit of `(N + 1) |C| ≤ (N + 1) n (5n + 6)` gates that acts on the Paulis of the first `W`
blocks as the encoding circuit `E_N = U_N ⋯ U_0` (`Frame.enc`): the gate count is linear in the
number of encoded blocks, against `O(n²)` for a generic stabilizer code. -/
theorem exists_encCirc :
    ∃ C : CliffordCircuit (Fin (m + 1) × ι),
      C.length ≤ (m + 1) * Fintype.card ι * (5 * ((m + 1) * Fintype.card ι) + 6) ∧
      ∀ (N W : ℕ) (h : N + m + 1 ≤ W), (encCirc C N h).length = (N + 1) * C.length ∧
        ∀ (P : Pauli (Fin W × ι)) (v : Symp ι F2[ℤ]), P.toSymp = windowSymp 0 W v →
          (CliffordCircuit.apply (encCirc C N h) P).toSymp = windowSymp 0 W (F.enc N v) := by
  set A := LinearMap.toMatrix' F.U
  have hA : A ∈ Matrix.symplecticGroup (Fin (m + 1) × ι) F2 := by
    rw [Symp.mem_symplecticGroup_iff]
    intro v w
    simp only [A, LinearMap.toMatrix'_mulVec]
    exact F.form_U v w
  obtain ⟨C, hlen, -, hCA⟩ := CliffordCircuit.realizes_of_mem hA
  have hC : ∀ Q, (CliffordCircuit.apply C Q).toSymp = F.U Q.toSymp := fun Q => by
    rw [← CliffordCircuit.toPauliAut_apply, PauliAut.toSymp_apply, hCA, LinearMap.toMatrix'_mulVec]
  refine ⟨C, ?_, fun N W h => ⟨length_encCirc C N h, fun P v hP => F.toSymp_encCirc hC N h hP⟩⟩
  simpa [Fintype.card_prod, Fintype.card_fin] using hlen

end Convolutional.Frame
