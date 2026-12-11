/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConvolutionalDecoding
import FTQCLean.Quantum.Code.Basic

/-!
# Encoding circuits of quantum convolutional codes and the constant-distance bound

**Encoding circuits** (Gottesman, Definition 9.3). A convolutional encoder applies the same
finite-memory unitary `U` again and again: at step `o` it acts on the `t` most recent qubits,
which are the `t - r` memory qubits left by the previous step and `r` new qubits carrying `s`
logical qubits and `r - s` ancillas in `|0⟩`. For a stabilizer code `U` is a Clifford, and we
work with its action on Paulis, a symplectic map. We take the window of `U` to be `m + 1`
whole blocks of `r` qubits (`t ≤ (m + 1) r`; a `t`-qubit `U` is extended by the identity): the
new block is the last one, the first `m` blocks hold the memory. The encoder on the infinite
chain of blocks is the composite `E_N = U_N ⋯ U_1 U_0`, where `U_o` is `U` applied to the blocks
`o, …, o + m`.

The main theorem (`Frame.enc_place_newIn`) says that this circuit produces the shift-invariant
stabilizer: if `U` leaves unchanged what it has produced when, `k = 1, …, m` steps later, it
sees it again in its memory (the book's requirement that `U_i` "leave the generators and logical
Paulis created by the previous `U_{i-1}` unchanged"), then the input `Z` on an ancilla of step
`o` (and the input `X`, `Z` on a logical qubit of step `o`) leave the circuit as the shift
`D^o g` of one fixed polynomial Pauli `g = U(Z_a)` (resp. `U(X_l)`, `U(Z_l)`). Since the circuit
preserves commutation, `g_a(D) ⊙ g_b(D⁻¹)` is the constant polynomial `c(Z_a, Z_b) = 0`, so the
outputs are the generators of a `QConvCode` (`Frame.toQConvCode`) with `s` conjugate pairs of
logical operators per block.

**Explicit encoders for Tables 9.2 and 9.3.** For Table 9.2 we take the book's Clifford on
`t = 7` qubits, eqs. (9.5)–(9.12) (with (9.9) corrected, see below), completed to a symplectic
map; the code it produces is the code of Table 9.2 up to the relabelling of the qubits that
moves the block boundary by two qubits (`Table92Enc.map_stabModule`). For Table 9.3 (`t = 6`,
not given in the book) we construct a Clifford producing exactly the generators and logical
operators of the table.

**The distance bound** (Gottesman, Proposition 9.3). The proof in the book splits the encoder
for a long code as `U_C U_B U_A`, where `U_A` does not touch the logical qubits `k_i + 1, …,
k_{i'}`, `U_B` acts on the `t` memory qubits and the following blocks up to `n_{i''}`, and `U_C`
acts after the erased region `R` of `r (i' - i)` qubits. Its core is linear algebra, which we
prove for any (not necessarily stabilizer) code whose codewords have this form
(`card_le_of_detects_bottleneck`): if all operators on `R` are detectable, the `2^{s (i' - i)}`
encoded states of the varying logical qubits give pairwise orthogonal nonzero vectors in a space
of dimension at most `2^t · 2^t · 2^{r ⌈t / r⌉}` — the Schmidt rank of `U_A |0…0⟩` across the
memory cut is at most `2^t`, which here appears as the `2^t` columns of its flattening. Hence
`s (i' - i) ≤ 2t + r ⌈t/r⌉ < 3t + r`, and erasing `r ⌈(3t + r)/s⌉` qubits is not correctable
(`not_detects_of_bottleneck`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2, Definition 9.3 (p. 146), Figure 9.2, eqs. (9.5)–(9.12) (p. 149), Tables 9.2 and
9.3 (p. 148), Proposition 9.3 and its proof (pp. 151–152).

## Main definitions

* `Convolutional.place`: a Pauli on a window of `m + 1` blocks placed on the infinite chain.
* `Convolutional.Frame`: a symplectic encoder frame; `Frame.act`, `Frame.enc`: one step and the
  composite encoding circuit; `Frame.out`: the polynomial Pauli produced from an input.
* `Frame.toQConvCode`: the convolutional code produced by an encoder.
* `Convolutional.linOfImages`: a linear map given by the images of the basis vectors.
* `Convolutional.monomial`: relabellings of the qubits of a block with delays;
  `Table92Enc.shift2` moves the block boundary by two qubits.
* `Table92Enc.frame`, `Table93Enc.frame`: encoders for Tables 9.2 and 9.3, and the codes
  `Table92Enc.code`, `Table93Enc.code` they produce.
* `Convolutional.opR`, `Convolutional.opC`, `Convolutional.bottleneckState`: the operators on
  the erased region, the unitary `U_C`, and the encoded states in the proof of
  Proposition 9.3.

## Main statements

* `Frame.pairing_act`, `Frame.pairing_enc`: the circuit preserves commutation.
* `Frame.enc_place_newIn`: **the encoding circuit produces the shift-invariant stabilizer**.
* `Frame.polyForm_out`: `out(p)(D) ⊙ out(q)(D⁻¹) = c(p, q)`.
* `Frame.isLogical_out`, `Frame.polyForm_out_xAt_zAt`: logical operators.
* `Convolutional.form_linOfImages`, `Convolutional.polyForm_monomial`.
* `Table92Enc.eq_9_5` … `Table92Enc.eq_9_12`: the book's equations; `Table92Enc.fixes_zAt`:
  the book's requirement on `U`; `Table92Enc.shift2_gen`, `Table92Enc.map_stabModule`: the
  encoder produces the code of Table 9.2; `Table92Enc.polyForm_out_xAt_zAt`: its logical pair.
* `Table93Enc.code_gen`, `Table93Enc.out_logical`: the encoder of Table 9.3 produces exactly
  the generators and logical operators of the table.
* `Convolutional.card_le_of_detects_bottleneck`, `Convolutional.not_detects_of_bottleneck`:
  Proposition 9.3.

## Book errata

* Eq. (9.9) has the same left-hand side `I ⊗ I ⊗ I ⊗ Z ⊗ I ⊗ I ⊗ I` as eq. (9.8); it must be
  `I ⊗ I ⊗ Z ⊗ I ⊗ I ⊗ I ⊗ I` (the third qubit is an ancilla), as the commutation relations
  force.
* The encoder of eqs. (9.5)–(9.12) produces the code of Table 9.2 with its blocks starting two
  qubits later than in the table.
* In the proof of Proposition 9.3 the number of orthogonal states `|φ_x⟩` is `2^{k_{i'} - k_i}`
  (not `k_{i'} - k_i`), to be compared with the dimension `2^{2t + r⌈t/r⌉}`; the projector
  `E = |0…0⟩⟨0…0|` may annihilate all codewords, so one must use a basis state `|b⟩` with
  `⟨ψ|E_b|ψ⟩ ≠ 0`, which exists since these projectors sum to the identity; and the argument
  bounds the distance by `c` (not `< c`), and only for the codes `Q_j` with `j` large enough —
  the first codes `Q_j` contain the arbitrary block code produced by `W`.
-/

open Finset Matrix Module
open scoped AddMonoidAlgebra

noncomputable section

namespace Convolutional

/-! ### Placing a window of blocks on the infinite chain -/

section Place

variable {ι : Type*} {m : ℕ}

/-- The Pauli on the window of blocks `0, …, m` placed on the blocks `o, …, o + m` of the
infinite chain. -/
def place (o : ℤ) (w : Symp (Fin (m + 1) × ι) F2) : Symp ι F2[ℤ] :=
  fun u => ∑ b : Fin (m + 1), w (Sum.map (Prod.mk b) (Prod.mk b) u) • delay (o + b)

theorem place_add (o : ℤ) (w w' : Symp (Fin (m + 1) × ι) F2) :
    place o (w + w') = place o w + place o w' := by
  funext u; simp [place, add_smul, Finset.sum_add_distrib]

@[simp] theorem place_zero (o : ℤ) : place o (0 : Symp (Fin (m + 1) × ι) F2) = 0 := by
  funext u; simp [place]

theorem place_delay (o c : ℤ) (w : Symp (Fin (m + 1) × ι) F2) :
    place (o + c) w = delay c • place o w := by
  funext u
  simp only [place, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, ← delay_add]; congr 2; ring

/-- The window `[a, a + W)` of the blocks `o, …, o + m`: the blocks `a - o + t`. -/
theorem blk_place (o : ℤ) (w : Symp (Fin (m + 1) × ι) F2) (g : ℤ) :
    blk (place o w) g = if h : o ≤ g ∧ g ≤ o + m then
      Symp.block ⟨(g - o).toNat, by omega⟩ w else 0 := by
  classical
  funext u
  simp only [blk_apply, place, coeff_finset_sum, AddMonoidAlgebra.coeff_smul, coeff_delay,
    Finsupp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(g - o).toNat, by omega⟩ (fun b _ hb => by
      rw [ite_eq_right fun h' => hb (Fin.ext (by simp; omega))]) (by simp)]
    rw [ite_eq_left (by simp; omega)]
    rcases u with i | i <;> rfl
  · exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h' => h (by omega)

theorem blk_place_of_not {o g : ℤ} (w : Symp (Fin (m + 1) × ι) F2)
    (h : ¬(o ≤ g ∧ g ≤ o + m)) : blk (place o w) g = 0 := by
  rw [blk_place, dite_eq_right h]

theorem supportedIn_place (o : ℤ) (w : Symp (Fin (m + 1) × ι) F2) :
    SupportedIn (place o w) o (m + 1) := fun u k hk => by
  by_contra h
  apply hk
  have := congrFun (blk_place_of_not w (o := o) (g := k) (by push_cast at h ⊢; omega)) u
  simpa using this

/-- The window `k` blocks later of a window: its blocks `k, …, m` moved to `0, …, m - k`. -/
def shiftDown (k : ℕ) (w : Symp (Fin (m + 1) × ι) F2) : Symp (Fin (m + 1) × ι) F2 :=
  fun u => Sum.elim (fun q : Fin (m + 1) × ι => if h : q.1 + k ≤ m then
      w (Sum.inl (⟨q.1 + k, by omega⟩, q.2)) else 0)
    (fun q : Fin (m + 1) × ι => if h : q.1 + k ≤ m then
      w (Sum.inr (⟨q.1 + k, by omega⟩, q.2)) else 0) u

theorem _root_.Symp.ext_block {κ : Type*} {v w : Symp (κ × ι) F2}
    (h : ∀ b, Symp.block b v = Symp.block b w) : v = w := by
  funext u
  rcases u with ⟨b, i⟩ | ⟨b, i⟩
  · exact congrFun (h b) (Sum.inl i)
  · exact congrFun (h b) (Sum.inr i)

theorem block_shiftDown (k : ℕ) (w : Symp (Fin (m + 1) × ι) F2) (b : Fin (m + 1)) :
    Symp.block b (shiftDown k w) =
      if h : (b : ℕ) + k ≤ m then Symp.block ⟨b + k, by omega⟩ w else 0 := by
  funext u
  rcases u with i | i <;> simp only [shiftDown, Symp.block_apply_inl, Symp.block_apply_inr,
    Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl

theorem windowSymp_place (o : ℤ) (k : ℕ) (w : Symp (Fin (m + 1) × ι) F2) :
    windowSymp (o + k) (m + 1) (place o w) = shiftDown k w := by
  refine Symp.ext_block fun b => ?_
  rw [block_windowSymp, blk_place, block_shiftDown]
  by_cases h : (b : ℕ) + k ≤ m
  · rw [dite_eq_left (by omega), dite_eq_left h]
    congr 2; ext; simp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right h]

theorem windowSymp_place_self (o : ℤ) (w : Symp (Fin (m + 1) × ι) F2) :
    windowSymp o (m + 1) (place o w) = w := by
  have := windowSymp_place o 0 w
  rw [Nat.cast_zero, add_zero] at this
  rw [this]
  refine Symp.ext_block fun b => ?_
  rw [block_shiftDown, dite_eq_left (by omega)]
  rfl

end Place

/-! ### Encoder frames and the encoding circuit -/

section Frame

variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem add_add_self_vec {κ : Type*} (x y : Symp κ F2) : x + (y + x) = y := by
  funext u
  simp only [Pi.add_apply]
  rw [add_comm (y u), ← add_assoc, F2.add_self, zero_add]

/-- The symplectic form of the windows of two Paulis is the sum over the blocks of the window. -/
theorem form_windowSymp_eq_sum (v w : Symp ι F2[ℤ]) (o : ℤ) :
    Symp.form (windowSymp o (m + 1) v) (windowSymp o (m + 1) w) =
      ∑ g ∈ Finset.Ico o (o + (m + 1 : ℕ)), Symp.form (blk v g) (blk w g) := by
  classical
  rw [Symp.form_eq_sum_block, ← image_window_eq,
    Finset.sum_image fun x _ y _ h => Fin.ext (by simpa using h)]
  simp only [block_windowSymp]

/-- A symplectic **encoder frame** with memory `m` blocks (Gottesman, Definition 9.3, for a
stabilizer code): the action on Paulis of a Clifford `U` on a window of `m + 1` blocks, whose
last block receives the `r` new qubits and whose first `m` blocks hold the memory. -/
structure Frame (ι : Type*) [Fintype ι] (m : ℕ) where
  /-- The action of the Clifford `U` on the Paulis of the window. -/
  U : Symp (Fin (m + 1) × ι) F2 →ₗ[F2] Symp (Fin (m + 1) × ι) F2
  /-- `U` preserves commutation. -/
  form_U : ∀ v w, Symp.form (U v) (U w) = Symp.form v w

namespace Frame

variable (F : Frame ι m)

/-- One step of the encoding circuit: `U` applied to the blocks `o, …, o + m` of a Pauli of the
infinite chain. -/
def act (o : ℤ) (v : Symp ι F2[ℤ]) : Symp ι F2[ℤ] :=
  v + place o (F.U (windowSymp o (m + 1) v) + windowSymp o (m + 1) v)

theorem windowSymp_act (o : ℤ) (v : Symp ι F2[ℤ]) :
    windowSymp o (m + 1) (F.act o v) = F.U (windowSymp o (m + 1) v) := by
  rw [act, map_add, windowSymp_place_self, add_add_self_vec]

theorem act_of_fixed {o : ℤ} {v : Symp ι F2[ℤ]}
    (h : F.U (windowSymp o (m + 1) v) = windowSymp o (m + 1) v) : F.act o v = v := by
  rw [act, h, F2.vec_add_self, place_zero, add_zero]

theorem blk_act_of_not {o g : ℤ} (v : Symp ι F2[ℤ]) (hg : ¬(o ≤ g ∧ g ≤ o + m)) :
    blk (F.act o v) g = blk v g := by
  rw [act, blk_add, blk_place_of_not _ hg, add_zero]

/-- **Each step of the circuit preserves commutation.** -/
theorem pairing_act (o : ℤ) (v w : Symp ι F2[ℤ]) :
    pairing (F.act o v) (F.act o w) = pairing v w := by
  classical
  set I := Finset.Ico o (o + (m + 1 : ℕ))
  set T := I ∪ supp v
  have hI : ∀ g, g ∉ I → ¬(o ≤ g ∧ g ≤ o + m) := fun g hg h =>
    hg (Finset.mem_Ico.2 ⟨h.1, by push_cast; omega⟩)
  have hT1 : ∀ g ∉ T, Symp.form (blk (F.act o v) g) (blk (F.act o w) g) = 0 := fun g hg => by
    rw [Finset.mem_union, not_or] at hg
    rw [F.blk_act_of_not v (hI g hg.1), blk_eq_zero_of_notMem_supp hg.2, map_zero,
      LinearMap.zero_apply]
  have hT2 : ∀ g ∉ T, Symp.form (blk v g) (blk w g) = 0 := fun g hg => by
    rw [Finset.mem_union, not_or] at hg
    rw [blk_eq_zero_of_notMem_supp hg.2, map_zero, LinearMap.zero_apply]
  have hIT : I ⊆ T := Finset.subset_union_left
  rw [pairing_eq_sum_of T hT1, pairing_eq_sum_of T hT2, ← Finset.sum_sdiff hIT,
    ← Finset.sum_sdiff hIT, ← form_windowSymp_eq_sum, ← form_windowSymp_eq_sum,
    windowSymp_act, windowSymp_act, F.form_U]
  congr 1
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mem_sdiff] at hg
  rw [F.blk_act_of_not v (hI g hg.2), F.blk_act_of_not w (hI g hg.2)]

/-- The encoding circuit `E_N = U_N ⋯ U_1 U_0` on the infinite chain of blocks (Gottesman,
Definition 9.3 and Figure 9.2). -/
def enc : ℕ → Symp ι F2[ℤ] → Symp ι F2[ℤ]
  | 0 => F.act 0
  | N + 1 => fun v => F.act (N + 1 : ℕ) (enc N v)

/-- **The encoding circuit preserves commutation.** -/
theorem pairing_enc (N : ℕ) (v w : Symp ι F2[ℤ]) :
    pairing (F.enc N v) (F.enc N w) = pairing v w := by
  induction N with
  | zero => exact F.pairing_act 0 v w
  | succ N ih => simp only [enc]; rw [F.pairing_act, ih]

omit [Fintype ι] in
/-- A Pauli `p` on the new block, as a Pauli on the window. -/
def newIn (p : Symp ι F2) : Symp (Fin (m + 1) × ι) F2 :=
  Sum.elim (fun q => if q.1 = Fin.last m then p (Sum.inl q.2) else 0)
    (fun q => if q.1 = Fin.last m then p (Sum.inr q.2) else 0)

omit [Fintype ι] in
theorem block_newIn (p : Symp ι F2) (b : Fin (m + 1)) :
    Symp.block b (newIn (m := m) p) = if b = Fin.last m then p else 0 := by
  funext u
  rcases u with i | i <;> simp only [newIn, Symp.block_apply_inl, Symp.block_apply_inr,
    Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl

omit [Fintype ι] in
theorem blk_place_newIn (o : ℤ) (p : Symp ι F2) (g : ℤ) :
    blk (place o (newIn (m := m) p)) g = if g = o + m then p else 0 := by
  rw [blk_place]
  split_ifs with h1 h2 h2
  · rw [block_newIn, ite_eq_left (Fin.ext (by simp; omega))]
  · rw [block_newIn, ite_eq_right fun h => h2 (by
      have := congrArg Fin.val h; simp at this; omega)]
  · exact absurd ⟨by omega, by omega⟩ h1
  · rfl

/-- The polynomial Pauli produced by the circuit from the input `p` on the new block at step
`0`: `U(p)` read as a Pauli on the blocks `0, …, m`. -/
def out (p : Symp ι F2) : Symp ι F2[ℤ] := place 0 (F.U (newIn p))

/-- `U` leaves unchanged what it produced from the input `p`, whenever it sees it again in its
memory `k = 1, …, m` steps later (Gottesman, p. 149: "This Clifford will then leave the
generators and logical Paulis created by the previous `U_{i-1}` unchanged"). -/
def Fixes (p : Symp ι F2) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → F.U (shiftDown k (F.U (newIn p))) = shiftDown k (F.U (newIn p))

omit [Fintype ι] in
theorem shiftDown_eq_zero {k : ℕ} (hk : m < k) (w : Symp (Fin (m + 1) × ι) F2) :
    shiftDown k w = 0 :=
  Symp.ext_block fun b => by rw [block_shiftDown, dite_eq_right (by omega), map_zero]

omit [Fintype ι] in
theorem windowSymp_place_newIn_of_lt {o o' : ℤ} (h : o' < o) (p : Symp ι F2) :
    windowSymp o' (m + 1) (place o (newIn (m := m) p)) = 0 :=
  Symp.ext_block fun b => by
    rw [block_windowSymp, blk_place_newIn, ite_eq_right (by omega), map_zero]

/-- **The encoding circuit produces the shift-invariant stabilizer** (Gottesman,
Definition 9.3 and pp. 146–149). If `U` fixes what it produced from the input `p`, then the
input `p` on the new block of step `o` leaves the circuit `E_N` (`N ≥ o`) as the shift by `o`
blocks of the fixed polynomial Pauli `U(p)`: the earlier steps do not touch it, step `o` turns
it into `U(p)`, and the later steps leave it unchanged. -/
theorem enc_place_newIn {p : Symp ι F2} (hp : F.Fixes p) {o N : ℕ} (ho : o ≤ N) :
    F.enc N (place o (newIn (m := m) p)) = delay (o : ℤ) • F.out p := by
  set x := place (o : ℤ) (newIn (m := m) p)
  set g := F.U (newIn p)
  rw [out, ← place_delay, zero_add]
  have c1 : ∀ o' : ℤ, o' < o → F.act o' x = x := fun o' h => F.act_of_fixed (by
    rw [windowSymp_place_newIn_of_lt h, map_zero])
  have c2 : F.act o x = place o g := by
    rw [act, windowSymp_place_self, ← place_add, add_add_self_vec]
  have c3 : ∀ k : ℕ, 1 ≤ k → F.act ((o : ℤ) + k) (place o g) = place o g := fun k hk =>
    F.act_of_fixed (by
      rw [windowSymp_place]
      rcases le_or_gt k m with hkm | hkm
      · exact hp k hk hkm
      · rw [shiftDown_eq_zero hkm, map_zero])
  have key : ∀ N, (N < o → F.enc N x = x) ∧ (o ≤ N → F.enc N x = place o g) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun h => c1 0 (by exact_mod_cast h), fun h => ?_⟩
      have : o = 0 := by omega
      subst this
      simpa [enc] using c2
    | succ N ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [enc]; rw [ih.1 (by omega)]; exact c1 _ (by exact_mod_cast h)
      · simp only [enc]
        rcases eq_or_lt_of_le h with h' | h'
        · rw [ih.1 (by omega), ← h']; exact c2
        · rw [ih.2 (by omega)]
          have := c3 (N + 1 - o) (by omega)
          rwa [show (o : ℤ) + ((N + 1 - o : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) by push_cast; omega]
            at this
  exact (key N).2 ho

/-- The commutation of two inputs on the new blocks of steps `o` and `o'`. -/
theorem pairing_place_newIn (o o' : ℤ) (p q : Symp ι F2) :
    pairing (place o (newIn (m := m) p)) (place o' (newIn (m := m) q)) =
      if o = o' then Symp.form p q else 0 := by
  rw [pairing_eq_sum_of {o + m} fun g hg => by
    rw [blk_place_newIn, ite_eq_right (by simpa using hg), map_zero, LinearMap.zero_apply],
    Finset.sum_singleton, blk_place_newIn, blk_place_newIn, ite_eq_left rfl]
  split_ifs with h h' h' <;> first | rfl | omega | simp

/-- **The outputs of the circuit commute as their inputs**: `out(p)(D) ⊙ out(q)(D⁻¹)` is the
constant polynomial `c(p, q)`. -/
theorem polyForm_out {p q : Symp ι F2} (hp : F.Fixes p) (hq : F.Fixes q) :
    polyForm (F.out p) (F.out q) = Symp.form p q • (1 : F2[ℤ]) := by
  refine ext_coeff fun k => ?_
  rw [coeff_polyForm]
  set o : ℕ := k.natAbs
  set o' : ℕ := (o + k).toNat
  have ho' : (o' : ℤ) = o + k := by simp only [o', o]; omega
  have h1 := pairing_delay_smul (F.out p) (F.out q) (o : ℤ) (o' : ℤ)
  rw [← F.enc_place_newIn hp (o := o) (N := o + o') (by omega),
    ← F.enc_place_newIn hq (o := o') (N := o + o') (by omega), F.pairing_enc,
    pairing_place_newIn, show (o' : ℤ) - o = k by omega] at h1
  rw [← h1]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_one_int, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  congr 1
  apply propext
  constructor
  · intro h; have : (o : ℤ) = o' := by exact_mod_cast h
    omega
  · intro h; exact_mod_cast (show (o : ℤ) = o' by omega)

/-- The Pauli `Z` on the qubit `i` of a block. -/
def zAt [DecidableEq ι] (i : ι) : Symp ι F2 := Symp.mk 0 (Pi.single i 1)

/-- The Pauli `X` on the qubit `i` of a block. -/
def xAt [DecidableEq ι] (i : ι) : Symp ι F2 := Symp.mk (Pi.single i 1) 0

variable [DecidableEq ι]

theorem form_zAt_zAt (i j : ι) : Symp.form (zAt i) (zAt j) = 0 := by simp [zAt]

theorem form_xAt_xAt (i j : ι) : Symp.form (xAt i) (xAt j) = 0 := by simp [xAt]

theorem form_xAt_zAt (i j : ι) : Symp.form (xAt i) (zAt j) = if i = j then 1 else 0 := by
  simp only [xAt, zAt, Symp.form_mk, zero_dotProduct, zero_sub, single_dotProduct, one_mul,
    Pi.single_apply, F2.neg_eq]

/-- **The convolutional code produced by an encoder** (Gottesman, Definition 9.3): the
generators are the outputs `M_a = U(Z_a)` of the ancillas `a` of the new block. -/
def toQConvCode {κ : Type*} (anc : κ → ι) (hfix : ∀ a, F.Fixes (zAt (anc a))) :
    QConvCode ι κ where
  gen a := F.out (zAt (anc a))
  polyForm_gen a b := by rw [F.polyForm_out (hfix a) (hfix b), form_zAt_zAt, zero_smul]

/-- The ancilla inputs of step `o` leave the circuit as the shifted generators `D^o M_a`. -/
theorem enc_place_zAt {κ : Type*} (anc : κ → ι) (hfix : ∀ a, F.Fixes (zAt (anc a))) (a : κ)
    {o N : ℕ} (ho : o ≤ N) :
    F.enc N (place o (newIn (m := m) (zAt (anc a)))) =
      delay (o : ℤ) • (F.toQConvCode anc hfix).gen a :=
  F.enc_place_newIn (hfix a) ho

/-- An input commuting with the ancilla inputs gives a logical operator of the code. -/
theorem isLogical_out {κ : Type*} (anc : κ → ι) (hfix : ∀ a, F.Fixes (zAt (anc a)))
    {p : Symp ι F2} (hp : F.Fixes p) (hc : ∀ a, Symp.form p (zAt (anc a)) = 0) :
    (F.toQConvCode anc hfix).IsLogical (F.out p) := fun a => by
  rw [toQConvCode, F.polyForm_out hp (hfix a), hc a, zero_smul]

/-- The logical inputs `X_l`, `Z_l` give conjugate pairs of logical operators. -/
theorem polyForm_out_xAt_zAt {l l' : ι} (hl : F.Fixes (xAt l)) (hl' : F.Fixes (zAt l')) :
    polyForm (F.out (xAt l)) (F.out (zAt l')) = if l = l' then 1 else 0 := by
  rw [F.polyForm_out hl hl', form_xAt_zAt]
  split_ifs <;> simp

end Frame

end Frame

/-! ### Encoders given by the images of the basis vectors -/

section OfImages

variable {η : Type*} [Fintype η] [DecidableEq η]

/-- The linear map with prescribed images `img u` of the basis vectors `e_u`. -/
def linOfImages (img : η ⊕ η → Symp η F2) : Symp η F2 →ₗ[F2] Symp η F2 where
  toFun v := ∑ u, v u • img u
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem linOfImages_single (img : η ⊕ η → Symp η F2) (u : η ⊕ η) :
    linOfImages img (Pi.single u 1) = img u := by
  change ∑ u', (Pi.single u (1 : F2) : η ⊕ η → F2) u' • img u' = img u
  rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A linear map is symplectic as soon as the images of the basis vectors have the right
commutation relations. -/
theorem form_linOfImages (img : η ⊕ η → Symp η F2)
    (h : ∀ u u', Symp.form (img u) (img u') = Symp.form (Pi.single u 1) (Pi.single u' 1))
    (v w : Symp η F2) :
    Symp.form (linOfImages img v) (linOfImages img w) = Symp.form v w := by
  have : (Symp.form (ι := η) (K := F2)).compl₁₂ (linOfImages img) (linOfImages img) =
      Symp.form :=
    LinearMap.BilinForm.ext_basis (Pi.basisFun F2 (η ⊕ η)) fun i j => by
      simp [linOfImages_single, h]
  exact LinearMap.congr_fun₂ this v w

end OfImages

/-! ### Relabelling the qubits of a block -/

section Monomial

variable {ι : Type*} [Fintype ι]

/-- The relabelling of the qubits of the infinite chain that moves the qubit `σ⁻¹ i` of each
block to the position `i` of the block `e i` steps later. -/
def monomial (σ : ι ≃ ι) (e : ι → ℤ) : Symp ι F2[ℤ] →ₗ[F2[ℤ]] Symp ι F2[ℤ] where
  toFun v u := delay (e (Sum.elim id id u)) * v (Sum.map σ.symm σ.symm u)
  map_add' v w := by funext u; simp [mul_add]
  map_smul' f v := by funext u; simp [mul_left_comm]

omit [Fintype ι] in
theorem blk_monomial (σ : ι ≃ ι) (e : ι → ℤ) (v : Symp ι F2[ℤ]) (g : ℤ) :
    blk (monomial σ e v) g =
      fun u => blk v (g - e (Sum.elim id id u)) (Sum.map σ.symm σ.symm u) := by
  funext u; simp [monomial, coeff_delay_mul]

/-- Relabelling preserves the polynomial symplectic product, hence commutation. -/
theorem polyForm_monomial (σ : ι ≃ ι) (e : ι → ℤ) (v w : Symp ι F2[ℤ]) :
    polyForm (monomial σ e v) (monomial σ e w) = polyForm v w := by
  have key : ∀ (a b : ι → F2[ℤ]),
      ∑ s, delay (e s) * a (σ.symm s) * bar (delay (e s) * b (σ.symm s)) =
        ∑ s, a s * bar (b s) := fun a b => by
    rw [← Equiv.sum_comp σ.symm.symm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, map_mul, bar_delay]
    calc delay (e (σ s)) * a s * (delay (-e (σ s)) * bar (b s))
        = (delay (e (σ s)) * delay (-e (σ s))) * (a s * bar (b s)) := by ring
      _ = a s * bar (b s) := by rw [delay_mul_delay_neg, one_mul]
  have hx : ∀ (x : Symp ι F2[ℤ]) s, monomial σ e x (Sum.inl s) =
      delay (e s) * x (Sum.inl (σ.symm s)) := fun _ _ => rfl
  have hz : ∀ (x : Symp ι F2[ℤ]) s, monomial σ e x (Sum.inr s) =
      delay (e s) * x (Sum.inr (σ.symm s)) := fun _ _ => rfl
  simp only [polyForm, dotBar, Symp.x_apply, Symp.z_apply, hx, hz]
  rw [key (fun s => v (Sum.inl s)) (fun s => w (Sum.inr s)),
    key (fun s => v (Sum.inr s)) (fun s => w (Sum.inl s))]

omit [Fintype ι] in
theorem ext_blk {v w : Symp ι F2[ℤ]} (h : ∀ g, blk v g = blk w g) : v = w :=
  funext fun u => ext_coeff fun k => congrFun (h k) u

end Monomial

/-! ### An encoder for the code of Table 9.2: the book's Clifford, eqs. (9.5)–(9.12) -/

namespace Table92Enc

/-- A Pauli on the window of two blocks of five qubits, given by its `x` and `z` parts on the
qubits `0, …, 9` (qubit `5 b + p` is position `p` of block `b`). The book's seven qubits
`1, …, 7` are the qubits `3, …, 9`. -/
def w92 (x z : Fin 10 → F2) : Symp (Fin 2 × Fin 5) F2 :=
  Symp.mk (fun q => x (finProdFinEquiv q)) (fun q => z (finProdFinEquiv q))

/-- The images under `U` of the `X` basis vectors (qubit `5 b + p` is position `p`
of window block `b`). -/
def imgX : Fin 10 → Symp (Fin 2 × Fin 5) F2 :=
  ![w92 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1] ![0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
    w92 ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    w92 ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
    w92 ![0, 0, 0, 1, 0, 1, 1, 1, 0, 1] ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0],
    w92 ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] ![0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]
/-- The images under `U` of the `Z` basis vectors (qubit `5 b + p` is position `p`
of window block `b`). -/
def imgZ : Fin 10 → Symp (Fin 2 × Fin 5) F2 :=
  ![w92 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1] ![0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
    w92 ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0] ![0, 0, 0, 0, 1, 0, 1, 1, 1, 0],
    w92 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0] ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    w92 ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    w92 ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0] ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    w92 ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    w92 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1] ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0]]

/-- The images of all basis vectors. -/
def img : (Fin 2 × Fin 5) ⊕ (Fin 2 × Fin 5) → Symp (Fin 2 × Fin 5) F2 :=
  Sum.elim (fun q => imgX (finProdFinEquiv q)) (fun q => imgZ (finProdFinEquiv q))

set_option maxRecDepth 100000 in
theorem img_form (u u' : (Fin 2 × Fin 5) ⊕ (Fin 2 × Fin 5)) :
    Symp.form (img u) (img u') = Symp.form (Pi.single u 1) (Pi.single u' 1) := by
  revert u u'; decide +kernel

/-- The encoder frame of Table 9.2: the Clifford `U` of Gottesman, eqs. (9.5)–(9.12), acting on
the last two qubits of the previous block (the memory, `t - r = 2`) and the five new qubits,
extended by the identity on the first three qubits of the previous block, and completed to a
symplectic map (the book: "the action on the other independent Paulis can be anything with the
right commutation relations"). -/
def frame : Frame (Fin 5) 1 := ⟨linOfImages img, form_linOfImages img img_form⟩

/-- `U` acts only on the book's seven qubits. -/
theorem U_eq_on_first : ∀ i : Fin 10, i.val < 3 →
    frame.U (w92 (Pi.single i 1) 0) = w92 (Pi.single i 1) 0 ∧
      frame.U (w92 0 (Pi.single i 1)) = w92 0 (Pi.single i 1) := by
  decide +kernel

/-- Eq. (9.5): `X ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I ↦ X ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I`. -/
theorem eq_9_5 : frame.U (w92 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 0) =
    w92 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 0 := by decide +kernel

/-- Eq. (9.6): `Z ⊗ X ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I ↦ Z ⊗ X ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I`. -/
theorem eq_9_6 : frame.U (w92 ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) =
    w92 ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- Eq. (9.7): `I ⊗ I ⊗ I ⊗ X ⊗ I ⊗ I ⊗ I ↦ I ⊗ X ⊗ X ⊗ X ⊗ X ⊗ X ⊗ I` (the logical `X̄`). -/
theorem eq_9_7 : frame.U (w92 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0] 0) =
    w92 ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] 0 := by decide +kernel

/-- Eq. (9.8): `I ⊗ I ⊗ I ⊗ Z ⊗ I ⊗ I ⊗ I ↦ I ⊗ X ⊗ I ⊗ Z ⊗ I ⊗ X ⊗ I` (the logical `Z̄`). -/
theorem eq_9_8 : frame.U (w92 0 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]) =
    w92 ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0] := by decide +kernel

/-- Eq. (9.9), corrected: `I ⊗ I ⊗ Z ⊗ I ⊗ I ⊗ I ⊗ I ↦ X ⊗ Z ⊗ Z ⊗ X ⊗ I ⊗ I ⊗ I`. (The book
prints the left-hand side of eq. (9.8) again.) -/
theorem eq_9_9 : frame.U (w92 0 ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]) =
    w92 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0] ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel

/-- Eq. (9.10): `I ⊗ I ⊗ I ⊗ I ⊗ Z ⊗ I ⊗ I ↦ I ⊗ X ⊗ Z ⊗ Z ⊗ X ⊗ I ⊗ I`. -/
theorem eq_9_10 : frame.U (w92 0 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]) =
    w92 ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0] ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0] := by decide +kernel

/-- Eq. (9.11): `I ⊗ I ⊗ I ⊗ I ⊗ I ⊗ Z ⊗ I ↦ I ⊗ I ⊗ X ⊗ Z ⊗ Z ⊗ X ⊗ I`. -/
theorem eq_9_11 : frame.U (w92 0 ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]) =
    w92 ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel

/-- Eq. (9.12): `I ⊗ I ⊗ I ⊗ I ⊗ I ⊗ I ⊗ Z ↦ I ⊗ I ⊗ I ⊗ X ⊗ Z ⊗ Z ⊗ X`. -/
theorem eq_9_12 : frame.U (w92 0 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) =
    w92 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1] ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0] := by decide +kernel

theorem fixes_of {p : Symp (Fin 5) F2}
    (h : frame.U (shiftDown 1 (frame.U (Frame.newIn p))) =
      shiftDown 1 (frame.U (Frame.newIn p))) :
    frame.Fixes p := fun k h1 h2 => by
  obtain rfl : k = 1 := by omega
  exact h

/-- `U` leaves unchanged what it produced (the book's requirement on `U_i`): for the four
ancillas and the logical qubit of the new block. -/
theorem fixes_zAt (i : Fin 5) : frame.Fixes (Frame.zAt i) :=
  fixes_of (by revert i; decide +kernel)

theorem fixes_xAt : frame.Fixes (Frame.xAt 1) := fixes_of (by decide +kernel)

/-- The ancillas of the new block: the book's qubits `3, 5, 6, 7` of the window. -/
def anc : Fin 4 → Fin 5 := ![0, 2, 3, 4]

/-- The convolutional code produced by the encoder of eqs. (9.5)–(9.12). -/
def code : QConvCode (Fin 5) (Fin 4) := frame.toQConvCode anc fun _ => fixes_zAt _

/-- The logical operators produced from the logical qubit (position `1` of the new block). -/
theorem isLogical_out_xAt : code.IsLogical (frame.out (Frame.xAt 1)) :=
  frame.isLogical_out anc _ fixes_xAt fun a => by revert a; decide +kernel

theorem isLogical_out_zAt : code.IsLogical (frame.out (Frame.zAt 1)) :=
  frame.isLogical_out anc _ (fixes_zAt 1) fun a => by revert a; decide +kernel

theorem polyForm_out_xAt_zAt :
    polyForm (frame.out (Frame.xAt 1)) (frame.out (Frame.zAt 1)) = 1 := by
  rw [frame.polyForm_out_xAt_zAt fixes_xAt (fixes_zAt 1), ite_eq_left rfl]

/-- The relabelling moving the block boundary two qubits later: position `p` of a block of the
encoder becomes position `p + 2` (mod 5), in the next block for `p = 3, 4`. -/
def shift2 : Symp (Fin 5) F2[ℤ] →ₗ[F2[ℤ]] Symp (Fin 5) F2[ℤ] :=
  monomial (Equiv.addRight 2) ![1, 1, 0, 0, 0]

theorem blk_gen_of_not {j : Fin 4} {t : ℤ} (ht : ¬(0 ≤ t ∧ t < 2)) :
    blk (Table92.gen j) t = 0 :=
  blk_eq_zero_of_supportedIn (Table92.supportedIn_gen j) (by simpa using ht)

theorem blk_gen_zero (j : Fin 4) : blk (Table92.gen j) 0 = Table92.half j 0 := by
  simpa using Table92.blk_gen j 0

theorem blk_gen_one (j : Fin 4) : blk (Table92.gen j) 1 = Table92.half j 1 := by
  simpa using Table92.blk_gen j 1

/-- **The encoder produces the code of Table 9.2**: after moving the block boundary by two
qubits, its generators are `D M_j` for the generators `M_j` (9.13)–(9.16) of Table 9.2. -/
theorem shift2_gen (a : Fin 4) : shift2 (code.gen a) = delay (1 : ℤ) • Table92.gen a := by
  refine ext_blk fun g => ?_
  rw [blk_delay_smul]
  simp only [shift2, code, Frame.toQConvCode, Frame.out]
  rw [blk_monomial]
  by_cases hg : 0 ≤ g ∧ g ≤ 2
  · obtain ⟨h0, h2⟩ := hg
    interval_cases g
    · rw [blk_gen_of_not (by norm_num)]
      simp only [blk_place]
      revert a; decide +kernel
    · rw [show (1 : ℤ) - 1 = 0 by norm_num, blk_gen_zero]
      simp only [blk_place]
      revert a; decide +kernel
    · rw [show (2 : ℤ) - 1 = 1 by norm_num, blk_gen_one]
      simp only [blk_place]
      revert a; decide +kernel
  · rw [blk_gen_of_not (by omega)]
    funext u
    rw [blk_place_of_not]
    · rfl
    · rcases u with i | i <;> fin_cases i <;> simp <;> omega

/-- **The encoder of eqs. (9.5)–(9.12) produces the code of Table 9.2**, with the block
boundary moved by two qubits: the relabelling `shift2`, which preserves commutation
(`polyForm_monomial`), maps its stabilizer onto the stabilizer of Table 9.2. -/
theorem map_stabModule : code.stabModule.map shift2 = Table92.code.stabModule := by
  rw [QConvCode.stabModule, Submodule.map_span, ← Set.range_comp]
  have h : (shift2 ∘ code.gen) = fun a => delay (1 : ℤ) • Table92.gen a :=
    funext shift2_gen
  rw [h, QConvCode.stabModule]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    have : Table92.code.gen a = delay (-1 : ℤ) • (delay (1 : ℤ) • Table92.gen a) := by
      rw [smul_smul, ← delay_add, neg_add_cancel, delay_zero, one_smul]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end Table92Enc

/-! ### An encoder for the code of Table 9.3 -/

namespace Table93Enc

/-- A Pauli on the window of two blocks of three qubits, given by its `x` and `z` parts on the
qubits `0, …, 5` (qubit `3 b + p` is position `p` of block `b`). -/
def w93 (x z : Fin 6 → F2) : Symp (Fin 2 × Fin 3) F2 :=
  Symp.mk (fun q => x (finProdFinEquiv q)) (fun q => z (finProdFinEquiv q))

/-- The images under `U` of the `X` basis vectors (qubit `3 b + p` is position `p`
of window block `b`). -/
def imgX : Fin 6 → Symp (Fin 2 × Fin 3) F2 :=
  ![w93 ![1, 0, 1, 1, 1, 1] ![1, 0, 0, 1, 0, 0],
    w93 ![0, 0, 1, 1, 0, 0] ![0, 1, 0, 1, 0, 0],
    w93 ![0, 1, 1, 0, 0, 1] ![1, 1, 0, 1, 0, 0],
    w93 ![1, 1, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 0],
    w93 ![0, 0, 0, 0, 0, 1] ![0, 0, 0, 0, 0, 0],
    w93 ![0, 0, 0, 0, 0, 0] ![1, 1, 1, 1, 1, 0]]
/-- The images under `U` of the `Z` basis vectors (qubit `3 b + p` is position `p`
of window block `b`). -/
def imgZ : Fin 6 → Symp (Fin 2 × Fin 3) F2 :=
  ![w93 ![1, 0, 0, 0, 1, 1] ![0, 0, 1, 1, 0, 0],
    w93 ![1, 0, 1, 1, 1, 0] ![0, 1, 1, 1, 0, 0],
    w93 ![1, 1, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 0],
    w93 ![0, 1, 1, 0, 0, 0] ![1, 0, 1, 0, 0, 0],
    w93 ![1, 1, 1, 1, 0, 1] ![0, 0, 0, 0, 1, 1],
    w93 ![0, 0, 0, 0, 1, 1] ![1, 1, 1, 1, 1, 0]]

/-- The images of all basis vectors. -/
def img : (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3) → Symp (Fin 2 × Fin 3) F2 :=
  Sum.elim (fun q => imgX (finProdFinEquiv q)) (fun q => imgZ (finProdFinEquiv q))

theorem img_form (u u' : (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)) :
    Symp.form (img u) (img u') = Symp.form (Pi.single u 1) (Pi.single u' 1) := by
  revert u u'; decide +kernel

/-- An encoder frame for Table 9.3 with `t = 6` (Gottesman, p. 149: "Similarly, we can pick
`t = 6` for the code of table 9.3"): the logical qubit enters at position `0` of the new
block and the ancillas at positions `1`, `2`; the memory is the previous block. -/
def frame : Frame (Fin 3) 1 := ⟨linOfImages img, form_linOfImages img img_form⟩

theorem fixes_of {p : Symp (Fin 3) F2}
    (h : frame.U (shiftDown 1 (frame.U (Frame.newIn p))) =
      shiftDown 1 (frame.U (Frame.newIn p))) :
    frame.Fixes p := fun k h1 h2 => by
  obtain rfl : k = 1 := by omega
  exact h

theorem fixes_zAt (i : Fin 3) : frame.Fixes (Frame.zAt i) :=
  fixes_of (by revert i; decide +kernel)

theorem fixes_xAt : frame.Fixes (Frame.xAt 0) := fixes_of (by decide +kernel)

/-- The ancillas of the new block. -/
def anc : Fin 2 → Fin 3 := ![1, 2]

/-- The convolutional code produced by the encoder. -/
def code : QConvCode (Fin 3) (Fin 2) := frame.toQConvCode anc fun _ => fixes_zAt _

theorem blk_gen_of_not {j : Fin 2} {t : ℤ} (ht : ¬(0 ≤ t ∧ t < 2)) :
    blk (Table93.gen j) t = 0 :=
  blk_eq_zero_of_supportedIn (Table93.supportedIn_gen j) (by simpa using ht)

theorem eq_of_blocks {w : Symp (Fin 2 × Fin 3) F2} {v : Symp (Fin 3) F2[ℤ]}
    (hv : SupportedIn v 0 2) (h0 : blk v 0 = Symp.block 0 w) (h1 : blk v 1 = Symp.block 1 w) :
    place 0 w = v := by
  refine ext_blk fun g => ?_
  rw [blk_place]
  split_ifs with hg
  · obtain ⟨hg0, hg1⟩ := hg
    interval_cases g
    · rw [h0]; rfl
    · rw [h1]; rfl
  · exact (blk_eq_zero_of_supportedIn hv (by simp at hg ⊢; omega)).symm

/-- **The encoder produces the code of Table 9.3**: its generators are exactly
`M₁ = X X X | X Z Y` and `M₂ = Z Z Z | Z Y X`. -/
theorem code_gen (a : Fin 2) : code.gen a = Table93.gen a := by
  refine eq_of_blocks (Table93.supportedIn_gen a) ?_ ?_
  · rw [show ((0 : ℤ)) = ((0 : Fin 2) : ℤ) by simp, Table93.blk_gen]
    revert a; decide
  · rw [show ((1 : ℤ)) = ((1 : Fin 2) : ℤ) by simp, Table93.blk_gen]
    revert a; decide

/-- **The encoder produces the logical operators of Table 9.3**: `X̄ = X Y Z` and
`Z̄ = Z X Y` on the previous block. -/
theorem out_logical : frame.out (Frame.xAt 0) = Table93.logX ∧
    frame.out (Frame.zAt 0) = Table93.logZ := by
  have hX : SupportedIn Table93.logX 0 2 := fun u => by
    rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [Table93.logX])
  have hZ : SupportedIn Table93.logZ 0 2 := fun u => by
    rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [Table93.logZ])
  have hX0 : blk Table93.logX 0 = Symp.mk ![1, 1, 0] ![0, 1, 1] := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [Table93.logX]
  have hX1 : blk Table93.logX 1 = 0 := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [Table93.logX]
  have hZ0 : blk Table93.logZ 0 = Symp.mk ![0, 1, 1] ![1, 0, 1] := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [Table93.logZ]
  have hZ1 : blk Table93.logZ 1 = 0 := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [Table93.logZ]
  refine ⟨eq_of_blocks hX ?_ ?_, eq_of_blocks hZ ?_ ?_⟩
  · rw [hX0]; decide
  · rw [hX1]; decide
  · rw [hZ0]; decide
  · rw [hZ1]; decide

end Table93Enc

/-! ### The distance bound of Proposition 9.3 -/

section Bottleneck

open scoped Kronecker

variable {P M R F₁ F₂ X : Type*} [Fintype P] [Fintype M] [Fintype R] [Fintype F₁] [Fintype F₂]
  [DecidableEq P] [DecidableEq M] [DecidableEq R] [DecidableEq F₁] [DecidableEq F₂]

/-- The space of the code split into the past `P` (qubits not acted on by `U_B`), the memory
`M` (the last `t` qubits before the erased region), the erased region `R`, the qubits `F₁`
after `R` acted on by `U_B`, and the rest `F₂`: an operator `E` on `R`, as `1 ⊗ 1 ⊗ E ⊗ 1`. -/
def opR (E : Matrix R R ℂ) : Matrix (P × M × R × F₁ × F₂) (P × M × R × F₁ × F₂) ℂ :=
  (1 : Matrix P P ℂ) ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix (F₁ × F₂) (F₁ × F₂) ℂ)))

/-- The unitary `U_C`, acting on `F₁ × F₂` only. -/
def opC (C : Matrix (F₁ × F₂) (F₁ × F₂) ℂ) : Matrix (P × M × R × F₁ × F₂) (P × M × R × F₁ × F₂) ℂ :=
  (1 : Matrix P P ℂ) ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ C))

/-- The state `U_B (|ψ⟩ ⊗ |η⟩ ⊗ |ζ₁⟩ ⊗ |ζ₂⟩)`: `|ψ⟩ = U_A |0…0⟩` lives on `P × M`, the varying
logical input `|η⟩` on `R`, and the fixed inputs `|ζ₁⟩`, `|ζ₂⟩` on `F₁`, `F₂`; `U_B` acts on
`M × R × F₁`. -/
def preState (ψ : P × M → ℂ) (B : Matrix (M × R × F₁) (M × R × F₁) ℂ) (η : R → ℂ)
    (ζ₁ : F₁ → ℂ) (ζ₂ : F₂ → ℂ) : P × M × R × F₁ × F₂ → ℂ :=
  fun i => (∑ m', ∑ r', ∑ g, B (i.2.1, i.2.2.1, i.2.2.2.1) (m', r', g) * ψ (i.1, m') * η r' *
    ζ₁ g) * ζ₂ i.2.2.2.2

/-- The encoded state `U_C U_B U_A |0 … 0 x 0 … 0⟩` (Gottesman, proof of Proposition 9.3). -/
def bottleneckState (ψ : P × M → ℂ) (B : Matrix (M × R × F₁) (M × R × F₁) ℂ)
    (C : Matrix (F₁ × F₂) (F₁ × F₂) ℂ) (η : R → ℂ) (ζ₁ : F₁ → ℂ) (ζ₂ : F₂ → ℂ) :
    P × M × R × F₁ × F₂ → ℂ :=
  opC (M := M) (R := R) C *ᵥ preState ψ B η ζ₁ ζ₂

omit [DecidableEq R] in
theorem opR_mulVec (E : Matrix R R ℂ) (v : P × M × R × F₁ × F₂ → ℂ) (i : P × M × R × F₁ × F₂) :
    (opR E *ᵥ v) i = ∑ r', E i.2.2.1 r' * v (i.1, i.2.1, r', i.2.2.2) := by
  simp [opR, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, Finset.sum_ite_eq]

omit [Fintype P] [Fintype M] [Fintype R] [Fintype F₁] [Fintype F₂] in
theorem opR_one : opR (P := P) (M := M) (F₁ := F₁) (F₂ := F₂) (1 : Matrix R R ℂ) = 1 := by
  simp [opR]

/-- `U_C` commutes with the operators on `R` and is unitary, so it drops out. -/
theorem conj_opC {C : Matrix (F₁ × F₂) (F₁ × F₂) ℂ} (hC : Cᴴ * C = 1) (E : Matrix R R ℂ) :
    (opC (P := P) (M := M) (R := R) C)ᴴ * opR E * opC C = opR E := by
  simp only [opC, opR, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    mul_one, hC]

theorem inner_conj {n : Type*} [Fintype n] (A E : Matrix n n ℂ) (u w : n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (E *ᵥ (A *ᵥ w)) = star u ⬝ᵥ ((Aᴴ * E * A) *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Reading the projector `|b⟩⟨b|` on `R`. -/
theorem inner_opR_single (b : R) (v w : P × M × R × F₁ × F₂ → ℂ) :
    star v ⬝ᵥ (opR (Matrix.single b b 1) *ᵥ w) =
      ∑ q : P × M × (F₁ × F₂), star (v (q.1, q.2.1, b, q.2.2)) * w (q.1, q.2.1, b, q.2.2) := by
  simp only [dotProduct, opR_mulVec, Matrix.single_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single b (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp [Pi.star_apply]

theorem sum_opR_single_mulVec (v : P × M × R × F₁ × F₂ → ℂ) :
    ∑ b : R, opR (Matrix.single b b 1) *ᵥ v = v := by
  funext i
  have key : ∀ b : R, (opR (Matrix.single b b 1) *ᵥ v) i =
      if b = i.2.2.1 then v (i.1, i.2.1, b, i.2.2.2) else 0 := fun b => by
    rw [opR_mulVec]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single i.2.2.1 (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
      simp
    · exact Finset.sum_eq_zero fun r _ => by simp [h]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun b _ => key b, Finset.sum_ite_eq']
  simp

/-- **The linear algebra of Proposition 9.3** (Gottesman, pp. 151–152). Let the codewords for
the basis states `x` of the varying logical qubits be `U_C U_B (|ψ⟩ ⊗ |η_x⟩ ⊗ |ζ₁⟩ ⊗ |ζ₂⟩)`, an
orthonormal family, where `U_C` is unitary and acts after the region `R`, `U_B` acts on the
memory `M`, on `R` and on `F₁`, and `|ψ⟩` lives on the past and the memory. If the code detects
every operator on `R` (equivalently, corrects the erasure of `R`), then the number of basis
states is at most `|M|² |F₁|`: for a basis state `|b⟩` of `R` with `⟨Ψ|E_b|Ψ⟩ ≠ 0`, the states
`⟨b|_R U_B (|ψ⟩ ⊗ |η_x⟩ ⊗ …)` are orthogonal, nonzero, and lie in the image of a space of
dimension `|M| · |M| · |F₁|` (the Schmidt rank of `|ψ⟩` across `P | M` is at most `|M|`). -/
theorem card_le_of_detects_bottleneck [Fintype X] [DecidableEq X] (ψ : P × M → ℂ)
    (B : Matrix (M × R × F₁) (M × R × F₁) ℂ) {C : Matrix (F₁ × F₂) (F₁ × F₂) ℂ}
    (hC : Cᴴ * C = 1) (η : X → R → ℂ) (ζ₁ : F₁ → ℂ) (ζ₂ : F₂ → ℂ)
    (hon : ∀ x y, star (bottleneckState ψ B C (η x) ζ₁ ζ₂) ⬝ᵥ
      bottleneckState ψ B C (η y) ζ₁ ζ₂ = if x = y then 1 else 0)
    (hdet : ∀ E : Matrix R R ℂ, opR E ∈ QCode.detectable
      (Submodule.span ℂ (Set.range fun x => bottleneckState ψ B C (η x) ζ₁ ζ₂))) :
    Fintype.card X ≤ Fintype.card M * Fintype.card M * Fintype.card F₁ := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · simp
  -- the detection conditions on an orthonormal family
  have hkl : ∀ E : Matrix R R ℂ, ∃ c : ℂ, ∀ x y,
      star (bottleneckState ψ B C (η x) ζ₁ ζ₂) ⬝ᵥ (opR E *ᵥ bottleneckState ψ B C (η y) ζ₁ ζ₂) =
        if x = y then c else 0 := fun E => by
    obtain ⟨c, hc⟩ := QCode.mem_detectable_iff.1 (hdet E)
    refine ⟨c, fun x y => ?_⟩
    rw [hc _ (Submodule.subset_span ⟨x, rfl⟩) _ (Submodule.subset_span ⟨y, rfl⟩), hon]
    split_ifs <;> simp
  choose c hc using hkl
  -- some projector `|b⟩⟨b|` on `R` has a nonzero constant
  have hsum : ∑ b : R, c (Matrix.single b b 1) = 1 := by
    have h1 := hon x0 x0
    have h2 := congrArg (fun v => star (bottleneckState ψ B C (η x0) ζ₁ ζ₂) ⬝ᵥ v)
      (sum_opR_single_mulVec (bottleneckState ψ B C (η x0) ζ₁ ζ₂))
    rw [ite_eq_left rfl, ← h2, dotProduct_sum] at h1
    refine (Finset.sum_congr rfl fun b _ => ?_).trans h1
    rw [hc, ite_eq_left rfl]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  -- the states `⟨b|_R U_B (…)` are orthogonal with the same nonzero norm
  set φ : X → P × M × (F₁ × F₂) → ℂ :=
    fun x q => preState ψ B (η x) ζ₁ ζ₂ (q.1, q.2.1, b, q.2.2) with hφ
  have horth : ∀ x y, star (φ x) ⬝ᵥ φ y = if x = y then c (Matrix.single b b 1) else 0 := by
    intro x y
    rw [← hc, bottleneckState, bottleneckState, inner_conj, conj_opC hC, inner_opR_single]
    rfl
  -- they all lie in the image of a space of dimension `|M| |M| |F₁|`
  let L : (M × M × F₁ → ℂ) →ₗ[ℂ] (P × M × (F₁ × F₂) → ℂ) :=
    { toFun := fun h q => ∑ m', ψ (q.1, m') * h (m', q.2.1, q.2.2.1) * ζ₂ q.2.2.2
      map_add' := fun h h' => by
        funext q; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a h => by
        funext q; simp [Finset.mul_sum, mul_left_comm, mul_assoc] }
  set hv : X → M × M × F₁ → ℂ :=
    fun x k => ∑ r', ∑ g, B (k.2.1, b, k.2.2) (k.1, r', g) * η x r' * ζ₁ g with hhv
  have hφL : φ = L ∘ hv := by
    funext x q
    simp only [hφ, hhv, preState, Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun r' _ =>
      Finset.sum_congr rfl fun g _ => ?_
    ring
  have hli : LinearIndependent ℂ φ := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (fun v => star (φ i) ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_zero,
      dotProduct_zero, Finset.sum_ite_eq, hi, ite_true] at this
    exact (mul_eq_zero.1 this).resolve_right hb
  have hli' : LinearIndependent ℂ hv := LinearIndependent.of_comp L (hφL ▸ hli)
  have := hli'.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod] at this
  rw [Nat.mul_assoc]; exact this

/-- **Proposition 9.3** (Gottesman, p. 151): a quantum convolutional code with encoders of
`t` qubits, adding `s` logical qubits in each block of `r` new qubits, cannot correct the erasure
of the `r ⌈(3t + r)/s⌉` qubits of the region `R` lying after the first blocks: if the `t`
memory qubits, the `r ⌈t/r⌉` qubits after `R` reached by `U_B`, and the `s ⌈(3t + r)/s⌉`
varying logical qubits encoded in `R` are as in the proof of the book, then some operator on
`R` is not detectable. Hence the distance of the code is at most `c = r ⌈(3t + r)/s⌉`. -/
theorem not_detects_of_bottleneck [Fintype X] [DecidableEq X] {t r s : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hM : Fintype.card M = 2 ^ t) (hF : Fintype.card F₁ = 2 ^ (r * ((t + r - 1) / r)))
    (hX : Fintype.card X = 2 ^ (s * ((3 * t + r + s - 1) / s))) (ψ : P × M → ℂ)
    (B : Matrix (M × R × F₁) (M × R × F₁) ℂ) {C : Matrix (F₁ × F₂) (F₁ × F₂) ℂ}
    (hC : Cᴴ * C = 1) (η : X → R → ℂ) (ζ₁ : F₁ → ℂ) (ζ₂ : F₂ → ℂ)
    (hon : ∀ x y, star (bottleneckState ψ B C (η x) ζ₁ ζ₂) ⬝ᵥ
      bottleneckState ψ B C (η y) ζ₁ ζ₂ = if x = y then 1 else 0) :
    ¬∀ E : Matrix R R ℂ, opR E ∈ QCode.detectable
      (Submodule.span ℂ (Set.range fun x => bottleneckState ψ B C (η x) ζ₁ ζ₂)) := by
  intro hdet
  have h := card_le_of_detects_bottleneck ψ B hC η ζ₁ ζ₂ hon hdet
  rw [hX, hM, hF, ← pow_add, ← pow_add] at h
  have h' := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h
  -- `s ⌈(3t + r)/s⌉ ≥ 3t + r` and `r ⌈t/r⌉ ≤ t + r - 1`
  have h1 : 3 * t + r ≤ s * ((3 * t + r + s - 1) / s) := by
    have := Nat.div_add_mod (3 * t + r + s - 1) s
    have := Nat.mod_lt (3 * t + r + s - 1) hs
    generalize s * ((3 * t + r + s - 1) / s) = A at *
    omega
  have h2 : r * ((t + r - 1) / r) ≤ t + r - 1 := Nat.mul_div_le _ _
  omega

end Bottleneck

end Convolutional
