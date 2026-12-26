/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CatState
import FTQCLean.FT.Gadget.ShorECGadget

/-!
# Fault-tolerant preparation by verification

**Cat states.** The cat state `|cat⟩ = (|0⋯0⟩ + |1⋯1⟩)/√2` cannot be prepared transversally: a
single bit flip in the middle of the usual circuit of CNOTs spreads into many bit flips. The cat
state is therefore checked before use: the parities `Z_i Z_j` of pairs of its qubits are measured
with an extra ancilla and two CNOTs, and the state is discarded unless all checks report even
parity. The notes state, informally, that this makes the preparation fault tolerant for one
fault. Following Gottesman (Section 12.1.3), we make this precise.

* On the cat state every Pauli error acts as a bit-flip pattern followed by at most one phase
  flip: `P |cat⟩ = i^k X^x |cat_{Σ z}⟩` (`FT.toMatrix_mulVec_catState_zero`), since `Z` errors are
  degenerate (an even number of them is no error at all). An error whose bit-flip pattern is
  `0`, `1⋯1` or a single qubit is therefore an error of weight at most one on `|cat⟩` up to a phase
  (`FT.exists_weight_le_one_of_catState`).
* A parity check of `Z_i Z_j` on the cat state with the Pauli error `P` reports the parity
  `x_i + x_j` of the bit flips of `P` deterministically (`FT.toMatrix_Z_mul_Z_mulVec_of_support`).
* One fault in a check produces on the cat qubits an error whose bit-flip part is on at most one
  qubit: a bit flip only propagates from control to target, and phase flips propagated from the
  check ancilla are degenerate on the cat state (Gottesman's analysis of figure 12.4). One fault
  in the preparation circuit produces an arbitrary Pauli error.

A run of the verification (`FT.CatCheck.Run`) records the error after the preparation and after
each check, the reported parities, and which locations are faulty, with the effect of faults just
described. **Verification lemma** (`FT.CatCheck.Run.exists_weight_le_one`): if the checked pairs
connect all the qubits, there is at most one fault in the preparation and the checks, and all
checks report even parity, then the accepted state is `c · F |cat⟩` with `F` of weight at most
one. The pairs `(i, i + 1)` of a chain connect all the qubits (`FT.CatCheck.chainPairs`).

**Encoded states.** Gottesman's Theorem 13.1: an encoded stabilizer state is prepared fault
tolerantly by measuring, with Shor's procedure, the generators of the combined stabilizer `S'`
(the generators of the code and the logical operator, `Z̄` for `|0̄⟩`), and correcting; the input
may be the output of any non-fault-tolerant encoding circuit, or any state. We define this
gadget (`FT.ShorPrep.gadget`) from the Shor error-correction gadget of `S'` and prove the
propagation half of `FT.IsFTPrep` (`FT.ShorPrep.prop`): with `s ≤ 1` faults the output has at
most `s` errors with respect to the code `S`, whatever the input. For the correctness half, if
the code space of `S'` is the line of `|0̄⟩`, the decoded output is `|0⟩⟨0|` scaled by the total
weight `∑_c ‖W_c‖²` of the Kraus operators (`FT.ShorPrep.decodeOut_eq_smul`). This weight is
one by trace preservation of the Shor gadget, proved in `FTQCLean.FT.Gadget.ShorTP`, which
assembles the full `FT.IsFTPrep 1` instance (`FT.ShorPrep.isFTPrep`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the verification of the cat state,
cases (1)–(3)) and §2.3 (preparation of `|0_L⟩` with `{G₁, …, G_{n−1}, Z_L}`); D. Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 12.1.3 (constructing cat states,
figure 12.4 and equation (12.6)) and Section 13.1.1 (Theorem 13.1).

## Main definitions

* `FT.CatCheck.Run`: a run of the verification of a cat state.
* `FT.CatCheck.chainPairs`: the checks on the consecutive pairs of a chain.
* `FT.ShorPrep.gadget`: preparation by Shor error correction for the combined stabilizer.

## Main statements

* `FT.toMatrix_mulVec_catState_zero`: Pauli errors on the cat state.
* `FT.exists_weight_le_one_of_catState`: errors with at most one bit flip, or with the bit flips
  of a stabilizer, are of weight at most one on the cat state.
* `FT.toMatrix_Z_mul_Z_mulVec_of_support`: the parity checks are deterministic.
* `FT.CatCheck.Run.exists_weight_le_one`: the verification lemma.
* `FT.ShorPrep.prop`: propagation for preparation by Shor error correction.
* `FT.ShorPrep.decodeOut_eq_smul`: correctness of that preparation, scaled by the total weight
  of the Kraus operators.
-/

open Finset Pauli Matrix

namespace FT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pauli errors on the cat state -/

omit [DecidableEq ι] in
/-- A Pauli operator supported on one qubit has weight at most one. -/
theorem weight_le_one_of_forall_ne (P : Pauli ι) (i : ι)
    (h : ∀ k, k ≠ i → P.x k = 0 ∧ P.z k = 0) : P.weight ≤ 1 := by
  rw [GenPauli.weight_eq_card_support]
  refine card_le_one.mpr fun a ha b hb => ?_
  have key : ∀ k ∈ P.support, k = i := fun k hk => by
    by_contra hki
    rw [GenPauli.mem_support] at hk
    exact hk.elim (fun h' => h' (h k hki).1) fun h' => h' (h k hki).2
  rw [key a ha, key b hb]

/-- **Pauli errors on the cat state** (Gottesman, Section 12.1.3, p. 197: "an odd number of `Z`
errors gives us the same state as just one `Z` error"): `i^k X^x Z^z |cat⟩ = i^k X^x |cat_{Σ z}⟩`,
where `|cat_s⟩ = (|0⋯0⟩ + (−1)^s |1⋯1⟩)/√2`. -/
theorem toMatrix_mulVec_catState_zero [Nonempty ι] (P : Pauli ι) :
    toMatrix P *ᵥ catState ι 0 =
      Complex.I ^ P.phase.val • (toMatrix (ofX P.x : Pauli ι) *ᵥ catState ι (∑ i, P.z i)) := by
  funext t
  rw [Pi.smul_apply, toMatrix_mulVec_apply, toMatrix_mulVec_apply]
  simp only [GenPauli.ofX_phase, GenPauli.ofX_z, GenPauli.ofX_x, zero_dotProduct,
    show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl, pow_zero, one_mul,
    smul_eq_mul]
  by_cases h0 : t + P.x = 0
  · rw [h0, catState_apply_zero, catState_apply_zero, dotProduct_zero]
    simp
  · by_cases h1 : t + P.x = 1
    · have hz : P.z ⬝ᵥ (1 : ι → F2) = ∑ i, P.z i := by simp [dotProduct]
      rw [h1, catState_apply_one, catState_apply_one, hz]
      simp only [show (0 : F2).val = 0 from rfl, pow_zero, mul_one]
      ring
    · rw [catState_apply_of_ne h0 h1, catState_apply_of_ne h0 h1, mul_zero, mul_zero]

/-- The cat state `|cat_s⟩` is `|cat⟩` with at most one phase flip, at the qubit `i`. -/
theorem exists_catState_eq (i : ι) (s : F2) :
    ∃ F : Pauli ι, F.x = 0 ∧ (∀ k, k ≠ i → F.x k = 0 ∧ F.z k = 0) ∧
      catState ι s = toMatrix F *ᵥ catState ι 0 := by
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  · exact ⟨1, rfl, fun _ _ => ⟨rfl, rfl⟩, by simp⟩
  · refine ⟨Z i, rfl, fun k hk => ⟨rfl, by simp [hk]⟩, ?_⟩
    rw [toMatrix_Z_mulVec_catState, zero_add]

/-- **Errors of weight at most one on the cat state** (Gottesman, Section 12.1.3, p. 197). A
Pauli error on the cat state whose bit flips are none, all the qubits (a stabilizer of the cat
state), or a single qubit acts on `|cat⟩` as an error of weight at most one, up to a phase:
`X_i ⊗ Z_j` can be rewritten as `−i Y_i`. -/
theorem exists_weight_le_one_of_catState [Nonempty ι] (P : Pauli ι)
    (hx : P.x = 0 ∨ P.x = 1 ∨ ∃ j, P.x = Pi.single j 1) :
    ∃ F : Pauli ι, F.weight ≤ 1 ∧ ∃ c : ℂ,
      toMatrix P *ᵥ catState ι 0 = c • (toMatrix F *ᵥ catState ι 0) := by
  rw [toMatrix_mulVec_catState_zero]
  rcases hx with hx | hx | ⟨j, hx⟩
  · obtain ⟨F, -, hF, hcat⟩ := exists_catState_eq (Classical.arbitrary ι) (∑ i, P.z i)
    refine ⟨F, weight_le_one_of_forall_ne F _ hF, Complex.I ^ P.phase.val, ?_⟩
    rw [hx, ← hcat]
    simp [show (ofX 0 : Pauli ι) = 1 from rfl]
  · obtain ⟨F, -, hF, hcat⟩ := exists_catState_eq (Classical.arbitrary ι) (∑ i, P.z i)
    refine ⟨F, weight_le_one_of_forall_ne F _ hF,
      Complex.I ^ P.phase.val * (-1) ^ (∑ i, P.z i).val, ?_⟩
    rw [hx, toMatrix_ofX_one_mulVec_catState, ← hcat, smul_smul]
  · obtain ⟨F, hFx, hF, hcat⟩ := exists_catState_eq j (∑ i, P.z i)
    have hw : (X j * F).weight ≤ 1 :=
      weight_le_one_of_forall_ne _ j fun k hk => by simp [hk, (hF k hk).1, (hF k hk).2]
    refine ⟨X j * F, hw, Complex.I ^ P.phase.val, ?_⟩
    rw [hx, hcat, map_mul, ← mulVec_mulVec]
    rfl

/-- **The parity checks are deterministic** (Trivedi, NAT3045 (2026), Part 3, §2.2: the
verification measures the stabilizers `Z_i Z_j` of the cat state; Gottesman, figure 12.4). On a
state supported on `x` and `x + 1⋯1`, such as the cat state with an error whose bit flips are
`x`, the operator `Z_i Z_j` acts as the sign `(−1)^{x_i + x_j}`. -/
theorem toMatrix_Z_mul_Z_mulVec_of_support (i j : ι) (x : ι → F2) {w : (ι → F2) → ℂ}
    (hw : ∀ t, w t ≠ 0 → t = x ∨ t = x + 1) :
    toMatrix (Z i * Z j) *ᵥ w = (-1 : ℂ) ^ (x i + x j).val • w := by
  funext t
  rw [map_mul, ← mulVec_mulVec, toMatrix_Z_mulVec_apply, toMatrix_Z_mulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases ht : w t = 0
  · rw [ht]; ring
  have key : ∀ a b : F2, (-1 : ℂ) ^ (a + 1).val * (-1) ^ (b + 1).val = (-1) ^ (a + b).val ∧
      (-1 : ℂ) ^ a.val * (-1) ^ b.val = (-1) ^ (a + b).val := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]
  rcases hw t ht with rfl | rfl
  · rw [← mul_assoc, (key _ _).2]
  · simp only [Pi.add_apply, Pi.one_apply]
    rw [← mul_assoc, (key _ _).1]

/-! ### Verification of the cat state -/

namespace CatCheck

/-- **A run of the verification of a cat state** by parity checks on the pairs `pairs`
(Trivedi, NAT3045 (2026), Part 3, §2.2, the cat-state preparation and verification circuit;
Gottesman, Section 12.1.3, figure 12.4). It records the Pauli error `err k` on the cat state
before the check `k` (`err 0` is the error left by the preparation), the reported parities, and
the faulty locations: whether the preparation is faulty, and the faulty checks. A fault-free
preparation leaves no error; a faulty one an arbitrary error. A fault-free check reports the
parity of the bit flips of the current error on its pair
(`FT.toMatrix_Z_mul_Z_mulVec_of_support`) and does not change it; a faulty check reports an
arbitrary parity and multiplies the error by a Pauli operator whose bit flips are on at most one
qubit (a bit flip propagates only from control to target, and phase flips are degenerate on the
cat state). -/
structure Run (pairs : List (ι × ι)) where
  /-- The error on the cat state before the check `k`. -/
  err : ℕ → Pauli ι
  /-- The parity reported by the check `k`. -/
  out : ℕ → F2
  /-- Whether the preparation circuit is faulty. -/
  prep : Bool
  /-- The faulty checks. -/
  faulty : Finset ℕ
  faulty_lt : ∀ k ∈ faulty, k < pairs.length
  /-- A fault-free preparation gives the cat state. -/
  prep_good : prep = false → err 0 = 1
  /-- A fault-free check. -/
  good : ∀ k (hk : k < pairs.length), k ∉ faulty →
    err (k + 1) = err k ∧ out k = (err k).x pairs[k].1 + (err k).x pairs[k].2
  /-- A faulty check. -/
  bad : ∀ k ∈ faulty, ∃ G : Pauli ι, (G.x = 0 ∨ ∃ j, G.x = Pi.single j 1) ∧
    err (k + 1) = G * err k

namespace Run

variable {pairs : List (ι × ι)} (R : Run (ι := ι) pairs)

/-- On a stretch of fault-free checks the error does not change. -/
theorem err_add_eq (a : ℕ) : ∀ n, a + n ≤ pairs.length →
    (∀ k, a ≤ k → k < a + n → k ∉ R.faulty) → R.err (a + n) = R.err a := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro hm hk
    rw [← add_assoc, (R.good (a + n) (by omega) (hk _ (by omega) (by omega))).1]
    exact ih (by omega) fun k h1 h2 => hk k h1 (by omega)

/-- **Verification of the cat state** (Trivedi, NAT3045 (2026), Part 3, §2.2, cases (1)–(3);
Gottesman, Section 12.1.3, equation (12.6)). If the checked pairs connect all the qubits (every
bit pattern equal on all checked pairs is constant), there is at most one fault in the
preparation and the checks, and every check reports even parity, then the accepted state is
`c · F |cat⟩` with `F` a Pauli operator of weight at most one. -/
theorem exists_weight_le_one [Nonempty ι]
    (hconn : ∀ x : ι → F2, (∀ p ∈ pairs, x p.1 = x p.2) → x = 0 ∨ x = 1)
    (hR : R.prep.toNat + #R.faulty ≤ 1) (hacc : ∀ k < pairs.length, R.out k = 0) :
    ∃ F : Pauli ι, F.weight ≤ 1 ∧ ∃ c : ℂ,
      toMatrix (R.err pairs.length) *ᵥ catState ι 0 = c • (toMatrix F *ᵥ catState ι 0) := by
  rcases Nat.lt_or_ge #R.faulty 1 with h0 | h1
  · -- the checks are fault free: the preparation error passed all the checks
    have hnone : ∀ k, k ∉ R.faulty := fun k hk => by
      have := card_pos.mpr ⟨k, hk⟩
      omega
    have hall : ∀ n ≤ pairs.length, R.err n = R.err 0 := fun n hn => by
      simpa using R.err_add_eq 0 n (by omega) fun k _ _ => hnone k
    rw [hall _ le_rfl]
    refine exists_weight_le_one_of_catState _ ?_
    have hc := hconn (R.err 0).x fun p hp => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have h := (R.good k hk (hnone k)).2
      rw [hacc k hk, hall k hk.le] at h
      have h' := congrArg (· + (R.err 0).x pairs[k].2) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using h'.symm
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · -- one faulty check and a fault-free preparation
    have hprep : R.prep = false := by
      cases h : R.prep
      · rfl
      · rw [h, Bool.toNat_true] at hR
        omega
    have hcard : #R.faulty = 1 := by omega
    obtain ⟨f, hf⟩ := card_eq_one.mp hcard
    have hfm : f < pairs.length := R.faulty_lt f (by simp [hf])
    obtain ⟨G, hG, hGe⟩ := R.bad f (by simp [hf])
    have hbefore : R.err f = 1 := by
      rw [← R.prep_good hprep]
      simpa using R.err_add_eq 0 f (by omega) fun k _ hk => by simp [hf]; omega
    have hafter : R.err pairs.length = G := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hfm)
      rw [hn, R.err_add_eq (f + 1) n (by omega) fun k hk _ => by simp [hf]; omega, hGe,
        hbefore, mul_one]
    rw [hafter]
    refine exists_weight_le_one_of_catState G ?_
    rcases hG with hG | hG
    · exact Or.inl hG
    · exact Or.inr (Or.inr hG)

end Run

/-- The checks on the consecutive pairs `(i, i + 1)` of a chain of `n + 1` qubits. -/
def chainPairs (n : ℕ) : List (Fin (n + 1) × Fin (n + 1)) :=
  List.ofFn fun i : Fin n => (i.castSucc, i.succ)

/-- The consecutive pairs of a chain connect all its qubits: a bit pattern equal on them is
constant (Trivedi, NAT3045 (2026), Part 3, §2.2: the stabilizers `Z₁Z₂, …, Z_{n−1}Z_n`). -/
theorem eq_zero_or_eq_one_of_chainPairs (n : ℕ) (x : Fin (n + 1) → F2)
    (h : ∀ p ∈ chainPairs n, x p.1 = x p.2) : x = 0 ∨ x = 1 := by
  have hc : ∀ i : Fin (n + 1), x i = x 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      exact (h (i.castSucc, i.succ) (List.mem_ofFn.mpr ⟨i, rfl⟩)).symm
  rcases F2.eq_zero_or_eq_one (x 0) with h0 | h0
  · exact Or.inl (funext fun i => by rw [hc i, h0]; rfl)
  · exact Or.inr (funext fun i => by rw [hc i, h0]; rfl)

end CatCheck

/-! ### Preparation of encoded states by Shor error correction -/

namespace ShorPrep

variable {lam κ lam' κ' : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  [Fintype lam'] [DecidableEq lam'] [Fintype κ'] [DecidableEq κ'] {S S' : StabCode ι}

omit [Fintype ι] in
/-- The column matrix of a state, the preparation of the state from the one-dimensional input
space. -/
theorem of_mulVec_one (W : Matrix (ι → F2) (ι → F2) ℂ) (v : (ι → F2) → ℂ) [Fintype ι] :
    (W * Matrix.of fun x (_ : Unit) => v x) *ᵥ (fun _ => 1) = W *ᵥ v := by
  rw [← mulVec_mulVec]
  congr 1
  funext x
  simp [mulVec, dotProduct]

variable (F' : S'.Frame lam' κ')

/-- **Preparation by Shor error correction** (Trivedi, NAT3045 (2026), Part 3, §2.3; Gottesman,
Section 13.1.1, Theorem 13.1). Shor's error correction for the combined stabilizer `S'` (the
generators of the code and of the logical state, `{G₁, …, G_{n−k}, Z̄₁, …, Z̄_k}` for `|0̄⟩`),
with frame `F'`, is applied to a normalized input state `v`. The input is arbitrary: it models
the output of the non-fault-tolerant encoding circuit, with any number of faults in it ("fault
tolerant error correction can make an encoded state out of random junk"); the fault count `s`
is that of the error-correction part. -/
def gadget : Gadget ℕ Unit (ι → F2) (ShorEC.Record κ') :=
  fun s => {W | ∃ W' ∈ ShorEC.gadget F' (fun _ => s), ∃ v : (ι → F2) → ℂ, star v ⬝ᵥ v = 1 ∧
    W = fun c => W' c * Matrix.of fun x (_ : Unit) => v x}

omit [DecidableEq lam'] [DecidableEq κ'] in
/-- More errors give a larger space (Trivedi, NAT3045 (2026), Part 3, §1.2). -/
theorem errorSpace_mono_left {S : StabCode ι} {r r' : ℕ} (h : r ≤ r') :
    S.errorSpace r ≤ S.errorSpace r' :=
  Submodule.span_mono fun _ ⟨E, hE, ψ, hψ, hφ⟩ => ⟨E, hE.trans h, ψ, hψ, hφ⟩

omit [DecidableEq lam'] [DecidableEq κ'] in
/-- A larger stabilizer has smaller spaces of states with at most `r` errors. -/
theorem errorSpace_anti {S S' : StabCode ι} (h : S ≤ S') (r : ℕ) :
    S'.errorSpace r ≤ S.errorSpace r :=
  Submodule.span_mono fun _ ⟨E, hE, ψ, hψ, hφ⟩ => ⟨E, hE, ψ, StabCode.codeSpace_anti h hψ, hφ⟩

omit [DecidableEq lam'] [DecidableEq κ'] in
/-- **Propagation for preparation by Shor error correction** (Gottesman, Theorem 13.1, the PPP;
Trivedi, NAT3045 (2026), Part 3, §1.2, condition (1) for preparation): if the combined stabilizer
contains the stabilizer `S` of the code, then with `s ≤ 1` faults every Kraus operator prepares a
state with at most `s` errors with respect to the code, whatever the input. -/
theorem prop (hSS' : S ≤ S') {s : ℕ} (hs : s ≤ 1) {W : ShorEC.Record κ' → Matrix (ι → F2) Unit ℂ}
    (hW : W ∈ gadget F' s) (c : ShorEC.Record κ') :
    W c *ᵥ (fun _ => 1) ∈ S.errorSpace s := by
  obtain ⟨W', hW', v, -, rfl⟩ := hW
  rw [of_mulVec_one]
  exact errorSpace_anti hSS' s (ShorEC.ecA F' (σ := fun _ => s) hs hW' c v)

variable (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype lam'] [DecidableEq lam']
  in
/-- The ideal decoder of the code applied to a state with at most one error with respect to the
stabilizer of the encoded `|0̄⟩` returns multiples of the logical `|0⟩`, at every syndrome. -/
theorem exists_decodeKraus_mulVec_eq_smul [Finite κ] (hmin : F.IsMinWeight) (hd : S.DistGE 3)
    (h0 : S'.codeSpace = ℂ ∙ (F.encoderMatrix z *ᵥ Pi.single 0 1)) {w : (ι → F2) → ℂ}
    (hw : w ∈ S'.errorSpace 1) (k : κ → F2) :
    ∃ α : ℂ, F.decodeKraus z k *ᵥ w = α • Pi.single 0 1 := by
  cases nonempty_fintype κ
  suffices hle : S'.errorSpace 1 ≤
      (ℂ ∙ (Pi.single 0 1 : (lam → F2) → ℂ)).comap (F.decodeKraus z k).mulVecLin by
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hle hw)
    exact ⟨α, hα.symm⟩
  rw [StabCode.errorSpace, Submodule.span_le]
  rintro _ ⟨G, hG, ψ, hψ, rfl⟩
  rw [h0] at hψ
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hψ
  rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_smul, mulVec_smul,
    ShorEC.decodeKraus_mulVec]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · have h := F.logicalAction_toSymp_eq_zero hmin (t := 1) hd hG
    rw [GenPauli.toSymp_eq_zero_iff] at h
    rw [h, toMatrix_scalar, smul_mulVec, one_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact zero_mem _

omit [Fintype ι] [DecidableEq ι] [Fintype lam'] [DecidableEq lam'] [Fintype κ'] [DecidableEq κ']
  in
/-- A trace-preserving family of Kraus operators sending `w` to multiples of a unit vector `e`
gives `‖w‖² |e⟩⟨e|`. -/
theorem sum_vecMulVec_eq_smul {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype K]
    (D : K → Matrix n m ℂ) (hD : ∑ k, (D k)ᴴ * D k = 1) {e : n → ℂ} (he : star e ⬝ᵥ e = 1)
    {w : m → ℂ} (α : K → ℂ) (hα : ∀ k, D k *ᵥ w = α k • e) :
    ∑ k, vecMulVec (D k *ᵥ w) (star (D k *ᵥ w)) = (star w ⬝ᵥ w) • vecMulVec e (star e) := by
  have hnorm : star w ⬝ᵥ w = ∑ k, α k * star (α k) := by
    calc star w ⬝ᵥ w = star w ⬝ᵥ ((∑ k, (D k)ᴴ * D k) *ᵥ w) := by rw [hD, one_mulVec]
      _ = ∑ k, star (D k *ᵥ w) ⬝ᵥ (D k *ᵥ w) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
      _ = ∑ k, α k * star (α k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hα k, star_smul, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul,
          mul_one, mul_comm]
  simp only [hα, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, hnorm, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

omit [DecidableEq lam'] in
/-- **Correctness of preparation by Shor error correction, up to normalization** (Gottesman,
Theorem 13.1, the PCP: "an ideal decoder applied to such a state will give the ideal output
state"; Trivedi, NAT3045 (2026), Part 3, §2.3, preparation of `|0_L⟩`). Let the combined
stabilizer `S'` have as code space the line of the encoded `|0̄⟩`. For a code of distance at
least three with a table of least weight, with `s ≤ 1` faults
the decoded output of the gadget is the ideal state `|0⟩⟨0|` times the total weight
`∑_c ‖W_c‖²` of the Kraus operators on the input. -/
theorem decodeOut_eq_smul (hmin : F.IsMinWeight) (hd : S.DistGE 3)
    (h0 : S'.codeSpace = ℂ ∙ (F.encoderMatrix z *ᵥ Pi.single 0 1)) {s : ℕ} (hs : s ≤ 1)
    {W : ShorEC.Record κ' → Matrix (ι → F2) Unit ℂ} (hW : W ∈ gadget F' s) :
    decodeOut (F.decodeKraus z) W (fun _ => 1) (fun _ => 1) =
      (∑ c, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)) •
        vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) := by
  rw [decodeOut, Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨W', hW', v, -, rfl⟩ := hW
  have hw : W' c *ᵥ v ∈ S'.errorSpace 1 :=
    (errorSpace_mono_left hs) (ShorEC.ecA F' (σ := fun _ => s) hs hW' c v)
  have hα := fun k => exists_decodeKraus_mulVec_eq_smul F z hmin hd h0 hw k
  choose α hα using hα
  simp only [of_mulVec_one]
  refine sum_vecMulVec_eq_smul _ (F.sum_conjTranspose_decodeKraus_mul_self z) ?_ α hα
  simp [dotProduct, Pi.single_apply]

end ShorPrep

end FT
