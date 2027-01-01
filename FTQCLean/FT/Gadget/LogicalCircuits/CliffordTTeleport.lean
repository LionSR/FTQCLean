/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordTCompile

/-!
# Teleporting the `T` gate with a phase correction

Gottesman (arXiv:1310.2984, Section 6, l.441–449) completes the Clifford gates by the `π/8` gate
`T`, which conjugates the Pauli operators into the Clifford group: teleporting the data through
`(I ⊗ T)|Φ⟩` with the Bell outcome `m = (a | b)` applies `X^m T X^m = ± T (S†)^{a_q}`, so the
teleportation must be followed by the Clifford correction `S^{a_q}` chosen from the outcome. This
file compiles a logical Clifford+T circuit on `Bd` data blocks into a chain of out-and-back pairs
on the register of `Bd + 2` blocks: each Clifford step is compiled as in
`CliffordWord.compileStep`, and the `j`-th `T` gate on the qubit `q` is two pairs on the block
of `q`, the first teleported through `(I ⊗ T_q)|Φ⟩`, the second through `(I ⊗ S_q^{c j})|Φ⟩`,
where the correction bit `c j` is the `X` bit at `q` of the Bell outcome of the first.

The pairs of the chain (`CliffordWord.ttPairs`) do not depend on the correction bits; only the
gates (`CliffordWord.ttMat`) and the frame maps (`CliffordWord.ttFrame`) of the steps do. The
bookkeeping is the slot of each pair (`CliffordWord.ttSlot`): a Clifford pair with its circuit,
the `T` pair of the `i`-th `T` gate, or its correction pair.

## Main definitions

* `CliffordWord.ttPairs`: the pairs of the compiled chain.
* `CliffordWord.ttCirc c Ct k`, `CliffordWord.ttMat c Ct k`, `CliffordWord.ttFrame c Ct k`: the
  Clifford circuit, the gate and the frame map of step `k` for the correction bits `c`.
* `CliffordWord.ttRule`: the correction bits read off the Bell outcomes of the `T` steps.

## Main statements

* `CliffordWord.pmat_mul_tGate_mul_pmat`: `X^a Z^b T_q X^a Z^b = ± T_q (S_q†)^{a_q}`.
* `CliffordWord.ttRule_eq`, `CliffordWord.ttRule_congr`: the correction bit of the `i`-th `T` gate
  is the `X` bit of the Bell outcome of its `T` step, and the rule reads nothing else.
* `CliffordWord.ttCirc_ttRule_congr`, `CliffordWord.ttMat_ttRule_congr`,
  `CliffordWord.ttFrame_ttRule_congr`: the rule is causal, step `k` reads only the Bell outcomes
  of the steps before `k`.
* `CliffordWord.outPairGate_ttPairs`: the pairs carry the circuits of the rule `c = 0`.
* `CliffordWord.pairWord_ttPairs`: for every rule, the corrected gates multiply to the unitary of
  the Clifford+T circuit.
* `CliffordWord.re_sum_readOut_ttCompile`: **the logical compile theorem** for a fixed history of
  Bell outcomes, with the correction bits read off that history;
  `CliffordWord.sum_re_sum_readOut_ttCompile`: summed over the histories, the law `ctLawOn` of
  the circuit.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport
open MagicRealize (rf rf_zero rf_one)

namespace CliffordWord

/-! ### The `T` gate conjugated by a Pauli operator -/

section TGate

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The `T` gate as a diagonal matrix. -/
theorem tGate_eq_diagonal (q : Q) :
    Clifford.tGate q = diagonal fun s : Q → F2 => rf (Real.pi / 8) (s q) := by
  rw [Clifford.tGate, Clifford.rot_eq_diagonal]
  rfl

/-- `T_q S_q†` is the diagonal matrix of the `T` phases with the bit at `q` flipped. -/
theorem tGate_mul_conjTranspose_phaseGate (q : Q) :
    Clifford.tGate q * (Clifford.phaseGate q)ᴴ =
      diagonal fun s : Q → F2 => rf (Real.pi / 8) (s q + 1) := by
  rw [tGate_eq_diagonal, Clifford.phaseGate, Clifford.rot_conjTranspose, Clifford.rot_eq_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext s
  change rf (Real.pi / 8) (s q) * rf (-(Real.pi / 4)) (s q) = _
  rcases F2.eq_zero_or_eq_one (s q) with e | e <;> rw [e]
  · rw [zero_add, rf_zero, rf_zero, rf_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [show (1 : F2) + 1 = 0 from rfl, rf_one, rf_one, rf_zero, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **A diagonal gate of one qubit conjugated by a Pauli operator**: `X^a Z^b` conjugates the
diagonal matrix with entries `g (s q)` into `± ` the one with entries `g (s q + a q)`. -/
theorem pmat_mul_diagonal_mul_pmat (g : F2 → ℂ) (q : Q) (a b : Q → F2) :
    pmat a b * diagonal (fun s : Q → F2 => g (s q)) * pmat a b =
      F2.sign ℂ (b ⬝ᵥ a) • diagonal fun s : Q → F2 => g (s q + a q) := by
  ext t s
  rw [Matrix.mul_apply, Matrix.smul_apply, diagonal_apply, Finset.sum_eq_single (s + a)]
  · rw [mul_diagonal, pmat_apply, pmat_apply, ite_eq_left (rfl : s + a = s + a), add_assoc,
      F2.vec_add_self, add_zero, Pi.add_apply]
    by_cases hts : t = s
    · subst t
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, dotProduct_add, F2.sign_add]
      have := F2.sign_mul_self (R := ℂ) (b ⬝ᵥ s)
      linear_combination (F2.sign ℂ (b ⬝ᵥ a) * g (s q + a q)) * this
    · rw [ite_eq_right hts, ite_eq_right hts, zero_mul, zero_mul, smul_zero]
  · intro u _ hu
    rw [pmat_apply, ite_eq_right hu, mul_zero]
  · simp

/-- **`T` conjugated by a Pauli operator** (Gottesman arXiv:1310.2984, Section 6, l.447–449):
`X^a Z^b T_q X^a Z^b = ± T_q (S_q†)^{a_q}`, the sign `(-1)^{b·a}`. -/
theorem pmat_mul_tGate_mul_pmat (q : Q) (a b : Q → F2) :
    pmat a b * Clifford.tGate q * pmat a b =
      F2.sign ℂ (b ⬝ᵥ a) • (Clifford.tGate q * if a q = 1 then (Clifford.phaseGate q)ᴴ else 1) := by
  rw [tGate_eq_diagonal, pmat_mul_diagonal_mul_pmat]
  rcases F2.eq_zero_or_eq_one (a q) with e | e
  · simp only [e, add_zero, ite_eq_right (zero_ne_one : (0 : F2) ≠ 1), Matrix.mul_one]
  · rw [e, ite_eq_left rfl, ← tGate_eq_diagonal, tGate_mul_conjTranspose_phaseGate]

/-- The phase gate commutes with the `T` gate on the same qubit up to the unitarity of `S`:
`S_q T_q S_q† = T_q`. -/
theorem phaseGate_mul_tGate_mul_conjTranspose (q : Q) :
    Clifford.phaseGate q * (Clifford.tGate q * (Clifford.phaseGate q)ᴴ) = Clifford.tGate q := by
  have hc : Clifford.phaseGate q * Clifford.tGate q = Clifford.tGate q * Clifford.phaseGate q := by
    rw [Clifford.phaseGate, Clifford.tGate, Clifford.rot_mul_rot, Clifford.rot_mul_rot, add_comm]
  have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, Clifford.phaseGate, hu, Matrix.mul_one]

end TGate

/-- **The `T` gate on qubit `j` of block `d`** is the `T` gate on the qubit `(d, j)`. -/
theorem blockGate_tGate {B : ℕ} {K : Type} [Fintype K] [DecidableEq K] (d : Fin B) (j : K) :
    blockGate d (Clifford.tGate j) = Clifford.tGate (d, j) :=
  blockGate_onSite d j _

/-! ### The pairs and the slots of the compiled chain -/

section Slots

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The pairs of one step of a Clifford+T circuit** (Gottesman arXiv:1310.2984, Section 6,
l.441–449): the pairs `compileStep s` of a Clifford step; for a `T` gate on the qubit `q`, two
pairs on the block of `q` with no link, the first for the teleportation through
`(I ⊗ T)|Φ⟩`, the second for the correction. Their circuits are empty: the gates of these two
pairs are supplied by the slots (`CliffordWord.ttSlot`). -/
noncomputable def ttStepPairs : CTStep Bd K → List (OutPair Bd K)
  | .cliff s => compileStep s
  | .t q => [⟨q.1, [], none, fun _ he => nomatch he⟩, ⟨q.1, [], none, fun _ he => nomatch he⟩]

/-- **The pairs of the compiled chain of a Clifford+T circuit**: the pairs of its steps, then one
pair with the identity gate on data block `0`, which clears the spare blocks also for the empty
circuit. -/
noncomputable def ttPairs (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) : List (OutPair Bd K) :=
  Ct.flatMap ttStepPairs ++ [⟨⟨0, hBd⟩, [], none, fun _ he => nomatch he⟩]

theorem ttPairs_ne_nil (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) : ttPairs hBd Ct ≠ [] := by
  simp [ttPairs]

variable (K) in
/-- **The slot of a pair of the compiled chain**: a Clifford pair with its circuit, the `T` pair
of the `i`-th `T` gate on the qubit `q` of its block, or the correction pair of that gate. -/
inductive TTSlot where
  /-- A pair with the Clifford circuit `g`. -/
  | cliff (g : CliffordCircuit K)
  /-- The `T` pair of the `i`-th `T` gate, on the qubit `q`. -/
  | tOut (i : ℕ) (q : K)
  /-- The correction pair of the `i`-th `T` gate, on the qubit `q`. -/
  | corr (i : ℕ) (q : K)

/-- **The slot of the pair `j`** of the compiled chain of `Ct`, the `T` gates counted from `n`.
Past the pairs of the steps (the final pair) the slot is the empty Clifford circuit. -/
noncomputable def ttSlot : List (CTStep Bd K) → ℕ → ℕ → TTSlot K
  | [], _, _ => .cliff []
  | .cliff s :: Ct, n, j => if h : j < (compileStep s).length then .cliff (compileStep s)[j].gate
      else ttSlot Ct n (j - (compileStep s).length)
  | .t q :: Ct, n, j => if j = 0 then .tOut n q.2 else if j = 1 then .corr n q.2
      else ttSlot Ct (n + 1) (j - 2)

/-- **The Clifford circuit of a slot** for the correction bits `c`: the circuit of a Clifford
pair, the empty circuit at a `T` pair, and `S_q^{c i}` at the correction pair of the `i`-th `T`
gate. -/
def slotCirc (c : ℕ → Bool) : TTSlot K → CliffordCircuit K
  | .cliff g => g
  | .tOut _ _ => []
  | .corr i q => if c i then [.S q] else []

/-- **The gate of a slot**: `T_q` at a `T` pair, the matrix of the circuit otherwise. -/
noncomputable def slotMat (c : ℕ → Bool) : TTSlot K → Matrix (K → F2) (K → F2) ℂ
  | .cliff g => CliffordCircuit.toMatrix g
  | .tOut _ q => Clifford.tGate q
  | .corr i q => CliffordCircuit.toMatrix (slotCirc c (.corr i q))

/-- **The gate of a slot with the phase of its Bell outcome absorbed**: `T_q (S_q†)^{c i}` at the
`T` pair of the `i`-th `T` gate, the matrix of the circuit otherwise. -/
noncomputable def slotNorm (c : ℕ → Bool) : TTSlot K → Matrix (K → F2) (K → F2) ℂ
  | .cliff g => CliffordCircuit.toMatrix g
  | .tOut i q => Clifford.tGate q * if c i then (Clifford.phaseGate q)ᴴ else 1
  | .corr i q => CliffordCircuit.toMatrix (slotCirc c (.corr i q))

/-- **The Clifford circuit of step `k`** of the compiled chain of `Ct` for the correction bits
`c`: the circuit of the slot of pair `k / 2` at the even steps, the empty circuit at the odd
steps (the teleportations back). -/
noncomputable def ttCirc (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) : CliffordCircuit K :=
  if k % 2 = 0 then slotCirc c (ttSlot Ct 0 (k / 2)) else []

/-- **The gate of step `k`** of the compiled chain of `Ct` for the correction bits `c`
(Gottesman arXiv:1310.2984, Section 6, l.441–449): `T_q` at the even step of a `T` pair, the
matrix of the circuit of the step otherwise. -/
noncomputable def ttMat (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) :
    Matrix (K → F2) (K → F2) ℂ :=
  if k % 2 = 0 then slotMat c (ttSlot Ct 0 (k / 2)) else 1

/-- **The frame map of step `k`** of the compiled chain of `Ct` for the correction bits `c`: the
frame map of its circuit, the identity at the `T` steps. -/
noncomputable def ttFrame (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) :
    Symp K F2 →ₗ[F2] Symp K F2 :=
  CliffordCircuit.frameLin (ttCirc c Ct k)

/-- **The correction bits from the Bell outcomes `H j` of the pairs `j`** of the compiled chain of
`Ct`: bit `i` is the `X` bit at its qubit of the Bell outcome of the `T` pair of the `i`-th `T`
gate. -/
noncomputable def ttRuleAt : List (CTStep Bd K) → (ℕ → Symp K F2) → ℕ → Bool
  | [], _, _ => false
  | .cliff s :: Ct, H, i => ttRuleAt Ct (fun j => H (j + (compileStep s).length)) i
  | .t q :: _, H, 0 => decide (Symp.x (H 0) q.2 = 1)
  | .t _ :: Ct, H, i + 1 => ttRuleAt Ct (fun j => H (j + 2)) i

/-- **The correction rule of the compiled chain** (Gottesman arXiv:1310.2984, Section 6,
l.441–449: the correction of a teleported `T` gate is chosen from its Bell outcome): from the
Bell outcomes `hist k` of the steps of the chain, the correction bit of the `i`-th `T` gate is the
`X` bit at its qubit of the Bell outcome of the even step of its `T` pair. -/
noncomputable def ttRule (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (hist : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2) : ℕ → Bool :=
  ttRuleAt Ct fun j => if h : 2 * j < 2 * (ttPairs hBd Ct).length then hist ⟨2 * j, h⟩ else 0

/-- The slot of a `T` pair determines the correction bit of its `T` gate. -/
theorem ttRuleAt_of_slot (Ct : List (CTStep Bd K)) :
    ∀ {n j i : ℕ} {q : K}, ttSlot Ct n j = .tOut i q →
      n ≤ i ∧ ∀ H, ttRuleAt Ct H (i - n) = decide (Symp.x (H j) q = 1) := by
  induction Ct with
  | nil => intro n j i q h; cases h
  | cons s Ct ih =>
    intro n j i q h
    cases s with
    | cliff s =>
      rw [ttSlot] at h
      split_ifs at h with hj
      obtain ⟨hn, hH⟩ := ih h
      refine ⟨hn, fun H => ?_⟩
      rw [ttRuleAt, hH, Nat.sub_add_cancel (by omega)]
    | t q' =>
      rw [ttSlot] at h
      split_ifs at h with h0 h1
      · cases h
        subst h0
        exact ⟨le_rfl, fun H => by rw [Nat.sub_self, ttRuleAt]⟩
      · obtain ⟨hn, hH⟩ := ih h
        refine ⟨by omega, fun H => ?_⟩
        rw [show i - n = i - (n + 1) + 1 by omega, ttRuleAt, hH, Nat.sub_add_cancel (by omega)]

/-- **The correction pair follows its `T` pair**: the pair before the correction pair of the
`i`-th `T` gate is its `T` pair. -/
theorem ttSlot_pred_of_corr (Ct : List (CTStep Bd K)) :
    ∀ {n j i : ℕ} {q : K}, ttSlot Ct n j = .corr i q → 1 ≤ j ∧ ttSlot Ct n (j - 1) = .tOut i q := by
  induction Ct with
  | nil => intro n j i q h; cases h
  | cons s Ct ih =>
    intro n j i q h
    cases s with
    | cliff s =>
      rw [ttSlot] at h
      split_ifs at h with hj
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, ?_⟩
      rw [ttSlot, dite_eq_right (by omega), show j - 1 - (compileStep s).length =
        j - (compileStep s).length - 1 by omega, h2]
    | t q' =>
      rw [ttSlot] at h
      split_ifs at h with h0 h1
      · cases h
        subst h1
        exact ⟨le_rfl, by rw [ttSlot, ite_eq_left rfl]⟩
      · obtain ⟨h1', h2⟩ := ih h
        refine ⟨by omega, ?_⟩
        rw [ttSlot, ite_eq_right (by omega), ite_eq_right (by omega),
          show j - 1 - 2 = j - 2 - 1 by omega, h2]

/-- **The correction rule reads only the Bell outcomes of the `T` pairs.** -/
theorem ttRuleAt_congr (Ct : List (CTStep Bd K)) :
    ∀ {n : ℕ} {H H' : ℕ → Symp K F2}, (∀ j i q, ttSlot Ct n j = .tOut i q → H j = H' j) →
      ttRuleAt Ct H = ttRuleAt Ct H' := by
  induction Ct with
  | nil => intro n H H' _; rfl
  | cons s Ct ih =>
    intro n H H' h
    cases s with
    | cliff s =>
      funext i
      rw [ttRuleAt, ttRuleAt, ih (n := n) fun j i q hs => h _ i q (by
        rw [ttSlot, dite_eq_right (by omega), Nat.add_sub_cancel]
        exact hs)]
    | t q =>
      funext i
      cases i with
      | zero => rw [ttRuleAt, ttRuleAt, h 0 n q.2 (by rw [ttSlot, ite_eq_left rfl])]
      | succ i =>
        rw [ttRuleAt, ttRuleAt, ih (n := n + 1) fun j i q hs => h _ i q (by
          rw [ttSlot, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
          exact hs)]

/-- **The correction bit of the `i`-th `T` gate** is the `X` bit at its qubit `q` of the Bell
outcome of the even step `k` of its `T` pair. -/
theorem ttRule_eq (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (hist : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2) {k : Fin (2 * (ttPairs hBd Ct).length)}
    (hk : (k : ℕ) % 2 = 0) {i : ℕ} {q : K} (hs : ttSlot Ct 0 ((k : ℕ) / 2) = .tOut i q) :
    ttRule hBd Ct hist i = decide (Symp.x (hist k) q = 1) := by
  obtain ⟨-, hH⟩ := ttRuleAt_of_slot Ct hs
  have hk' : 2 * ((k : ℕ) / 2) = k := by omega
  rw [ttRule, ← Nat.sub_zero i, hH, dite_eq_left (by omega)]
  simp only [hk', Fin.eta]

/-- **The correction rule reads only the Bell outcomes of the even steps of the `T` pairs.** -/
theorem ttRule_congr (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    {hist hist' : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2}
    (h : ∀ k : Fin (2 * (ttPairs hBd Ct).length), (k : ℕ) % 2 = 0 →
      ∀ i q, ttSlot Ct 0 ((k : ℕ) / 2) = .tOut i q → hist k = hist' k) :
    ttRule hBd Ct hist = ttRule hBd Ct hist' := by
  refine ttRuleAt_congr Ct (n := 0) fun j i q hs => ?_
  split_ifs with hj
  · exact h ⟨2 * j, hj⟩ (by simp) i q (by simpa using hs)
  · rfl

/-- **The correction rule is causal**: the circuit of step `k` reads only the Bell outcomes of the
steps before `k`. -/
theorem ttCirc_ttRule_congr (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    {hist hist' : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2} (k : ℕ)
    (h : ∀ k' : Fin (2 * (ttPairs hBd Ct).length), (k' : ℕ) < k → hist k' = hist' k') :
    ttCirc (ttRule hBd Ct hist) Ct k = ttCirc (ttRule hBd Ct hist') Ct k := by
  unfold ttCirc
  split_ifs with hk
  · rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · rfl
    · rfl
    · obtain ⟨h1, h2⟩ := ttSlot_pred_of_corr Ct hs
      obtain ⟨-, hH⟩ := ttRuleAt_of_slot Ct h2
      have e : ttRule hBd Ct hist i = ttRule hBd Ct hist' i := by
        rw [ttRule, ttRule, ← Nat.sub_zero i, hH, hH]
        congr 3
        split_ifs with hj
        · rw [h ⟨2 * (k / 2 - 1), hj⟩ (by rw [Fin.val_mk]; omega)]
        · rfl
      rw [slotCirc, slotCirc, e]
  · rfl

/-- The gate of step `k` reads only the Bell outcomes of the steps before `k`. -/
theorem ttMat_ttRule_congr (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    {hist hist' : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2} (k : ℕ)
    (h : ∀ k' : Fin (2 * (ttPairs hBd Ct).length), (k' : ℕ) < k → hist k' = hist' k') :
    ttMat (ttRule hBd Ct hist) Ct k = ttMat (ttRule hBd Ct hist') Ct k := by
  have e := ttCirc_ttRule_congr hBd Ct k h
  unfold ttMat
  unfold ttCirc at e
  split_ifs with hk
  · rw [ite_eq_left hk, ite_eq_left hk] at e
    rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · rfl
    · rfl
    · rw [hs] at e
      rw [slotMat, slotMat, e]
  · rfl

/-- The frame map of step `k` reads only the Bell outcomes of the steps before `k`. -/
theorem ttFrame_ttRule_congr (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    {hist hist' : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2} (k : ℕ)
    (h : ∀ k' : Fin (2 * (ttPairs hBd Ct).length), (k' : ℕ) < k → hist k' = hist' k') :
    ttFrame (ttRule hBd Ct hist) Ct k = ttFrame (ttRule hBd Ct hist') Ct k := by
  rw [ttFrame, ttFrame, ttCirc_ttRule_congr hBd Ct k h]

end Slots

/-! ### The pairs carry no correction bit -/

section Pairs

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

theorem ttPairs_cons (hBd : 0 < Bd) (s : CTStep Bd K) (Ct : List (CTStep Bd K)) :
    ttPairs hBd (s :: Ct) = ttStepPairs s ++ ttPairs hBd Ct := by
  simp [ttPairs]

/-- The circuit of pair `m` of the compiled chain is the circuit of its slot for the rule `0`. -/
theorem getElem_ttPairs_gate (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) :
    ∀ (n m : ℕ) (hm : m < (ttPairs hBd Ct).length),
      (ttPairs hBd Ct)[m].gate = slotCirc (fun _ => false) (ttSlot Ct n m) := by
  induction Ct with
  | nil =>
    intro n m hm
    obtain rfl : m = 0 := by simpa [ttPairs] using hm
    rfl
  | cons s Ct ih =>
    intro n m hm
    simp only [ttPairs_cons] at hm ⊢
    cases s with
    | cliff s =>
      simp only [ttStepPairs] at hm ⊢
      rw [ttSlot]
      by_cases h1 : m < (compileStep s).length
      · rw [List.getElem_append_left h1, dite_eq_left h1]
        rfl
      · rw [List.getElem_append_right (by omega), dite_eq_right h1]
        exact ih n _ _
    | t q =>
      simp only [ttStepPairs] at hm ⊢
      rw [ttSlot]
      by_cases h0 : m = 0
      · subst h0
        rfl
      by_cases h1 : m = 1
      · subst h1
        rfl
      rw [ite_eq_right h0, ite_eq_right h1, List.getElem_append_right (by simp; omega)]
      exact ih (n + 1) _ _

/-- **The pairs of the compiled chain do not depend on the correction bits**: the circuit
`outPairGate` of step `k` of the pairs is the circuit of the step for the rule `0`, the empty
circuit at the `T` and the correction pairs. -/
theorem outPairGate_ttPairs (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (k : Fin (2 * (ttPairs hBd Ct).length)) :
    outPairGate (ttPairs hBd Ct) k = ttCirc (fun _ => false) Ct k := by
  unfold outPairGate ttCirc
  split_ifs
  · exact getElem_ttPairs_gate hBd Ct 0 _ _
  · rfl

/-- Past the pairs of the steps, the slot is the empty Clifford circuit. -/
theorem ttSlot_add_length (Ct : List (CTStep Bd K)) :
    ∀ n j, ttSlot Ct n (j + (Ct.flatMap ttStepPairs).length) = .cliff [] := by
  induction Ct with
  | nil => intro n j; rfl
  | cons s Ct ih =>
    intro n j
    cases s with
    | cliff s =>
      simp only [List.flatMap_cons, List.length_append, ttStepPairs]
      rw [ttSlot, dite_eq_right (by omega), show j + ((compileStep s).length +
        (Ct.flatMap ttStepPairs).length) - (compileStep s).length =
          j + (Ct.flatMap ttStepPairs).length by omega, ih]
    | t q =>
      simp only [List.flatMap_cons, List.length_append, ttStepPairs, List.length_cons,
        List.length_nil]
      rw [ttSlot, ite_eq_right (by omega), ite_eq_right (by omega),
        show j + (0 + 1 + 1 + (Ct.flatMap ttStepPairs).length) - 2 =
          j + (Ct.flatMap ttStepPairs).length by omega, ih]

/-- **The corrected gates of the pairs of the steps multiply to the unitary of the circuit**, for
every rule `c`: at each `T` gate the correction `S^{c i}` cancels the phase `(S†)^{c i}`. -/
theorem pairWord_flatMap_ttStepPairs (c : ℕ → Bool) (Ct : List (CTStep Bd K)) :
    ∀ n, pairWord (Ct.flatMap ttStepPairs) (fun j => slotNorm c (ttSlot Ct n j)) = ctWord Ct := by
  induction Ct with
  | nil => intro n; rfl
  | cons s Ct ih =>
    intro n
    rw [List.flatMap_cons, pairWord_append, ctWord_cons]
    cases s with
    | cliff s =>
      have hsh : (fun j => slotNorm c (ttSlot (.cliff s :: Ct) n (j + (ttStepPairs
          (.cliff s : CTStep Bd K)).length))) = fun j => slotNorm c (ttSlot Ct n j) := by
        funext j
        simp only [ttStepPairs]
        rw [ttSlot, dite_eq_right (by omega), Nat.add_sub_cancel]
      rw [hsh, ih n]
      congr 1
      simp only [ttStepPairs]
      rw [pairWord_congr (compileStep s) (W' := fun j => if h : j < (compileStep s).length then
          CliffordCircuit.toMatrix (compileStep s)[j].gate else 1) fun j hj => by
        rw [ttSlot, dite_eq_left hj, dite_eq_left hj, slotNorm],
        ← outPairWord_eq_pairWord, outPairWord_compileStep]
      rfl
    | t q =>
      have hsh : (fun j => slotNorm c (ttSlot (.t q :: Ct) n (j + (ttStepPairs
          (.t q : CTStep Bd K)).length))) = fun j => slotNorm c (ttSlot Ct (n + 1) j) := by
        funext j
        simp only [ttStepPairs, List.length_cons, List.length_nil]
        rw [ttSlot, ite_eq_right (by omega), ite_eq_right (by omega),
          show j + (0 + 1 + 1) - 2 = j by omega]
      rw [hsh, ih (n + 1)]
      congr 1
      simp only [ttStepPairs, pairWord, optLinkMat, Option.elim, Matrix.one_mul]
      rw [ttSlot, ttSlot, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, slotNorm,
        slotNorm, ← blockGate_mul, CTStep.mat, ← blockGate_tGate]
      congr 1
      by_cases hc : c n = true
      · simp only [slotCirc, hc, ite_true, CliffordCircuit.toMatrix, CliffordGate.toMatrix,
          Matrix.one_mul]
        exact phaseGate_mul_tGate_mul_conjTranspose q.2
      · rw [slotCirc, ite_eq_right hc, ite_eq_right hc, Matrix.mul_one]
        exact Matrix.one_mul (Clifford.tGate q.2)

/-- **The corrected gates of the compiled chain multiply to the unitary of the circuit**
(Gottesman arXiv:1310.2984, Section 6, l.441–449), for every rule `c`. -/
theorem pairWord_ttPairs (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (c : ℕ → Bool) :
    pairWord (ttPairs hBd Ct) (fun j => slotNorm c (ttSlot Ct 0 j)) = ctWord Ct := by
  have h0 := ttSlot_add_length Ct 0 0
  rw [zero_add] at h0
  rw [ttPairs, pairWord_append, pairWord_flatMap_ttStepPairs c Ct 0]
  simp only [pairWord, zero_add, h0, slotNorm, optLinkMat, Option.elim, Matrix.one_mul]
  rw [show CliffordCircuit.toMatrix ([] : CliffordCircuit K) = 1 from rfl, blockGate_one,
    Matrix.one_mul]

end Pairs

/-! ### The logical law of the compiled chain -/

section Law

open SingleShotBlocks SingleShotBlocks.TeleChain

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The gate applied by step `k` with the Bell outcome `m`** (Gottesman arXiv:1310.2984,
Section 6, l.441–449). If the correction bit of the `T` gate of step `k` (if any) is the `X` bit
of `m` at its qubit, then teleporting through the gate `ttMat c Ct k` with the frame map
`ttFrame c Ct k` and the Bell outcome `m` applies, up to a phase, the gate of the slot with the
phase absorbed (`CliffordWord.slotNorm`) at the even steps and the identity at the odd steps. -/
theorem bellGate_ttMat (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) (m : Symp K F2)
    (hc : k % 2 = 0 → ∀ i q, ttSlot Ct 0 (k / 2) = .tOut i q → c i = decide (Symp.x m q = 1)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ bellGate (ttMat c Ct k) (ttFrame c Ct k) m =
      u • if k % 2 = 0 then slotNorm c (ttSlot Ct 0 (k / 2)) else 1 := by
  have hcl : ∀ g : CliffordCircuit K, ∃ u : ℂ, ‖u‖ = 1 ∧
      bellGate (CliffordCircuit.toMatrix g) (CliffordCircuit.frameLin g) m =
        u • CliffordCircuit.toMatrix g :=
    fun g => bellGate_eq_smul_of_normalizer (CliffordCircuit.toMatrix_mul_pmat g) m
  unfold ttMat ttFrame ttCirc
  split_ifs with hk
  · rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · exact hcl g
    · refine ⟨F2.sign ℂ (Symp.z m ⬝ᵥ Symp.x m), by simp [F2.sign], ?_⟩
      rw [slotMat, slotCirc, slotNorm, hc hk i q hs, bellGate, CliffordCircuit.frameLin_nil,
        pmat_mul_tGate_mul_pmat]
      simp only [decide_eq_true_eq]
    · exact hcl _
  · exact hcl []

/-- **The logical compile theorem for a Clifford+T circuit, for one history of Bell outcomes**
(Gottesman arXiv:1310.2984, Theorem 1 and Section 6, l.441–449). Let `C` be a chain on the
register of `Bd` data blocks and two spare blocks whose teleported gates and links are those of
the pairs `ttPairs hBd Ct` of a logical Clifford+T circuit `Ct`. Fix the Bell outcomes `h k` of
all steps, and let the correction bits `c` be read off them by `ttRule`. Start from any matrix
`σ` on the data blocks, tensored with any matrix `τ` of trace one on the spare blocks. Then the
signed pushforward of the products of the phase-point coefficients of the initial state and of
the vectorization states `teleState (ttMat c Ct k)` of the gates, along the Bell outcomes and the
linked logical run with the frame maps `ttFrame c Ct k`, restricted to the Bell outcomes `h` and
every block read in its basis `bas`, is `4^{-|K| N}` (`N` the number of steps) times the law
`ctLawOn σ` of the circuit on the data blocks when the spare blocks read `0`, and `0`
otherwise. -/
theorem re_sum_readOut_ttCompile {T : ℕ} (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (C : TeleChain (Bd + 2) T (2 * (ttPairs hBd Ct).length))
    (hg : C.gate = outPairTele (ttPairs hBd Ct)) (hl : C.link = outPairLink (ttPairs hBd Ct))
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (h : Fin (2 * (ttPairs hBd Ct).length) → (K → Bool) × (K → Bool))
    (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    let c := ttRule hBd Ct fun k => bpt (h k).1 (h k).2
    (∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
      ∑ u : Fin (2 * (ttPairs hBd Ct).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin (2 * (ttPairs hBd Ct).length), ppCoef (teleState (ttMat c Ct k))
          (u k).1 (u k).2) *
        if C.bellRun linkSymp (fun k => ttFrame c Ct k) (FTQCLean.Tower.blockFrame (bpt x z)) u =
              (fun k => bpt (h k).1 (h k).2) ∧
            readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z)) (fun k F =>
              pairPt (ttFrame c Ct k) (u k) + ttFrame c Ct k (F (C.gate k).data))
                (2 * (ttPairs hBd Ct).length)) = y
        then 1 else 0).re =
      (((2 : ℝ) ^ Fintype.card K)⁻¹ ^ 2) ^ (2 * (ttPairs hBd Ct).length) *
        if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
          ctLawOn σ (fun i => bas (Fin.castAdd 2 i)) Ct (fun i => y (Fin.castAdd 2 i))
        else 0 := by
  intro c
  have hlk : ∀ k e, C.link k = some e → ∀ p,
      FTQCLean.Tower.blockFrame (LogicalTeleport.permFrame (linkEquiv (K := K) e) p) =
        linkSymp e (FTQCLean.Tower.blockFrame p) :=
    fun k e he p => blkOf_permFrame_linkEquiv (C.link_ne k e he) p
  have key := C.sum_ppCoef_bellState (U := fun k => ttMat c Ct k)
    (Γ := fun k => ttFrame c Ct k) (fun k p q => map_add _ p q) hlk (regTensor σ τ)
    fun H F => if H = (fun k => bpt (h k).1 (h k).2) ∧ readOut bas F = y then (1 : ℂ) else 0
  refine (congrArg Complex.re key).trans ?_
  have hcol : ∀ ρ : (Fin (2 * (ttPairs hBd Ct).length) → (K → Bool) × (K → Bool)) →
      Matrix (Fin (Bd + 2) × K → F2) (Fin (Bd + 2) × K → F2) ℂ,
      ∑ h' : Fin (2 * (ttPairs hBd Ct).length) → (K → Bool) × (K → Bool), ∑ x, ∑ z,
        ppCoef (ρ h') x z * (if (fun k => bpt (h' k).1 (h' k).2) =
          (fun k => bpt (h k).1 (h k).2) ∧ readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) =
            y then 1 else 0) =
      ∑ x, ∑ z, ppCoef (ρ h) x z * if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) =
          y then 1 else 0 := by
    intro ρ
    rw [Finset.sum_eq_single h]
    · simp only [true_and]
    · intro h' _ hne
      have hne' : (fun k => bpt (h' k).1 (h' k).2) ≠ fun k => bpt (h k).1 (h k).2 := by
        intro e
        refine hne (funext fun k => ?_)
        have e1 := congrArg Symp.x (congrFun e k)
        have e2 := congrArg Symp.z (congrFun e k)
        simp only [bpt, Symp.x_mk, Symp.z_mk] at e1 e2
        exact Prod.ext (toF_injective e1) (toF_injective e2)
      simp [hne']
    · simp
  rw [hcol fun h' => C.idealState (fun k => bellGate (ttMat c Ct k) (ttFrame c Ct k)
      (bpt (h' k).1 (h' k).2)) linkEquiv (regTensor σ τ) (2 * (ttPairs hBd Ct).length)]
  have hr : (((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2) ^ (2 * (ttPairs hBd Ct).length) =
      ((((2 : ℝ) ^ Fintype.card K)⁻¹ ^ 2) ^ (2 * (ttPairs hBd Ct).length) : ℝ) := by
    push_cast
    rfl
  rw [hr, Complex.re_ofReal_mul, ← mixedBorn_eq_re_sum,
    C.idealState_congr_smul (U := fun k => if (k : ℕ) % 2 = 0 then
      slotNorm c (ttSlot Ct 0 ((k : ℕ) / 2)) else 1)
      (fun k => bellGate_ttMat c Ct k _ fun hk _ _ hs => ttRule_eq hBd Ct _ hk hs),
    mixedBorn_idealState_outPairs (ttPairs hBd Ct) (ttPairs_ne_nil hBd Ct) C hg hl
      (W := fun j => slotNorm c (ttSlot Ct 0 j)) (fun m hm => by simp [Nat.add_mod])
      (fun m hm => by simp) σ hτ bas y, pairWord_ttPairs]
  rfl

/-- **The logical compile theorem for a Clifford+T circuit** (Gottesman arXiv:1310.2984,
Theorem 1 and Section 6, l.441–449: the `π/8` gate teleported through `(I ⊗ T)|Φ⟩`, then the
correction `S^b` teleported through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the Bell outcome). Summing
`CliffordWord.re_sum_readOut_ttCompile` over all histories `h` of Bell outcomes, each history
with the correction bits read off it, gives probability `0` to every outcome not reading `0` on
the spare blocks, and on the others the law `ctLawOn σ` of the circuit on the data blocks. -/
theorem sum_re_sum_readOut_ttCompile {T : ℕ} (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    (C : TeleChain (Bd + 2) T (2 * (ttPairs hBd Ct).length))
    (hg : C.gate = outPairTele (ttPairs hBd Ct)) (hl : C.link = outPairLink (ttPairs hBd Ct))
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    ∑ h : Fin (2 * (ttPairs hBd Ct).length) → (K → Bool) × (K → Bool),
      (∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
        ∑ u : Fin (2 * (ttPairs hBd Ct).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
          (∏ k : Fin (2 * (ttPairs hBd Ct).length),
            ppCoef (teleState (ttMat (ttRule hBd Ct fun k => bpt (h k).1 (h k).2) Ct k))
              (u k).1 (u k).2) *
          if C.bellRun linkSymp
                (fun k => ttFrame (ttRule hBd Ct fun k => bpt (h k).1 (h k).2) Ct k)
                (FTQCLean.Tower.blockFrame (bpt x z)) u = (fun k => bpt (h k).1 (h k).2) ∧
              readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z)) (fun k F =>
                pairPt (ttFrame (ttRule hBd Ct fun k => bpt (h k).1 (h k).2) Ct k) (u k) +
                  ttFrame (ttRule hBd Ct fun k => bpt (h k).1 (h k).2) Ct k (F (C.gate k).data))
                  (2 * (ttPairs hBd Ct).length)) = y
          then 1 else 0).re =
      if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
        ctLawOn σ (fun i => bas (Fin.castAdd 2 i)) Ct (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  rw [Finset.sum_congr rfl fun h _ => re_sum_readOut_ttCompile hBd Ct C hg hl σ hτ bas h y,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hK : ((2 : ℝ) ^ Fintype.card K * 2 ^ Fintype.card K) * ((2 ^ Fintype.card K)⁻¹ ^ 2) = 1 := by
    field_simp
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← mul_pow, hK, one_pow, one_mul]

end Law

end CliffordWord
