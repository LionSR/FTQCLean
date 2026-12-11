/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryReorder

/-!
# Lemma 14.5 in the memory model from decoded rectangles

`FTQCLean.FT.ExRec.HilbertChannelLevel` proves Lemma 14.5 for channel circuits: the decoded
`FT(C)`, with every good rectangle replaced by an ideal location of its channel
(`HilbertStrip.goodFamCh`), is a realization of the noisy `C` with the same outcome distribution.
This file proves the same step for circuits with a noiseless classical memory
(`HilbertStrip.CMCircuit`) and faults seeing the selected gate
(`FTQCLean.FT.ExRec.HilbertMemoryViewNoise`), from **decoded rectangles**: one memory-controlled
instrument per location of `C`, on the logical register of `C` times a syndrome register per
block, controlled by the memory of `C`.

## The data

* `CMCircuit.DecRect C blk S` (**decoded rectangles**): for each location `j`, Kraus operators
  `op j m p` on `(B → Lb) × (B → S)` for every memory value `m`, each with an outcome `lab j p` of
  the location (the memory is updated by `C.upd j m (lab j p)`); every family trace preserving,
  seeing the memory only through the instrument `C.gate j m`, and acting on the blocks of `j` and
  their syndrome registers.
* `DecRect.state`: the classical-quantum state of the decoded rectangles applied in order.
* `CMCircuit.GoodLoc R j` (**a correct good rectangle**): a filter `Pf` and an ideal location of
  the instrument of `j` (`IdealCM`, block-local, seeing only the selected instrument) which, on
  every Hermitian input passing `Pf`, acts on every branch of the next memory as the rectangle.
  The agreement is required per *memory branch*, not per Kraus operator: a preparation discards
  the logical input, and its rectangle is a preparation only as a channel.

## Main results

* `DecRect.mul_state_eq` (**the filter invariant**): a filter that every rectangle between `j₀`
  and `j` commutes with, and that is passed by the initial state (`j₀ = 0`) or contains the
  range of every Kraus operator of the rectangle `j₀ - 1`, passes the state before `j`.
* `CMCircuit.goodLoc_ofKraus` (the analogue of `goodFamCh_spec`): Kraus operators acting on the
  filtered inputs as `gate j m (lab p) ⊗ A m p` give a correct good rectangle.
* `DecRect.simView` (**the simulating realization**): bad locations are the decoded rectangles,
  good locations the ideal locations of their `GoodLoc`; a `ViewLocalRealization` of `C` with
  faults confined to the bad locations.
* `DecRect.simView_state`, `DecRect.simView_out` (**Lemma 14.5 into the class**): if every good
  filter passes the state before its location, the simulating realization has the state, and so
  the outcome distribution, of the decoded rectangles.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 14.5, 14.6, Theorem 14.1,
Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-! ### Filters along memory-controlled instruments -/

namespace CKFam

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]

theorem mul_step_of_range (F : CKFam X M) (ρ : M → Matrix X X ℂ) {P : Matrix X X ℂ}
    (hP : ∀ m k, P * (F.fam m).op k = (F.fam m).op k) (m' : M) :
    P * F.step ρ m' = F.step ρ m' := by
  simp only [step, Matrix.mul_sum, mul_ite, Matrix.mul_zero]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]

theorem mul_step_of_commute (F : CKFam X M) {ρ : M → Matrix X X ℂ} {P : Matrix X X ℂ}
    (hP : ∀ m k, P * (F.fam m).op k = (F.fam m).op k * P) (hρ : ∀ m, P * ρ m = ρ m)
    (m' : M) : P * F.step ρ m' = F.step ρ m' := by
  simp only [step, Matrix.mul_sum, mul_ite, Matrix.mul_zero]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.mul_assoc _ P, hρ]

theorem step_isHermitian (F : CKFam X M) {ρ : M → Matrix X X ℂ} (hρ : ∀ m, (ρ m).IsHermitian)
    (m' : M) : (F.step ρ m').IsHermitian := by
  have key : ∀ m k, (if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ
      else 0).IsHermitian := fun m k => by
    split_ifs
    · exact isHermitian_mul_mul_conjTranspose _ (hρ m)
    · exact isHermitian_zero
  change (∑ m, ∑ k, (if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ
      else 0)).IsHermitian
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => (key m k).eq

end CKFam

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)
  (S : Type) [Fintype S] [DecidableEq S]

/-! ### Decoded rectangles -/

/-- **Decoded rectangles** of a circuit with a noiseless classical memory (Gottesman, Lemma 14.5
in decoded coordinates): for every location `j` and memory value `m`, Kraus operators on the
logical register of `C` times a syndrome register `S` per block, each reporting an outcome of
the location, trace preserving, seeing the memory only through the selected instrument, and
acting on the blocks of `j` and their syndrome registers. -/
structure DecRect where
  /-- The Kraus indices of the rectangle of `j`. -/
  P : Fin (n + 2) → Type
  [instFintypeP : ∀ j, Fintype (P j)]
  [instDecEqP : ∀ j, DecidableEq (P j)]
  /-- The Kraus operators, given the memory. -/
  op : ∀ j, M → P j → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ
  /-- The outcome reported by each Kraus operator. -/
  lab : ∀ j, P j → C.O j
  tp : ∀ j m, ∑ p, (op j m p)ᴴ * op j m p = 1
  /-- The rectangles see the memory only through the selected instrument. -/
  congr : ∀ j m m', C.gate j m = C.gate j m' → op j m = op j m'
  /-- The rectangles act on the blocks of their location and their syndrome registers. -/
  loc_local : ∀ j m p, HilbertMB.IsBlockLocal (op j m p) (blk j)

attribute [instance] DecRect.instFintypeP DecRect.instDecEqP

open Classical in
/-- A memory value selecting the instrument `g` at `j`, if there is one. -/
noncomputable def rep (j : Fin (n + 2)) (g : C.O j → Matrix (B → Lb) (B → Lb) ℂ) : M :=
  if h : ∃ m, C.gate j m = g then h.choose else C.m0

theorem gate_rep (j : Fin (n + 2)) (m : M) : C.gate j (C.rep j (C.gate j m)) = C.gate j m := by
  classical
  have h : ∃ m', C.gate j m' = C.gate j m := ⟨m, rfl⟩
  rw [rep, dite_eq_left h]
  exact h.choose_spec

namespace DecRect

variable {C blk S} (R : C.DecRect blk S)

theorem op_rep (j : Fin (n + 2)) (m : M) : R.op j (C.rep j (C.gate j m)) = R.op j m :=
  R.congr j _ _ (C.gate_rep j m)

/-- The rectangle of `j` as a memory-controlled instrument. -/
def loc (j : Fin (n + 2)) : CKFam ((B → Lb) × (B → S)) M :=
  CKFam.uni (R.P j) (R.op j) fun m p => C.upd j m (R.lab j p)

/-- The rectangle `t`, extended by the identity after the last location. -/
def locN (t : ℕ) : CKFam ((B → Lb) × (B → S)) M :=
  if h : t < n + 2 then R.loc ⟨t, h⟩ else CKFam.one

theorem locN_of_lt {t : ℕ} (h : t < n + 2) : R.locN t = R.loc ⟨t, h⟩ := by
  rw [locN, dite_eq_left h]

theorem locN_of_ge {t : ℕ} (h : ¬ t < n + 2) : R.locN t = CKFam.one := by
  rw [locN, dite_eq_right h]

variable [Fintype M] [DecidableEq M]

/-- **The state of the decoded rectangles** after the first `t` of them, from the decoded
initial state `ρ0` and the initial memory of `C`. -/
def state (ρ0 : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ) (t : ℕ) :
    M → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ :=
  (CKFam.chain R.locN 0 t).step (Pi.single C.m0 ρ0)

variable (ρ0 : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ)

theorem state_zero : R.state ρ0 0 = Pi.single C.m0 ρ0 :=
  CKFam.step_one _

theorem state_succ (t : ℕ) : R.state ρ0 (t + 1) = (R.locN t).step (R.state ρ0 t) := by
  rw [state, CKFam.chain, CKFam.step_comp, zero_add]
  rfl

theorem state_isHermitian (hρ0 : ρ0.IsHermitian) : ∀ t m, (R.state ρ0 t m).IsHermitian
  | 0, m => by
    rw [state_zero]
    by_cases hm : m = C.m0
    · subst hm
      rw [Pi.single_eq_same]
      exact hρ0
    · rw [Pi.single_eq_of_ne hm]
      exact isHermitian_zero
  | t + 1, m => by
    rw [state_succ]
    exact CKFam.step_isHermitian _ (state_isHermitian hρ0 t) m

/-- **The filter invariant** (the leading EC gadgets of a good exRec filter its input, Gottesman,
proof of Theorem 14.1): a filter `P` which commutes with every Kraus operator of the rectangles
`j₀, …, j - 1`, and which either passes the initial state (`j₀ = 0`) or passes every output of
the rectangle `j₀ - 1`, passes the state before the rectangle `j`. -/
theorem mul_state_eq {P : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {j₀ j : ℕ}
    (hj : j₀ ≤ j)
    (hcomm : ∀ t, j₀ ≤ t → t < j → ∀ (h : t < n + 2) m p,
      P * R.op ⟨t, h⟩ m p = R.op ⟨t, h⟩ m p * P)
    (hstart : (j₀ = 0 ∧ P * ρ0 = ρ0) ∨ ∃ t, ∃ h : t < n + 2, j₀ = t + 1 ∧
      ∀ ρ m, P * (R.loc ⟨t, h⟩).step ρ m = (R.loc ⟨t, h⟩).step ρ m) :
    ∀ m, P * R.state ρ0 j m = R.state ρ0 j m := by
  induction j, hj using Nat.le_induction with
  | base =>
    rcases hstart with ⟨rfl, h0⟩ | ⟨t, ht, rfl, hP⟩
    · intro m
      rw [state_zero]
      by_cases hm : m = C.m0
      · subst hm
        rw [Pi.single_eq_same, h0]
      · rw [Pi.single_eq_of_ne hm, Matrix.mul_zero]
    · intro m
      rw [state_succ, R.locN_of_lt ht]
      exact hP _ m
  | succ j hj ih =>
    intro m
    have ih' := ih fun t h1 h2 => hcomm t h1 (by omega)
    rw [state_succ]
    by_cases hlt : j < n + 2
    · rw [R.locN_of_lt hlt]
      exact CKFam.mul_step_of_commute _ (fun m p => hcomm j hj (by omega) hlt m p) ih' m
    · rw [R.locN_of_ge hlt, CKFam.step_one]
      exact ih' m

end DecRect

/-! ### Correct good rectangles -/

variable {C blk S} [DecidableEq M]

/-- **A correct good rectangle** (Gottesman, Definition 14.6 and Theorem 14.1 in decoded
coordinates, for the memory model): a filter `Pf` on the decoded register and an ideal location
of the instrument of `j` (Kraus operators `K g k` given the selected instrument `g`, reporting
outcomes `outc g k`), acting on the blocks of `j`, such that on every Hermitian input passing
`Pf` the ideal location and the rectangle agree on every branch of the next memory. -/
structure GoodLoc (R : C.DecRect blk S) (j : Fin (n + 2)) where
  /-- The input filter of the rectangle. -/
  Pf : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ
  /-- The Kraus indices of the ideal location. -/
  I : Type
  [instFintypeI : Fintype I]
  [instDecEqI : DecidableEq I]
  /-- The Kraus operators of the ideal location, given the selected instrument. -/
  K : (C.O j → Matrix (B → Lb) (B → Lb) ℂ) → I →
    Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ
  /-- The outcomes they report. -/
  outc : (C.O j → Matrix (B → Lb) (B → Lb) ℂ) → I → C.O j
  ideal : ∀ m, IdealCM (C.gateK j m) ⟨I, K (C.gate j m)⟩ (outc (C.gate j m))
  loc_local : ∀ m k, HilbertMB.IsBlockLocal (K (C.gate j m) k) (blk j)
  /-- On the filtered inputs the ideal location acts as the rectangle, branch by branch. -/
  agree : ∀ (m m' : M) (σ : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ), Pf * σ = σ →
    σ.IsHermitian →
    ∑ k with C.upd j m (outc (C.gate j m) k) = m', K (C.gate j m) k * σ * (K (C.gate j m) k)ᴴ =
      ∑ p with C.upd j m (R.lab j p) = m', R.op j m p * σ * (R.op j m p)ᴴ

attribute [instance] GoodLoc.instFintypeI GoodLoc.instDecEqI

section OfKraus

variable (R : C.DecRect blk S) (j : Fin (n + 2)) {P : Matrix (B → S) (B → S) ℂ}
  (A : M → R.P j → Matrix (B → S) (B → S) ℂ)

/-- The Kraus operators of the good location built from Kraus-level correctness. -/
noncomputable def kOf (g : C.O j → Matrix (B → Lb) (B → Lb) ℂ) :
    R.P j ⊕ C.O j → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ :=
  Sum.elim (fun p => g (R.lab j p) ⊗ₖ (A (C.rep j g) p * P)) fun a => g a ⊗ₖ (1 - P)

variable {R j A}

omit [DecidableEq M] in
theorem op_mul_eq_kOf (hPP : P * P = P)
    (hA : ∀ m p, R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      C.gate j m (R.lab j p) ⊗ₖ A m p) (m : M) (p : R.P j) :
    R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      kOf R j (P := P) A (C.gate j m) (Sum.inl p) := by
  have hQQ : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hPP]
  change _ = C.gate j m (R.lab j p) ⊗ₖ (A (C.rep j (C.gate j m)) p * P)
  rw [← R.op_rep j m, ← hQQ, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one,
    C.gate_rep j m]

omit [DecidableEq M] in
/-- **The syndrome operators of every outcome form a trace-preserving family on the range of the
filter** (trace preservation of the rectangle and orthogonality of the projective instrument,
`KFam.IsProj.eq_of_sum_kronecker`). -/
theorem sum_kOf_fib (hP : P.IsHermitian) (hPP : P * P = P)
    (hA : ∀ m p, R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      C.gate j m (R.lab j p) ⊗ₖ A m p) (m : M) (a : C.O j) :
    ∑ p with R.lab j p = a, (A (C.rep j (C.gate j m)) p * P)ᴴ *
      (A (C.rep j (C.gate j m)) p * P) = P := by
  set A' := fun p => A (C.rep j (C.gate j m)) p * P
  set Q := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P
  have hQ : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hP.eq]
  have hQQ : Q * Q = Q := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hPP]
  have hW : ∀ p, R.op j m p * Q = C.gate j m (R.lab j p) ⊗ₖ A' p :=
    fun p => op_mul_eq_kOf hPP hA m p
  have hsum : ∑ p, ((C.gate j m (R.lab j p))ᴴ * C.gate j m (R.lab j p)) ⊗ₖ ((A' p)ᴴ * A' p) =
      Q := by
    have h1 : Q * (∑ p, (R.op j m p)ᴴ * R.op j m p) * Q = Q := by
      rw [R.tp, Matrix.mul_one, hQQ]
    rw [Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : Q * ((R.op j m p)ᴴ * R.op j m p) * Q = (R.op j m p * Q)ᴴ * (R.op j m p * Q) := by
      rw [conjTranspose_mul, hQ.eq]
      simp only [Matrix.mul_assoc]
    rw [e, hW, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hs : ∑ a, ((C.gate j m a)ᴴ * C.gate j m a) ⊗ₖ (∑ p with R.lab j p = a, (A' p)ᴴ * A' p) =
      Q := by
    rw [← hsum, ← Finset.sum_fiberwise univ (R.lab j)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HilbertExRec.kronecker_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  exact (C.gate_proj j m).eq_of_sum_kronecker (G := ⟨C.O j, C.gate j m⟩) hs a

/-- **The good location from Kraus-level correctness** (the memory-model analogue of
`goodFamCh_spec`): if every Kraus operator of the rectangle of `j` acts on the inputs filtered by
`1 ⊗ P` as the Kraus operator of its outcome times an operator `A m p` on the syndromes, the
ideal instrument with the syndrome operators `A m p P`, completed by `gate ⊗ (1 - P)`, is a
correct good rectangle with the filter `1 ⊗ P`. -/
noncomputable def goodLoc_ofKraus (hgate : C.GateLocal blk) (hP : P.IsHermitian)
    (hPP : P * P = P) (hPl : ManyBody.IsSupportedOn (X := fun _ : B => S) P (blk j))
    (hA : ∀ m p, R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      C.gate j m (R.lab j p) ⊗ₖ A m p) : GoodLoc R j where
  Pf := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P
  I := R.P j ⊕ C.O j
  K := kOf R j (P := P) A
  outc _ x := Sum.elim (R.lab j) id x
  ideal m := by
    classical
    refine ⟨Sum.elim (fun p => A (C.rep j (C.gate j m)) p * P) fun _ => 1 - P, fun x => ?_,
      fun a => ?_⟩
    · rcases x with p | a <;> rfl
    · rw [Finset.sum_filter, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, id]
      have h1 := sum_kOf_fib hP hPP hA m a
      rw [Finset.sum_filter] at h1
      have h2 : ∀ a' : C.O j, ∑ b : C.O j, (if b = a' then (1 - P)ᴴ * (1 - P) else 0) =
          1 - P := by
        intro a'
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
      have h3 : P + (1 - P) = (1 : Matrix (B → S) (B → S) ℂ) := by abel
      refine (congrArg₂ (· + ·) ?_ ?_).trans h3
      · convert h1 using 1
        exact Finset.sum_congr rfl fun x _ => by congr
      · convert h2 a using 1
        exact Finset.sum_congr rfl fun x _ => by congr
  loc_local m x := by
    rcases x with p | a
    · rw [← op_mul_eq_kOf hPP hA m p]
      exact (R.loc_local j m p).mul
        (HilbertMB.isBlockLocal_kronecker (ManyBody.isSupportedOn_one _) hPl)
    · exact HilbertMB.isBlockLocal_kronecker (hgate j m a) ((ManyBody.isSupportedOn_one _).sub hPl)
  agree m m' σ h1 h2 := by
    set Q := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P
    have hQ : Q.IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hP.eq]
    have hQQ : Q * Q = Q := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hPP]
    have h2' : σ * Q = σ := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, hQ.eq, h2.eq] at this
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
    have hz : ∀ a, kOf R j (P := P) A (C.gate j m) (Sum.inr a) * σ *
        (kOf R j (P := P) A (C.gate j m) (Sum.inr a))ᴴ = 0 := by
      intro a
      rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2']
      change (C.gate j m a ⊗ₖ (1 - P) * Q) * σ * (C.gate j m a ⊗ₖ (1 - P) * Q)ᴴ = 0
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
        kronecker_zero, Matrix.zero_mul, Matrix.zero_mul]
    simp only [hz, ite_self, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [mul_mul_conjTranspose_eq_of_filter hQ h1 h2' (kOf R j (P := P) A (C.gate j m) (Sum.inl p)),
      mul_mul_conjTranspose_eq_of_filter hQ h1 h2' (R.op j m p), ← op_mul_eq_kOf hPP hA m p,
      Matrix.mul_assoc _ Q Q, hQQ]

end OfKraus

/-! ### The simulating realization -/

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype S] [DecidableEq S] in
theorem isBlockLocal_zero (T : Finset B) :
    HilbertMB.IsBlockLocal (0 : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ) T :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

section Sim

variable [Fintype M] (R : C.DecRect blk S) (Bd : Finset (Fin (n + 2)))
  (G : ∀ j, j ∉ Bd → GoodLoc R j)

/-- The Kraus indices of the ideal location of a good location `j`; empty if `j` is bad. -/
abbrev gIdx (j : Fin (n + 2)) : Type :=
  Σ' h : j ∉ Bd, (G j h).I

/-- At a good location, its Kraus indices are those of its `GoodLoc`. -/
def gIdxEquiv {j : Fin (n + 2)} (hj : j ∉ Bd) : gIdx R Bd G j ≃ (G j hj).I where
  toFun y := y.2
  invFun k := ⟨hj, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype M] in
theorem isEmpty_gIdx {j : Fin (n + 2)} (hj : j ∈ Bd) : IsEmpty (gIdx R Bd G j) :=
  ⟨fun y => y.1 hj⟩

omit [Fintype M] in
/-- **The simulating realization** (Lemma 14.5 in the memory model): at a bad location the decoded
rectangle, at a good location the ideal location of its `GoodLoc`. A realization of `C` with
block-local faults seeing the selected gate, confined to the bad locations. -/
noncomputable def simView (env0 : Matrix (B → S) (B → S) ℂ) (h0 : env0.PosSemidef)
    (h1 : env0.trace = 1) : C.ViewLocalRealization blk S Bd where
  env := env0
  env_psd := h0
  env_trace := h1
  I j := R.P j ⊕ gIdx R Bd G j
  instDecEqI _ := Classical.decEq _
  op j g x := Sum.elim (fun p => if j ∈ Bd then R.op j (C.rep j g) p else 0)
    (fun y => (G j y.1).K g y.2) x
  outc j g x := Sum.elim (R.lab j) (fun y => (G j y.1).outc g y.2) x
  tp j m := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hj : j ∈ Bd
    · have := isEmpty_gIdx R Bd G hj
      simp only [hj, ite_true, R.op_rep, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact R.tp j m
    · simp only [hj, ite_false, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [← Equiv.sum_comp (gIdxEquiv R Bd G hj).symm]
      exact ((G j hj).ideal m).idealOn.isTP (C.gate_proj j m).tp
  ideal j hj m := by
    obtain ⟨A, hA, hs⟩ := (G j hj).ideal m
    refine ⟨Sum.elim (fun _ => 0) fun y => A (gIdxEquiv R Bd G hj y), fun x => ?_, fun a => ?_⟩
    · rcases x with p | y
      · change (if j ∈ Bd then _ else 0) = _ ⊗ₖ 0
        simp only [hj, ↓reduceIte, kronecker_zero]
      · exact hA y.2
    · rw [Finset.sum_filter, Fintype.sum_sum_type,
        Finset.sum_eq_zero (fun p _ => by split_ifs <;> simp), zero_add, ← hs a,
        Finset.sum_filter, ← Equiv.sum_comp (gIdxEquiv R Bd G hj).symm]
      exact Finset.sum_congr rfl fun k _ => by congr
  loc_local j m x := by
    rcases x with p | y
    · change HilbertMB.IsBlockLocal (if j ∈ Bd then R.op j (C.rep j (C.gate j m)) p else 0)
        (blk j)
      split_ifs
      · exact R.loc_local j _ p
      · exact isBlockLocal_zero _
    · exact (G j y.1).loc_local m y.2

variable {env0 : Matrix (B → S) (B → S) ℂ} {h0 : env0.PosSemidef}
  {h1 : env0.trace = 1}

/-- **A location of the simulating realization acts as the decoded rectangle** on every
Hermitian state passing the filter of the location if it is good. -/
theorem simView_loc_step (j : Fin (n + 2)) (ρ : M → Matrix ((B → Lb) × (B → S))
    ((B → Lb) × (B → S)) ℂ) (hρ : ∀ m, (ρ m).IsHermitian)
    (hf : ∀ hj : j ∉ Bd, ∀ m, (G j hj).Pf * ρ m = ρ m) :
    ((simView R Bd G env0 h0 h1).toViewRealization.loc j).step ρ = (R.loc j).step ρ := by
  funext m'
  simp only [CKFam.step]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ∑ x : R.P j ⊕ gIdx R Bd G j, (if C.upd j m (Sum.elim (R.lab j)
      (fun y => (G j y.1).outc (C.gate j m) y.2) x) = m' then
      Sum.elim (fun p => if j ∈ Bd then R.op j (C.rep j (C.gate j m)) p else 0)
        (fun y => (G j y.1).K (C.gate j m) y.2) x * ρ m *
      (Sum.elim (fun p => if j ∈ Bd then R.op j (C.rep j (C.gate j m)) p else 0)
        (fun y => (G j y.1).K (C.gate j m) y.2) x)ᴴ else 0) =
    ∑ p : R.P j, (if C.upd j m (R.lab j p) = m' then R.op j m p * ρ m * (R.op j m p)ᴴ else 0)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hj : j ∈ Bd
  · have := isEmpty_gIdx R Bd G hj
    simp only [hj, ite_true, R.op_rep, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  · simp only [hj, ite_false, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero, ite_self,
      Finset.sum_const_zero, zero_add]
    rw [← Equiv.sum_comp (gIdxEquiv R Bd G hj).symm]
    have h := (G j hj).agree m m' (ρ m) (hf hj m) (hρ m)
    rw [Finset.sum_filter, Finset.sum_filter] at h
    exact h

/-- **Lemma 14.5 in the memory model, the state**: if every filter of a good location passes the
state of the decoded rectangles before it, the simulating realization has, after every number of
locations, the state of the decoded rectangles. -/
theorem simView_state {ρ0 : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ}
    (hρ0 : ρ0 = C.inState ⊗ₖ env0)
    (hinv : ∀ j (hj : j ∉ Bd) m, (G j hj).Pf * R.state ρ0 j.val m = R.state ρ0 j.val m) :
    ∀ t, (simView R Bd G env0 h0 h1).toViewRealization.toRealization.state t = R.state ρ0 t
  | 0 => by
    rw [R.state_zero, hρ0]
    exact CKFam.step_one _
  | t + 1 => by
    have hherm : ρ0.IsHermitian := by
      rw [hρ0]
      rw [IsHermitian, conjTranspose_kronecker, h0.isHermitian.eq]
      exact congrArg (· ⊗ₖ env0) (posSemidef_vecMulVec_self_star C.input).isHermitian.eq
    rw [CMCircuit.Realization.state_succ, simView_state hρ0 hinv t, R.state_succ]
    by_cases ht : t < n + 2
    · rw [R.locN_of_lt ht]
      have hl : (simView R Bd G env0 h0 h1).toViewRealization.toRealization.locN t =
          (simView R Bd G env0 h0 h1).toViewRealization.loc ⟨t, ht⟩ := by
        simp only [CMCircuit.Realization.locN, dite_eq_left ht]
        rfl
      rw [hl]
      exact simView_loc_step R Bd G _ _ (R.state_isHermitian ρ0 hherm t)
        fun hj m => hinv ⟨t, ht⟩ hj m
    · rw [R.locN_of_ge ht]
      have hl : (simView R Bd G env0 h0 h1).toViewRealization.toRealization.locN t =
          CKFam.one := by
        simp only [CMCircuit.Realization.locN, dite_eq_right ht]
      rw [hl, CKFam.step_one]
      exact CKFam.step_one _

/-- **Lemma 14.5 in the memory model, the outcome distribution**: the simulating realization of
`C` (faults confined to the bad locations, block-local, seeing the selected gate) has the
outcome distribution of the decoded rectangles read out on the logical register. -/
theorem simView_out [DecidableEq Out]
    {ρ0 : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} (hρ0 : ρ0 = C.inState ⊗ₖ env0)
    (hinv : ∀ j (hj : j ∉ Bd) m, (G j hj).Pf * R.state ρ0 j.val m = R.state ρ0 j.val m)
    (o : Out) :
    (simView R Bd G env0 h0 h1).toViewRealization.out o =
      ∑ m, ∑ x with C.read m x = o, ∑ e, (R.state ρ0 (n + 2) m (x, e) (x, e)).re := by
  change ∑ mr, ∑ x with C.read mr x = o, ∑ e,
    ((simView R Bd G env0 h0 h1).toViewRealization.toRealization.state (n + 2) mr
      (x, e) (x, e)).re = _
  rw [simView_state R Bd G hρ0 hinv]

end Sim

end CMCircuit

end HilbertStrip
