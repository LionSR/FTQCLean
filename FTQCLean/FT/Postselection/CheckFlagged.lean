/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckFine
import FTQCLean.FT.Postselection.FlaggedPairs
import FTQCLean.FT.Postselection.CheckGSJBound

/-!
# The `Z`-flagged `d = 3` check on 15 qubits, with any set of faults

The circuit of `FlaggedCertificate` (Chan, Strikis, Sun, Cai, arXiv:2609.17706, Fig. 8) with
real `T` gates, on `tri7`:
* `lift w`: data `w`, partners in `|+⟩`, flags in `|0⟩`. `readout`: partners measured in `X` and
  postselected on `+`, flags measured in `Z` and postselected on `0`.
* `p6 1`: the root measured in `X`, postselected on `+`, and reset (`(1 + X₆)/2`).
* `full S`: the Clifford part with the Pauli faults of `S` inserted; `out S`: the normalized
  accepted data output of `T · readout · full S · lift · T†` on the magic state.

`full_lift`: all the faults move to the end as one Pauli `fin S`, or the root rejects them.
`out_wrong_eq_zero`: if the masks of `fin S` are accepted by `FlaggedCertificate.accept`, the
output has no component along a code vector orthogonal to the magic state.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFine

namespace CheckFlagged

/-- The state space of the 15 qubits. -/
abbrev V := (Fin 15 → F2) → ℂ

/-- Operators on the 15 qubits. -/
abbrev Op := Matrix (Fin 15 → F2) (Fin 15 → F2) ℂ

/-- The partners. -/
def pq : Fin 6 → Fin 15 := ![1, 2, 5, 7, 11, 14]

/-- The flags. -/
def fq : Fin 2 → Fin 15 := ![4, 9]

/-- The configuration with data `x`, partners `p` and flags `g`. -/
def join (x : Fin 7 → F2) (p : Fin 6 → F2) (g : Fin 2 → F2) : Fin 15 → F2 :=
  ![x 3, p 0, p 1, x 1, g 0, p 2, x 0, p 3, x 5, g 1, x 2, p 4, x 4, x 6, p 5]

/-- The register as data, partners and flags. -/
def split : (Fin 15 → F2) ≃ (Fin 7 → F2) × (Fin 6 → F2) × (Fin 2 → F2) where
  toFun y := (y ∘ dq, y ∘ pq, y ∘ fq)
  invFun t := join t.1 t.2.1 t.2.2
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv t := by ext i <;> fin_cases i <;> rfl

theorem join_comp (x : Fin 7 → F2) (p : Fin 6 → F2) (g : Fin 2 → F2) :
    join x p g ∘ dq = x ∧ join x p g ∘ pq = p ∧ join x p g ∘ fq = g :=
  Prod.ext_iff.1 (split.apply_symm_apply (x, p, g)) |>.imp_right Prod.ext_iff.1

/-- The data state `w`, partners in `|+⟩`, flags in `|0⟩`. -/
def lift (w : (Fin 7 → F2) → ℂ) : V := fun y => if y ∘ fq = 0 then w (y ∘ dq) else 0

/-- The partners postselected on `+`, the flags on `0`. -/
def readout (u : V) : (Fin 7 → F2) → ℂ := fun x => ∑ p, u (join x p 0)

theorem readout_lift (w : (Fin 7 → F2) → ℂ) : readout (lift w) = (64 : ℂ) • w := by
  funext x
  simp only [readout, lift, (join_comp _ _ _).1, (join_comp _ _ _).2.2, ↓reduceIte, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Pi.smul_apply, nsmul_eq_mul,
    smul_eq_mul]
  norm_num

theorem dot_split (z t : Fin 15 → F2) :
    z ⬝ᵥ t = (z ∘ dq) ⬝ᵥ (t ∘ dq) + (z ∘ pq) ⬝ᵥ (t ∘ pq) + (z ∘ fq) ⬝ᵥ (t ∘ fq) := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply]
  simp [dq, pq, fq]
  ring

/-- The data part of a frame. -/
def restr (P : Pauli (Fin 15)) : Pauli (Fin 7) := ⟨P.x ∘ dq, P.z ∘ dq, P.phase⟩

/-- **A frame with no `Z` on the partners and no `X` on the flags acts on the data part.** -/
theorem toMatrix_mulVec_lift (P : Pauli (Fin 15)) (hz : P.z ∘ pq = 0) (hx : P.x ∘ fq = 0)
    (w : (Fin 7 → F2) → ℂ) : toMatrix P *ᵥ lift w = lift (toMatrix (restr P) *ᵥ w) := by
  funext y
  have hf : (y + P.x) ∘ fq = y ∘ fq := by
    rw [show (y + P.x) ∘ fq = y ∘ fq + P.x ∘ fq from rfl, hx, add_zero]
  rw [CheckGSJ.toMatrix_mulVec_apply, lift, lift, hf]
  split_ifs with h
  · rw [CheckGSJ.toMatrix_mulVec_apply, dot_split, hz, hf, h]
    simp [restr, zero_dotProduct, dotProduct_zero, show (y + P.x) ∘ dq = y ∘ dq + P.x ∘ dq from rfl]
  · simp

/-- **A `Z` on a partner is rejected.** -/
theorem readout_kill_z (P : Pauli (Fin 15)) {i₀ : Fin 6} (h : P.z (pq i₀) = 1)
    (w : (Fin 7 → F2) → ℂ) : readout (toMatrix P *ᵥ lift w) = 0 := by
  funext x
  set e : Fin 6 → F2 := Pi.single i₀ 1
  have hflip : ∀ p, (toMatrix P *ᵥ lift w) (join x (p + e) 0) =
      -(toMatrix P *ᵥ lift w) (join x p 0) := fun p => by
    rw [CheckGSJ.toMatrix_mulVec_apply, CheckGSJ.toMatrix_mulVec_apply]
    have hl : lift w (join x (p + e) 0 + P.x) = lift w (join x p 0 + P.x) := by
      simp only [lift, show ∀ q, (join x q 0 + P.x) ∘ fq = join x q 0 ∘ fq + P.x ∘ fq from
        fun q => rfl, show ∀ q, (join x q 0 + P.x) ∘ dq = join x q 0 ∘ dq + P.x ∘ dq from
        fun q => rfl, (join_comp _ _ _).1, (join_comp _ _ _).2.2]
    have h2 : P.z ⬝ᵥ (join x (p + e) 0 + P.x) = P.z ⬝ᵥ (join x p 0 + P.x) + 1 := by
      rw [dot_split, dot_split]
      simp only [show ∀ q, (join x q 0 + P.x) ∘ fq = join x q 0 ∘ fq + P.x ∘ fq from fun q => rfl,
        show ∀ q, (join x q 0 + P.x) ∘ dq = join x q 0 ∘ dq + P.x ∘ dq from fun q => rfl,
        show ∀ q, (join x q 0 + P.x) ∘ pq = join x q 0 ∘ pq + P.x ∘ pq from fun q => rfl,
        (join_comp _ _ _).1, (join_comp _ _ _).2.1, (join_comp _ _ _).2.2, add_right_comm p e,
        dotProduct_add (P.z ∘ pq) (p + P.x ∘ pq) e]
      simp [e, dotProduct_single, h, add_assoc, add_comm, add_left_comm]
    rw [hl, h2, CheckGSJ.neg_one_pow_add_one]
    ring
  have hs := Equiv.sum_comp (Equiv.addRight e) fun p => (toMatrix P *ᵥ lift w) (join x p 0)
  simp only [Equiv.coe_addRight, hflip, sum_neg_distrib] at hs
  simp only [readout, Pi.zero_apply]
  linear_combination -hs / 2

/-- **An `X` on a flag is rejected.** -/
theorem readout_kill_x (P : Pauli (Fin 15)) (h : P.x ∘ fq ≠ 0) (w : (Fin 7 → F2) → ℂ) :
    readout (toMatrix P *ᵥ lift w) = 0 := by
  funext x
  refine sum_eq_zero fun p _ => ?_
  have hf : (join x p 0 + P.x) ∘ fq ≠ 0 := by
    rwa [show (join x p 0 + P.x) ∘ fq = join x p 0 ∘ fq + P.x ∘ fq from rfl,
      (join_comp _ _ _).2.2, zero_add]
  rw [CheckGSJ.toMatrix_mulVec_apply, lift]
  simp [hf]

/-! ### The circuit -/

theorem cnot_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (c t : ι) (h : c ≠ t) :
    (Clifford.cnot c t)ᴴ = Clifford.cnot c t := by
  have inv : ∀ a : ι → F2, Function.update (Function.update a t (a t + a c)) t
      (Function.update a t (a t + a c) t + Function.update a t (a t + a c) c) = a := fun a => by
    funext i
    by_cases hi : i = t
    · subst hi; simp [Function.update_of_ne h, add_assoc, CharTwo.add_self_eq_zero]
    · simp [hi]
  ext a b
  simp only [conjTranspose_apply, Clifford.cnot, of_apply]
  have : b = Function.update a t (a t + a c) ↔ a = Function.update b t (b t + b c) :=
    ⟨fun h1 => by rw [h1, inv], fun h1 => by rw [h1, inv]⟩
  simp only [this]
  split_ifs <;> simp

theorem toMatrix_append (C D : CliffordCircuit (Fin 15)) : CliffordCircuit.toMatrix (C ++ D) =
    CliffordCircuit.toMatrix D * CliffordCircuit.toMatrix C := by
  induction C with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g C ih => simp [CliffordCircuit.toMatrix, ih, Matrix.mul_assoc]

/-- **The backward half undoes the forward half.** -/
theorem gB_mul_gA : CliffordCircuit.toMatrix gB * CliffordCircuit.toMatrix gA = 1 := by
  have hrev : ∀ C : CliffordCircuit (Fin 15), (∀ g ∈ C, g.toMatrixᴴ = g.toMatrix) →
      CliffordCircuit.toMatrix C.reverse = (CliffordCircuit.toMatrix C)ᴴ := fun C hC => by
    induction C with
    | nil => simp [CliffordCircuit.toMatrix]
    | cons g C ih =>
      rw [List.reverse_cons, toMatrix_append, ih fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'),
        show CliffordCircuit.toMatrix [g] = g.toMatrix by simp [CliffordCircuit.toMatrix],
        show CliffordCircuit.toMatrix (g :: C) = CliffordCircuit.toMatrix C * g.toMatrix from rfl,
        conjTranspose_mul, hC g List.mem_cons_self]
  have hg : ∀ g ∈ gA, g.toMatrixᴴ = g.toMatrix := fun g hg => by
    obtain ⟨⟨c, t⟩, _, rfl⟩ := List.mem_map.1 hg
    unfold gate
    split_ifs with h
    · exact cnot_conjTranspose _ _ h
    · simp [CliffordGate.toMatrix]
  rw [gB, hrev gA hg]
  exact (Matrix.mem_unitaryGroup_iff').1 (CliffordCircuit.toMatrix_mem_unitaryGroup gA)

/-- `X` on the root. -/
def x6 : Pauli (Fin 15) := ⟨Pi.single 6 1, 0, 0⟩

/-- The root postselected on the sign `s` of `X` (`s = 1`: outcome `+`, then reset). -/
noncomputable def p6 (s : ℂ) : Op := (1 / 2 : ℂ) • (1 + s • toMatrix x6)

theorem x6_mul_self : toMatrix x6 * toMatrix x6 = 1 := by
  rw [← map_mul, show x6 * x6 = 1 by ext i <;> simp [x6, CharTwo.add_self_eq_zero], map_one]

/-- **The root measurement on a frame**: a `Z` on the root flips the sign; otherwise the root
is absorbed. -/
theorem p6_mul_toMatrix (E : Pauli (Fin 15)) :
    (E.z 6 = 1 → p6 1 * toMatrix E = toMatrix E * p6 (-1)) ∧
      (E.z 6 = 0 → p6 1 * toMatrix E = toMatrix (clr E) * p6 1) := by
  have hform : ∀ F : Pauli (Fin 15), Symp.form x6.toSymp F.toSymp = F.z 6 := fun F => by
    simp [Symp.form, x6, GenPauli.toSymp]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have h := toMatrix_mul_eq_neg_iff.2 ((hform E).trans hz)
    simp only [p6, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, h]
    simp
  · have hc : toMatrix x6 * toMatrix (clr E) = toMatrix (clr E) * toMatrix x6 :=
      toMatrix_mul_eq_iff.2 ((hform _).trans (by simp [clr]))
    have hp : p6 1 * toMatrix (clr E) = toMatrix (clr E) * p6 1 := by
      simp only [p6, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        one_mul, mul_one, hc]
    rcases F2.eq_zero_or_eq_one (E.x 6) with hx | hx
    · have hE : E = clr E := by
        ext i <;> simp [clr] <;> by_cases hi : i = 6 <;> simp [hi, hx, hz]
      rw [← hE] at hp; rwa [← hE]
    · have hE : E = clr E * x6 := by
        ext i <;> simp [clr, x6]
        · by_cases hi : i = 6 <;> simp [hi, hx]
        · by_cases hi : i = 6 <;> simp [hi, hz]
      have h6 : p6 1 * toMatrix x6 = p6 1 := by
        simp only [p6, one_smul, Matrix.smul_mul, Matrix.add_mul, one_mul, x6_mul_self, add_comm]
      rw [hE, map_mul, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, h6, ← hE]

theorem q0_props : restr (CliffordCircuit.apply gB x6) = CheckCircuit.xAll ∧
    (CliffordCircuit.apply gB x6).z ∘ pq = 0 ∧ (CliffordCircuit.apply gB x6).x ∘ fq = 0 := by
  decide +kernel

/-- **The ideal check** fixes the lifted state between the `T` layers. -/
theorem ideal_lift (s : ℂ) :
    (CliffordCircuit.toMatrix gB * p6 s * CliffordCircuit.toMatrix gA) *ᵥ lift (tNᴴ *ᵥ mag) =
      ((1 + s) / 2) • lift (tNᴴ *ᵥ mag) := by
  obtain ⟨h1, h2, h3⟩ := q0_props
  have hq : CliffordCircuit.toMatrix gB * p6 s * CliffordCircuit.toMatrix gA =
      (1 / 2 : ℂ) • (1 + s • toMatrix (CliffordCircuit.apply gB x6)) := by
    rw [p6, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      CliffordCircuit.toMatrix_mul_toMatrix, Matrix.add_mul, Matrix.smul_mul, mul_one,
      Matrix.mul_assoc, gB_mul_gA, mul_one]
  rw [hq, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, toMatrix_mulVec_lift _ h2 h3, h1,
    xAll_mulVec_v]
  funext y; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-! ### Many faults -/

/-- A gate list with an insertion before the first gate and after every gate. -/
noncomputable def run : CliffordCircuit (Fin 15) → (ℕ → Op) → Op
  | [], ins => ins 0
  | g :: L, ins => run L (fun n => ins (n + 1)) * g.toMatrix * ins 0

/-- The Pauli insertions moved to the end. -/
def frun : CliffordCircuit (Fin 15) → (ℕ → Pauli (Fin 15)) → Pauli (Fin 15)
  | [], e => e 0
  | g :: L, e => frun L (fun n => e (n + 1)) * CliffordCircuit.apply (g :: L) (e 0)

theorem run_toMatrix (L : CliffordCircuit (Fin 15)) (e : ℕ → Pauli (Fin 15)) :
    run L (fun n => toMatrix (e n)) = toMatrix (frun L e) * CliffordCircuit.toMatrix L := by
  induction L generalizing e with
  | nil => simp [run, frun, CliffordCircuit.toMatrix]
  | cons g L ih =>
    have h : CliffordCircuit.toMatrix L * (g.toMatrix * toMatrix (e 0)) =
        toMatrix (CliffordCircuit.apply (g :: L) (e 0)) * CliffordCircuit.toMatrix (g :: L) := by
      rw [← CliffordCircuit.toMatrix_mul_toMatrix, ← Matrix.mul_assoc]; rfl
    rw [run, frun, ih, map_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h]

/-- **The circuit with the Pauli insertions `eB` (backward half) and `eA` (forward half).** The
faults move to the end; a `Z` on the root at the measurement rejects them. -/
theorem full_lift (eA eB : ℕ → Pauli (Fin 15)) :
    (run gB (fun n => toMatrix (eB n)) * p6 1 * run gA (fun n => toMatrix (eA n))) *ᵥ
      lift (tNᴴ *ᵥ mag) = if (frun gA eA).z 6 = 1 then 0 else
      toMatrix (frun gB eB * CliffordCircuit.apply gB (clr (frun gA eA))) *ᵥ lift (tNᴴ *ᵥ mag) := by
  rw [run_toMatrix, run_toMatrix]
  set A := frun gA eA
  have e : ∀ s : ℂ, ∀ P : Pauli (Fin 15), toMatrix (frun gB eB) * CliffordCircuit.toMatrix gB *
      (toMatrix P * p6 s) * CliffordCircuit.toMatrix gA = toMatrix (frun gB eB *
      CliffordCircuit.apply gB P) * (CliffordCircuit.toMatrix gB * p6 s *
      CliffordCircuit.toMatrix gA) := fun s P => by
    rw [map_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CliffordCircuit.toMatrix gB) (toMatrix P),
      CliffordCircuit.toMatrix_mul_toMatrix]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (p6 1)]
  split_ifs with h
  · rw [(p6_mul_toMatrix A).1 h, e, ← mulVec_mulVec, ideal_lift]; norm_num
  · rw [(p6_mul_toMatrix A).2 (by rcases F2.eq_zero_or_eq_one (A.z 6) with h' | h'
      <;> simp_all), e, ← mulVec_mulVec, ideal_lift]; norm_num

theorem testBit_lt15 {m j : ℕ} (hm : m < 2 ^ 15) (h : m.testBit j = true) : j < 15 := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
    (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hc)))] at h
  exact Bool.false_ne_true h

theorem vec_pq_of (z : ℕ) (h : z &&& 18598 ≠ 0) :
    ∃ i : Fin 6, (vec z : Fin 15 → F2) (pq i) = 1 := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have key : ∀ j < 15, Nat.testBit 18598 j = true → ∃ i : Fin 6, ((pq i : Fin 15) : ℕ) = j := by
    decide
  obtain ⟨i, hi⟩ := key j (testBit_lt15 (by norm_num) hj.2) hj.2
  exact ⟨i, by simp [vec, hi, hj.1]⟩

theorem vec_fq_of (x : ℕ) (h : x &&& 528 ≠ 0) : (vec x : Fin 15 → F2) ∘ fq ≠ 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have key : ∀ j < 15, Nat.testBit 528 j = true → ∃ i : Fin 2, ((fq i : Fin 15) : ℕ) = j := by
    decide
  obtain ⟨i, hi⟩ := key j (testBit_lt15 (by norm_num) hj.2) hj.2
  intro h0
  have := congrFun h0 i
  simp [vec, hi, hj.1] at this

theorem gat_lt (m : ℕ) : gat m < 128 := by
  have : ∀ l : List Bool, bits l < 2 ^ l.length := fun l => by
    induction l with
    | nil => simp [bits]
    | cons b l ih => simp only [bits, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
                     split_ifs <;> omega
  exact this _

/-- **An accepted frame leaves no wrong magic component.** If the frame `P` of the faults (and
the root syndrome) has the masks `r`, `x`, `z`, and `accept r x z`, the accepted data output
`T · readout (toMatrix P · lift (T† m̄))` has no component along a code vector orthogonal to the
magic state. -/
theorem wrong_eq_zero_accept {r : Bool} {x z : ℕ} (ha : accept r x z = true)
    {P : Pauli (Fin 15)} (hx : P.x = vec x) (hz : P.z = vec z) (hr : r = false)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ (tN *ᵥ readout (toMatrix P *ᵥ lift (tNᴴ *ᵥ mag))) = 0 := by
  simp only [accept, hr, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
  rcases ha with ((h | h) | h)
  · obtain ⟨i, hi⟩ := vec_pq_of z h
    rw [readout_kill_z P (hz ▸ hi)]; simp
  · rw [readout_kill_x P (hx ▸ vec_fq_of x h)]; simp
  by_cases hzp : P.z ∘ pq = 0
  · by_cases hxf : P.x ∘ fq = 0
    · rw [toMatrix_mulVec_lift P hzp hxf, readout_lift, mulVec_smul, dotProduct_smul]
      have hf := goodD_fine _ (gat_lt x) _ (gat_lt z) h
      have hr : restr P = ⟨vec (gat x), vec (gat z), P.phase⟩ := by
        simp only [restr, hx, hz, vec_gat]
      refine (smul_eq_zero.2 (Or.inr (wrong_eq_zero_fine ?_ hφ hφm)))
      rw [hr]
      rcases Bool.or_eq_true _ _ ▸ hf with h1 | h1
      · exact Or.inl (fineOK_of_fineM (gat_lt x) (gat_lt z) h1 _)
      · right
        have h127 : (vec 127 : Fin 7 → F2) = 1 := by decide
        set Fd : Pauli (Fin 7) := ⟨vec (gat x), vec (gat z), P.phase⟩
        have : Fd * CheckCircuit.xAll =
            ⟨vec (gat x ^^^ 127), vec (gat z), (Fd * CheckCircuit.xAll).phase⟩ := by
          ext i <;> simp [Fd, CheckCircuit.xAll, vec_xor, h127]
        rw [this]
        exact fineOK_of_fineM (Nat.xor_lt_two_pow (n := 7) (gat_lt x) (by norm_num))
          (gat_lt z) h1 _
    · rw [readout_kill_x P hxf]; simp
  · obtain ⟨i, hi⟩ : ∃ i, P.z (pq i) = 1 := by
      by_contra hc; push Not at hc
      exact hzp (funext fun i => by
        rcases F2.eq_zero_or_eq_one (P.z (pq i)) with h' | h'
        · exact h'
        · exact absurd h' (hc i))
    rw [readout_kill_z P hi]; simp

end CheckFlagged
