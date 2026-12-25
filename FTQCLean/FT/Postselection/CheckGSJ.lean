/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCircuit
import FTQCLean.FT.Postselection.GSJCertificate
import FTQCLean.Clifford.Matrix.Gates

/-!
# The GSJ `d = 3` check circuit on 13 qubits: single faults

The Hilbert space of the 13 qubits of `GSJCertificate`, split into the 7 data qubits `dq` and the
6 partners `pq`.
* `lift w`: the data state `w` with every partner in `|+⟩` (unnormalized).
* `readout u`: every partner measured in `X` and postselected on `+` (unnormalized).
* `toMatrix_mulVec_lift`: a Pauli operator with no `Z` on the partners acts on `lift w` by its
  data part.
* `readout_kill`: one with a `Z` on a partner is rejected by the readout.
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit

namespace CheckGSJ

/-- The state space of the 13 qubits. -/
abbrev V13 := (Fin 13 → F2) → ℂ

/-- The partners. -/
def pq : Fin 6 → Fin 13 := ![1, 2, 4, 6, 9, 12]

/-- The configuration with data `x` and partners `p`. -/
def join (x : Fin 7 → F2) (p : Fin 6 → F2) : Fin 13 → F2 :=
  ![x 6, p 0, p 1, x 4, p 2, x 0, p 3, x 5, x 2, p 4, x 1, x 3, p 5]

theorem join_dq (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p ∘ dq = x := by
  funext i; fin_cases i <;> rfl

theorem join_pq (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p ∘ pq = p := by
  funext i; fin_cases i <;> rfl

theorem join_add (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p = join x 0 + join 0 p := by
  funext i; fin_cases i <;> simp [join]

/-- The register as data and partners. -/
def split : (Fin 13 → F2) ≃ (Fin 7 → F2) × (Fin 6 → F2) where
  toFun y := (y ∘ dq, y ∘ pq)
  invFun xp := join xp.1 xp.2
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv xp := by ext i <;> fin_cases i <;> rfl

/-- The data state `w` with the partners in `|+⟩`. -/
def lift (w : (Fin 7 → F2) → ℂ) : V13 := fun y => w (y ∘ dq)

/-- The partners postselected on `+`. -/
def readout (u : V13) : (Fin 7 → F2) → ℂ := fun x => ∑ p, u (join x p)

theorem readout_lift (w : (Fin 7 → F2) → ℂ) : readout (lift w) = (64 : ℂ) • w := by
  funext x
  simp only [readout, lift, join_dq, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num

/-- The action of a Pauli matrix on a vector. -/
theorem toMatrix_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Pauli ι)
    (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix P *ᵥ v) t = Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val *
      v (t + P.x) := by
  rw [mulVec, dotProduct, sum_eq_single (t + P.x)]
  · rw [toMatrix_apply]
    split_ifs with h
    · rfl
    · exact absurd (StabilizerSectors.add_add_cancel t P.x).symm h
  · intro s _ hs
    rw [toMatrix_apply]
    split_ifs with h
    · exact absurd (by rw [h, StabilizerSectors.add_add_cancel]) hs
    · rw [zero_mul]
  · simp

theorem dot_split (z t : Fin 13 → F2) :
    z ⬝ᵥ t = (z ∘ dq) ⬝ᵥ (t ∘ dq) + (z ∘ pq) ⬝ᵥ (t ∘ pq) := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply]
  simp [dq, pq]
  ring

/-- **A Pauli operator with no `Z` on the partners acts on the data part.** -/
theorem toMatrix_mulVec_lift (P : Pauli (Fin 13)) (hP : P.z ∘ pq = 0)
    (w : (Fin 7 → F2) → ℂ) : toMatrix P *ᵥ lift w = lift (toMatrix (restr P) *ᵥ w) := by
  funext y
  rw [toMatrix_mulVec_apply, lift, lift, toMatrix_mulVec_apply, dot_split, hP]
  have : (y + P.x) ∘ dq = y ∘ dq + P.x ∘ dq := rfl
  simp [restr, zero_dotProduct, this, dotProduct_add]

theorem neg_one_pow_add_one (a : F2) : (-1 : ℂ) ^ (a + 1).val = -(-1) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- **A frame with a `Z` on a partner is rejected by the readout.** -/
theorem readout_kill (P : Pauli (Fin 13)) {i₀ : Fin 6} (h : P.z (pq i₀) = 1)
    (w : (Fin 7 → F2) → ℂ) : readout (toMatrix P *ᵥ lift w) = 0 := by
  funext x
  set e : Fin 6 → F2 := Pi.single i₀ 1
  have hflip : ∀ p, (toMatrix P *ᵥ lift w) (join x (p + e)) =
      -(toMatrix P *ᵥ lift w) (join x p) := fun p => by
    rw [toMatrix_mulVec_apply, toMatrix_mulVec_apply]
    have hc : ∀ q : Fin 6 → F2, (join x q + P.x) ∘ dq = x + P.x ∘ dq := fun q => by
      rw [show (join x q + P.x) ∘ dq = join x q ∘ dq + P.x ∘ dq from rfl, join_dq]
    have h2 : P.z ⬝ᵥ (join x (p + e) + P.x) = P.z ⬝ᵥ (join x p + P.x) + 1 := by
      rw [dot_split, dot_split, hc, hc]
      rw [show (join x (p + e) + P.x) ∘ pq = join x (p + e) ∘ pq + P.x ∘ pq from rfl,
        show (join x p + P.x) ∘ pq = join x p ∘ pq + P.x ∘ pq from rfl, join_pq, join_pq,
        add_right_comm p e, dotProduct_add (P.z ∘ pq) (p + P.x ∘ pq) e]
      simp [e, dotProduct_single, h, add_assoc]
    rw [lift, lift, hc, hc, h2, neg_one_pow_add_one]
    ring
  have hs := Equiv.sum_comp (Equiv.addRight e) fun p => (toMatrix P *ᵥ lift w) (join x p)
  simp only [Equiv.coe_addRight, hflip, sum_neg_distrib] at hs
  simp only [readout, Pi.zero_apply]
  linear_combination -hs / 2

/-! ### The circuit with one fault -/

theorem toMatrix_append (C D : CliffordCircuit (Fin 13)) : CliffordCircuit.toMatrix (C ++ D) =
    CliffordCircuit.toMatrix D * CliffordCircuit.toMatrix C := by
  induction C with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g C ih => simp [CliffordCircuit.toMatrix, ih, Matrix.mul_assoc]

theorem cnot_conjTranspose (c t : Fin 13) (h : c ≠ t) :
    (Clifford.cnot c t)ᴴ = Clifford.cnot c t := by
  have inv : ∀ a : Fin 13 → F2, Function.update (Function.update a t (a t + a c)) t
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

/-- **The backward half undoes the forward half.** -/
theorem gB_mul_gA : CliffordCircuit.toMatrix gB * CliffordCircuit.toMatrix gA = 1 := by
  have hrev : ∀ C : CliffordCircuit (Fin 13), (∀ g ∈ C, g.toMatrixᴴ = g.toMatrix) →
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
    dsimp only
    split_ifs with h
    · exact cnot_conjTranspose c t h
    · simp [CliffordGate.toMatrix]
  rw [gB, hrev gA hg]
  exact (Matrix.mem_unitaryGroup_iff').1 (CliffordCircuit.toMatrix_mem_unitaryGroup gA)

/-- The root postselected on the sign `s` of `X` (`s = 1`: outcome `+`, then reset to `|+⟩`). -/
noncomputable def p5 (s : ℂ) : Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + s • toMatrix x5)

theorem form_x5 (E : Pauli (Fin 13)) : Symp.form x5.toSymp E.toSymp = E.z 5 := by
  simp [Symp.form, x5, GenPauli.toSymp]

theorem x5_mul_self : toMatrix x5 * toMatrix x5 = 1 := by
  rw [← map_mul, show x5 * x5 = 1 by ext i <;> simp [x5, CharTwo.add_self_eq_zero], map_one]

/-- **The root measurement on a frame**: an `X` on the root is absorbed, a `Z` flips the sign. -/
theorem p5_mul_toMatrix (E : Pauli (Fin 13)) :
    p5 1 * toMatrix E = match meas E with
      | some E' => toMatrix E' * p5 1
      | none => toMatrix E * p5 (-1) := by
  unfold meas
  split_ifs with hz
  · have h := toMatrix_mul_eq_neg_iff.2 ((form_x5 E).trans hz)
    simp only [p5, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, h]
    simp
  · have hz0 : E.z 5 = 0 := by rcases F2.eq_zero_or_eq_one (E.z 5) with h | h <;> simp_all
    obtain ⟨E', hE'⟩ : ∃ E' : Pauli (Fin 13), E' = ⟨Function.update E.x 5 0, E.z, E.phase⟩ :=
      ⟨_, rfl⟩
    rw [← hE']
    have hc : toMatrix x5 * toMatrix E' = toMatrix E' * toMatrix x5 :=
      toMatrix_mul_eq_iff.2 ((form_x5 E').trans (by rw [hE']; exact hz0))
    have hp : p5 1 * toMatrix E' = toMatrix E' * p5 1 := by
      simp only [p5, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        one_mul, mul_one, hc]
    rcases F2.eq_zero_or_eq_one (E.x 5) with hx | hx
    · have hE : E = E' := by
        subst hE'; ext i <;> simp; by_cases hi : i = 5 <;> simp [hi, hx]
      rw [hE]; exact hp
    · have hE : E = E' * x5 := by
        subst hE'
        ext i <;> simp [x5]
        · by_cases hi : i = 5 <;> simp [hi, hx]
        · simp [hz0]
      have h5 : p5 1 * toMatrix x5 = p5 1 := by
        simp only [p5, one_smul, Matrix.smul_mul, Matrix.add_mul, one_mul, x5_mul_self, add_comm]
      rw [hE, map_mul, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, h5]

end CheckGSJ
