/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCircuit
import FTQCLean.FT.Postselection.GSJCertificate
import FTQCLean.Clifford.Matrix.Gates

/-!
# The GSJ `d = 3` check circuit on 13 qubits: one fault

The double-cat check of Gidney, Shutty, Jones (arXiv:2409.17595) with real `T` gates, on the
`[[7,1,3]]` code `tri7`: 7 data qubits (`dq`) and 6 partners (`pq`), in `GSJCertificate`.
* `lift w`: data `w`, partners in `|+⟩`. `readout`: partners measured in `X`, postselected on `+`.
* `p5 1`: the root measured in `X`, postselected on `+`, and reset (`(1 + X₅)/2`).
* `kOp k E`: the Clifford part `gB · p5 1 · gA` with one Pauli fault `E` at position `k`.

**`single_fault`**: start in the encoded magic state, partners in `|+⟩`; apply `T†` on the data,
`kOp k E` for any of the 606 single faults of `faults`, the readout, and `T` on the data. The
output has no component along any code vector orthogonal to the magic state. So the accepted
wrong-magic amplitude has no term of order `q` (fault distance at least 2). Two faults can
give one: the exponent 2 is tight, by Chan, Strikis, Sun, Cai (arXiv:2609.17706); not proved.

The `T` layers are uniform (`T^{†⊗7}` before, `T^{⊗7}` after), as in the GSJ circuit, whose
first layer is `S_DAG` on all data qubits; so here there is no difference of convention.

The `O(q²)` bound for coherent faults at all locations is `CheckGSJBound.gsj_bound`. Faults on
the `T` gates themselves are covered only as faults just after `T†` or just before `T`, with
other coefficients.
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

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem toMatrix_append (C D : CliffordCircuit ι) : CliffordCircuit.toMatrix (C ++ D) =
    CliffordCircuit.toMatrix D * CliffordCircuit.toMatrix C := by
  induction C with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g C ih => simp [CliffordCircuit.toMatrix, ih, Matrix.mul_assoc]

theorem cnot_conjTranspose (c t : ι) (h : c ≠ t) :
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

/-- **A circuit of self-adjoint gates is undone by its reverse.** -/
theorem reverse_mul_self (C : CliffordCircuit ι) (hC : ∀ g ∈ C, g.toMatrixᴴ = g.toMatrix) :
    CliffordCircuit.toMatrix C.reverse * CliffordCircuit.toMatrix C = 1 := by
  have hrev : ∀ C : CliffordCircuit ι, (∀ g ∈ C, g.toMatrixᴴ = g.toMatrix) →
      CliffordCircuit.toMatrix C.reverse = (CliffordCircuit.toMatrix C)ᴴ := fun C hC => by
    induction C with
    | nil => simp [CliffordCircuit.toMatrix]
    | cons g C ih =>
      rw [List.reverse_cons, toMatrix_append, ih fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'),
        show CliffordCircuit.toMatrix [g] = g.toMatrix by simp [CliffordCircuit.toMatrix],
        show CliffordCircuit.toMatrix (g :: C) = CliffordCircuit.toMatrix C * g.toMatrix from rfl,
        conjTranspose_mul, hC g List.mem_cons_self]
  rw [hrev C hC]
  exact (Matrix.mem_unitaryGroup_iff').1 (CliffordCircuit.toMatrix_mem_unitaryGroup C)

end General

/-- **The backward half undoes the forward half.** -/
theorem gB_mul_gA : CliffordCircuit.toMatrix gB * CliffordCircuit.toMatrix gA = 1 :=
  reverse_mul_self gA fun g hg => by
    obtain ⟨⟨c, t⟩, _, rfl⟩ := List.mem_map.1 hg
    dsimp only
    split_ifs with h
    · exact cnot_conjTranspose c t h
    · simp [CliffordGate.toMatrix]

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

/-! ### The ideal check and one fault -/

theorem q0_props : (restr (CliffordCircuit.apply gB x5)).x = 1 ∧
    (CliffordCircuit.apply gB x5).z = 0 ∧ (CliffordCircuit.apply gB x5).phase = 0 := by
  decide +kernel

/-- **The ideal check**: `R† (1 + s X₅)/2 R = (1 + s Q)/2`, `Q` being `X` on the data and on
some partners. -/
theorem ideal_lift (s : ℂ) :
    (CliffordCircuit.toMatrix gB * p5 s * CliffordCircuit.toMatrix gA) *ᵥ lift (tNᴴ *ᵥ mag) =
      ((1 + s) / 2) • lift (tNᴴ *ᵥ mag) := by
  obtain ⟨h1, h2, h3⟩ := q0_props
  have hq : CliffordCircuit.toMatrix gB * p5 s * CliffordCircuit.toMatrix gA =
      (1 / 2 : ℂ) • (1 + s • toMatrix (CliffordCircuit.apply gB x5)) := by
    rw [p5, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      CliffordCircuit.toMatrix_mul_toMatrix, Matrix.add_mul, Matrix.smul_mul, mul_one,
      Matrix.mul_assoc, gB_mul_gA, mul_one]
  have hr : restr (CliffordCircuit.apply gB x5) = CheckCircuit.xAll := by
    ext i
    · exact congrFun h1 i
    · simp [restr, CheckCircuit.xAll, h2]
    · simp [restr, CheckCircuit.xAll, h3]
  rw [hq, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec,
    toMatrix_mulVec_lift _ (by rw [h2]; rfl), hr, xAll_mulVec_v]
  funext y; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- The Clifford part with one Pauli fault at a position of `faults`. -/
noncomputable def kOp : Bool × ℕ → Pauli (Fin 13) → Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ
  | (true, i), E => CliffordCircuit.toMatrix gB * p5 1 * CliffordCircuit.toMatrix (gA.drop i) *
      toMatrix E * CliffordCircuit.toMatrix (gA.take i)
  | (false, j), E => CliffordCircuit.toMatrix (gB.drop j) * toMatrix E *
      CliffordCircuit.toMatrix (gB.take j) * p5 1 * CliffordCircuit.toMatrix gA

/-- **One fault moves to the end as its frame.** -/
theorem kOp_lift (k : Bool × ℕ) (E : Pauli (Fin 13)) :
    kOp k E *ᵥ lift (tNᴴ *ᵥ mag) = match prop k E with
      | none => 0
      | some P => toMatrix P *ᵥ lift (tNᴴ *ᵥ mag) := by
  have hA : ∀ i, CliffordCircuit.toMatrix gA =
      CliffordCircuit.toMatrix (gA.drop i) * CliffordCircuit.toMatrix (gA.take i) := fun i => by
    rw [← toMatrix_append, List.take_append_drop]
  have hB : ∀ j, CliffordCircuit.toMatrix gB =
      CliffordCircuit.toMatrix (gB.drop j) * CliffordCircuit.toMatrix (gB.take j) := fun j => by
    rw [← toMatrix_append, List.take_append_drop]
  obtain ⟨b, i⟩ := k
  cases b with
  | true =>
    have h1 := p5_mul_toMatrix (CliffordCircuit.apply (gA.drop i) E)
    simp only [kOp, prop]
    rw [Matrix.mul_assoc (CliffordCircuit.toMatrix gB * p5 1),
      CliffordCircuit.toMatrix_mul_toMatrix, ← Matrix.mul_assoc,
      Matrix.mul_assoc (CliffordCircuit.toMatrix gB), h1]
    cases meas (CliffordCircuit.apply (gA.drop i) E) with
    | none =>
      simp only [Option.map_none]
      rw [← Matrix.mul_assoc, CliffordCircuit.toMatrix_mul_toMatrix]
      rw [show ∀ P : Pauli (Fin 13), toMatrix P * CliffordCircuit.toMatrix gB *
          p5 (-1) * CliffordCircuit.toMatrix (gA.drop i) * CliffordCircuit.toMatrix (gA.take i) =
          toMatrix P * (CliffordCircuit.toMatrix gB * p5 (-1) * CliffordCircuit.toMatrix gA) from
          fun P => by rw [hA i]; simp only [Matrix.mul_assoc]]
      rw [← mulVec_mulVec, ideal_lift]
      simp
    | some E2 =>
      simp only [Option.map_some]
      rw [← Matrix.mul_assoc, CliffordCircuit.toMatrix_mul_toMatrix]
      rw [show ∀ P : Pauli (Fin 13), toMatrix P * CliffordCircuit.toMatrix gB *
          p5 1 * CliffordCircuit.toMatrix (gA.drop i) * CliffordCircuit.toMatrix (gA.take i) =
          toMatrix P * (CliffordCircuit.toMatrix gB * p5 1 * CliffordCircuit.toMatrix gA) from
          fun P => by rw [hA i]; simp only [Matrix.mul_assoc]]
      rw [← mulVec_mulVec, ideal_lift]
      norm_num
  | false =>
    simp only [kOp, prop]
    rw [CliffordCircuit.toMatrix_mul_toMatrix]
    rw [show toMatrix (CliffordCircuit.apply (gB.drop i) E) * CliffordCircuit.toMatrix (gB.drop i) *
        CliffordCircuit.toMatrix (gB.take i) * p5 1 * CliffordCircuit.toMatrix gA =
        toMatrix (CliffordCircuit.apply (gB.drop i) E) *
          (CliffordCircuit.toMatrix gB * p5 1 * CliffordCircuit.toMatrix gA) by
        rw [hB i]; simp only [Matrix.mul_assoc]]
    rw [← mulVec_mulVec, ideal_lift]
    norm_num

theorem noKernel_hS {F : Pauli (Fin 7)} (h : NoKernel F) :
    ∀ x : Fin 7 → F2, (∀ i ∉ F.support, x i = 0) → tri7.checkMatrix *ᵥ x = 0 → x = 0 :=
  fun x hx => h x fun i h1 h2 => hx i (by
    rw [GenPauli.support_def, Symp.mem_support]; exact fun h => h.elim (· h1) (· h2))

/-- **One fault in the GSJ `d = 3` check circuit leaves no wrong magic component.** Start in the
encoded magic state of `tri7` with the partners in `|+⟩`, apply `T†` on the data, the Clifford
part with one Pauli fault of `faults` (the root postselected on `+` and reset), postselect the
partners on `+`, and apply `T` on the data. The result has no component along any code vector
orthogonal to the magic state. -/
theorem single_fault {f : (Bool × ℕ) × Pauli (Fin 13)} (hf : f ∈ faults)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ (tN *ᵥ readout (kOp f.1 f.2 *ᵥ lift (tNᴴ *ᵥ mag))) = 0 := by
  have hc := List.all_eq_true.1 cert_eq_true f hf
  rw [kOp_lift]
  cases hp : prop f.1 f.2 with
  | none =>
    rw [show readout (0 : V13) = 0 from funext fun x => by simp [readout]]; simp
  | some P =>
    rw [hp] at hc
    dsimp only
    have hP : Passes P := of_decide_eq_true hc
    by_cases hz : ∃ i, P.z (pq i) = 1
    · obtain ⟨i, hi⟩ := hz
      rw [readout_kill P hi]; simp
    · have hz0 : P.z ∘ pq = 0 := funext fun i => by
        rcases F2.eq_zero_or_eq_one (P.z (pq i)) with h | h
        · exact h
        · exact absurd ⟨i, h⟩ hz
      rw [toMatrix_mulVec_lift P hz0, readout_lift, mulVec_smul, dotProduct_smul]
      have hk : NoKernel (restr P) ∨ NoKernel (restr P * GSJCertificate.xAll) := by
        rcases hP with ⟨p, hp', h1⟩ | h | h
        · exfalso; apply hz
          simp only [partners, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨2, h1⟩, ⟨3, h1⟩, ⟨4, h1⟩, ⟨5, h1⟩]
        · exact Or.inl h
        · exact Or.inr h
      rcases hk with h | h
      · rw [wrong_eq_zero (restr P) (Or.inl subset_rfl) (noKernel_hS h) hφ hφm, smul_zero]
      · rw [wrong_eq_zero (restr P) (Or.inr subset_rfl) (noKernel_hS h) hφ hφm, smul_zero]

end CheckGSJ
