/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcRunRound

/-!
# Logical steps of the distillation rounds: CNOT by merges and gate teleportation

The rounds of Section 17.3.5 use two logical steps made of lattice-surgery instructions.

* `cnot_by_merges`: the CNOT of Section 17.3.4: an ancilla reset to `|+⟩`, the measurements
  of `Z_c Z_a`, `X_a X_t` and `Z_a`; on states with the ancilla in `|0⟩` it acts as the CNOT
  from `c` to `t` up to a Pauli frame on `c` and `t` fixed by the outcomes, the ancilla left in
  the measured basis state.
* `teleport_diag`: a diagonal gate teleported from an input state `w` on the qubit `i` into the
  qubit `q` by the measurements of `Z_q Z_i` and `X_i`: the gate `diag (w (· + b₁))` up to
  `Z_q^{b₂}`. With `w = |T⟩` it is `T` or `T†` (Protocol 13.2), with `w = |Y⟩` it is `S` or
  `S†`, and with an arbitrary state it is an arbitrary diagonal operator, which is what makes a
  bad input a local error on `q`.

The rounds themselves are built from a `RoundLayout`: the register is a qubit `c` and `n`
qubits `a`, prepared in `|+⟩`; the code qubits are the parities `c + x · a` for the nonzero
`x ∈ F₂ⁿ` (the punctured Reed–Muller codes: `n = 3` gives the 7-qubit code, `n = 4` the
15-qubit code). Each input `j` is teleported onto the parity of the position `pos j` by CNOTs by
merges from the register qubits in the support of `(1, pos j)` into the input, followed by the
`Z` measurement of the input; finally the qubits `a` are measured in the `X` basis. When each
position receives the phase `R_{-θ}` with `θ 2ⁿ = 2π`, the qubit `c` is left in `R_θ |+⟩`
(`RoundLayout.nonempty_logicalRound`); up to two bad inputs act on at most two positions,
which the `X` checks detect.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (CNOT by lattice surgery) and 13.3 (gate teleportation in Protocol 13.2).
-/

open Finset Matrix

namespace SurfaceComputation

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The CNOT from `c` to `t` on the logical qubits. -/
def cnotOp (c t : A) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun u u' => if u = Function.update u' t (u' t + u' c) then 1 else 0

/-- The diagonal operator `d (u_q)` on the qubit `q`. -/
def diagAt (q : A) (d : F2 → ℂ) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.diagonal fun u => d (u q)

/-- The state `v` on the qubit `i` next to the state `ψ` of the other qubits (read with the
qubit `i` set to `0`). -/
def attach (i : A) (v : F2 → ℂ) (ψ : (A → F2) → ℂ) : (A → F2) → ℂ :=
  fun u => v (u i) * ψ (Function.update u i 0)

/-- The `X` basis state `|±_b⟩ = (|0⟩ + (-1)^b |1⟩) / √2`. -/
noncomputable def xKet (b : F2) : F2 → ℂ :=
  fun a => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (b.val * a.val)

open LogicalCompile in
/-- The sign `(-1)^{a b}` of a product of two bits. -/
theorem neg_one_pow_val_mul (a b : F2) : (-1 : ℂ) ^ (a.val * b.val) = F2.sign ℂ (a * b) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [F2.sign_eq_ite, show (1 : F2).val = 1 from rfl]

/-- The square of `√2` as a complex number. -/
theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

open LogicalCompile in
/-- The action of the Pauli operator `X^a Z^b` on the qubit `o`. -/
theorem pauliAt_mulVec (o : A) (a b : F2) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (pauliAt o a b *ᵥ ψ) u = F2.sign ℂ (b * (u o + a)) * ψ (u + Pi.single o a) := by
  simp only [mulVec, dotProduct, pauliAt, Matrix.of_apply]
  rw [Finset.sum_eq_single (u + Pi.single o a)]
  · simp [add_assoc, F2.vec_add_self, neg_one_pow_val_mul]
  · intro v _ hv
    have h : u ≠ v + Pi.single o a := fun h => hv (by rw [h, add_assoc, F2.vec_add_self, add_zero])
    simp [h]
  · simp

/-- The action of the diagonal operator `d (u_q)` on the qubit `q`. -/
theorem diagAt_mulVec (q : A) (d : F2 → ℂ) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (diagAt q d *ᵥ ψ) u = d (u q) * ψ u := by
  rw [diagAt, mulVec_diagonal]

/-- The action of the CNOT from `c` to `t`: the bit of `t` is shifted by the bit of `c`. -/
theorem cnotOp_mulVec {c t : A} (hct : c ≠ t) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (cnotOp c t *ᵥ ψ) u = ψ (Function.update u t (u t + u c)) := by
  simp only [mulVec, dotProduct, cnotOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have key : ∀ u' : A → F2, u = Function.update u' t (u' t + u' c) ↔
      u' = Function.update u t (u t + u c) := by
    intro u'
    constructor <;> rintro rfl <;> funext k <;> by_cases hk : k = t
    all_goals first
      | (subst hk; simp [Function.update_of_ne hct, add_assoc, F2.add_self])
      | simp [hk]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The parity `u_i` read by the `Z` measurement of the qubit `i`. -/
theorem sum_single_mul (i : A) (u : A → F2) : ∑ k, (Pi.single i 1 : A → F2) k * u k = u i := by
  simp [Pi.single_apply]

/-- The parity `u_i + u_j` read by the measurement of `Z_i Z_j`. -/
theorem sum_single_add_single_mul (i j : A) (u : A → F2) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : A → F2) k * u k = u i + u j := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

omit [Fintype A] in
/-- Setting a coordinate forgets a shift of that coordinate. -/
theorem update_add_single_self (u : A → F2) (i : A) (a b : F2) :
    Function.update (u + Pi.single i a) i b = Function.update u i b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

omit [Fintype A] in
/-- Setting a coordinate commutes with a shift of another coordinate. -/
theorem update_add_single_of_ne {i j : A} (hij : i ≠ j) (u : A → F2) (b c : F2) :
    Function.update (u + Pi.single j b) i c = Function.update u i c + Pi.single j b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Pi.single_eq_of_ne hij]
  · simp [hk]

omit [Fintype A] in
/-- Setting a coordinate after a shift of it and of another coordinate. -/
theorem update_add_single_add_single {i j : A} (hij : i ≠ j) (u : A → F2) (a b c : F2) :
    Function.update (u + (Pi.single i a + Pi.single j b)) i c =
      Function.update u i c + Pi.single j b := by
  rw [← add_assoc, update_add_single_of_ne hij, update_add_single_self]

open LogicalCompile in
/-- **The CNOT by lattice surgery, with its frame and scalar**: the frame is `X_t^{b₁ + b₃}
Z_c^{b₂}` and the scalar `(-1)^{b₂ (b₁ + b₃)} / (2 √2)`. -/
theorem cnot_by_merges_eq (c a t : A) (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (b₁ b₂ b₃ : F2) (ψ : (A → F2) → ℂ) :
      (LInstr.mz a).kraus b₃ *ᵥ ((LInstr.mxx a t).kraus b₂ *ᵥ ((LInstr.mzz c a).kraus b₁ *ᵥ
        ((LInstr.prep a PrepState.plus).kraus 0 *ᵥ attach a (Pi.single 0 1) ψ))) =
      (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F2.sign ℂ (b₂ * (b₁ + b₃))) • attach a (Pi.single b₃ 1)
        (pauliAt t (b₁ + b₃) 0 *ᵥ (pauliAt c 0 b₂ *ᵥ (cnotOp c t *ᵥ ψ))) := by
  funext u
  have h3 : ∀ x y z : F2, x + y + z + x = y + z := by decide
  simp only [LInstr.kraus, xProj_mulVec, zProj_mulVec, sum_single_add_single_mul, sum_single_mul,
    resetOp_mulVec]
  simp only [attach, Pi.smul_apply, smul_eq_mul, pauliAt_mulVec, cnotOp_mulVec hct,
    PrepState.vec, GateTeleportation.ketPlus, update_add_single_add_single hat,
    update_add_single_of_ne hat, Function.update_idem, Function.update_self, Pi.add_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hct, Pi.single_eq_of_ne hat,
    Function.update_of_ne hca, Function.update_of_ne hat.symm, Pi.single_zero, add_zero,
    update_add_single_self, zero_mul, F2.sign_zero, one_mul]
  rw [update_eq_add_single (Function.update u a 0) t, Function.update_of_ne hat.symm, h3,
    neg_one_pow_val]
  generalize u a = α
  generalize u c = γ
  rcases F2.eq_zero_or_eq_one α with rfl | rfl <;> rcases F2.eq_zero_or_eq_one γ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₂ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₃ with rfl | rfl <;>
    simp [F2.sign_eq_ite, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- **The CNOT by lattice surgery**: with the ancilla `a` in `|0⟩`, the reset of `a` to `|+⟩`
and the measurements of `Z_c Z_a`, `X_a X_t`, `Z_a` act as the CNOT from `c` to `t` up to a
Pauli frame `X_t^x Z_c^z` fixed by the outcomes, the ancilla left in `|b₃⟩`. -/
theorem cnot_by_merges (c a t : A) (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (b₁ b₂ b₃ : F2) : ∃ x z : F2, ∀ ψ : (A → F2) → ℂ, ∃ κ : ℂ,
      (LInstr.mz a).kraus b₃ *ᵥ ((LInstr.mxx a t).kraus b₂ *ᵥ ((LInstr.mzz c a).kraus b₁ *ᵥ
        ((LInstr.prep a PrepState.plus).kraus 0 *ᵥ attach a (Pi.single 0 1) ψ))) =
      κ • attach a (Pi.single b₃ 1)
        (pauliAt t x 0 *ᵥ (pauliAt c 0 z *ᵥ (cnotOp c t *ᵥ ψ))) :=
  ⟨b₁ + b₃, b₂, fun ψ => ⟨_, cnot_by_merges_eq c a t hca hat hct b₁ b₂ b₃ ψ⟩⟩

open LogicalCompile in
/-- **Teleportation of a diagonal gate**: with the state `w` on the qubit `i`, the measurements
of `Z_q Z_i` (outcome `b₁`) and `X_i` (outcome `b₂`) apply `Z_q^{b₂} diag (w (· + b₁))` to
`q`, the qubit `i` left in `|±_{b₂}⟩`. -/
theorem teleport_diag (q i : A) (hqi : q ≠ i) (w : F2 → ℂ) (b₁ b₂ : F2)
    (ψ : (A → F2) → ℂ) : ∃ κ : ℂ,
      (LInstr.mx i).kraus b₂ *ᵥ ((LInstr.mzz q i).kraus b₁ *ᵥ attach i w ψ) =
      κ • attach i (xKet b₂) (pauliAt q 0 b₂ *ᵥ (diagAt q (fun a => w (a + b₁)) *ᵥ ψ)) := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F2.sign ℂ (b₂ * b₁), ?_⟩
  funext u
  simp only [LInstr.kraus, xProj_mulVec, zProj_mulVec, sum_single_add_single_mul]
  simp only [attach, Pi.smul_apply, smul_eq_mul, pauliAt_mulVec, diagAt_mulVec, xKet,
    update_add_single_self, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqi,
    Pi.single_zero, add_zero, Function.update_of_ne hqi, neg_one_pow_val, neg_one_pow_val_mul]
  generalize u i = x
  generalize u q = y
  generalize ψ (Function.update u i 0) = P
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₂ with rfl | rfl <;>
    simp [F2.sign_eq_ite, show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;> simp [ofReal_sqrt_two_sq]

/-- The reset of the qubit `i` reads the state `w` of `i` at the outcome. -/
theorem resetOp_attach (i : A) (φ w : F2 → ℂ) (b : F2) (ψ : (A → F2) → ℂ) :
    resetOp i φ b *ᵥ attach i w ψ = w b • attach i φ ψ := by
  funext u
  simp only [resetOp_mulVec, attach, Function.update_self, Function.update_idem, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The amplitudes of `|Y⟩`: `|Y⟩ = R_{π/4} |+⟩`. -/
theorem stateY_vec_apply (z : F2) :
    PrepState.stateY.vec z = MagicRealize.rf (Real.pi / 4) z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [PrepState.vec, ketY, MagicRealize.rot_eq_diagonal, mulVec_diagonal,
    GateTeleportation.ketPlus]

/-- **The layout of a distillation round**: the code `{(c, a) ↦ c + x · a}` of the nonzero
positions `x ∈ F₂ⁿ`, the `K` inputs teleported in the order `e`, the input `j` into the code
qubit `pos j`. -/
structure RoundLayout (J : Type) where
  /-- The number of rows of the code. -/
  n : ℕ
  /-- The number of inputs. -/
  K : ℕ
  /-- The order in which the inputs are teleported. -/
  e : Fin K ≃ J
  /-- The code qubit into which an input is teleported. -/
  pos : J → {x : Fin n → F2 // x ≠ 0}

namespace RoundLayout

open LogicalCompile

section CondState

variable {M P : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- A state of the register `M ⊕ P` that is, for each configuration `m` of `M`, the amplitude
`F m` times the product of the states `v p` of the qubits `p` of `P`, shifted by the bits
`Y p m`. -/
def condState (F : (M → F2) → ℂ) (v : P → F2 → ℂ) (Y : P → (M → F2) → F2) :
    (M ⊕ P → F2) → ℂ :=
  fun u => F (fun i => u (Sum.inl i)) * ∏ p, v p (u (Sum.inr p) + Y p fun i => u (Sum.inl i))

omit [Fintype M] [DecidableEq M] [DecidableEq P] in
/-- A scalar factor of a conditional product state. -/
theorem smul_condState (κ : ℂ) (F : (M → F2) → ℂ) (v : P → F2 → ℂ) (Y : P → (M → F2) → F2) :
    κ • condState F v Y = condState (κ • F) v Y := by
  funext u
  simp only [condState, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype M] [Fintype P] in
/-- An update on `P` leaves the register coordinates. -/
@[simp] theorem update_inr_inl (u : M ⊕ P → F2) (p : P) (b : F2) (j : M) :
    Function.update u (Sum.inr p) b (Sum.inl j) = u (Sum.inl j) :=
  Function.update_of_ne Sum.inl_ne_inr _ _

omit [Fintype M] [Fintype P] in
/-- A shift of a qubit of `P` leaves the register coordinates. -/
@[simp] theorem single_inr_inl (p : P) (b : F2) (j : M) :
    (Pi.single (Sum.inr p) b : M ⊕ P → F2) (Sum.inl j) = 0 :=
  Pi.single_eq_of_ne Sum.inl_ne_inr _

omit [Fintype M] [Fintype P] in
/-- The register part of a configuration updated on the register. -/
theorem inl_update_inl (u : M ⊕ P → F2) (i : M) (b : F2) :
    (fun j => Function.update u (Sum.inl i) b (Sum.inl j)) =
      Function.update (fun j => u (Sum.inl j)) i b := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- **The reset of a register qubit.** -/
theorem resetOp_inl_condState (i : M) (φ : F2 → ℂ) (b : F2) (F : (M → F2) → ℂ)
    (v : P → F2 → ℂ) :
    resetOp (Sum.inl i) φ b *ᵥ condState F v 0 =
      condState (fun m => φ (m i) * F (Function.update m i b)) v 0 := by
  funext u
  simp only [resetOp_mulVec, condState, inl_update_inl, Pi.zero_apply, add_zero,
    Function.update_of_ne (Sum.inr_ne_inl), mul_assoc]

/-- **The `Z` measurement of a qubit of `P`.** -/
theorem zProj_inr_condState (p : P) (β : F2) (F : (M → F2) → ℂ) (v : P → F2 → ℂ)
    (Y : P → (M → F2) → F2) :
    zProj (Pi.single (Sum.inr p) 1) β *ᵥ condState F v Y =
      condState (fun m => F m * v p (β + Y p m)) (Function.update v p (Pi.single β 1))
        (Function.update Y p 0) := by
  funext u
  rw [zProj_mulVec, sum_single_mul]
  simp only [condState]
  rw [Fintype.prod_eq_mul_prod_compl p, Fintype.prod_eq_mul_prod_compl p
    (fun q => Function.update v p (Pi.single β 1) q _)]
  have hc : ∏ q ∈ {p}ᶜ, Function.update v p (Pi.single β 1) q
      (u (Sum.inr q) + Function.update Y p 0 q fun i => u (Sum.inl i)) =
      ∏ q ∈ {p}ᶜ, v q (u (Sum.inr q) + Y q fun i => u (Sum.inl i)) :=
    Finset.prod_congr rfl fun q hq => by
      have hq' : q ≠ p := by simpa using hq
      simp only [Function.update_of_ne hq']
  rw [hc]
  simp only [Function.update_self, Pi.zero_apply, add_zero]
  by_cases h : u (Sum.inr p) = β
  · subst h; simp [mul_assoc]
  · simp [h]

/-- **The `X` measurement of a register qubit** when no qubit of `P` is shifted. -/
theorem xProj_inl_condState (i : M) (s : F2) (F : (M → F2) → ℂ) (v : P → F2 → ℂ) :
    xProj (Pi.single (Sum.inl i) 1) s *ᵥ condState F v 0 =
      condState (xProj (Pi.single i 1) s *ᵥ F) v 0 := by
  funext u
  have h1 : (fun j => (u + Pi.single (Sum.inl i) 1 : M ⊕ P → F2) (Sum.inl j)) =
      (fun j => u (Sum.inl j)) + Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h2 : ∀ q : P, (u + Pi.single (Sum.inl i) 1 : M ⊕ P → F2) (Sum.inr q) = u (Sum.inr q) :=
    fun q => by simp
  simp only [xProj_mulVec, condState, h1, h2, Pi.zero_apply, add_zero]
  ring

omit [Fintype M] in
/-- A conditional product state with the qubit `a` unshifted is the state of `a` attached to the
state of the other qubits. -/
theorem condState_eq_attach {a : P} (F : (M → F2) → ℂ) (v : P → F2 → ℂ)
    (Y : P → (M → F2) → F2) (hYa : Y a = 0) :
    condState F v Y = attach (Sum.inr a) (v a) (condState F (Function.update v a 1) Y) := by
  funext u
  have hm : (fun j => Function.update u (Sum.inr a) 0 (Sum.inl j)) = fun j => u (Sum.inl j) :=
    funext fun j => Function.update_of_ne Sum.inl_ne_inr _ _
  simp only [attach, condState, hm]
  rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a
    (fun q => Function.update v a 1 q _)]
  have hc : ∏ q ∈ {a}ᶜ, Function.update v a 1 q
      (Function.update u (Sum.inr a) 0 (Sum.inr q) + Y q fun j => u (Sum.inl j)) =
      ∏ q ∈ {a}ᶜ, v q (u (Sum.inr q) + Y q fun j => u (Sum.inl j)) :=
    Finset.prod_congr rfl fun q hq => by
      have hq' : q ≠ a := by simpa using hq
      simp only [Function.update_of_ne hq',
        Function.update_of_ne (fun h => hq' (Sum.inr_injective h))]
  rw [hc, hYa]
  simp only [Function.update_self, Pi.one_apply, Pi.zero_apply, add_zero]
  ring

/-- **The CNOT gadget from a register qubit to a qubit of `P`**: the CNOT by lattice surgery
with control `i`, ancilla `a` and target `p` shifts `p` by the bit `m i` plus the frame bit
`b₁ + b₃`, multiplies the amplitude by the sign `(-1)^{b₂ m_i}`, and leaves `a` in `|b₃⟩`. -/
theorem gadget_condState (i : M) {a p : P} (hap : a ≠ p) (b₀ b₁ b₂ b₃ : F2)
    (F : (M → F2) → ℂ) (v : P → F2 → ℂ) (Y : P → (M → F2) → F2) (hYa : Y a = 0) :
    (LInstr.mz (Sum.inr a)).kraus b₃ *ᵥ ((LInstr.mxx (Sum.inr a) (Sum.inr p)).kraus b₂ *ᵥ
      ((LInstr.mzz (Sum.inl i) (Sum.inr a)).kraus b₁ *ᵥ
        ((LInstr.prep (Sum.inr a) PrepState.plus).kraus b₀ *ᵥ condState F v Y))) =
    (v a b₀ * (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F2.sign ℂ (b₂ * (b₁ + b₃)))) •
      condState (fun m => F2.sign ℂ (b₂ * m i) * F m) (Function.update v a (Pi.single b₃ 1))
        (Function.update Y p fun m => Y p m + m i + (b₁ + b₃)) := by
  have hia : (Sum.inl i : M ⊕ P) ≠ Sum.inr a := Sum.inl_ne_inr
  have hap' : (Sum.inr a : M ⊕ P) ≠ Sum.inr p := fun h => hap (Sum.inr_injective h)
  have hip : (Sum.inl i : M ⊕ P) ≠ Sum.inr p := Sum.inl_ne_inr
  have hk : ∀ b, (LInstr.prep (Sum.inr a) PrepState.plus : LInstr (M ⊕ P)).kraus b =
      resetOp (Sum.inr a) PrepState.plus.vec b := fun _ => rfl
  have hplus : ∀ ψ : (M ⊕ P → F2) → ℂ, attach (Sum.inr a) PrepState.plus.vec ψ =
      (LInstr.prep (Sum.inr a) PrepState.plus).kraus 0 *ᵥ
        attach (Sum.inr a) (Pi.single 0 1) ψ := fun ψ => by
    rw [hk, resetOp_attach, Pi.single_eq_same, one_smul]
  rw [condState_eq_attach F v Y hYa, hk, resetOp_attach, hplus, mulVec_smul,
    mulVec_smul, mulVec_smul, cnot_by_merges_eq _ _ _ hia hap' hip, smul_smul]
  congr 1
  funext u
  simp only [attach, pauliAt_mulVec, cnotOp_mulVec hip, update_add_single_self, condState,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hip, zero_mul, F2.sign_zero, one_mul,
    Pi.single_zero, add_zero, Function.update_of_ne hap'.symm, update_inr_inl, single_inr_inl]
  rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a
    (fun q => Function.update v a (Pi.single b₃ 1) q _)]
  have hc : ∀ q ∈ ({a}ᶜ : Finset P), Function.update v a 1 q
      (Function.update (Function.update u (Sum.inr a) 0) (Sum.inr p)
        (u (Sum.inr p) + (b₁ + b₃) + u (Sum.inl i)) (Sum.inr q) + Y q fun j => u (Sum.inl j)) =
      Function.update v a (Pi.single b₃ 1) q
        (u (Sum.inr q) + Function.update Y p (fun m => Y p m + m i + (b₁ + b₃)) q
          fun j => u (Sum.inl j)) := fun q hq => by
    have hq' : q ≠ a := by simpa using hq
    have hqa : (Sum.inr q : M ⊕ P) ≠ Sum.inr a := fun h => hq' (Sum.inr_injective h)
    simp only [Function.update_of_ne hq']
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      congr 1
      ring
    · have hqp' : (Sum.inr q : M ⊕ P) ≠ Sum.inr p := fun h => hqp (Sum.inr_injective h)
      simp only [Function.update_of_ne hqp, Function.update_of_ne hqp', Function.update_of_ne hqa]
  rw [Finset.prod_congr rfl hc]
  simp only [Function.update_self, Function.update_of_ne hap, hYa, Pi.zero_apply, add_zero,
    Pi.one_apply]
  ring

end CondState

/-- The coefficients `(1, x)` of the bit `c + x · a` of the codeword `(c, a)` at the position
`x`. -/
def codeCoef {n : ℕ} (x : Fin n → F2) : Fin (n + 1) → F2 := vecCons 1 x

/-- The vector after `a + b` steps is the vector after `a` steps run for `b` more steps. -/
theorem stv_add {V : Type*} [Fintype V] (B : ℕ → Matrix V V ℂ) (φ : V → ℂ) (a : ℕ) :
    ∀ b, stv B φ (a + b) = stv (fun t => B (a + t)) (stv B φ a) b
  | 0 => rfl
  | b + 1 => by
    change B (a + b) *ᵥ stv B φ (a + b) = B (a + b) *ᵥ _
    rw [stv_add B φ a b]

/-- The steps of a run are linear. -/
theorem stv_smul {V : Type*} [Fintype V] (B : ℕ → Matrix V V ℂ) (κ : ℂ) (φ : V → ℂ) :
    ∀ t, stv B (κ • φ) t = κ • stv B φ t
  | 0 => rfl
  | t + 1 => by
    change B t *ᵥ stv B (κ • φ) t = κ • (B t *ᵥ stv B φ t)
    rw [stv_smul B κ φ t, mulVec_smul]

/-- A product over the first `i + 1` indices is the product over the first `i` times the
`i`-th factor. -/
@[to_additive /-- A sum over the first `i + 1` indices is the sum over the first `i` plus the
`i`-th term. -/]
theorem prod_lt_succ {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin N → M) {i : ℕ} (hi : i < N) :
    ∏ i' : Fin N, (if (i' : ℕ) < i + 1 then f i' else 1) =
      (∏ i' : Fin N, if (i' : ℕ) < i then f i' else 1) * f ⟨i, hi⟩ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : Fin N)),
    ← Finset.mul_prod_erase Finset.univ (fun i' : Fin N => if (i' : ℕ) < i then f i' else 1)
      (Finset.mem_univ (⟨i, hi⟩ : Fin N))]
  simp only [lt_add_one, ↓reduceIte, lt_irrefl, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i' hi' => ?_
  have hne : (i' : ℕ) ≠ i := fun h => (Finset.mem_erase.1 hi').1 (Fin.ext h)
  have hlt : (i' : ℕ) < i + 1 ↔ (i' : ℕ) < i := by omega
  simp only [hlt]

/-- A sum of the bits `x_i + y_i` over the positions where `c_i = 1`. -/
theorem sum_ite_eq_one {N : ℕ} (c x y : Fin N → F2) :
    ∑ i, (if c i = 1 then x i + y i else 0) = (∑ i, if c i = 1 then y i else 0) + c ⬝ᵥ x := by
  rw [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (c i) with h | h <;> simp [h, add_comm]

/-- The character sum of `F₂ⁿ`. -/
theorem sum_sgn_dotProduct {n : ℕ} (v : Fin n → F2) :
    ∑ t : Fin n → F2, F2.sign ℂ (t ⬝ᵥ v) = if v = 0 then (2 : ℂ) ^ n else 0 := by
  simpa [neg_one_pow_val] using F2.sum_neg_one_pow_dotProduct (R := ℂ) v

/-- Two vectors of `F₂ⁿ` add up to zero exactly when they are equal. -/
theorem add_eq_zero_iff_eq' {n : ℕ} (a b : Fin n → F2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [add_assoc, F2.vec_add_self] using this
  · rintro rfl
    exact F2.vec_add_self a

/-- The function `α (c) (-1)^{t · a}` of the coordinates `(c, a)` of the register. -/
noncomputable def chi {n : ℕ} (t : Fin n → F2) (α : F2 → ℂ) : (Fin (n + 1) → F2) → ℂ :=
  fun m => α (vecHead m) * F2.sign ℂ (t ⬝ᵥ vecTail m)

/-- The Fourier coefficient of `F` at `t` in the coordinates `a`, a function of `c`. -/
noncomputable def fcoef {n : ℕ} (t : Fin n → F2) (F : (Fin (n + 1) → F2) → ℂ) : F2 → ℂ :=
  fun c => (2 ^ n : ℂ)⁻¹ * ∑ a : Fin n → F2, F2.sign ℂ (t ⬝ᵥ a) * F (vecCons c a)

/-- **Fourier inversion** in the coordinates `a`. -/
theorem sum_chi_fcoef {n : ℕ} (F : (Fin (n + 1) → F2) → ℂ) : ∑ t, chi t (fcoef t F) = F := by
  funext m
  have key : ∀ a : Fin n → F2, ∑ t : Fin n → F2, F2.sign ℂ (t ⬝ᵥ a) * F2.sign ℂ (t ⬝ᵥ vecTail m) =
      if a = vecTail m then (2 : ℂ) ^ n else 0 := fun a => by
    simp only [← F2.sign_add, ← dotProduct_add, sum_sgn_dotProduct, add_eq_zero_iff_eq']
  simp only [Finset.sum_apply, chi, fcoef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc ∑ a, ∑ t, (2 ^ n : ℂ)⁻¹ * (F2.sign ℂ (t ⬝ᵥ a) * F (vecCons (vecHead m) a)) *
        F2.sign ℂ (t ⬝ᵥ vecTail m)
      = ∑ a, (2 ^ n : ℂ)⁻¹ * F (vecCons (vecHead m) a) *
          ∑ t : Fin n → F2, F2.sign ℂ (t ⬝ᵥ a) * F2.sign ℂ (t ⬝ᵥ vecTail m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = F m := by
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Matrix.cons_head_tail]
        field_simp

/-- The `X` measurement of the register qubit `a_i` on the function `chi t α`. -/
theorem xProj_chi {n : ℕ} (i : Fin n) (s : F2) (t : Fin n → F2) (α : F2 → ℂ) :
    xProj (Pi.single i.succ 1) s *ᵥ chi t α = (if t i = s then (1 : ℂ) else 0) • chi t α := by
  funext m
  have h0 : vecHead (m + Pi.single i.succ 1) = vecHead m := by
    simp [vecHead]
  have h1 : vecTail (m + Pi.single i.succ 1) = vecTail m + Pi.single i 1 := by
    funext j
    simp [vecTail, Pi.single_apply, Fin.succ_inj]
  simp only [xProj_mulVec, chi, h0, h1, dotProduct_add, dotProduct_single, F2.sign_add,
    neg_one_pow_val, Pi.smul_apply, smul_eq_mul, mul_one]
  have hs1 : F2.sign ℂ 1 = -1 := by simp [F2.sign_eq_ite]
  rcases F2.eq_zero_or_eq_one (t i) with h | h <;> rcases F2.eq_zero_or_eq_one s with h' | h' <;>
    simp [h, h', hs1] <;> ring

/-- The sign of a sum of bits is the product of the signs. -/
theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → F2) :
    F2.sign ℂ (∑ x ∈ s, f x) = ∏ x ∈ s, F2.sign ℂ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, F2.sign_add, ih]

/-- The diagonal entries of `R_{-θ}` as exponentials of signs. -/
theorem rf_neg_eq_exp (θ : ℝ) (y : F2) :
    MagicRealize.rf (-θ) y = Complex.exp (θ * F2.sign ℂ y * Complex.I) := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [rf_eq, F2.sign_eq_ite]

/-- `R_θ R_{-θ} = 1` entrywise. -/
theorem rf_mul_rf_neg (θ : ℝ) (y : F2) : MagicRealize.rf θ y * MagicRealize.rf (-θ) y = 1 := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [rf_eq, ← Complex.exp_add]

/-- **The transversal phase**: when `θ 2ⁿ = 2π`, the product of `R_{-θ}` over the bits
`c + x · a` of a codeword at all nonzero positions `x` is `R_θ` of `c`. -/
theorem prod_rf_neg {n : ℕ} {θ : ℝ} (hθ : θ * 2 ^ n = 2 * Real.pi) (c : F2) (a : Fin n → F2) :
    ∏ x : {x : Fin n → F2 // x ≠ 0}, MagicRealize.rf (-θ) (c + x.val ⬝ᵥ a) =
      MagicRealize.rf θ c := by
  have hsum : ∑ x : {x : Fin n → F2 // x ≠ 0}, F2.sign ℂ (c + x.val ⬝ᵥ a) =
      F2.sign ℂ c * ((if a = 0 then (2 : ℂ) ^ n else 0) - 1) := by
    have h := Fintype.sum_eq_add_sum_subtype_ne (fun x : Fin n →
      F2 => F2.sign ℂ c * F2.sign ℂ (x ⬝ᵥ a)) 0
    simp only [zero_dotProduct, F2.sign_zero, mul_one, ← Finset.mul_sum] at h
    rw [sum_sgn_dotProduct] at h
    simp only [F2.sign_add, ← Finset.mul_sum]
    linear_combination (-1 : ℂ) * h
  have hθ' : (θ : ℂ) * 2 ^ n = 2 * Real.pi := by exact_mod_cast hθ
  have hX : Complex.exp (θ * F2.sign ℂ c * (if a = 0 then (2 : ℂ) ^ n else 0) * Complex.I) = 1 := by
    split_ifs
    · rw [show (θ : ℂ) * F2.sign ℂ c * 2 ^ n * Complex.I =
        F2.sign ℂ c * (2 * Real.pi * Complex.I) by
        rw [← hθ']; ring]
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · simp [F2.sign_eq_ite, Complex.exp_two_pi_mul_I]
      · simp [F2.sign_eq_ite, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    · simp
  simp only [rf_neg_eq_exp]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum,
    show (θ : ℂ) * (F2.sign ℂ c * ((if a = 0 then (2 : ℂ) ^ n else 0) - 1)) * Complex.I =
      ((-θ : ℝ) : ℂ) * F2.sign ℂ c * Complex.I +
        θ * F2.sign ℂ c * (if a = 0 then (2 : ℂ) ^ n else 0) * Complex.I by push_cast; ring,
    Complex.exp_add, hX, mul_one, ← rf_neg_eq_exp, neg_neg]

/-- **Two positions of a code of distance three are separated**: for nonzero `x` and `y` there
is `a` with `x · a = y · a = 1`. -/
theorem exists_dotProduct_eq_one {n : ℕ} (x y : {x : Fin n → F2 // x ≠ 0}) :
    ∃ a : Fin n → F2, x.val ⬝ᵥ a = 1 ∧ y.val ⬝ᵥ a = 1 := by
  have one_of : ∀ b : F2, b ≠ 0 → b = 1 := fun b hb => (F2.eq_zero_or_eq_one b).resolve_left hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.property
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 y.property
  by_cases hyi : y.val i = 0
  · by_cases hxi' : x.val i' = 0
    · refine ⟨Pi.single i 1 + Pi.single i' 1, ?_, ?_⟩ <;>
        simp [dotProduct_add, dotProduct_single, hyi, hxi', one_of _ hi, one_of _ hi']
    · exact ⟨Pi.single i' 1, by simp [dotProduct_single, one_of _ hxi'],
        by simp [dotProduct_single, one_of _ hi']⟩
  · exact ⟨Pi.single i 1, by simp [dotProduct_single, one_of _ hi],
      by simp [dotProduct_single, one_of _ hyi]⟩

/-- At most two nonzero positions are separated by one vector `a`. -/
theorem exists_dotProduct_eq_one_of_card_le {n : ℕ} (E : Finset {x : Fin n → F2 // x ≠ 0})
    (hE : E.card ≤ 2) : ∃ a : Fin n → F2, ∀ x ∈ E, x.val ⬝ᵥ a = 1 := by
  obtain h | h | h : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  · exact ⟨0, by simp [Finset.card_eq_zero.1 h]⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨a, h1, -⟩ := exists_dotProduct_eq_one x x
    exact ⟨a, by simpa using h1⟩
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 h
    obtain ⟨a, h1, h2⟩ := exists_dotProduct_eq_one x y
    exact ⟨a, by simp [h1, h2]⟩

/-- **The sum over codewords does not see the logical bit** when the factors at the positions
outside a set of at most two positions are constant. -/
theorem sum_prod_shift {n : ℕ} (E : Finset {x : Fin n → F2 // x ≠ 0}) (hE : E.card ≤ 2)
    (G : {x : Fin n → F2 // x ≠ 0} → F2 → ℂ) (hG : ∀ x ∉ E, ∀ y, G x y = G x 0) (c : F2) :
    ∑ a : Fin n → F2, ∏ x, G x (c + x.val ⬝ᵥ a) = ∑ a : Fin n → F2, ∏ x, G x (x.val ⬝ᵥ a) := by
  obtain ⟨a₀, ha₀⟩ := exists_dotProduct_eq_one_of_card_le E hE
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · rw [← Equiv.sum_comp (Equiv.addRight a₀) (fun a => ∏ x, G x (x.val ⬝ᵥ a))]
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, dotProduct_add]
    by_cases hx : x ∈ E
    · rw [ha₀ x hx, add_comm]
    · exact (hG x hx _).trans (hG x hx _).symm

/-- **The amplitude of a round in the coordinates `(c, a)`**: the signs of the corrections
`h x` at the positions combine into the sign of a codeword. -/
theorem sum_sgn_mul_prod {n : ℕ} (D' : {x : Fin n → F2 // x ≠ 0} → F2 → ℂ)
    (h : {x : Fin n → F2 // x ≠ 0} → F2) (z₀ : F2) (z s : Fin n → F2) (c : F2) :
    ∑ a : Fin n → F2, F2.sign ℂ (s ⬝ᵥ a) * (F2.sign ℂ (z₀ * c + z ⬝ᵥ a) * ∏ x,
      D' x (c + x.val ⬝ᵥ a)) =
      F2.sign ℂ ((z₀ + ∑ x, h x) * c) * ∑ a : Fin n → F2, F2.sign ℂ ((s + z + ∑ x,
        h x • x.val) ⬝ᵥ a) *
        ∏ x, (F2.sign ℂ (h x * (c + x.val ⬝ᵥ a)) * D' x (c + x.val ⬝ᵥ a)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprod : ∏ x, D' x (c + x.val ⬝ᵥ a) = F2.sign ℂ (∑ x, h x * (c + x.val ⬝ᵥ a)) *
      ∏ x, (F2.sign ℂ (h x * (c + x.val ⬝ᵥ a)) * D' x (c + x.val ⬝ᵥ a)) := by
    rw [sgn_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← mul_assoc, F2.sign_mul_self, one_mul]
  have hlin : ∑ x, h x * (c + x.val ⬝ᵥ a) = (∑ x, h x) * c + (∑ x, h x • x.val) ⬝ᵥ a := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, sum_dotProduct, smul_dotProduct,
      smul_eq_mul]
  rw [hprod, hlin, add_dotProduct, add_dotProduct, add_mul, F2.sign_add, F2.sign_add, F2.sign_add,
    F2.sign_add,
    F2.sign_add]
  ring

/-- **The accepting branch of a round**: if the factors outside at most two positions are
multiples of `R_{-θ}` after their corrections, the logical amplitude is a multiple of `R_θ`. -/
theorem exists_eq_mul_rf {n : ℕ} {θ : ℝ} (hθ : θ * 2 ^ n = 2 * Real.pi)
    (E : Finset {x : Fin n → F2 // x ≠ 0}) (hE : E.card ≤ 2)
    (D' : {x : Fin n → F2 // x ≠ 0} → F2 → ℂ) (h : {x : Fin n → F2 // x ≠ 0} → F2)
    (hD : ∀ x ∉ E, ∃ c : ℂ, ∀ y, F2.sign ℂ (h x * y) * D' x y = c * MagicRealize.rf (-θ) y)
    (z₀ : F2) (z s : Fin n → F2) (hacc : s + z + ∑ x, h x • x.val = 0) :
    ∃ μ : ℂ, ∀ c, F2.sign ℂ ((z₀ + ∑ x, h x) * c) * ∑ a : Fin n → F2, F2.sign ℂ (s ⬝ᵥ a) *
      (F2.sign ℂ (z₀ * c + z ⬝ᵥ a) * ∏ x, D' x (c + x.val ⬝ᵥ a)) = μ * MagicRealize.rf θ c := by
  set G : {x : Fin n → F2 // x ≠ 0} → F2 → ℂ :=
    fun x y => F2.sign ℂ (h x * y) * D' x y * MagicRealize.rf θ y with hGdef
  have hG : ∀ x ∉ E, ∀ y, G x y = G x 0 := fun x hx y => by
    obtain ⟨c, hc⟩ := hD x hx
    simp only [hGdef]
    rw [hc, hc, mul_assoc, mul_comm (MagicRealize.rf (-θ) y), rf_mul_rf_neg, mul_assoc,
      mul_comm (MagicRealize.rf (-θ) 0), rf_mul_rf_neg]
  refine ⟨∑ a : Fin n → F2, ∏ x, G x (x.val ⬝ᵥ a), fun c => ?_⟩
  have hE' : ∀ a : Fin n → F2, ∏ x, (F2.sign ℂ (h x * (c + x.val ⬝ᵥ a)) * D' x (c + x.val ⬝ᵥ a)) =
      (∏ x, G x (c + x.val ⬝ᵥ a)) * MagicRealize.rf θ c := fun a => by
    rw [← prod_rf_neg hθ c a, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [hGdef, mul_assoc, rf_mul_rf_neg, mul_one]
  rw [sum_sgn_mul_prod D' h z₀ z s c, hacc, ← mul_assoc, F2.sign_mul_self, one_mul]
  simp only [zero_dotProduct, F2.sign_zero, one_mul, hE', ← Finset.sum_mul,
    sum_prod_shift E hE G hG c]

/-- **The rejecting branch of a round**: if every factor is a multiple of `R_{-θ}` after its
correction and the check fails, the amplitude vanishes. -/
theorem sum_sgn_mul_prod_eq_zero {n : ℕ} {θ : ℝ} (hθ : θ * 2 ^ n = 2 * Real.pi)
    (D' : {x : Fin n → F2 // x ≠ 0} → F2 → ℂ) (h : {x : Fin n → F2 // x ≠ 0} → F2)
    (hD : ∀ x, ∃ c : ℂ, ∀ y, F2.sign ℂ (h x * y) * D' x y = c * MagicRealize.rf (-θ) y)
    (z₀ : F2) (z s : Fin n → F2) (hrej : s + z + ∑ x, h x • x.val ≠ 0) (c : F2) :
    ∑ a : Fin n → F2, F2.sign ℂ (s ⬝ᵥ a) * (F2.sign ℂ (z₀ * c + z ⬝ᵥ a) * ∏ x,
      D' x (c + x.val ⬝ᵥ a)) =
      0 := by
  choose μ hμ using hD
  rw [sum_sgn_mul_prod D' h z₀ z s c]
  simp only [hμ, Finset.prod_mul_distrib, prod_rf_neg hθ, ← Finset.sum_mul]
  rw [show ∑ a : Fin n → F2, F2.sign ℂ ((s + z + ∑ x, h x • x.val) ⬝ᵥ a) = 0 by
    simp only [dotProduct_comm _ (_ : Fin n → F2)]
    rw [sum_sgn_dotProduct]
    simp [hrej]]
  simp

variable {J : Type} (D : RoundLayout J)

/-- The logical qubits of the round: the register `Fin (n + 1)` holding the encoded `|+̄⟩` in
the coordinates `(c, a)`, the ancilla `none` of the CNOT gadgets, the inputs `some j`. -/
abbrev Reg : Type := Fin (D.n + 1) ⊕ Option J

/-- The number of steps of the block of one input: a CNOT gadget for each register qubit, then
the `Z` measurement of the input. -/
def L : ℕ := 4 * (D.n + 1) + 1

/-- The first step of the block of the `k`-th input. -/
def off (k : ℕ) : ℕ := D.n + 1 + D.L * k

/-- The number of steps of the round. -/
def len : ℕ := D.off D.K + D.n

/-- The step `q` of the CNOT gadget from the register qubit `i` to the input `j`. -/
def gadgetInstr (j : J) (i : Fin (D.n + 1)) (q : ℕ) : LInstr D.Reg :=
  if q = 0 then .prep (.inr none) .plus
  else if q = 1 then .mzz (.inl i) (.inr none)
  else if q = 2 then .mxx (.inr none) (.inr (some j))
  else .mz (.inr none)

/-- Whether the CNOT gadget from the register qubit `i` to the input `j` is run on the records
`r`: the guard `g j` holds and `(1, pos j)_i = 1`. -/
def ex (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (j : J) (i : Fin (D.n + 1)) : Bool :=
  g j r && decide (codeCoef (D.pos j).val i = 1)

/-- The step `t` of the block of the input `j`: the CNOT gadgets from the register qubits `i`
with `(1, pos j)_i = 1`, then the `Z` measurement of `j`, all of them if `g j` holds. -/
def blockInstr (g : J → (ℕ → F2) → Bool) (j : J) (t : ℕ) : GInstr D.Reg :=
  if h : t / 4 < D.n + 1 then ⟨fun r => D.ex g r j ⟨t / 4, h⟩, D.gadgetInstr j ⟨t / 4, h⟩ (t % 4)⟩
  else ⟨g j, .mz (.inr (some j))⟩

/-- **The step `t` of the round**: the resets of the register to `|+⟩`, the blocks of the inputs,
the `X` measurements of the register qubits `a`. -/
def instrAt (g : J → (ℕ → F2) → Bool) (t : ℕ) : GInstr D.Reg :=
  if h₁ : t < D.n + 1 then ug (.prep (.inl ⟨t, h₁⟩) .plus)
  else if h₂ : t < D.off D.K then
    D.blockInstr g (D.e ⟨(t - (D.n + 1)) / D.L,
      Nat.div_lt_of_lt_mul (by unfold off at h₂; omega)⟩) ((t - (D.n + 1)) % D.L)
  else if h₃ : t - D.off D.K < D.n then ug (.mx (.inl (Fin.succ ⟨t - D.off D.K, h₃⟩)))
  else ug .skip

/-- The program of the round. -/
def prog (g : J → (ℕ → F2) → Bool) : List (GInstr D.Reg) :=
  List.ofFn fun t : Fin D.len => D.instrAt g t

/-- The round uses Clifford instructions only. -/
theorem instrAt_isCliff (g : J → (ℕ → F2) → Bool) (t : ℕ) : (D.instrAt g t).instr.IsCliff := by
  unfold instrAt blockInstr gadgetInstr
  split_ifs <;> trivial

/-- The steps of the reset of the register. -/
theorem instrAt_of_lt (g : J → (ℕ → F2) → Bool) {t : ℕ} (h : t < D.n + 1) :
    D.instrAt g t = ug (.prep (.inl ⟨t, h⟩) .plus) := by
  rw [instrAt, dite_eq_left h]

/-- The steps of the block of the `k`-th input. -/
theorem instrAt_off (g : J → (ℕ → F2) → Bool) (k : Fin D.K) {t : ℕ} (ht : t < D.L) :
    D.instrAt g (D.off k + t) = D.blockInstr g (D.e k) t := by
  have hk : D.L * (k + 1) ≤ D.L * D.K := Nat.mul_le_mul_left _ k.isLt
  have hL : 0 < D.L := by unfold L; omega
  have h1 : (D.off k + t - (D.n + 1)) / D.L = k := by
    rw [show D.off k + t - (D.n + 1) = D.L * k + t by unfold off; omega, Nat.mul_add_div hL,
      Nat.div_eq_of_lt ht, add_zero]
  have h2 : (D.off k + t - (D.n + 1)) % D.L = t := by
    rw [show D.off k + t - (D.n + 1) = D.L * k + t by unfold off; omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  rw [instrAt, dite_eq_right (by unfold off; omega),
    dite_eq_left (by unfold off; rw [mul_add] at hk; omega)]
  simp only [h1, h2]

/-- The steps of the CNOT gadgets in a block. -/
theorem blockInstr_gadget (g : J → (ℕ → F2) → Bool) (j : J) (i : Fin (D.n + 1)) {q : ℕ}
    (hq : q < 4) : D.blockInstr g j (4 * i + q) =
      ⟨fun r => D.ex g r j i, D.gadgetInstr j i q⟩ := by
  have h1 : (4 * (i : ℕ) + q) / 4 = i := by omega
  have h2 : (4 * (i : ℕ) + q) % 4 = q := by omega
  rw [blockInstr, dite_eq_left (by rw [h1]; exact i.isLt)]
  simp only [h1, h2]

/-- The last step of a block. -/
theorem blockInstr_last (g : J → (ℕ → F2) → Bool) (j : J) :
    D.blockInstr g j (4 * (D.n + 1)) = ⟨g j, .mz (.inr (some j))⟩ := by
  rw [blockInstr, dite_eq_right (by omega)]

/-- The steps of the `X` measurements. -/
theorem instrAt_x (g : J → (ℕ → F2) → Bool) (i : Fin D.n) :
    D.instrAt g (D.off D.K + i) = ug (.mx (.inl i.succ)) := by
  rw [instrAt, dite_eq_right (by unfold off; omega), dite_eq_right (by omega),
    dite_eq_left (by simp)]
  simp

/-- The guards of the round read only earlier records when the guard of the `k`-th input reads
only the records before its block. -/
theorem instrAt_guard_congr {g : J → (ℕ → F2) → Bool}
    (hg : ∀ (k : Fin D.K) (r r' : ℕ → F2), (∀ s < D.off k, r s = r' s) →
      g (D.e k) r = g (D.e k) r') (t : ℕ) {r r' : ℕ → F2} (h : ∀ s < t, r s = r' s) :
    (D.instrAt g t).guard r = (D.instrAt g t).guard r' := by
  unfold instrAt
  split_ifs with h₁ h₂
  · rfl
  · unfold blockInstr
    split_ifs
    · simp only [ex]
      rw [hg _ r r' fun s hs => h s (by
        have := Nat.mul_div_le (t - (D.n + 1)) D.L
        simp only [off] at hs; omega)]
    · simp only
      rw [hg _ r r' fun s hs => h s (by
        have := Nat.mul_div_le (t - (D.n + 1)) D.L
        simp only [off] at hs; omega)]
  · rfl
  · rfl

variable [Fintype J] [DecidableEq J]

/-- The operator of the step `t` of the round on the records `r`. -/
noncomputable def op (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (t : ℕ) :
    Matrix (D.Reg → F2) (D.Reg → F2) ℂ :=
  gk (D.instrAt g t) r (r t)

/-- **The run of the round step by step.** -/
theorem progProd_mulVec {g : J → (ℕ → F2) → Bool}
    (hg : ∀ (k : Fin D.K) (r r' : ℕ → F2), (∀ s < D.off k, r s = r' s) →
      g (D.e k) r = g (D.e k) r') (l : Fin (D.prog g).length → F2) (φ : (D.Reg → F2) → ℂ) :
    progProd (D.prog g) l *ᵥ φ = stv (D.op g (LogicalCompile.ext l)) φ D.len := by
  have hA : ∀ t, progOp (D.prog g) t l = D.op g (LogicalCompile.ext l) t := fun t => by
    have hget : (D.prog g).get t = D.instrAt g t := by
      rw [List.get_eq_getElem]
      simp only [prog, List.getElem_ofFn]
    have hpast : (D.instrAt g t).guard (pastRec t l) =
        (D.instrAt g t).guard (LogicalCompile.ext l) :=
      D.instrAt_guard_congr hg t fun s hs => by
        simp [pastRec, LogicalCompile.ext, hs, hs.trans t.isLt]
    simp only [progOp, op, gk, hget, hpast, LogicalCompile.ext, t.isLt, ↓reduceDIte]
  rw [show progProd (D.prog g) l = runProd _ (fun t l => progOp (D.prog g) t l) l from rfl,
    runProd_mulVec_eq φ l _ _ _ hA]
  exact congrArg (stv _ φ) List.length_ofFn

/-- The inputs of the round. -/
def inp : J ↪ D.Reg := ⟨fun j => .inr (some j), fun _ _ h => by simpa using h⟩

/-- The states of the qubits `none` (the ancilla, in `|0⟩`) and `some j` (the input `w j`)
before the round. -/
noncomputable def v0 (w : J → F2 → ℂ) : Option J → F2 → ℂ := fun p => p.elim (Pi.single 0 1) w

/-- The input state of the round as a conditional product state. -/
theorem inState_eq (w : J → F2 → ℂ) :
    inState D.inp w = condState (fun m => 1 * if ∀ i : Fin (D.n + 1), 0 ≤ (i : ℕ) → m i = 0
      then 1 else 0) (v0 w) 0 := by
  funext u
  have key : (∀ a : D.Reg, (∀ j, D.inp j ≠ a) → u a = 0) ↔
      (∀ i : Fin (D.n + 1), 0 ≤ (i : ℕ) → u (.inl i) = 0) ∧ u (.inr none) = 0 := by
    constructor
    · intro h
      exact ⟨fun i _ => h _ fun j => Sum.inr_ne_inl, h _ fun j hj => Option.some_ne_none j
        (Sum.inr_injective (show (Sum.inr (some j) : D.Reg) = Sum.inr none from hj))⟩
    · rintro ⟨h1, h2⟩ a ha
      rcases a with i | _ | j
      · exact h1 i (Nat.zero_le _)
      · exact h2
      · exact absurd rfl (ha j)
  simp only [inState, condState]
  simp only [key]
  simp only [Fintype.prod_option, v0, Option.elim_none, Option.elim_some, Pi.zero_apply, add_zero,
    Pi.single_apply]
  change (∏ j, w j (u (.inr (some j)))) * _ = _
  by_cases h1 : ∀ i : Fin (D.n + 1), 0 ≤ (i : ℕ) → u (.inl i) = 0 <;>
    by_cases h2 : u (.inr none) = 0 <;> simp [h1, h2]

/-- **The reset of the register**: after the first `k` steps the register qubits from `k` on
are in `|0⟩`, the others in `|+⟩`. -/
theorem stv_prep (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) :
    ∀ k ≤ D.n + 1, ∃ κ : ℂ, stv (D.op g r) (inState D.inp w) k =
      condState (fun m => κ * if ∀ i : Fin (D.n + 1), k ≤ (i : ℕ) → m i = 0 then 1 else 0)
        (v0 w) 0
  | 0, _ => ⟨1, D.inState_eq w⟩
  | k + 1, hk => by
    obtain ⟨κ, hκ⟩ := stv_prep g r w k (by omega)
    have hk' : k < D.n + 1 := by omega
    refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * κ * if r k = 0 then 1 else 0, ?_⟩
    change D.op g r k *ᵥ stv (D.op g r) (inState D.inp w) k = _
    rw [hκ, op, D.instrAt_of_lt g hk', gk_ug]
    change resetOp _ _ _ *ᵥ _ = _
    rw [resetOp_inl_condState]
    congr 1
    funext m
    have key : (∀ i : Fin (D.n + 1), k ≤ (i : ℕ) → Function.update m ⟨k, hk'⟩ (r k) i = 0) ↔
        r k = 0 ∧ ∀ i : Fin (D.n + 1), k + 1 ≤ (i : ℕ) → m i = 0 := by
      constructor
      · intro h
        refine ⟨by simpa using h ⟨k, hk'⟩ le_rfl, fun i hi => ?_⟩
        have hne : i ≠ ⟨k, hk'⟩ := fun h' => by rw [h'] at hi; simp at hi
        simpa [Function.update_of_ne hne] using h i (by omega)
      · rintro ⟨h0, h⟩ i hi
        by_cases hik : i = ⟨k, hk'⟩
        · subst hik; simp [h0]
        · rw [Function.update_of_ne hik]
          exact h i (by have : (i : ℕ) ≠ k := fun h' => hik (Fin.ext h'); omega)
    simp only [PrepState.vec, GateTeleportation.ketPlus, key]
    by_cases h1 : r k = 0 <;>
      by_cases h2 : ∀ i : Fin (D.n + 1), k + 1 ≤ (i : ℕ) → m i = 0 <;> simp [h1]

/-- The bit recorded by the measurement `q` of the gadget `i` in the block of the `k`-th
input. -/
def bit (r : ℕ → F2) (k i q : ℕ) : F2 := r (D.off k + (4 * i + q))

/-- The `Z` frame bits on the register from the block of the `k`-th input. -/
def zetaB (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (k : Fin D.K) : Fin (D.n + 1) → F2 :=
  fun i => if D.ex g r (D.e k) i then D.bit r k i 2 else 0

/-- The correction bit of the input `j`: its `Z` outcome plus the `X` frame bits of its
gadgets. -/
def delta (j : J) (r : ℕ → F2) : F2 :=
  r (D.off (D.e.symm j) + 4 * (D.n + 1)) + ∑ i : Fin (D.n + 1),
    if codeCoef (D.pos j).val i = 1 then D.bit r (D.e.symm j) i 1 + D.bit r (D.e.symm j) i 3
    else 0

omit [Fintype J] [DecidableEq J] in
/-- The correction bit of the input `j` depends only on the outcomes before the block of the
next input. -/
theorem delta_congr (j : J) {r r' : ℕ → F2}
    (h : ∀ s < D.off (D.e.symm j + 1), r s = r' s) : D.delta j r = D.delta j r' := by
  have hL : D.off (D.e.symm j + 1) = D.off (D.e.symm j) + (4 * (D.n + 1) + 1) := by
    simp only [off, L]
    ring
  simp only [delta, bit]
  congr 1
  · exact h _ (by omega)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    rw [h _ (by omega), h _ (by omega)]

/-- The factor of the `k`-th input in the amplitude of the register. -/
noncomputable def tB (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) (k : Fin D.K)
    (m : Fin (D.n + 1) → F2) : ℂ :=
  if g (D.e k) r then w (D.e k) (D.delta (D.e k) r + codeCoef (D.pos (D.e k)).val ⬝ᵥ m) else 1

/-- The steps of the CNOT gadgets in the block of the `k`-th input. -/
theorem op_gadget (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (k : Fin D.K) (i : Fin (D.n + 1))
    {q : ℕ} (hq : q < 4) : D.op g r (D.off k + (4 * i + q)) =
      gk ⟨fun r => D.ex g r (D.e k) i, D.gadgetInstr (D.e k) i q⟩ r (D.bit r k i q) := by
  rw [op, D.instrAt_off g k (by unfold L; omega), D.blockInstr_gadget g _ i hq]
  rfl

/-- **The CNOT gadgets of a block**: after the first `i` gadgets of the block of the `k`-th
input, the amplitude carries the signs of the `Z` frame bits and the input is shifted by the
register bits of the gadgets run and their `X` frame bits. -/
theorem stv_gadgets (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (k : Fin D.K)
    (F : (Fin (D.n + 1) → F2) → ℂ) (v : Option J → F2 → ℂ) :
    ∀ i ≤ D.n + 1, ∃ (κ : ℂ) (v' : Option J → F2 → ℂ), (∀ j, v' (some j) = v (some j)) ∧
      stv (fun t => D.op g r (D.off k + t)) (condState F v 0) (4 * i) =
        κ • condState (fun m => F2.sign ℂ (∑ i' : Fin (D.n + 1), if (i' : ℕ) < i then
            (if D.ex g r (D.e k) i' then D.bit r k i' 2 * m i' else 0) else 0) * F m) v'
          (Function.update 0 (some (D.e k)) fun m => ∑ i' : Fin (D.n + 1), if (i' : ℕ) < i then
            (if D.ex g r (D.e k) i' then m i' + (D.bit r k i' 1 + D.bit r k i' 3) else 0)
            else 0)
  | 0, _ => ⟨1, v, fun _ => rfl, by
      simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, F2.sign_zero,
        one_mul, one_smul]
      rw [show Function.update (0 : Option J → (Fin (D.n + 1) → F2) → F2) (some (D.e k))
        (fun _ => 0) = 0 from Function.update_eq_self_iff.2 rfl]
      rfl⟩
  | i + 1, hi => by
    obtain ⟨κ, v', hv', hst⟩ := stv_gadgets g r k F v i (by omega)
    have hi' : i < D.n + 1 := by omega
    have hB := fun q (hq : q < 4) => D.op_gadget g r k ⟨i, hi'⟩ hq
    have hstep : stv (fun t => D.op g r (D.off k + t)) (condState F v 0) (4 * (i + 1)) =
        D.op g r (D.off k + (4 * i + 3)) *ᵥ (D.op g r (D.off k + (4 * i + 2)) *ᵥ
          (D.op g r (D.off k + (4 * i + 1)) *ᵥ (D.op g r (D.off k + (4 * i + 0)) *ᵥ
            stv (fun t => D.op g r (D.off k + t)) (condState F v 0) (4 * i)))) := by
      rw [show 4 * (i + 1) = 4 * i + 4 by ring, stv_add]
      rfl
    rw [hstep, hst, hB 0 (by omega), hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
    simp only [mulVec_smul, sum_lt_succ _ hi']
    by_cases hex : D.ex g r (D.e k) ⟨i, hi'⟩ = true
    · refine ⟨κ * (v' none (D.bit r k i 0) * (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        F2.sign ℂ (D.bit r k i 2 * (D.bit r k i 1 + D.bit r k i 3)))),
        Function.update v' none (Pi.single (D.bit r k i 3) 1),
        fun j => by rw [Function.update_of_ne (Option.some_ne_none j), hv' j], ?_⟩
      simp only [gk, hex, ↓reduceIte, gadgetInstr, show (1 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      rw [gadget_condState _ (Option.some_ne_none (D.e k)).symm _ _ _ _ _ _ _
        (by simp), smul_smul, Function.update_idem, Function.update_self]
      congr 2
      · funext m
        rw [F2.sign_add]
        ring
      · congr 1
        funext m
        ring
    · simp only [gk, hex, Bool.false_eq_true, ↓reduceIte, skip_kraus_mulVec, smul_smul, add_zero]
      exact ⟨_, v', hv', rfl⟩

/-- **The block of an input**: its CNOT gadgets and its `Z` measurement multiply the amplitude
by the signs of the `Z` frame bits and by the input state read at the correction bit plus the
codeword bit at its position. -/
theorem stv_block (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) (k : Fin D.K)
    (F : (Fin (D.n + 1) → F2) → ℂ) (v : Option J → F2 → ℂ) (hv : v (some (D.e k)) = w (D.e k)) :
    ∃ (κ : ℂ) (v' : Option J → F2 → ℂ), (∀ j, j ≠ D.e k → v' (some j) = v (some j)) ∧
      stv (fun t => D.op g r (D.off k + t)) (condState F v 0) D.L =
        κ • condState (fun m => F2.sign ℂ (D.zetaB g r k ⬝ᵥ m) * F m * D.tB g r w k m) v' 0 := by
  obtain ⟨κ, v', hv', hst⟩ := D.stv_gadgets g r k F v (D.n + 1) le_rfl
  have hB : D.op g r (D.off k + 4 * (D.n + 1)) = gk ⟨g (D.e k), .mz (.inr (some (D.e k)))⟩ r
      (r (D.off k + 4 * (D.n + 1))) := by
    rw [op, D.instrAt_off g k (by unfold L; omega), D.blockInstr_last]
  have hZ : ∀ m : Fin (D.n + 1) → F2, (∑ i' : Fin (D.n + 1), if (i' : ℕ) < D.n + 1 then
      (if D.ex g r (D.e k) i' then D.bit r k i' 2 * m i' else 0) else 0) =
      D.zetaB g r k ⬝ᵥ m := fun m => by
    simp only [dotProduct, zetaB, Fin.is_lt, ↓reduceIte, ite_mul, zero_mul]
  have hstep : stv (fun t => D.op g r (D.off k + t)) (condState F v 0) D.L =
      D.op g r (D.off k + 4 * (D.n + 1)) *ᵥ
        stv (fun t => D.op g r (D.off k + t)) (condState F v 0) (4 * (D.n + 1)) := rfl
  rw [hstep, hst, hB, mulVec_smul]
  simp only [hZ]
  by_cases hgj : g (D.e k) r = true
  · refine ⟨κ, Function.update v' (some (D.e k)) (Pi.single (r (D.off k + 4 * (D.n + 1))) 1),
      fun j hj => by rw [Function.update_of_ne (by simpa using hj), hv'], ?_⟩
    simp only [gk, hgj, ↓reduceIte]
    change κ • (zProj (Pi.single (Sum.inr (some (D.e k))) 1) _ *ᵥ _) = _
    rw [zProj_inr_condState, Function.update_idem, Function.update_self,
      show Function.update (0 : Option J → (Fin (D.n + 1) → F2) → F2) (some (D.e k)) 0 = 0
        from Function.update_eq_self_iff.2 rfl]
    congr 2
    funext m
    have hex : ∀ i', D.ex g r (D.e k) i' = decide (codeCoef (D.pos (D.e k)).val i' = 1) :=
      fun i' => by simp [ex, hgj]
    simp only [tB, hgj, ↓reduceIte, hv', hv, Fin.is_lt, hex, decide_eq_true_eq, delta,
      Equiv.symm_apply_apply]
    rw [sum_ite_eq_one (codeCoef (D.pos (D.e k)).val) m, add_assoc]
  · refine ⟨κ * if r (D.off k + 4 * (D.n + 1)) = 0 then 1 else 0, v', fun j _ => hv' j, ?_⟩
    have hex : ∀ i', D.ex g r (D.e k) i' = false := fun i' => by simp [ex, hgj]
    simp only [gk, hgj, Bool.false_eq_true, ↓reduceIte, skip_kraus_mulVec, smul_smul, hex,
      ite_self, Finset.sum_const_zero]
    rw [show Function.update (0 : Option J → (Fin (D.n + 1) → F2) → F2) (some (D.e k))
      (fun _ => 0) = 0 from Function.update_eq_self_iff.2 rfl]
    congr 2
    funext m
    simp [tB, hgj]

/-- **The blocks of the inputs**: after the first `k` blocks the amplitude carries the signs of
their `Z` frame bits and their factors, the inputs not yet teleported untouched. -/
theorem stv_blocks (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) :
    ∀ k ≤ D.K, ∃ (κ : ℂ) (v : Option J → F2 → ℂ),
      (∀ k' : Fin D.K, k ≤ (k' : ℕ) → v (some (D.e k')) = w (D.e k')) ∧
      stv (D.op g r) (inState D.inp w) (D.off k) = κ • condState (fun m =>
        F2.sign ℂ ((∑ k' : Fin D.K, if (k' : ℕ) < k then D.zetaB g r k' else 0) ⬝ᵥ m) *
          ∏ k' : Fin D.K, if (k' : ℕ) < k then D.tB g r w k' m else 1) v 0
  | 0, _ => by
    obtain ⟨κ, hκ⟩ := D.stv_prep g r w (D.n + 1) le_rfl
    refine ⟨κ, v0 w, fun k' _ => rfl, ?_⟩
    rw [show D.off 0 = D.n + 1 by simp [off], hκ, smul_condState]
    congr 1
    funext m
    have h : ∀ i : Fin (D.n + 1), ¬ D.n + 1 ≤ (i : ℕ) := fun i => by omega
    simp [h]
  | k + 1, hk => by
    obtain ⟨κ, v, hv, hst⟩ := stv_blocks g r w k (by omega)
    have hk' : k < D.K := by omega
    obtain ⟨κ', v', hv', hblk⟩ := D.stv_block g r w ⟨k, hk'⟩ _ v (hv ⟨k, hk'⟩ le_rfl)
    refine ⟨κ * κ', v', fun k' hk'' => ?_, ?_⟩
    · rw [hv' _ fun h => by have := congrArg Fin.val (D.e.injective h); simp at this; omega,
        hv k' (by omega)]
    · rw [show D.off (k + 1) = D.off k + D.L by simp only [off]; ring, stv_add, hst, stv_smul,
        hblk, smul_smul]
      congr 2
      funext m
      rw [sum_lt_succ _ hk', prod_lt_succ _ hk', add_dotProduct, F2.sign_add]
      ring

/-- **The `X` measurements of the register**: after the first `i` of them, the Fourier
components of the amplitude with characters `t` agreeing with the outcomes on the first `i`
coordinates survive. -/
theorem stv_x (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (F : (Fin (D.n + 1) → F2) → ℂ)
    (v : Option J → F2 → ℂ) : ∀ i ≤ D.n,
    stv (fun t => D.op g r (D.off D.K + t)) (condState F v 0) i =
      condState (∑ t : Fin D.n → F2, (if ∀ i' : Fin D.n, (i' : ℕ) < i →
        t i' = r (D.off D.K + i') then (1 : ℂ) else 0) • chi t (fcoef t F)) v 0
  | 0, _ => by
    simp only [stv, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte, one_smul,
      sum_chi_fcoef]
  | i + 1, hi => by
    have hi' : i < D.n := by omega
    change D.op g r (D.off D.K + i) *ᵥ stv _ _ i = _
    rw [stv_x g r F v i (by omega), op,
      show D.instrAt g (D.off D.K + i) = _ from D.instrAt_x g ⟨i, hi'⟩, gk_ug]
    change xProj _ _ *ᵥ _ = _
    rw [xProj_inl_condState, mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mulVec_smul, xProj_chi, smul_smul]
    congr 1
    have key : (∀ i' : Fin D.n, (i' : ℕ) < i + 1 → t i' = r (D.off D.K + i')) ↔
        t ⟨i, hi'⟩ = r (D.off D.K + i) ∧
          ∀ i' : Fin D.n, (i' : ℕ) < i → t i' = r (D.off D.K + i') := by
      constructor
      · intro h
        exact ⟨h ⟨i, hi'⟩ (by simp), fun i' hi'' => h i' (by omega)⟩
      · rintro ⟨h1, h2⟩ i' hi''
        by_cases hii : (i' : ℕ) = i
        · have : i' = ⟨i, hi'⟩ := Fin.ext hii
          subst this
          exact h1
        · exact h2 i' (by omega)
    simp only [key, ite_and]
    split_ifs <;> simp

/-- The amplitude of the register after the blocks of the inputs. -/
noncomputable def FT (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) :
    (Fin (D.n + 1) → F2) → ℂ :=
  fun m => F2.sign ℂ ((∑ k, D.zetaB g r k) ⬝ᵥ m) * ∏ k, D.tB g r w k m

/-- The outcomes of the `X` measurements of the register. -/
def sX (r : ℕ → F2) : Fin D.n → F2 := fun i => r (D.off D.K + i)

/-- **The output of the round**: the register in `chi s (fcoef s F_T)` for the outcomes `s` of
its `X` measurements, the ancilla and the inputs in states that do not matter. -/
theorem progProd_mulVec_inState {g : J → (ℕ → F2) → Bool}
    (hg : ∀ (k : Fin D.K) (r r' : ℕ → F2), (∀ s < D.off k, r s = r' s) →
      g (D.e k) r = g (D.e k) r') (l : Fin (D.prog g).length → F2) (w : J → F2 → ℂ) :
    ∃ (κ : ℂ) (v : Option J → F2 → ℂ), progProd (D.prog g) l *ᵥ inState D.inp w =
      κ • condState (chi (D.sX (LogicalCompile.ext l))
        (fcoef (D.sX (LogicalCompile.ext l)) (D.FT g (LogicalCompile.ext l) w))) v 0 := by
  obtain ⟨κ, v, -, hst⟩ := D.stv_blocks g (LogicalCompile.ext l) w D.K le_rfl
  refine ⟨κ, v, ?_⟩
  rw [D.progProd_mulVec hg, len, stv_add, hst, stv_smul, D.stv_x _ _ _ _ D.n le_rfl]
  congr 2
  rw [Finset.sum_eq_single (D.sX (LogicalCompile.ext l))]
  · simp only [sX, Fin.is_lt, implies_true, ↓reduceIte, one_smul]
    rfl
  · intro t _ ht
    have : ¬ ∀ i' : Fin D.n, t i' = LogicalCompile.ext l (D.off D.K + i') :=
      fun h => ht (funext h)
    simp [this]
  · simp

/-- The factor of the position `x` in the amplitude of the register: the product of the factors
of the inputs teleported into `x`, read at the bit `y` of the codeword. -/
noncomputable def posFactor (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ)
    (x : {x : Fin D.n → F2 // x ≠ 0}) (y : F2) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j => D.pos j = x), if g j r then w j (D.delta j r + y) else 1

omit [DecidableEq J] in
/-- The amplitude of the register in the coordinates `(c, a)`, grouped by positions. -/
theorem FT_vecCons (g : J → (ℕ → F2) → Bool) (r : ℕ → F2) (w : J → F2 → ℂ) (c : F2)
    (a : Fin D.n → F2) : D.FT g r w (vecCons c a) =
      F2.sign ℂ (vecHead (∑ k, D.zetaB g r k) * c + vecTail (∑ k, D.zetaB g r k) ⬝ᵥ a) *
        ∏ x, D.posFactor g r w x (c + x.val ⬝ᵥ a) := by
  simp only [FT, dotProduct_cons]
  congr 1
  have hT : ∏ k, D.tB g r w k (vecCons c a) = ∏ j, (if g j r then
      w j (D.delta j r + codeCoef (D.pos j).val ⬝ᵥ vecCons c a) else 1) :=
    Equiv.prod_comp D.e (fun j => if g j r then
      w j (D.delta j r + codeCoef (D.pos j).val ⬝ᵥ vecCons c a) else 1)
  rw [hT, ← Finset.prod_fiberwise Finset.univ D.pos]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]
  simp [codeCoef]

omit [DecidableEq J] in
/-- **A distillation round from its layout**: the program of `RoundLayout`, accepted when the
`X` checks vanish after the frame, is a logical round as soon as the factor of every position
whose inputs are good is a multiple of `R_{-θ}` after its correction `h`, with `θ 2ⁿ = 2π` and
the output target a multiple of `R_θ`. -/
theorem nonempty_logicalRound {vin : J → F2 → ℂ} {vout : F2 → ℂ} (g : J → (ℕ → F2) → Bool)
    (hg : ∀ (k : Fin D.K) (r r' : ℕ → F2), (∀ s < D.off k, r s = r' s) →
      g (D.e k) r = g (D.e k) r')
    {θ : ℝ} (hθ : θ * 2 ^ D.n = 2 * Real.pi) (κ₀ : ℂ)
    (hvout : ∀ y, MagicRealize.rf θ y = κ₀ * vout y)
    (h : {x : Fin D.n → F2 // x ≠ 0} → (ℕ → F2) → F2)
    (hgood : ∀ x r (w : J → F2 → ℂ), (∀ j, D.pos j = x → ∃ c : ℂ, w j = c • vin j) →
      ∃ c : ℂ, ∀ y, F2.sign ℂ (h x r * y) * D.posFactor g r w x y = c * MagicRealize.rf (-θ) y) :
    Nonempty (LogicalRound J vin vout) := by
  classical
  refine ⟨{
      A := D.Reg
      prog := D.prog g
      cliff := fun t => ?_
      inp := D.inp
      out := .inl 0
      out_ne := fun j => by simp [inp]
      accept := fun l => decide (D.sX (LogicalCompile.ext l) +
        vecTail (∑ k, D.zetaB g (LogicalCompile.ext l) k) +
          ∑ x, h x (LogicalCompile.ext l) • x.val = 0)
      frame := fun l => (0, vecHead (∑ k, D.zetaB g (LogicalCompile.ext l) k) +
        ∑ x, h x (LogicalCompile.ext l))
      good := fun l w hacc hbad => ?_
      reject := fun l w hrej hall => ?_ }⟩
  · have hget : (D.prog g).get t = D.instrAt g t := by
      rw [List.get_eq_getElem]
      simp only [prog, List.getElem_ofFn]
    rw [hget]
    exact D.instrAt_isCliff g _
  · obtain ⟨κ, v, hst⟩ := D.progProd_mulVec_inState hg l w
    simp only [decide_eq_true_eq] at hacc
    set r := LogicalCompile.ext l
    set E := (Finset.univ.filter fun j => ¬ ∃ c : ℂ, w j = c • vin j).image D.pos
    have hE : E.card ≤ 2 := Finset.card_image_le.trans hbad
    have hD : ∀ x ∉ E, ∃ c : ℂ, ∀ y, F2.sign ℂ (h x r * y) * D.posFactor g r w x y =
        c * MagicRealize.rf (-θ) y := fun x hx => hgood x r w fun j hj => by
      by_contra hb
      exact hx (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, hj⟩)
    obtain ⟨μ, hμ⟩ := exists_eq_mul_rf hθ E hE (fun x => D.posFactor g r w x) (fun x => h x r)
      hD _ _ _ hacc
    have hc : ∀ c, F2.sign ℂ ((vecHead (∑ k, D.zetaB g r k) + ∑ x, h x r) * c) *
        fcoef (D.sX r) (D.FT g r w) c = (2 ^ D.n : ℂ)⁻¹ * μ * κ₀ * vout c := fun c => by
      rw [mul_assoc _ κ₀, ← hvout, mul_assoc, ← hμ c, fcoef]
      simp only [FT_vecCons]
      ring
    refine ⟨fun u => κ * ((2 ^ D.n : ℂ)⁻¹ * μ * κ₀) *
      F2.sign ℂ (D.sX r ⬝ᵥ vecTail (fun i => u (.inl i))) * ∏ p, v p (u (.inr p)), fun u => ?_⟩
    have htail : vecTail (fun i => Function.update u (.inl 0) 0 (.inl i)) =
        vecTail (fun i => u (.inl i)) := by
      funext i
      simp [vecTail, Fin.succ_ne_zero]
    have hhead : vecHead (fun i => u (.inl i)) = u (.inl 0) := rfl
    rw [hst]
    simp only [htail]
    simp only [pauliAt_mulVec, Pi.single_zero, add_zero, Pi.smul_apply, smul_eq_mul, condState,
      chi, Pi.zero_apply, Function.update_apply, reduceCtorEq, ↓reduceIte, hhead]
    linear_combination (κ * F2.sign ℂ (D.sX r ⬝ᵥ vecTail (fun i => u (.inl i))) *
      ∏ p, v p (u (.inr p))) * hc (u (.inl 0))
  · obtain ⟨κ, v, hst⟩ := D.progProd_mulVec_inState hg l w
    simp only [decide_eq_false_iff_not] at hrej
    have hzero : fcoef (D.sX (LogicalCompile.ext l)) (D.FT g (LogicalCompile.ext l) w) = 0 :=
      funext fun c => by
        simp only [fcoef, FT_vecCons, Pi.zero_apply]
        rw [sum_sgn_mul_prod_eq_zero hθ _ (fun x => h x (LogicalCompile.ext l))
          (fun x => hgood x _ w fun j _ => hall j) _ _ _ hrej c, mul_zero]
    rw [hst]
    funext u
    simp [hzero, condState, chi]

end RoundLayout

end SurfaceComputation
