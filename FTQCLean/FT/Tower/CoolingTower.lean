/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.HoistedPreparations

/-!
# Cooling instead of preparing: no preparation at all

Gottesman's Section 15.4.3 (p. 294) on amplitude damping without fresh ancillas: "The amplitude
damping channel drives qubits towards the `|0⟩` state. But this is a cooling process! Given
enough time, qubits will relax to an entropy-free state. This means that even though our control
is only unitary, we can subvert the noise process to provide fresh ancillas. ... For a weak
enough amplitude damping channel, a threshold theorem is once again possible", and (p. 295) "If
the fixed point is sufficiently close to pure, the entropy in a qubit at the fixed point just acts
like a small preparation error rate `p_P`". `FTQCLean.FT.Assumptions.WaitingAncillas` proves the
waiting in diamond norm on abstract circuits, and `FTQCLean.FT.Tower.WaitingResets` the threshold
for the classical repetition-code tower; `FTQCLean.FT.Tower.TwirledNoise` treats twirled
amplitude damping of the gates of the quantum towers. This file proves a threshold for the
quantum towers with **no preparation at all**: every qubit is present from the start, the stored
qubits in hot diagonal states, cooled by untwirled (generalized) amplitude damping.

**The circuit** (`HCool.bodyC`). The circuit `B` with its preparations replaced by the first use
of a stored qubit (the body of `Hoist.hoist B`, `FTQCLean.FT.Tower.HoistedPreparations`): a wait
for `|0⟩`, a Hadamard gate for `|+⟩`. It prepares nothing (`HCool.isPrep_bodyC`); its qubits are
those of `B` and one stored qubit per label.

**The input.** On `ρ ⊗ |b⟩⟨b|` (`HCool.inB`), `bodyC B` has the record distribution of `B` on `ρ`
with the bit flips `b` moved to the preparations (`HCool.recDistI_bodyC`, from the Heisenberg
simulation `Hoist.sback_relab` and the matrix elements `HCool.pmatO_rel`). The cooled input
`HCool.coolIn ρ e` is the product state `ρ ⊗ ⊗_l diag(1 - e l, e l)` (`HCool.coolIn_apply`); by
linearity it is a mixture of independent bit flips of probabilities `e l`, i.e. independent
preparation faults (`HCool.recDistI_bodyC_coolIn`).

**Cooling.** `k` steps of generalized amplitude damping `γ` towards ground population `η` take a
diagonal qubit of ground population `η₀` to the diagonal qubit of ground population
`η + (1 - γ) ^ k (η₀ - η)` (`HCool.gad_pow_thermal`, no twirling), so stored qubits starting in any
diagonal (hot) states and left to cool are the cooled input with excited populations
`HCool.coolPop γ η k (η₀ l) ≤ (1 - η) + (1 - γ) ^ k` (`HCool.coolIn_gad`, `HCool.coolPop_le`).

## Main statements

* `HCool.towerS_cool_statDist_le`: the level-`l` Clifford tower without preparations, its stored
  qubits in diagonal states of excited populations `e x ≤ q`, under any adversarial local
  stochastic Pauli noise of rate `p`, is within `T p_th ((p + q) / p_th) ^ (2 ^ l)` of the ideal
  distribution if `p + q ≤ p_th = 1 / 327645`.
* `HCool.towerS_gad_cool_statDist_le`, `HCool.towerS_ad_cool_threshold` (**a threshold for
  amplitude damping without fresh ancillas**): with cooling by generalized amplitude damping the
  rate is `p + (1 - η) + (1 - γ) ^ k`; for amplitude damping (`η = 1`, `γ > 0`) and `p < p_th`
  there is a cooling time `k` after which all high levels reach any accuracy, whatever the hot
  diagonal states the stored qubits start in. Non-vacuity: `HCool.phaseMinus_cool`.
* `HCool.magic_cool_statDist_le`, `HCool.magic_gad_cool_statDist_le`: the same for the
  Clifford + `T` tower with encoded magic states; non-vacuity `HCool.tInj_ad_cool_statDist_le`,
  the `T` gate by injection with amplitude-damping cooling.

## Restrictions

* The stored qubits start in diagonal states (hot thermal states, e.g. maximally mixed); initial
  coherences would decay only as `√(1 - γ) ^ k`, a diamond-norm rather than a stochastic error
  (`WaitingAncillas.IsDamping.pow_eq`).
* Untwirled damping is applied to the stored qubits while they cool, before the computation;
  the noise of the locations is local stochastic Pauli noise (twirled amplitude damping of the
  gates is of this kind, `FTQCLean.FT.Tower.TwirledNoise`). Untwirled amplitude damping during
  the gates, and the reuse of used (entangled) ancillas by waiting and algorithmic cooling
  (pp. 294-295), are not formalized on the quantum towers.
* Every preparation uses its own stored qubit (`|L_B|` stored qubits).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294-295; Theorem 14.7.
-/

open Matrix Finset

namespace HCool

open CSSTower HTower STower Hoist

/-! ### The circuit without any preparation -/

section Body

variable {Out : Type}

/-- **The circuit `B` without any preparation** (Gottesman, Section 15.4.3, pp. 294-295). Its
qubits are the wires of `hoist B`: the initial qubits `inl q` and one stored qubit `inr l` for
every label `l`; its program is the body of `hoist B`: the locations of `B` on the current wires
of their qubits, the preparation of `q` at `l` becoming the first use of the stored qubit `inr l`
(a wait for `|0⟩`, a Hadamard gate for `|+⟩`). Nothing is ever prepared: the stored qubits are
whatever the input puts on them. -/
def bodyC (B : STower.Circuit Out) : STower.Circuit Out where
  Q := B.Q ⊕ B.L
  L := B.L
  prog := relab Sum.inl B.prog
  nodup := by rw [map_fst_relab]; exact B.nodup
  complete l := by rw [map_fst_relab]; exact B.complete l
  basis := B.basis
  readout := B.readout
  had l := if prepAt B.prog l then B.basis l else B.had l
  ph l := !prepAt B.prog l && B.ph l
  dg := B.dg

/-- **No preparation at all.** -/
theorem isPrep_bodyC (B : STower.Circuit Out) : ∀ y ∈ (bodyC B).prog, isPrep y.2 = false :=
  fun y hy => isPrep_body B (Sum.inl y.1, y.2) (List.mem_map_of_mem hy)

theorem card_bodyC_Q (B : STower.Circuit Out) :
    Fintype.card (bodyC B).Q = Fintype.card B.Q + Fintype.card B.L :=
  Fintype.card_sum

/-- The bit flips `b` of the stored qubits, as faults of the preparations at the start. -/
def xG {L : Type} (b : L → Bool) : L → Fault := fun l => tau false (b l)

theorem xG_x {L : Type} (b : L → Bool) (l : L) : (xG b l).1.1.1 = b l := rfl

/-- **The Heisenberg evolution of the circuit without preparations** is that of `B`, with the
bit flips `b` of the stored qubits moved to the preparations of `B`. -/
theorem rel_heis_bodyC (B : STower.Circuit Out) (F : B.L → Fault) (b : B.L → Bool)
    (a : B.L → Bool) :
    ∃ cl, Rel Sum.inl cl b (B.heis (hFault B F (xG b)) a)
      ((bodyC B).heis F a : PW (B.Q ⊕ B.L)) := by
  have hR := sback_relab (Q := B.Q) B.basis B.had B.ph B.dg a
    (fun l => if prepAt B.prog l then B.basis l else B.had l)
    (fun l => !prepAt B.prog l && B.ph l) (hFault B F (xG b)) F b B.prog
    Sum.inl (fun _ => false) (some (0, 0, 0)) (some (0, 0, 0)) B.nodup Sum.inl_injective
    (fun l _ ⟨q, hq⟩ => by cases hq) (fun _ h => by cases h) (fun x hx => by
      rw [prepAt_of_mem B.nodup hx]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [h, hFault, xG_x, prepAt_of_mem B.nodup hx]
      · simp [h, hFault, prepAt_of_mem B.nodup hx]) (by
      refine ⟨?_, fun x _ => ⟨rfl, fun h => by cases h⟩⟩
      simp [offs, sgn4])
  exact ⟨_, hR⟩

end Body

/-! ### Inputs diagonal on the stored qubits -/

section Input

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- The isometry from the qubits `Q` to the wires, the stored qubits in `|b⟩`. -/
noncomputable def embB (b : L → Bool) : Matrix (Q ⊕ L → F2) (Q → F2) ℂ :=
  Matrix.of fun x c => if x = Sum.elim c (toF b) then 1 else 0

/-- The input `ρ ⊗ |b⟩⟨b|`. -/
noncomputable def inB (ρ : Matrix (Q → F2) (Q → F2) ℂ) (b : L → Bool) :
    Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ :=
  embB b * ρ * (embB b)ᴴ

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem sumElim_inj {c d : Q → F2} {x : L → F2} :
    (Sum.elim c x : Q ⊕ L → F2) = Sum.elim d x ↔ c = d := by
  constructor
  · intro h
    funext q
    exact congrFun h (.inl q)
  · rintro rfl
    rfl

theorem embB_conj_apply (b : L → Bool) (M : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ)
    (c d : Q → F2) :
    ((embB (Q := Q) b)ᴴ * M * embB b : Matrix (Q → F2) (Q → F2) ℂ) c d =
      M (Sum.elim c (toF b)) (Sum.elim d (toF b)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embB, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.elim d (toF b))]
  · rw [Finset.sum_eq_single (Sum.elim c (toF b))]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · intro y _ hy
    simp [hy]
  · simp

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem sg_sum (f : L → F2) : sg (∑ l, f l) = ∏ l, sg (f l) := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => simp
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.prod_insert hl, sg_add, ih]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem phaseChar_sum' (f : L → ZMod 4) :
    Pauli.phaseChar (∑ l, f l) = ∏ l, Pauli.phaseChar (f l) := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.prod_insert hl, AddChar.map_add_eq_mul, ih]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem phaseChar_offs {cl b : L → Bool} {v : Q ⊕ L → Bool}
    (hv : ∀ l, v (.inr l) = true → cl l = true) :
    Pauli.phaseChar (offs b cl v) = sg (toF (v ∘ Sum.inr) ⬝ᵥ toF b) := by
  rw [offs, phaseChar_sum', dotProduct, sg_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [phaseChar_sgn4]
  congr 1
  simp only [toF_apply, Function.comp_apply, ← bf_and]
  congr 1
  cases h : v (.inr l)
  · simp
  · simp [hv l h, Bool.and_comm]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem toF_sumElim (v : Q ⊕ L → Bool) :
    toF v = Sum.elim (toF (v ∘ Sum.inl)) (toF (v ∘ Sum.inr)) := by
  funext x
  rcases x with q | l <;> rfl

/-- **The matrix elements of a related operator** between `|c, b⟩` and `|d, b⟩` are those of the
operator of `B` between `|c⟩` and `|d⟩`. -/
theorem pmatO_rel {cl b : L → Bool} {W : PW Q} {W' : PW (Q ⊕ L)}
    (hR : Rel Sum.inl cl b W W') (c d : Q → F2) :
    pmatO W' (Sum.elim c (toF b)) (Sum.elim d (toF b)) = pmatO W c d := by
  rcases W with _ | w <;> rcases W' with _ | ⟨k, u, v⟩
  · rfl
  · obtain ⟨l, -, hu⟩ := hR
    have hu' : u (.inr l) = true := hu
    simp only [pmatO, pmat4, Matrix.smul_apply, pmat_apply]
    rw [ite_eq_right, smul_zero]
    · rfl
    intro h
    have h' := congrFun h (.inr l)
    simp [hu'] at h'
  · exact hR.elim
  · obtain ⟨hw, hx⟩ := hR
    subst hw
    have hu : toF u = Sum.elim (toF (u ∘ Sum.inl)) 0 := by
      funext x
      rcases x with q | l
      · rfl
      · have h1 : u (.inr l) = false := (hx (.inr l) fun ⟨q, hq⟩ => by cases hq).1
        simp [h1]
    have hv : ∀ l, v (.inr l) = true → cl l = true := fun l h => by
      obtain ⟨l', hl', hcl⟩ := (hx (.inr l) fun ⟨q, hq⟩ => by cases hq).2 h
      cases hl'
      exact hcl
    simp only [pmatO, pmat4, Matrix.smul_apply, pmat_apply, hu]
    have e : (Sum.elim d (toF b) : Q ⊕ L → F2) + Sum.elim (toF (u ∘ Sum.inl)) 0 =
        Sum.elim (d + toF (u ∘ Sum.inl)) (toF b) := by
      funext x
      rcases x with q | l <;> simp
    simp only [e, sumElim_inj, toF_sumElim v, sumElim_dotProduct_sumElim, sg_add,
      AddChar.map_add_eq_mul, phaseChar_offs hv, smul_eq_mul]
    split_ifs <;> ring

theorem trace_inB_rel {cl b : L → Bool} {W : PW Q} {W' : PW (Q ⊕ L)}
    (hR : Rel Sum.inl cl b W W') (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix.trace (inB ρ b * pmatO W') = Matrix.trace (ρ * pmatO W) := by
  rw [inB, Matrix.mul_assoc (embB b) ρ, Matrix.mul_assoc (embB b), Matrix.trace_mul_comm (embB b),
    Matrix.mul_assoc ρ, Matrix.mul_assoc ρ _ (embB b)]
  congr 2
  ext c d
  rw [embB_conj_apply, pmatO_rel hR]

/-- The probability of the bit pattern `b` of independent bits, `b l = 1` with probability `e l`. -/
noncomputable def wB (e : L → ℝ) (b : L → Bool) : ℝ := ∏ l, if b l then e l else 1 - e l

/-- **The cooled input**: `ρ` on the qubits `Q`, and on each stored qubit `l` independently the
diagonal state with excited population `e l`. -/
noncomputable def coolIn (ρ : Matrix (Q → F2) (Q → F2) ℂ) (e : L → ℝ) :
    Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ :=
  ∑ b, (wB e b : ℂ) • inB ρ b

omit [DecidableEq L] in
theorem inB_apply (ρ : Matrix (Q → F2) (Q → F2) ℂ) (b : L → Bool) (x y : Q ⊕ L → F2) :
    inB ρ b x y = if x ∘ Sum.inr = toF b ∧ y ∘ Sum.inr = toF b then
      ρ (x ∘ Sum.inl) (y ∘ Sum.inl) else 0 := by
  have hx : ∀ (z : Q ⊕ L → F2) (c : Q → F2),
      (z = Sum.elim c (toF b)) ↔ (z ∘ Sum.inr = toF b ∧ c = z ∘ Sum.inl) := by
    intro z c
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, rfl⟩
      funext w
      rcases w with q | l
      · rfl
      · exact congrFun h1 l
  simp only [inB, Matrix.mul_apply, Matrix.conjTranspose_apply, embB, Matrix.of_apply, hx]
  by_cases h : x ∘ Sum.inr = toF b ∧ y ∘ Sum.inr = toF b
  · rw [ite_eq_left h, Finset.sum_eq_single (y ∘ Sum.inl)]
    · rw [Finset.sum_eq_single (x ∘ Sum.inl)]
      · simp [h.1, h.2]
      · intro c _ hc
        simp [hc]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hy : y ∘ Sum.inr = toF b
    · have hx' : ¬ x ∘ Sum.inr = toF b := fun h' => h ⟨h', hy⟩
      rw [Finset.sum_eq_zero fun c _ => by simp [hx'], zero_mul]
    · simp [hy]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem toF_injective' : Function.Injective (toF : (L → Bool) → L → F2) := fun _ _ h =>
  funext fun l => bf_injective (congrFun h l)

/-- **The cooled input is the product state** `ρ ⊗ ⊗_l diag(1 - e l, e l)`: its matrix elements
are those of `ρ` on the qubits `Q` times, on every stored qubit, those of the diagonal state with
excited population `e l` (the thermal state `NonUnital.thermal (1 - e l)` of ground population
`1 - e l`). -/
theorem coolIn_apply (ρ : Matrix (Q → F2) (Q → F2) ℂ) (e : L → ℝ) (x y : Q ⊕ L → F2) :
    coolIn ρ e x y = ρ (x ∘ Sum.inl) (y ∘ Sum.inl) *
      ∏ l, NonUnital.thermal (1 - e l) (x (.inr l)) (y (.inr l)) := by
  simp only [coolIn, Matrix.sum_apply, Matrix.smul_apply, inB_apply, smul_eq_mul]
  have hb : ∀ l, toF (fun l => decide (x (.inr l) = 1)) l = x (.inr l) := by
    intro l
    rcases F2.eq_zero_or_eq_one (x (.inr l)) with h | h <;> simp [h, bf]
  set b₀ : L → Bool := fun l => decide (x (.inr l) = 1)
  have hb₀ : toF b₀ = x ∘ Sum.inr := funext hb
  rw [Finset.sum_eq_single b₀]
  · by_cases hxy : y ∘ Sum.inr = x ∘ Sum.inr
    · rw [ite_eq_left ⟨hb₀.symm, hxy.trans hb₀.symm⟩, mul_comm]
      congr 1
      rw [wB, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      have hy : y (.inr l) = x (.inr l) := congrFun hxy l
      rw [hy]
      rcases F2.eq_zero_or_eq_one (x (.inr l)) with h | h
      · simp [NonUnital.thermal, b₀, h]
      · simp [NonUnital.thermal, b₀, h]
    · rw [ite_eq_right fun h => hxy (h.2.trans h.1.symm), mul_zero]
      obtain ⟨l, hl⟩ : ∃ l, y (.inr l) ≠ x (.inr l) := by
        by_contra hc
        push Not at hc
        exact hxy (funext hc)
      rw [Finset.prod_eq_zero (Finset.mem_univ l), mul_zero]
      simp [NonUnital.thermal, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
  · intro b _ hb
    rw [ite_eq_right, mul_zero]
    rintro ⟨h1, -⟩
    exact hb (toF_injective' (h1.symm.trans hb₀.symm).symm |>.symm)
  · simp

end Input

/-! ### The Born rule of the circuit without preparations -/

section Born

variable {Out : Type}

/-- **The record distribution of the circuit without preparations on `ρ ⊗ |b⟩⟨b|`** is that of
`B` on `ρ` with the bit flips `b` of the stored qubits moved to the preparations of `B`: an `X`
fault after a preparation of `|0⟩`, a `Z` fault after a preparation of `|+⟩`. -/
theorem recDistI_bodyC (B : STower.Circuit Out) (ρ : Matrix (B.Q → F2) (B.Q → F2) ℂ)
    (F : B.L → Fault) (b : B.L → Bool) :
    MTower.recDistI (bodyC B) (inB (L := B.L) ρ b) F = MTower.recDistI B ρ (hFault B F (xG b)) := by
  refine eq_of_fhat_eq fun a => ?_
  have h1 := MTower.fourier_recDistI (bodyC B) (inB (L := B.L) ρ b) F a
  have h2 := MTower.fourier_recDistI B ρ (hFault B F (xG b)) a
  obtain ⟨cl, hR⟩ := rel_heis_bodyC B F b a
  exact h1.trans ((congrArg Complex.re (trace_inB_rel hR ρ)).trans h2.symm)

/-- The record distribution is linear in the input. -/
theorem recDistI_sum (C : STower.Circuit Out) {J : Type} [Fintype J] (w : J → ℝ)
    (ρ : J → Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    MTower.recDistI C (∑ j, (w j : ℂ) • ρ j) F r = ∑ j, w j * MTower.recDistI C (ρ j) F r := by
  unfold MTower.recDistI
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · simp only [Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
  · simp

/-- **The record distribution of the circuit without preparations on the cooled input** is the
average, over independent bit flips `b` of the stored qubits with probabilities `e`, of that of
`B` with the flips moved to the preparations. -/
theorem recDistI_bodyC_coolIn (B : STower.Circuit Out) (ρ : Matrix (B.Q → F2) (B.Q → F2) ℂ)
    (e : B.L → ℝ) (F : B.L → Fault) (r : B.L → Bool) :
    MTower.recDistI (bodyC B) (coolIn (L := B.L) ρ e) F r =
      ∑ b, wB e b * MTower.recDistI B ρ (hFault B F (xG b)) r := by
  refine (recDistI_sum (bodyC B) (wB e) (fun b => inB (L := B.L) ρ b) F r).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [recDistI_bodyC]

theorem bornLawI_vac [DecidableEq Out] (B : STower.Circuit Out) (F : B.L → Fault) :
    MTower.bornLawI B (MTower.vac B.Q) F = B.bornLaw F := by
  funext x
  unfold MTower.bornLawI
  rw [MTower.recDistI_vac, STower.Circuit.bornLaw_eq]

/-- The bit flip `c` of the stored qubit of the label `l`, as a fault of `B` at `l`. -/
def coolFault (B : STower.Circuit Out) (l : B.L) (c : Bool) : Fault :=
  if prepAt B.prog l then tau (B.basis l) c else 0

theorem hFault_xG (B : STower.Circuit Out) (F : B.L → Fault) (b : B.L → Bool) :
    hFault B F (xG b) = F + fun l => coolFault B l (b l) := rfl

theorem coolFault_false (B : STower.Circuit Out) (l : B.L) : coolFault B l false = 0 := by
  unfold coolFault tau
  split_ifs <;> rfl

/-- **The Born rule of the circuit without preparations on the cooled input `|0…0⟩ ⊗ ...`.** -/
theorem bornLawI_bodyC_coolIn [DecidableEq Out] (B : STower.Circuit Out) (e : B.L → ℝ)
    (F : B.L → Fault) (o : Out) :
    MTower.bornLawI (bodyC B) (coolIn (L := B.L) (MTower.vac B.Q) e) F o =
      ∑ b, wB e b * B.bornLaw (F + fun l => coolFault B l (b l)) o := by
  unfold MTower.bornLawI
  calc _ = ∑ r : B.L → Bool, ∑ b, (if B.readout r = o then
        wB e b * MTower.recDistI B (MTower.vac B.Q) (hFault B F (xG b)) r else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hc : B.readout r = o
        · have hc' : (bodyC B).readout r = o := hc
          simp only [hc', hc, ↓reduceIte]
          exact recDistI_bodyC_coolIn B _ e F r
        · have hc' : ¬ (bodyC B).readout r = o := hc
          simp [hc', hc]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hFault_xG, ← bornLawI_vac, MTower.bornLawI, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp

end Born

/-! ### Cooling by amplitude damping -/

section Damping

open NonUnital WaitingAncillas

/-- **Waiting cools a diagonal qubit** (Gottesman, Section 15.4.3, pp. 294-295): `k` steps of
generalized amplitude damping `γ` towards the thermal state of ground population `η` take the
diagonal state of ground population `η₀` to the diagonal state of ground population
`η + (1 - γ) ^ k (η₀ - η)`, without twirling. -/
theorem gad_pow_thermal {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (k : ℕ) (η₀ : ℝ) :
    ((gadChannel γ η).map ^ k) (thermal η₀) = thermal (η + (1 - γ) ^ k * (η₀ - η)) := by
  rw [(isDamping_gadChannel hγ hγ1 hη hη1).pow_eq k]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
  obtain ⟨s0, s1, s01, s10⟩ := thermal_apply η₀
  obtain ⟨u0, u1, u01, u10⟩ := thermal_apply (η + (1 - γ) ^ k * (η₀ - η))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, prepMap_apply, popMap_apply,
    cohMap_apply, trace_qubit]
  apply m2_ext <;> simp [zdiff, t0, t1, t01, t10, s0, s1, s01, s10, u0, u1, u01, u10, h10,
    h10.symm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- The excited population after cooling. -/
noncomputable def coolPop (γ η : ℝ) (k : ℕ) (η₀ : ℝ) : ℝ := 1 - (η + (1 - γ) ^ k * (η₀ - η))

/-- **The cooled input, physically**: the qubits `Q` in `ρ`, and every stored qubit `l`, started
in the diagonal (hot) state of ground population `η₀ l`, left to cool for `k` steps under
generalized amplitude damping. -/
theorem coolIn_gad {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    {γ η : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (η₀ : L → ℝ) :
    coolIn ρ (fun l => coolPop γ η k (η₀ l)) = Matrix.of fun x y => ρ (x ∘ Sum.inl) (y ∘ Sum.inl) *
      ∏ l, ((gadChannel γ η).map ^ k) (thermal (η₀ l)) (x (.inr l)) (y (.inr l)) := by
  ext x y
  rw [coolIn_apply, Matrix.of_apply]
  simp_rw [gad_pow_thermal hγ hγ1 hη hη1, coolPop, sub_sub_cancel]

theorem coolPop_nonneg {γ η η₀ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1) (h1 : η₀ ≤ 1)
    (k : ℕ) : 0 ≤ coolPop γ η k η₀ := by
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  have hs1 : (1 - γ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold coolPop
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hη1), mul_nonneg hs0
    (sub_nonneg.mpr h1)]

theorem coolPop_le {γ η η₀ : ℝ} (hγ1 : γ ≤ 1) (hη1 : η ≤ 1) (h0 : 0 ≤ η₀) (k : ℕ) :
    coolPop γ η k η₀ ≤ (1 - η) + (1 - γ) ^ k := by
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  unfold coolPop
  nlinarith [mul_nonneg hs0 (by linarith : 0 ≤ η₀ - η + 1)]

theorem coolPop_le_one {γ η η₀ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (h0 : 0 ≤ η₀)
    (k : ℕ) : coolPop γ η k η₀ ≤ 1 := by
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  have hs1 : (1 - γ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold coolPop
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hη, mul_nonneg hs0 h0]

end Damping

/-! ### The threshold without any preparation -/

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- The law of the bit flip of a cooled stored qubit of excited population `e`. -/
noncomputable def coolCoin (e : ℝ) (c : Bool) : ℝ := if c then e else 1 - e

omit [Fintype Out] [DecidableEq Out] in
theorem sum_coolFault_le (B : STower.Circuit Out) {e : ℝ} (he0 : 0 ≤ e) (l : B.L) :
    ∑ c with coolFault B l c ≠ 0, coolCoin e c ≤ e := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {true}) ?_ fun c hc _ => ?_).trans ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    cases c
    · exact absurd (coolFault_false B l) hc.2
    · simp
  · rw [Finset.mem_singleton] at hc
    subst hc
    simpa [coolCoin] using he0
  · simp [coolCoin]

/-- **The outcome distribution of the circuit without any preparation, on the cooled input**:
the circuit `bodyC B` (no preparation anywhere) on `|0…0⟩` on the qubits of `B` and, on every
stored qubit `l`, the diagonal state of excited population `e l`, under an adversarial local
stochastic Pauli noise `ν` of the locations. -/
noncomputable def coolOut (B : STower.Circuit Out) (e : B.L → ℝ) (ν : AdvNoise (snoisy B) I)
    (o : Out) : ℝ :=
  ∑ i, ν.w i * MTower.bornLawI (bodyC B) (coolIn (L := B.L) (MTower.vac B.Q) e) (ν.real i).val o

theorem exists_advNoise_cool (B : STower.Circuit Out) (e : B.L → ℝ) (he0 : ∀ x, 0 ≤ e x)
    (he1 : ∀ x, e x ≤ 1) (ν : AdvNoise (snoisy B) I) :
    ∃ ν' : AdvNoise (snoisy B) (I × (B.L → Bool)),
      (∀ x, ν'.rate x = ν.rate x + e x) ∧ ν'.out = coolOut B e ν := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins B ν (fun x => coolCoin (e x))
    (fun x c => by cases c <;> simp [coolCoin, he0 x, he1 x]) (fun x => by simp [coolCoin])
    (coolFault B) e (fun x => sum_coolFault_le B (he0 x) x)
  refine ⟨ν', hrate, ?_⟩
  rw [advNoise_coins_out B ν _ _ ν' hw hr]
  funext o
  unfold coolOut
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bornLawI_bodyC_coolIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wB, mul_assoc]
  rfl

/-- **The threshold without any preparation** (Gottesman, Section 15.4.3, pp. 294-295: "we can
subvert the noise process to provide fresh ancillas"). Let `C` be a Clifford circuit with `T`
locations, every qubit prepared before use, and `B` the level-`l` circuit of its tower. Run
`bodyC B`, which prepares nothing, on `|0…0⟩` on the qubits of `B` and, on its stored qubits,
any diagonal states of excited populations `e x ≤ q`, under any adversarial local stochastic
Pauli noise of rate `p`. If `p + q ≤ p_th = 1 / 327645`, the Born-rule outcome distribution is
within `T p_th ((p + q) / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem towerS_cool_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hth : p + q ≤ towerThreshold) (l : ℕ)
    (e : (towerS C l).L → ℝ) (he0 : ∀ x, 0 ≤ e x) (he : ∀ x, e x ≤ q) (he1 : ∀ x, e x ≤ 1)
    (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (coolOut (towerS C l) e ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + q) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_cool (towerS C l) e he0 he1 ν
  rw [← hout]
  exact towerS_born_statDist_le C hC (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) (he L)

/-- **Amplitude damping cooling without any preparation, on the Clifford tower**: the stored
qubits start in any diagonal (hot) states of ground populations `η₀ x` and are left to cool `k`
steps under generalized amplitude damping `γ` towards ground population `η` (`coolIn_gad`). If
`p + (1 - η) + (1 - γ) ^ k ≤ p_th`, the outcome distribution is within
`T p_th ((p + (1 - η) + (1 - γ) ^ k) / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem towerS_gad_cool_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + ((1 - η) + (1 - γ) ^ k) ≤ towerThreshold) (l : ℕ)
    (η₀ : (towerS C l).L → ℝ) (h0 : ∀ x, 0 ≤ η₀ x) (h1 : ∀ x, η₀ x ≤ 1)
    (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (coolOut (towerS C l) (fun x => coolPop γ η k (η₀ x)) ν) (snoisy C).ideal
        ≤
      Fintype.card C.L *
        (towerThreshold * ((p + ((1 - η) + (1 - γ) ^ k)) / towerThreshold) ^ (2 ^ l)) :=
  towerS_cool_statDist_le C hC hp0 (by have := pow_nonneg (by linarith : 0 ≤ 1 - γ) k; linarith)
    hth l _ (fun x => coolPop_nonneg hγ hγ1 hη1 (h1 x) k)
    (fun x => coolPop_le hγ1 hη1 (h0 x) k) (fun x => coolPop_le_one hγ hγ1 hη (h0 x) k) ν hν

/-- **A threshold for amplitude damping without any preparation**: under amplitude damping
`γ > 0` (towards `|0⟩`) and any adversarial local stochastic Pauli noise of rate `p < p_th`,
there is a cooling time `k` such that every accuracy `ε > 0` is reached by all high enough levels
of the tower without preparations, whatever the diagonal states the stored qubits start in. -/
theorem towerS_ad_cool_threshold (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (η₀ : (towerS C l).L → ℝ), (∀ x, 0 ≤ η₀ x) → (∀ x, η₀ x ≤ 1) →
      ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (towerS C l)) J), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (coolOut (towerS C l) (fun x => coolPop γ 1 k (η₀ x)) ν)
            (snoisy C).ideal ≤
          ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp) (by linarith : 1 - γ < 1)
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  obtain ⟨l₀, hl₀⟩ := WaitReset.exists_level_le 1 one_ne_zero (th := towerThreshold)
    (Nat.cast_nonneg (Fintype.card C.L)) (by rw [towerThreshold_eq]; norm_num)
    (by linarith : 0 ≤ p + ((1 - 1) + (1 - γ) ^ k)) (by linarith) hε
  refine ⟨k, l₀, fun l hl η₀ h0 h1 J _ ν hν => ?_⟩
  have h := towerS_gad_cool_statDist_le C hC hp0 hγ.le hγ1 zero_le_one le_rfl k (by linarith) l
    η₀ h0 h1 ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

/-- **Non-vacuity**: the phase circuit `S² H |0⟩` measured in the `X` basis (ideal outcome `1`),
its tower with no preparation at all, every stored qubit starting maximally mixed and cooled
`30` steps by amplitude damping `1 / 2`, and any adversarial noise of rate `10⁻⁶`. -/
theorem phaseMinus_cool (l : ℕ) (ν : AdvNoise (snoisy (towerS phaseMinus l)) I)
    (hν : ∀ L, ν.rate L ≤ 1 / 1000000) :
    totalVariationDistance (coolOut (towerS phaseMinus l) (fun _ => coolPop (1 / 2) 1 30 (1 / 2)) ν)
      (fun b => if b then 1 else 0) ≤
      5 * (towerThreshold * ((1 / 1000000 + 1 / 2 ^ 30) / towerThreshold) ^ (2 ^ l)) := by
  have h := towerS_gad_cool_statDist_le phaseMinus prepFirstH_phaseMinus (p := 1 / 1000000)
    (γ := 1 / 2) (η := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl 30
    (by rw [towerThreshold_eq]; norm_num) l (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num) ν hν
  rw [phaseMinus_ideal, show Fintype.card phaseMinus.L = 5 from rfl, Nat.cast_ofNat,
    show (1 / 1000000 + ((1 - 1) + (1 - 1 / 2) ^ 30) : ℝ) = 1 / 1000000 + 1 / 2 ^ 30 by
      norm_num] at h
  exact h

end Threshold

/-! ### Clifford + `T` circuits on an input -/

section Magic

open MTower ATower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

/-- **The physical outcome distribution of a level of the Clifford + `T` tower without any
preparation**: the slice of the level without preparations (`bodyC`), on the input of the level
(with its encoded magic states) on the qubits of the level and, on every stored qubit `x`, the
diagonal state of excited population `e x`; the controller decodes the record in time order. -/
noncomputable def coolPhysLaw (lv : ILevel A) (e : lv.B.L → ℝ) (F : lv.B.L → Fault) (o : Out) :
    ℝ :=
  ∑ r, if A.C.readout (lv.dec r) = o then
    recDistI (bodyC (lv.slice (lv.dec r))) (coolIn (L := lv.B.L) lv.inp e) F r else 0

omit [Fintype Out] in
theorem coolPhysLaw_eq (lv : ILevel A) (e : lv.B.L → ℝ) (F : lv.B.L → Fault) (o : Out) :
    coolPhysLaw lv e F o = ∑ b, wB e b * lv.physLaw (F + fun x => coolFault lv.B x (b x)) o := by
  unfold coolPhysLaw ILevel.physLaw
  calc _ = ∑ r, ∑ b, (if A.C.readout (lv.dec r) = o then wB e b *
        recDistI (lv.slice (lv.dec r)) lv.inp (F + fun x => coolFault lv.B x (b x)) r else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hc : A.C.readout (lv.dec r) = o
        · simp only [hc, ↓reduceIte]
          exact recDistI_bodyC_coolIn (lv.slice (lv.dec r)) lv.inp e F r
        · simp [hc]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp

/-- **The threshold without any preparation for Clifford + `T` circuits** (with encoded magic
states): the level-`l` circuit without preparations, on the input encoded `l` times and stored
qubits in diagonal states of excited populations `e x ≤ q`, under any adversarial local
stochastic Pauli noise of rate `p`, has a physical outcome distribution within
`|L| p_th ((p + q) / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on `ρ`, if
`p + q ≤ p_th = 1 / 327645`. -/
theorem magic_cool_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hth : p + q ≤ towerThreshold) (l : ℕ)
    (e : (ilevel A ρ l).B.L → ℝ) (he0 : ∀ x, 0 ≤ e x) (he : ∀ x, e x ≤ q) (he1 : ∀ x, e x ≤ 1)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i * coolPhysLaw (ilevel A ρ l) e (ν.real i).val o)
      (A.adaptLaw ρ) ≤
      Fintype.card A.C.L * (towerThreshold * ((p + q) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (ilevel A ρ l).B ν
    (fun x => coolCoin (e x)) (fun x c => by cases c <;> simp [coolCoin, he0 x, he1 x])
    (fun x => by simp [coolCoin]) (coolFault (ilevel A ρ l).B) e
    (fun x => sum_coolFault_le _ (he0 x) x)
  have h := magic_statDist_le hρ (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) (he L)
  convert h using 2
  funext o
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coolPhysLaw_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw, hr, wB, mul_assoc]
  rfl

/-- **Amplitude damping cooling without any preparation, for Clifford + `T` circuits**: the stored
qubits start in any diagonal (hot) states of ground populations `η₀ x` and cool `k` steps under
generalized amplitude damping `γ` towards ground population `η`; if
`p + (1 - η) + (1 - γ) ^ k ≤ p_th`, the physical outcome distribution is within
`|L| p_th ((p + (1 - η) + (1 - γ) ^ k) / p_th) ^ (2 ^ l)` of the adaptive Born law. -/
theorem magic_gad_cool_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + ((1 - η) + (1 - γ) ^ k) ≤ towerThreshold) (l : ℕ)
    (η₀ : (ilevel A ρ l).B.L → ℝ) (h0 : ∀ x, 0 ≤ η₀ x) (h1 : ∀ x, η₀ x ≤ 1)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i *
        coolPhysLaw (ilevel A ρ l) (fun x => coolPop γ η k (η₀ x)) (ν.real i).val o)
      (A.adaptLaw ρ) ≤ Fintype.card A.C.L *
        (towerThreshold * ((p + ((1 - η) + (1 - γ) ^ k)) / towerThreshold) ^ (2 ^ l)) :=
  magic_cool_statDist_le hρ hp0 (by have := pow_nonneg (by linarith : 0 ≤ 1 - γ) k; linarith)
    hth l _ (fun x => coolPop_nonneg hγ hγ1 hη1 (h1 x) k)
    (fun x => coolPop_le hγ1 hη1 (h0 x) k) (fun x => coolPop_le_one hγ hγ1 hη (h0 x) k) ν hν

/-- **Non-vacuity: the `T` gate by injection without any preparation**: the tower of `tInj` on
the magic state encoded `l` times, nothing prepared, the stored qubits starting in any diagonal
states and cooled `k` steps by amplitude damping `γ`, with `p + (1 - γ) ^ k ≤ p_th`, reproduces
the statistics of `T† |+⟩` measured in the `X` basis. -/
theorem tInj_ad_cool_statDist_le {p γ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hth : p + (1 - γ) ^ k ≤ towerThreshold) (l : ℕ) (η₀ : (ilevel tInj rhoA l).B.L → ℝ)
    (h0 : ∀ x, 0 ≤ η₀ x) (h1 : ∀ x, η₀ x ≤ 1) (ν : AdvNoise (snoisy (ilevel tInj rhoA l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i *
        coolPhysLaw (ilevel tInj rhoA l) (fun x => coolPop γ 1 k (η₀ x)) (ν.real i).val o)
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        6 * (towerThreshold * ((p + (1 - γ) ^ k) / towerThreshold) ^ (2 ^ l)) := by
  have h := magic_gad_cool_statDist_le isDensity_rhoA hp0 hγ hγ1 zero_le_one le_rfl k
    (by simpa using hth) l η₀ h0 h1 ν hν
  rw [tInj_adaptLaw] at h
  simpa using h

end Magic

end HCool
