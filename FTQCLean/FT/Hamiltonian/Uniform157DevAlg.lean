/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157PauliB

/-!
# Lemma 15.7: the algebra of the decoded deviation

A pattern of Pauli faults of `E` that is trivial at the locations outside a set `Ω` (it only
multiplies the ideal location by a constant, `QHam.IsTrivF`) and acts on the qubits of the
locations of `Ω` has a frame that commutes with every spacetime stabilizer of `E` avoiding
`Ω`: the phase of the stabilizer and the sign of the frame commute at every configuration
(Lemma 14.5 on frames). Hence, if the decoded configuration of a run of the simulation with
Pauli faults deviates from the ideal one by the frame of such a pattern, up to flips of cells
whose values the phase of the stabilizer does not see, and the decoded frame estimates deviate
by its sign bits, the phase of the stabilizer at the decoded configuration does not see the
faults (`QHam.mono_dCfg_sh_of_dev`).

The commutation is proved along the chain of the stabilizer: the phases of the frame of the
stabilizer at a register flipped by the frame of the faults, with the sign of the symplectic
form of the two Pauli operators, differ from the phases at the register by the signs of the
sign bits of the frame of the faults at the cells that the stabilizer flips (`QHam.FInv`). At
every location both frames are pushed through the same operators, and the two orders of the
pushes compare the phases (`QHam.push_comm`).

## Main definitions

* `QHam.IsTrivF`: a Pauli fault that is trivial at a location.
* `QHam.BFr.sBit`: the sign bit of a frame at a block.
* `QHam.FInv`: the commutation invariant of a Pauli frame and a binary frame.

## Main statements

* `QHam.sgn_mul_mono_gfr_of_stab`: a spacetime stabilizer commutes with the frame of the faults
  that it avoids up to trivial faults.
* `QHam.prod_sBit_mul_sgn`: the sign of a frame at a shifted configuration.
* `QHam.mono_dCfg_sh_of_dev`: the phase at the decoded configuration does not see the faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **A Pauli fault trivial at a location**: the location between the two Pauli operators,
with the cell flipped or not, is a nonzero multiple of the location. -/
def IsTrivF {Q : Type} [Fintype Q] [DecidableEq Q] (K : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (g : GFault Q) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ b, gSand K g b = c • K b

/-- The sign bit of a frame at a block: the sign bit of a live cell, the `Z` bit of a qubit. -/
def BFr.sBit {L Q : Type} {live : L → Prop} (W : BFr L Q) : {l : L // live l} ⊕ Q → Bool :=
  Sum.elim (fun l => W.a l.val) fun q => decide (W.z q = 1)

/-- The sign `±1` of a bit at a qubit times its value: `(-1)^(z u)` is `-1` exactly when both
bits are `1`. -/
theorem sg_mul_eq_ite (z u : F2) :
    F2.sign ℂ (z * u) = if decide (u = 1) then (if decide (z = 1) then (-1 : ℂ) else 1) else 1 := by
  rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one u with rfl | rfl <;> simp

/-- The sign `±1` of a bit `a` at the value `s + t` of a cell is its sign at `s` times its sign
at `t`. -/
theorem ite_and_add (a s t : Bool) :
    (if a && (s + t) then (-1 : ℂ) else 1) =
      (if a && s then (-1 : ℂ) else 1) * if a && t then (-1 : ℂ) else 1 := by
  cases a <;> cases s <;> cases t <;> simp [show (true + true : Bool) = false from rfl]

/-! ### Two frame pushes through one location -/

section Push

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Two Pauli matrices commute up to the sign of the symplectic form of their bits.** -/
theorem toMatrix_mul_comm_sg (π ρ : Pauli Q) :
    Pauli.toMatrix π * Pauli.toMatrix ρ =
      F2.sign ℂ (π.z ⬝ᵥ ρ.x + ρ.z ⬝ᵥ π.x) • (Pauli.toMatrix ρ * Pauli.toMatrix π) := by
  rw [GenPauli.toMatrix_mul_comm, Pauli.phaseChar_toPhase, Symp.form_apply]
  have e : Symp.z π.toSymp ⬝ᵥ Symp.x ρ.toSymp - Symp.x π.toSymp ⬝ᵥ Symp.z ρ.toSymp =
      π.z ⬝ᵥ ρ.x + ρ.z ⬝ᵥ π.x := by
    rw [GenPauli.x_toSymp, GenPauli.z_toSymp, GenPauli.x_toSymp, GenPauli.z_toSymp,
      dotProduct_comm π.x, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rw [e]
  rfl

/-- A Pauli matrix times a nonzero matrix is nonzero. -/
theorem toMatrix_mul_ne_zero (π : Pauli Q) {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ≠ 0) :
    Pauli.toMatrix π * M ≠ 0 := fun h => hM (by
  have := congrArg (Pauli.toMatrix π⁻¹ * ·) h
  simpa only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
    Matrix.mul_zero] using this)

/-- **The commutation of two frame pushes through one location** (Lemma 14.5): if the frame
`π_U` passes through the operators `K'` and `K` to `π_U'`, with the phases `ν` and the flip
`a`, and the frame `π_W` passes from `K'` to `K` to `π_W'`, with the phases `μ` and the flip
`f`, then the phases and the symplectic forms of the two frames before and after agree at
every value `b` whose image `K (b + a + f)` is nonzero. -/
theorem push_comm {K K' : Bool → Matrix (Q → F2) (Q → F2) ℂ} {πU πU' πW πW' : Pauli Q}
    {ν μ : Bool → ℂ} {a f : Bool}
    (hU' : ∀ b, K' b * Pauli.toMatrix πU = ν b • (Pauli.toMatrix πU' * K' (b + a)))
    (hU : ∀ b, K b * Pauli.toMatrix πU = ν b • (Pauli.toMatrix πU' * K (b + a)))
    (hW : ∀ b, K' b * Pauli.toMatrix πW = μ b • (Pauli.toMatrix πW' * K (b + f)))
    {b : Bool} (hb : K (b + a + f) ≠ 0) :
    ν b * μ (b + a) * F2.sign ℂ (πU'.z ⬝ᵥ πW'.x + πW'.z ⬝ᵥ πU'.x) =
      F2.sign ℂ (πU.z ⬝ᵥ πW.x + πW.z ⬝ᵥ πU.x) * (μ b * ν (b + f)) := by
  have hX : Pauli.toMatrix πU' * (Pauli.toMatrix πW' * K (b + a + f)) ≠ 0 :=
    toMatrix_mul_ne_zero _ (toMatrix_mul_ne_zero _ hb)
  have e1 : K' b * Pauli.toMatrix πU * Pauli.toMatrix πW =
      (ν b * μ (b + a)) • (Pauli.toMatrix πU' * (Pauli.toMatrix πW' * K (b + a + f))) := by
    rw [hU', Matrix.smul_mul, Matrix.mul_assoc, hW, Matrix.mul_smul, smul_smul]
  have e2 : K' b * Pauli.toMatrix πW * Pauli.toMatrix πU =
      (μ b * ν (b + f) * F2.sign ℂ (πW'.z ⬝ᵥ πU'.x + πU'.z ⬝ᵥ πW'.x)) •
        (Pauli.toMatrix πU' * (Pauli.toMatrix πW' * K (b + a + f))) := by
    rw [hW, Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_smul, ← Matrix.mul_assoc,
      toMatrix_mul_comm_sg πW' πU', Matrix.smul_mul, smul_smul, smul_smul,
      add_right_comm b f a, Matrix.mul_assoc]
  have e3 : K' b * Pauli.toMatrix πU * Pauli.toMatrix πW =
      F2.sign ℂ (πU.z ⬝ᵥ πW.x + πW.z ⬝ᵥ πU.x) • (K' b * Pauli.toMatrix πW * Pauli.toMatrix πU) := by
    rw [Matrix.mul_assoc, toMatrix_mul_comm_sg, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [e1, e2, smul_smul] at e3
  have h := smul_left_injective ℂ hX e3
  rw [add_comm (πW'.z ⬝ᵥ πU'.x)] at h
  linear_combination (F2.sign ℂ) (πU'.z ⬝ᵥ πW'.x + πW'.z ⬝ᵥ πU'.x) * h +
    F2.sign ℂ (πU.z ⬝ᵥ πW.x + πW.z ⬝ᵥ πU.x) * μ b * ν (b + f) *
      F2.sign_mul_self (R := ℂ) (πU'.z ⬝ᵥ πW'.x + πW'.z ⬝ᵥ πU'.x)

omit [Fintype Q] [DecidableEq Q] in
/-- **A relation of the phases at one value holds at both values**: if `ν (b + f) = ν b κ` at
one value `b`, with `ν` nowhere zero and `κ² = 1`, then it holds at every value. -/
theorem nu_add_eq_of_one {ν : Bool → ℂ} (hν : ∀ b, ν b ≠ 0) {κ : ℂ} (hκ : κ * κ = 1)
    {f b : Bool} (h : ν (b + f) = ν b * κ) (β : Bool) : ν (β + f) = ν β * κ := by
  cases f
  · rw [QCoh.bool_add_false] at h ⊢
    have h1 : κ = 1 := ((mul_right_eq_self₀ (a := ν b)).mp h.symm).resolve_right (hν b)
    rw [h1, mul_one]
  · by_cases hβ : β = b
    · rw [hβ]
      exact h
    · have hb : b = β + true := by cases b <;> cases β <;> first | rfl | exact absurd rfl hβ
      rw [hb, show β + true + true = β by cases β <;> rfl] at h
      linear_combination (-κ) * h - ν (β + true) * hκ

/-- An ideal location writes a nonzero operator at some value of its cell. -/
theorem exists_skraus_ne_zero (β h p d : Bool) (op : Op Q) : ∃ b, skraus β h p d op 0 b ≠ 0 := by
  by_contra hc
  simp only [not_exists, ne_eq, not_not] at hc
  have := ATower.sum_skraus_conj β h p d op 0
  simp only [hc, Matrix.conjTranspose_zero, Matrix.mul_zero, sum_const_zero] at this
  exact zero_ne_one this

/-- The sign `(-1)^(s (e + a))` is the sign `(-1)^(s e)` times the sign of `s a`. -/
theorem sg_bf_and_add_right (s e a : Bool) :
    F2.sign ℂ (F2.ofBool (s && (e + a))) = F2.sign ℂ (F2.ofBool (s && e)) * if s && a then (-1 : ℂ)
      else 1 := by
  cases s <;> cases e <;> cases a <;> simp [show (true + true : Bool) = false from rfl]

/-- **A frame trivial on the qubits of a location sees no change of the frame of a fault on
those qubits**: the symplectic form of a Pauli operator trivial on the qubits of the location
with the bits of the frame step of a fault acting on them is that with the bits before. -/
theorem sg_gStep_of_local {β h p : Bool} {op : Op Q} {g : GFault Q}
    (hg : g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧ g.xa ∈ supF (opSupp op) ∧
      g.za ∈ supF (opSupp op))
    {π : Pauli Q} (hπ : PTriv π (opSupp op)) (x z : Q → F2) :
    F2.sign ℂ (π.z ⬝ᵥ (gStep β h p op g (x, z)).1.1 + (gStep β h p op g (x, z)).1.2 ⬝ᵥ π.x) =
      F2.sign ℂ (π.z ⬝ᵥ x + z ⬝ᵥ π.x) := by
  obtain ⟨c, πW', hx, hz, hW⟩ := gSand_push β h p false op g ⟨x, z, 0⟩
  dsimp only at hx hz hW
  obtain ⟨b₀, hb₀⟩ := exists_skraus_ne_zero β h p false op
  have hloc : ∀ b, IsLocalMat (opSupp op) (gSand (fun b => skraus β h p false op 0 b) g b) :=
    fun b => ((isLocalMat_pmat hg.2.2.1 hg.2.2.2).mul (isLocalMat_skraus _ _ _ _ _ _)).mul
      (isLocalMat_pmat hg.1 hg.2.1)
  have hU' : ∀ b, gSand (fun b => skraus β h p false op 0 b) g b * Pauli.toMatrix π =
      (1 : ℂ) • (Pauli.toMatrix π * gSand (fun b => skraus β h p false op 0 b) g (b + false)) :=
    fun b => by rw [QCoh.bool_add_false, one_smul, isLocalMat_mul_toMatrix (hloc b) hπ]
  have hU : ∀ b, skraus β h p false op 0 b * Pauli.toMatrix π =
      (1 : ℂ) • (Pauli.toMatrix π * skraus β h p false op 0 (b + false)) :=
    fun b => by rw [QCoh.bool_add_false, one_smul,
      isLocalMat_mul_toMatrix (isLocalMat_skraus _ _ _ _ _ _) hπ]
  have key := push_comm hU' hU hW (b := b₀ + (gStep β h p op g (x, z)).2.1)
    (by rwa [show ∀ b f : Bool, b + f + false + f = b by decide])
  dsimp only at key
  rw [QCoh.bool_add_false] at key
  rw [← hx, ← hz]
  have hne := sg_ne_zero (F2.ofBool ((gStep β h p op g (x, z)).2.2 &&
    (b₀ + (gStep β h p op g (x, z)).2.1 + c)))
  exact mul_left_cancel₀ hne (by linear_combination key)

/-- **A trivial fault does not change the commutation of the frames**: if a frame passes
through an ideal location with the phases `ν` and the flip `a`, and the fault `g` at the
location is trivial, then the phases of the frame at the cell and the symplectic forms with the
frame of the fault before and after the location are related by the sign bit and the flip of
the frame step of the fault. -/
theorem nu_gStep_of_trivF {β h p d : Bool} {op : Op Q} {g : GFault Q}
    (hg : IsTrivF (fun b => skraus β h p d op 0 b) g) {π π' : Pauli Q} {a : Bool}
    {ν : Bool → ℂ} (hν : ∀ b, star (ν b) * ν b = 1)
    (hK : ∀ b, skraus β h p d op 0 b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * skraus β h p d op 0 (b + a)))
    (x z : Q → F2) (β' : Bool) :
    ν (β' + (gStep β h p op g (x, z)).2.1) *
        F2.sign ℂ (π'.z ⬝ᵥ (gStep β h p op g (x, z)).1.1 + (gStep β h p op g (x, z)).1.2 ⬝ᵥ π'.x) =
      ν β' * (if (gStep β h p op g (x, z)).2.2 && a then (-1 : ℂ) else 1) *
        F2.sign ℂ (π.z ⬝ᵥ x + z ⬝ᵥ π.x) := by
  obtain ⟨c₀, hc₀, hc⟩ := hg
  obtain ⟨c, πW', hx, hz, hW⟩ := gSand_push β h p d op g ⟨x, z, 0⟩
  dsimp only at hx hz hW
  obtain ⟨b₀, hb₀⟩ := exists_skraus_ne_zero β h p d op
  set f := (gStep β h p op g (x, z)).2.1
  set s := (gStep β h p op g (x, z)).2.2
  have hW' : ∀ b, skraus β h p d op 0 b * Pauli.toMatrix ⟨x, z, 0⟩ =
      (c₀⁻¹ * F2.sign ℂ (F2.ofBool (s && (b + c)))) • (Pauli.toMatrix πW' * skraus β h p d op 0 (b +
        f)) := by
    intro b
    rw [← smul_smul, ← hW b, hc b, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have key := push_comm hK hK hW' (b := b₀ + a + f)
    (by rwa [show ∀ b a f : Bool, b + a + f + a + f = b by decide])
  dsimp only at key
  rw [add_right_comm (b₀ + a + f) a c, sg_bf_and_add_right] at key
  rw [← hx, ← hz]
  have hν0 : ∀ b, ν b ≠ 0 := fun b h0 => by simpa [h0] using hν b
  have hρ : (if s && a then (-1 : ℂ) else 1) * (if s && a then (-1 : ℂ) else 1) = 1 := by
    split_ifs <;> norm_num
  have hωW := F2.sign_mul_self (R := ℂ) (π.z ⬝ᵥ x + z ⬝ᵥ π.x)
  have hω' := F2.sign_mul_self (R := ℂ) (π'.z ⬝ᵥ πW'.x + πW'.z ⬝ᵥ π'.x)
  have hμ : c₀⁻¹ * F2.sign ℂ (F2.ofBool (s && (b₀ + a + f + c))) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hc₀) (sg_ne_zero _)
  generalize (if s && a then (-1 : ℂ) else 1) = ρ at hρ key ⊢
  generalize (F2.sign ℂ) (π.z ⬝ᵥ x + z ⬝ᵥ π.x) = ωW at hωW key ⊢
  generalize (F2.sign ℂ) (π'.z ⬝ᵥ πW'.x + πW'.z ⬝ᵥ π'.x) = ω' at hω' key ⊢
  generalize (F2.sign ℂ) (F2.ofBool (s && (b₀ + a + f + c))) = σ at hμ key
  have h1 : ν (b₀ + a + f + f) = ν (b₀ + a + f) * (ρ * ωW * ω') :=
    mul_left_cancel₀ hμ (by
      linear_combination (-ωW) * key - c₀⁻¹ * σ * ν (b₀ + a + f + f) * hωW)
  rw [nu_add_eq_of_one hν0 (by linear_combination ωW * ωW * ω' * ω' * hρ + ω' * ω' * hωW + hω')
    h1 β']
  linear_combination ν β' * ρ * ωW * hω'

end Push

/-! ### The commutation invariant along a stabilizer chain -/

section Inv

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The commutation invariant of a Pauli frame and a binary frame**: the phase of `U` at a
register flipped by `W`, times the sign of the symplectic form of the two Pauli operators, is
the phase of `U` at the register times the signs of the sign bits of `W` at the cells that `U`
flips. -/
def FInv (U : PFrame L Q) (W : BFr L Q) : Prop :=
  ∀ s : L → Bool, U.ph (s + W.c) * F2.sign ℂ (U.pauli.z ⬝ᵥ W.x + W.z ⬝ᵥ U.pauli.x) =
    U.ph s * ∏ l, if W.a l && U.flip l then (-1 : ℂ) else 1

omit [DecidableEq L] [DecidableEq Q] in
/-- Every Pauli frame satisfies the commutation invariant with the trivial binary frame. -/
theorem finv_zero (U : PFrame L Q) : FInv U ⟨0, 0, 0, 0⟩ := fun s => by
  simp

omit [DecidableEq Q] in
/-- **The commutation invariant after one location**: if the Pauli frame is clean at the cell
`l` and its phases `ν` on the cell, with the flip `a` and the new operator `π'`, are related to
the flip `f`, the sign bit `s` and the new bits `x'`, `z'` of the binary frame at `l` by the
symplectic forms before and after, the invariant passes to the frames after the location. -/
theorem finv_next {U : PFrame L Q} {W : BFr L Q} (hW : FInv U W) {l : L} (hU : U.Clean l)
    {a f s : Bool} {ν : Bool → ℂ} {π' : Pauli Q} {x' z' : Q → F2}
    (h : ∀ β, ν (β + f) * F2.sign ℂ (π'.z ⬝ᵥ x' + z' ⬝ᵥ π'.x) =
      ν β * (if s && a then (-1 : ℂ) else 1) * F2.sign ℂ (U.pauli.z ⬝ᵥ W.x + W.z ⬝ᵥ U.pauli.x)) :
    FInv (U.next l a ν π') ⟨Function.update W.c l f, Function.update W.a l s, x', z'⟩ := by
  intro s₀
  change (U.next l a ν π').ph (s₀ + Function.update W.c l f) * F2.sign ℂ (π'.z ⬝ᵥ x' + z' ⬝ᵥ π'.x) =
    (U.next l a ν π').ph s₀ * ∏ l', if Function.update W.a l s l' &&
      Function.update U.flip l a l' then (-1 : ℂ) else 1
  have e1 : s₀ + Function.update W.c l f = Function.update (s₀ + W.c) l (s₀ l + f) := by
    funext l'
    by_cases hl : l' = l
    · subst hl
      simp
    · simp [Function.update_of_ne hl]
  have e2 : (fun l' => if Function.update W.a l s l' && Function.update U.flip l a l' then
      (-1 : ℂ) else 1) = Function.update (fun l' => if W.a l' && U.flip l' then (-1 : ℂ) else 1)
        l (if s && a then (-1 : ℂ) else 1) := by
    funext l'
    by_cases hl : l' = l
    · subst hl
      simp
    · simp [Function.update_of_ne hl]
  have e3 : (∏ l', if W.a l' && U.flip l' then (-1 : ℂ) else 1) =
      ∏ l' ∈ univ \ {l}, if W.a l' && U.flip l' then (-1 : ℂ) else 1 := by
    rw [← mul_prod_erase univ _ (mem_univ l), hU.1, sdiff_singleton_eq_erase]
    simp
  rw [e1, e2, prod_update_of_mem (mem_univ l), ← e3, PFrame.ph_next hU.2, PFrame.ph_next hU.2,
    PFrame.ph_update_of_clean hU.2, Function.update_self]
  linear_combination U.ph (s₀ + W.c) * h (s₀ l) +
    ν (s₀ l) * (if s && a then (-1 : ℂ) else 1) * hW s₀

end Inv

/-- **The commutation invariant through one location of a stabilizer chain**: at a location of
`A`, where the frame of the stabilizer is clean and trivial on the qubits of the location and
the fault acts on them, and at a location outside `A`, where the fault is trivial, the
invariant passes from the frames before the location to the frames after it. -/
theorem finv_astep (D : STower.Circuit Out) {A : Finset D.L} {G : D.L → GFault D.Q}
    {x : D.L × Op D.Q}
    (hx : (x.1 ∉ A → IsTrivF (idealK D x) (G x.1)) ∧
      (x.1 ∈ A → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
        (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2)))
    {U U' : PFrame D.L D.Q} {W : BFr D.L D.Q} (hW : FInv U W) (hs : AStep D A x U U') :
    FInv U' ⟨Function.update W.c x.1
        (gStep (D.basis x.1) (D.had x.1) (D.ph x.1) x.2 (G x.1) (W.x, W.z)).2.1,
      Function.update W.a x.1
        (gStep (D.basis x.1) (D.had x.1) (D.ph x.1) x.2 (G x.1) (W.x, W.z)).2.2,
      (gStep (D.basis x.1) (D.had x.1) (D.ph x.1) x.2 (G x.1) (W.x, W.z)).1.1,
      (gStep (D.basis x.1) (D.had x.1) (D.ph x.1) x.2 (G x.1) (W.x, W.z)).1.2⟩ := by
  by_cases hA : x.1 ∈ A
  · obtain ⟨hc, htr, rfl⟩ := hs.1 hA
    refine finv_next hW hc fun β => ?_
    rw [sg_gStep_of_local (hx.2 hA) htr]
    simp
  · obtain ⟨a, ν, π', hc, hν, hK, rfl⟩ := hs.2 hA
    exact finv_next hW hc (nu_gStep_of_trivF (hx.1 hA) hν hK W.x W.z)

/-- **The commutation invariant along a stabilizer chain**: along a chain of a spacetime
stabilizer avoiding `A`, the invariant passes from the first frame and a binary frame to the
last frame and the run of the binary frame through the faults, trivial outside `A` and acting
on the qubits of the locations of `A`. -/
theorem finv_gRun (D : STower.Circuit Out) {A : Finset D.L} {G : D.L → GFault D.Q}
    (hG : ∀ x ∈ D.prog, (x.1 ∉ A → IsTrivF (idealK D x) (G x.1)) ∧
      (x.1 ∈ A → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
        (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2))) :
    ∀ (P : List (D.L × Op D.Q)), (∀ x ∈ P, x ∈ D.prog) →
      ∀ (U V : PFrame D.L D.Q) (W : BFr D.L D.Q), FInv U W → AChain D A P U V →
        FInv V (gRun D.basis D.had D.ph G P W)
  | [], _, U, V, W, hW, h => by
    change U = V at h
    subst h
    exact hW
  | x :: P, hP, U, V, W, hW, ⟨U', hs, hch⟩ =>
    finv_gRun D hG P (fun y hy => hP y (List.mem_cons_of_mem _ hy)) U' V _
      (finv_astep D (hG x (hP x List.mem_cons_self)) hW hs) hch

/-- The sign `(-1)^a` of `a : F2` as a power. -/
theorem neg_one_pow_val_eq_sg (a : F2) : (-1 : ℂ) ^ a.val = F2.sign ℂ a := rfl

/-- **The phase of a spacetime stabilizer commutes with the frame of the faults that it avoids
up to trivial faults** (Lemma 14.5). -/
theorem sgn_mul_mono_gfr_of_stab {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (hV : Stab D A V) {G : D.L → GFault D.Q}
    (hG : ∀ x ∈ D.prog, (x.1 ∉ A → IsTrivF (idealK D x) (G x.1)) ∧
      (x.1 ∈ A → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
        (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2)))
    (t : Cfg D.L D.Q) :
    (gfr D G).sgn t * V.mono ((gfr D G).sh t) = V.mono t * (gfr D G).sgn (V.shiftE t) := by
  obtain ⟨U, -, -, hch⟩ := hV
  have hF : FInv V (gfr D G) :=
    finv_gRun D hG D.prog (fun _ h => h) U V ⟨0, 0, 0, 0⟩ (finv_zero U) hch
  obtain ⟨s, u⟩ := t
  have hF' := hF s
  rw [show V.shiftE (s, u) = (s + V.flip, u + V.pauli.x) from rfl,
    show (gfr D G).sh (s, u) = (s + (gfr D G).c, u + (gfr D G).x) from rfl]
  simp only [BFr.sgn, PFrame.mono, Pi.add_apply, dotProduct_add, neg_one_pow_val_eq_sg, F2.sign_add,
    ite_and_add, prod_mul_distrib]
  rw [F2.sign_add] at hF'
  have hSV := F2.sign_mul_self (R := ℂ) ((gfr D G).z ⬝ᵥ V.pauli.x)
  generalize (F2.sign ℂ) ((gfr D G).z ⬝ᵥ V.pauli.x) = SV at hF' hSV ⊢
  generalize (F2.sign ℂ) (V.pauli.z ⬝ᵥ (gfr D G).x) = ZW at hF' ⊢
  generalize V.ph (s + (gfr D G).c) = Vc at hF' ⊢
  generalize (∏ l, if ((gfr D G).a l && V.flip l) = true then (-1 : ℂ) else 1) = Pf at hF' ⊢
  linear_combination ((∏ x, if ((gfr D G).a x && s x) = true then (-1 : ℂ) else 1) *
    F2.sign ℂ ((gfr D G).z ⬝ᵥ u) * Complex.I ^ V.pauli.phase.val * F2.sign ℂ (V.pauli.z ⬝ᵥ u) *
      F2.sign ℂ (V.pauli.z ⬝ᵥ V.pauli.x)) * (SV * hF' - Vc * ZW * hSV)

-- The two decidability instances on `L` and `Q` belong to the statement of the lemma.
set_option linter.unusedDecidableInType false in
/-- **The signs of a frame at the blocks flipped by a shift**. -/
theorem prod_sBit_mul_sgn {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {live : L → Prop} [DecidablePred live] (W : BFr L Q) {t : Cfg L Q} (ht : t ∈ cfgT live)
    (p : Cfg L Q) :
    ((univ.filter fun i => cfgIdx live t i = true).toList.map
        fun i => if W.sBit i then (-1 : ℂ) else 1).prod * W.sgn p = W.sgn (p + t) := by
  rw [prod_map_toList, prod_filter, Fintype.prod_sum_type]
  have h1 : (∏ l : {l // live l}, if cfgIdx live t (Sum.inl l) = true then
      (if W.sBit (Sum.inl l) then (-1 : ℂ) else 1) else 1) =
      ∏ l, if W.a l && t.1 l then (-1 : ℂ) else 1 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype live, Fintype.prod_eq_one
      (fun l : {l // ¬ live l} => if W.a l.val && t.1 l.val then (-1 : ℂ) else 1)
      fun l => by simp [ht l.val l.property], mul_one]
    refine Fintype.prod_congr _ _ fun l => ?_
    simp only [cfgIdx, BFr.sBit, Sum.elim_inl]
    by_cases ha : W.a l.val <;> by_cases hl : t.1 l.val <;> simp [ha, hl]
  have h2 : (∏ q : Q, if cfgIdx live t (Sum.inr q) = true then
      (if W.sBit (live := live) (Sum.inr q) then (-1 : ℂ) else 1) else 1) =
      F2.sign ℂ (W.z ⬝ᵥ t.2) := by
    rw [dotProduct, sg_sum]
    refine Fintype.prod_congr _ _ fun q => ?_
    simp only [cfgIdx, BFr.sBit, Sum.elim_inr, sg_mul_eq_ite]
    rfl
  rw [h1, h2]
  obtain ⟨s, u⟩ := p
  simp only [BFr.sgn, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add, F2.sign_add,
    ite_and_add, prod_mul_distrib]
  ring

/-- A product of signs `±1` along a list squares to `1`. -/
theorem prod_ite_mul_self {ι : Type} (l : List ι) (b : ι → Bool) :
    (l.map fun i => if b i then (-1 : ℂ) else 1).prod *
      (l.map fun i => if b i then (-1 : ℂ) else 1).prod = 1 := by
  rw [← List.prod_map_mul]
  exact List.prod_eq_one fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    cases b i <;> simp

/-- The sign of a frame is nonzero. -/
theorem BFr.sgn_ne_zero {L Q : Type} [Fintype L] [Fintype Q] (W : BFr L Q) (p : Cfg L Q) :
    W.sgn p ≠ 0 := by
  rw [BFr.sgn_eq_sg]
  exact sg_ne_zero _

/-- **The phase at the decoded configuration does not see the faults, from the decoded
deviation**: if the decoded configuration of `p` moved by the frame `W'` is the decoded
configuration of `p` moved by the frame of a pattern `G'` of faults of `E` that is trivial
outside `Ω`, plus flips `δ` of cells whose values the phase of a stabilizer `V` avoiding `Ω`
does not see, and the decoded frame estimates move by the sign bits of that frame, then the
phase of `V` times the signs of the estimates is the same at both. -/
theorem mono_dCfg_sh_of_dev (E : STower.Circuit Out) (σ : E.L → ℕ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (W' : BFr (ftW E σ).L (ftW E σ).Q)
    (f : {l : E.L // IsLive E l} ⊕ E.Q → W7) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    {G' : E.L → GFault E.Q}
    (hG' : ∀ x ∈ E.prog, (x.1 ∉ Ω → IsTrivF (idealK E x) (G' x.1)) ∧
      (x.1 ∈ Ω → (G' x.1).xb ∈ supF (opSupp x.2) ∧ (G' x.1).zb ∈ supF (opSupp x.2) ∧
        (G' x.1).xa ∈ supF (opSupp x.2) ∧ (G' x.1).za ∈ supF (opSupp x.2)))
    (δ : E.L → Bool) (hδ : ∀ t : Cfg E.L E.Q, V.mono (t + (δ, 0)) = V.mono t)
    (hd : (starFam E σ).dCfg (IsLive E) (W'.sh p) =
      (gfr E G').sh ((starFam E σ).dCfg (IsLive E) p) + (δ, 0))
    (hs : ∀ i, dec ((starFam E σ).e i (W'.sh p) + f i) =
      xor (dec ((starFam E σ).e i p)) ((gfr E G').sBit i)) :
    V.mono ((starFam E σ).dCfg (IsLive E) p) *
        (starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p =
      V.mono ((starFam E σ).dCfg (IsLive E) (W'.sh p)) *
        (starFam E σ).sgE f (flipped E (V.flip, V.pauli.x)) (W'.sh p) := by
  set d := (starFam E σ).dCfg (IsLive E) p
  set P := ((flipped E (V.flip, V.pauli.x)).map
    fun i => if (gfr E G').sBit i then (-1 : ℂ) else 1).prod
  have h1 := sgn_mul_mono_gfr_of_stab hV hG' d
  have h2 := prod_sBit_mul_sgn (gfr E G') (stab_flip_mem_cfgT E Ω V hV) d
  have hsh : V.shiftE d = d + (V.flip, V.pauli.x) := rfl
  rw [hsh, ← h2] at h1
  replace h1 : (gfr E G').sgn d * V.mono ((gfr E G').sh d) =
      V.mono d * (P * (gfr E G').sgn d) := h1
  have hsg : (starFam E σ).sgE f (flipped E (V.flip, V.pauli.x)) (W'.sh p) =
      (starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p * P := by
    simp only [BlockFam.sgE, P, ← List.prod_map_mul, hs, Pi.zero_apply, add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    cases dec ((starFam E σ).e i p) <;> cases (gfr E G').sBit i <;> simp
  have hB : V.mono ((gfr E G').sh d) = V.mono d * P :=
    mul_left_cancel₀ ((gfr E G').sgn_ne_zero d) (by linear_combination h1)
  rw [hd, hδ, hsg, hB]
  linear_combination (-(V.mono d * (starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p)) *
    prod_ite_mul_self (flipped E (V.flip, V.pauli.x)) (gfr E G').sBit

end QHam
