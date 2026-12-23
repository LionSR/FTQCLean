/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.MarkedTarget
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryTargetPartition

/-!
# Sequential factories feeding distinct recovery copies

The second factory can act on a live reference correlated with the
data and the first factory word. Its actual operator is tensored
with the identity on both of those existing words. True reports
from the sources and the later recovery are never identified.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryTargetPair

open JointExtractionFault FactoryInitialization FactoryInstrumentBoundary PreparedFactory
open FactoryMarkedTarget RecoveryTargetPartition
open RecoveryFaultLocations (Schedule)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R A F G : Type} [DecidableEq I]
variable {p : ℕ}

local notation "W" => I → ZMod p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "Prior" => (R × W) × W
local notation "Out" => R × JointExtractionFault.Output I p
local notation "J" j:arg k:arg => ({j, k} : Finset I)
local notation "Live" j:arg k:arg => ({i : I // i ∈ J j k} → W)
local notation "Payload" j:arg k:arg => (R × W) × Live j k

/-- Two distinct copy names are two independent basis coordinates,
not a diagonal use of the same quantum word. -/
def pairWords (j k : I) (hjk : j ≠ k) : W × W ≃ Live j k where
  toFun w := fun i => if i.val = j then w.1 else w.2
  invFun w := (w ⟨j, by simp⟩, w ⟨k, by simp⟩)
  left_inv w := by simp [Ne.symm hjk]
  right_inv w := by
    funext i
    rcases i with ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      simp
    · obtain rfl := Finset.mem_singleton.mp h
      simp [Ne.symm hjk]

theorem pairWords_first (j k : I) (hjk : j ≠ k) (w : W × W) :
    pairWords j k hjk w ⟨j, by simp⟩ = w.1 := by
  simp [pairWords]

theorem pairWords_second (j k : I) (hjk : j ≠ k) (w : W × W) :
    pairWords j k hjk w ⟨k, by simp⟩ = w.2 := by
  simp [pairWords, Ne.symm hjk]

/-- The second source reads the reference and produces one word; the
previous data and marked word are only permuted between layouts. -/
def inputLayout : Prior ≃ R × (W × W) := Equiv.prodAssoc R W W

def outputLayout (j k : I) (hjk : j ≠ k) : Payload j k ≃ (W × R) × (W × W) where
  toFun y := ((y.2 ⟨k, by simp⟩, y.1.1), (y.1.2, y.2 ⟨j, by simp⟩))
  invFun y := ((y.1.2, y.2.1), pairWords j k hjk (y.2.2, y.1.1))
  left_inv y := by
    change (y.1, pairWords j k hjk ((pairWords j k hjk).symm y.2)) = y
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    simp only [pairWords_first, pairWords_second]

variable [Fintype I] [Fact p.Prime]

/-- Extend the second factory across the two existing words. It
need not be complete, and the old payload need not be separable. -/
noncomputable abbrev extend (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) :
    KrausFamily Prior (Payload j k) :=
  ⟨L.Index, fun i => (L.op i ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
    (outputLayout j k hjk) inputLayout⟩

omit [Fact p.Prime] in
theorem extend_op_apply (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R))
    (i : L.Index) (y : Payload j k) (z : Prior) :
    (extend j k hjk L).op i y z =
      L.op i (y.2 ⟨k, by simp⟩, y.1.1) z.1.1 *
        (1 : Matrix (W × W) (W × W) ℂ) (y.1.2, y.2 ⟨j, by simp⟩) (z.1.2, z.2) := rfl

variable [Fintype R]

theorem extend_gram (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) (i : L.Index) :
    ((extend j k hjk L).op i)ᴴ * (extend j k hjk L).op i =
      (((L.op i)ᴴ * L.op i) ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
        inputLayout inputLayout := by
  let V : Matrix ((W × R) × (W × W)) (R × (W × W)) ℂ :=
    L.op i ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)
  change (V.submatrix (outputLayout j k hjk) inputLayout)ᴴ *
    (V.submatrix (outputLayout j k hjk) inputLayout) = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _
    inputLayout (outputLayout j k hjk) inputLayout]
  exact congrArg (fun M : Matrix (R × (W × W)) (R × (W × W)) ℂ =>
    M.submatrix inputLayout inputLayout) (gram_tensorIdentity (L.op i))

theorem extend_effect (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) :
    (extend j k hjk L).effect =
      (L.effect ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix inputLayout inputLayout := by
  ext a b
  change (∑ i, (((extend j k hjk L).op i)ᴴ * (extend j k hjk L).op i)) a b =
    (∑ i, (L.op i)ᴴ * L.op i) (inputLayout a).1 (inputLayout b).1 *
      (1 : Matrix (W × W) (W × W) ℂ) (inputLayout a).2 (inputLayout b).2
  simp only [Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun M : Matrix Prior Prior ℂ => M a b) (extend_gram j k hjk L i)

theorem extend_isTP [DecidableEq R] (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R))
    (hL : L.IsTP) : (extend j k hjk L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, extend_effect,
    KrausFamily.isTP_iff_effect_eq_one.mp hL, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- Compose on the real, retained first outcome, with no fresh
reference or replacement of the first supplied word. -/
noncomputable abbrev prepare (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior)
    (first : K.Index → F) (L : F → KrausFamily R (W × R)) : KrausFamily A (Payload j k) :=
  onOutcome K first (fun f => extend j k hjk (L f))

/-- The shared live reference is contracted coherently between factories.
Only the old data and first word are fixed by the identity wires. -/
theorem prepare_op_apply (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior)
    (first : K.Index → F) (L : F → KrausFamily R (W × R)) (i : K.Index)
    (l : (L (first i)).Index) (a : A) (r : R) (x u v : W) :
    (prepare j k hjk K first L).op ⟨i, l⟩ ((r, x), pairWords j k hjk (u, v)) a =
      ∑ t : R, (L (first i)).op l (v, r) t * K.op i ((t, x), u) a := by
  classical
  let y : Payload j k := ((r, x), pairWords j k hjk (u, v))
  change (∑ z : Prior, (extend j k hjk (L (first i))).op l y z * K.op i z a) = _
  rw [← Equiv.sum_comp (inputLayout (I := I) (p := p) (R := R)).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  have entry (w : W × W) :
      (extend j k hjk (L (first i))).op l y (inputLayout.symm (t, w)) *
        K.op i (inputLayout.symm (t, w)) a =
        if w = (x, u) then (L (first i)).op l (v, r) t * K.op i ((t, x), u) a
        else 0 := by
    rw [extend_op_apply]
    change ((L (first i)).op l ((pairWords j k hjk (u, v)) ⟨k, by simp⟩, r) t *
      (1 : Matrix (W × W) (W × W) ℂ) (x, (pairWords j k hjk (u, v)) ⟨j, by simp⟩) w) *
      K.op i ((t, w.1), w.2) a = _
    rw [pairWords_first, pairWords_second]
    by_cases hw : w = (x, u)
    · subst w
      simp only [Matrix.one_apply_eq, mul_one, ite_true]
    · simp only [Matrix.one_apply_ne (Ne.symm hw), mul_zero, zero_mul, ite_eq_right hw]
  simp only [entry, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Each earlier outcome has its own continuation and effect; no
trace-preservation or independence hypothesis is hidden here. -/
theorem prepare_firstEffect [DecidableEq F] (j k : I) (hjk : j ≠ k)
    (K : KrausFamily A Prior) (first : K.Index → F) (L : F → KrausFamily R (W × R)) (f : F) :
    reportEffect (prepare j k hjk K first L) (fun i => first i.1) f =
      ∑ i with first i = f, (K.op i)ᴴ *
        (((L f).effect ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
          inputLayout inputLayout) * K.op i := by
  exact (onOutcome_reportEffect K first (fun f => extend j k hjk (L f)) f).trans (by
    rw [extend_effect])

variable [DecidableEq R]

/-- Send the pair through the compiled addressed circuit, allocating
the complement only. The two source indices remain distinguishable. -/
noncomputable abbrev run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G) : KrausFamily A Out :=
  RecoveryTargetPartition.append s C q b (J j k) (prepare j k hjk K first L)
    (fun i => (first i.1, second (first i.1) i.2))

theorem run_pairEffect [DecidableEq F] [DecidableEq G]
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G) (f : F × G) :
    reportEffect (run s C q b j k hjk K first L second)
      (fun i => (first i.1.1, second (first i.1.1) i.1.2)) f =
      reportEffect (prepare j k hjk K first L) (fun i => (first i.1, second (first i.1) i.2)) f :=
  append_reportEffect s C q b (J j k) (prepare j k hjk K first L) _ f

/-- Fixed source and recovery alternatives compose on the full
matrix, retaining all off-diagonal terms in the true raw sector. -/
theorem run_branch_entry [Fintype A]
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G)
    (ρ : Matrix A A ℂ) (i : K.Index) (l : (L (first i)).Index) (f : Raw) (y y' : Out) :
    branch (run s C q b j k hjk K first L second) ρ ⟨⟨i, l⟩, ⟨(), f⟩⟩ y y' =
      if PrivateReports.readRaw y.2 = f ∧ PrivateReports.readRaw y'.2 = f then
        (toMatrix s C q b (J j k) *
          branch (extend j k hjk (L (first i))) (branch K ρ i) l *
          (toMatrix s C q b (J j k))ᴴ : Matrix Out Out ℂ) y y' else 0 := by
  rw [append_branch_entry]
  rw [show branch (prepare j k hjk K first L) ρ ⟨i, l⟩ =
    branch (extend j k hjk (L (first i))) (branch K ρ i) l from
    bind_branch K (fun i => extend j k hjk (L (first i))) ρ i l]

section Native

local notation "Work" => TailOutput R I p

/-- The actual rotated terminal family, not a selected ideal ket. -/
noncomputable abbrev nativeSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit (ZMod p)) : KrausFamily R (W × R) :=
  let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
  rotateSource p α ha h₀ (terminal p P)

/-- A two-source native dit recovery keeps both actual verifier
reports. Either initializer disturbance can act on a different
point in its own factory; no correction guarantee is asserted here. -/
noncomputable abbrev ditFromFactories (s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K₁ K₂ : KrausFamily PUnit (ZMod p)) (b : W) (j k : I) (hjk : j ≠ k) :
    KrausFamily (R × W) Out :=
  let P₁ : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e₁ l₁ K₁
  let P₂ : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e₂ l₂ K₂
  run s (reedSolomon α (d + 1)) d b j k hjk
    (supply p (nativeSource α ha h₀ e₁ l₁ K₁)) (report p P₁)
    (fun _ => nativeSource α ha h₀ e₂ l₂ K₂) (fun _ => report p P₂)

/-- At fixed native alternatives, the marked pair lies in the span
of products of its two one-site target error spaces. The actual
coefficients are a coherent sum over one shared intermediate reference,
not two unrelated marginals and not a probabilistic mixture. -/
theorem native_pair_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K₁ K₂ : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K₁).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ K₂).Index)
    (a r : R) (x y : W) :
    let V₁ : KrausFamily R (W × R) := nativeSource α ha h₀ e₁ l₁ K₁
    let V₂ : KrausFamily R (W × R) := nativeSource α ha h₀ e₂ l₂ K₂
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    let M := prepare j k hjk (supply p V₁) (fun _ => ()) (fun _ => V₂)
    ∃ f g : R → W → ℂ, (∀ t, SelectedSupport p S (f t)) ∧
      (∀ t, SelectedSupport p S (g t)) ∧ ∀ u v : W,
      M.op ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) =
        (1 : Matrix W W ℂ) y x * ∑ t, f t u * g t v := by
  intro V₁ V₂ S M
  refine ⟨fun t u => V₁.op i (u, t) a, fun t v => V₂.op l (v, r) t, ?_, ?_, ?_⟩
  · intro t
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e₁ l₁ K₁ i a t
  · intro t
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e₂ l₂ K₂ l t r
  · intro u v
    change (prepare j k hjk (supply p V₁) (fun _ => ()) (fun _ => V₂)).op
      ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) = _
    rw [prepare_op_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change V₂.op l (v, r) t * (V₁.op i (u, t) a * (1 : Matrix W W ℂ) y x) =
      (1 : Matrix W W ℂ) y x * (V₁.op i (u, t) a * V₂.op l (v, r) t)
    ring

end Native

end FTQCLean.AharonovBenOr.FactoryTargetPair
