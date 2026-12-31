/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitSteaneKit
import FTQCLean.FT.Generic.KitSteaneBridge
import FTQCLean.FT.ExRec.HilbertMemoryColumns

/-!
# The transversal gadgets of the Steane kit are fault tolerant

The gadgets of the Hadamard, the `CNOT`, the Paulis and the phases of the Steane kit are seven
locations on the data qubits of their blocks. Their Kraus operators satisfy the GPP and GCP of
the code of the blocks with as many faults as faulty locations.

The slices of an operator of the blocks between configurations of the workspaces and states of
the environment (`SteaneKit.kSl`) are operators on the data qubits. A location acting on the
column `i` of the data qubits has slices that are transversal operators with the single
nontrivial column `i` (`SteaneKit.kSl_eq_column`), the column gate times a scalar if the location
is ideal (`SteaneKit.kCol_ideal`). So the slices of a Kraus operator of the gadget lie in the
span of the transversal gadgets with arbitrary operators on the faulty columns
(`SteaneKit.kSl_pOp_mem`), which satisfy the GPP and GCP of the Steane code by Proposition 11.1
(`MemTower.isGaMB_of_mem_span_partG`).

## Main statements

* `SteaneKit.kSl_pOp_mem`: the slices of the Kraus operators of a gadget of seven column
  locations.
* `SteaneKit.steane_had`, `steane_cx`, `steane_pauli`, `steane_phase`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, Proposition 11.1, Section 11.1, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Pointwise

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection EnvSlice

variable {u : Prop}

/-! ### Slices of an operator on blocks with workspaces and an environment -/

section Slices

variable {a : ℕ} {R : Type}

/-- **The configuration of the blocks** with the data `d` and the workspaces `w`. -/
def cfgK (d : Fin a → Fin 7 → F2) (w : Fin a → MemTower.QSpec.WSM) : Fin a × MQ → F2 :=
  fun x => eqW.symm (d x.1, w x.1) x.2

/-- On the data qubits a configuration of the blocks is given by the data. -/
theorem cfgK_dq (d : Fin a → Fin 7 → F2) (w : Fin a → MemTower.QSpec.WSM) (c : Fin a) (k : Fin 7) :
    cfgK d w (c, dq k) = d c k :=
  rfl

/-- Off the data qubits a configuration of the blocks is given by the workspaces. -/
theorem cfgK_nondata (d d' : Fin a → Fin 7 → F2) (w : Fin a → MemTower.QSpec.WSM) (c : Fin a) {z :
  MQ}
    (hz : ∀ k, z ≠ dq k) : cfgK d w (c, z) = cfgK d' w (c, z) := by
  change glM (d c) (w c).1 (w c).2.1 (w c).2.2 z = glM (d' c) (w c).1 (w c).2.1 (w c).2.2 z
  rcases z with ⟨k, i⟩ | p
  · have hk : k ≠ 0 := fun h => hz i (by rw [h]; rfl)
    simp [glM, SteaneCh.gl, hk]
  · rfl

/-- **Two configurations of the blocks have the same workspaces** exactly when they agree off
the data qubits. -/
theorem ws_eq_iff (d d' : Fin a → Fin 7 → F2) (w w' : Fin a → MemTower.QSpec.WSM) :
    w = w' ↔ ∀ c z, (∀ k, z ≠ dq k) → cfgK d w (c, z) = cfgK d' w' (c, z) := by
  refine ⟨fun h c z hz => h ▸ cfgK_nondata d d' w c hz, fun h => funext fun c => ?_⟩
  have e : eqW.symm (d' c, w c) = eqW.symm (d' c, w' c) := funext fun z => by
    by_cases hz : ∃ k, z = dq k
    · obtain ⟨k, rfl⟩ := hz
      rfl
    · push Not at hz
      exact (cfgK_nondata d' d w c hz).trans (h c z hz)
  exact congrArg Prod.snd (eqW.symm.injective e)

variable (a R) in
/-- The register of the blocks and the environment as the data qubits, the workspaces and the
environment. -/
def kE : (Fin a → Fin 7 → F2) × ((Fin a → MemTower.QSpec.WSM) × R) ≃ (Fin a × MQ → F2) × R where
  toFun p := (cfgK p.1 p.2.1, p.2.2)
  invFun q := (fun c => (eqW fun z => q.1 (c, z)).1, fun c => (eqW fun z => q.1 (c, z)).2, q.2)
  left_inv p := by
    obtain ⟨d, w, e⟩ := p
    simp [cfgK]
  right_inv q := by
    obtain ⟨σ, e⟩ := q
    refine Prod.ext (funext fun x => ?_) rfl
    change eqW.symm (eqW fun z => σ (x.1, z)) x.2 = σ x
    rw [Equiv.symm_apply_apply]

/-- **The slice of an operator on the blocks and an environment** between the workspaces and
states of the environment `x` and `y`: an operator on the data qubits. -/
def kSl (x y : (Fin a → MemTower.QSpec.WSM) × R)
    (X : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ) :
    Matrix (Fin a → Fin 7 → F2) (Fin a → Fin 7 → F2) ℂ :=
  Matrix.of fun d d' => X (cfgK d x.1, x.2) (cfgK d' y.1, y.2)

/-- The slices of an operator read through the workspaces of the blocks, as in the GPP and GCP
of the code of the blocks, are the slices `kSl`. -/
theorem of_esl_eq_kSl (w w' : Fin a → MemTower.QSpec.WSM) (e e' : R)
    (X : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ) :
    (Matrix.of fun d d' : Fin a → Fin 7 → F2 =>
      ((esl e e' X).submatrix (Equiv.curry (Fin a) MQ F2).symm
        (Equiv.curry (Fin a) MQ F2).symm) (fun b => eqW.symm (d b, w b))
        (fun b => eqW.symm (d' b, w' b))) = kSl (w, e) (w', e') X :=
  rfl

/-- **The slice of a product** is the sum over the intermediate workspaces and states of the
environment of the products of the slices. -/
theorem kSl_mul [Fintype R] (x y : (Fin a → MemTower.QSpec.WSM) × R)
    (X Y : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ) :
    kSl x y (X * Y) = ∑ z, kSl x z X * kSl z y Y := by
  ext d d'
  simp only [kSl, of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (kE a R).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The slices of the identity. -/
theorem kSl_one [DecidableEq R] (x y : (Fin a → MemTower.QSpec.WSM) × R) :
    kSl x y (1 : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ) =
      (if x = y then (1 : ℂ) else 0) • 1 := by
  ext d d'
  have h : (cfgK d x.1, x.2) = (cfgK d' y.1, y.2) ↔ (d, x) = (d', y) :=
    (kE a R).injective.eq_iff (a := (d, x)) (b := (d', y))
  simp only [kSl, of_apply, Matrix.one_apply, h, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x = y <;> by_cases hd : d = d' <;> simp [hx, hd]

/-- **The column operator of a slice**: the entries between data supported on the column `i`
of the blocks of `S`. -/
def kCol (x y : (Fin a → MemTower.QSpec.WSM) × R)
    (X : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ) (S : Finset (Fin a))
    (i : Fin 7) : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ :=
  Matrix.of fun z z' => kSl x y X (CompiledEC.extC S i z) (CompiledEC.extC S i z')

/-- **The slice of an operator acting on the column `i` of the blocks of `S`** is a transversal
operator with the single nontrivial column `i`. -/
theorem kSl_eq_column {X : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ}
    {S : Finset (Fin a)} {i : Fin 7}
    (hX : ∀ e e' : R, Matrix.IsSupportedOn (X := fun _ : Fin a × MQ => F2) (esl e e' X)
      (S ×ˢ {dq i})) (x y : (Fin a → MemTower.QSpec.WSM) × R) :
    kSl x y X = placeOn (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        (Function.update (fun _ => 1) i (kCol x y X S i))) := by
  ext d d'
  rw [placeOn_apply, DepthOne.transversalOp_update_apply]
  have hmem : ∀ c k, (c, dq k) ∈ S ×ˢ {dq i} ↔ c ∈ S ∧ k = i := fun c k => by
    simp only [mem_product, mem_singleton, dq_injective.eq_iff]
  by_cases hy : ∀ c k, ¬(c ∈ S ∧ k = i) → d c k = d' c k
  · have h1 : ∀ v ∉ S, d v = d' v := fun v hv => funext fun k => hy v k fun h => hv h.1
    have h2 : ∀ k ≠ i, (fun a : {c // c ∈ S} => d a k) = fun a : {c // c ∈ S} => d' a k :=
      fun k hk => funext fun a => hy a k fun h => hk h.2
    rw [ite_eq_left h1, ite_eq_left h2]
    have hext : ∀ (z : Fin a → Fin 7 → F2) c k, ¬(c ∈ S ∧ k = i) →
        CompiledEC.extC S i (fun a : {c // c ∈ S} => z a i) c k = 0 := fun z c k h => by
      simp [CompiledEC.extC, h]
    have hon : ∀ (z : Fin a → Fin 7 → F2) (w : Fin a → MemTower.QSpec.WSM) v, v ∈ S ×ˢ {dq i} →
        cfgK z w v = cfgK (CompiledEC.extC S i fun a : {c // c ∈ S} => z a i) w v := by
      rintro z w ⟨c, q⟩ hv
      simp only [mem_product, mem_singleton] at hv
      obtain ⟨hc, rfl⟩ := hv
      rw [cfgK_dq, cfgK_dq]
      simp [CompiledEC.extC, hc]
    refine (hX x.2 y.2).apply_eq (hon d x.1) (hon d' y.1) fun v hv => ?_
    obtain ⟨c, q⟩ := v
    by_cases hq : ∃ k, q = dq k
    · obtain ⟨k, rfl⟩ := hq
      have hck : ¬(c ∈ S ∧ k = i) := fun h => hv ((hmem c k).2 h)
      change cfgK d x.1 (c, dq k) = cfgK d' y.1 (c, dq k) ↔
        cfgK (CompiledEC.extC S i fun a : {c // c ∈ S} => d a i) x.1 (c, dq k) =
          cfgK (CompiledEC.extC S i fun a : {c // c ∈ S} => d' a i) y.1 (c, dq k)
      rw [cfgK_dq, cfgK_dq, cfgK_dq, cfgK_dq, hext d c k hck, hext d' c k hck]
      exact iff_of_true (hy c k hck) rfl
    · push Not at hq
      rw [cfgK_nondata d (CompiledEC.extC S i fun a : {c // c ∈ S} => d a i) x.1 c hq,
        cfgK_nondata d' (CompiledEC.extC S i fun a : {c // c ∈ S} => d' a i) y.1 c hq]
  · push Not at hy
    obtain ⟨c, k, hck, hne⟩ := hy
    have h0 : kSl x y X d d' = 0 :=
      (hX x.2 y.2).apply_eq_zero (v := (c, dq k))
        (fun h => hck ((hmem c k).1 h).1 ((hmem c k).1 h).2) hne
    rw [h0]
    symm
    split_ifs with h1 h2
    · exfalso
      by_cases hc : c ∈ S
      · exact hne (congrFun (h2 k (hck hc)) ⟨c, hc⟩)
      · exact hne (congrFun (h1 c hc) k)
    · rfl
    · rfl

/-- **The column operator of an ideal location of a column**: the column gate, times an entry
of the environment operator, between equal workspaces. -/
theorem kCol_ideal (x y : (Fin a → MemTower.QSpec.WSM) × R) (S : Finset (Fin a)) (i : Fin 7)
    (G : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (A : Matrix R R ℂ) :
    kCol x y (liftI (colιM S i) G ⊗ₖ A) S i = (if x.1 = y.1 then A x.2 y.2 else 0) • G := by
  have hcomp : ∀ (z : {c // c ∈ S} → F2) (w : Fin a → MemTower.QSpec.WSM),
      cfgK (CompiledEC.extC S i z) w ∘ colιM S i = z := by
    intro z w
    funext c
    simp [colιM, cfgK_dq, CompiledEC.extC, c.property]
  have hoff : ∀ z z' : {c // c ∈ S} → F2, F2.EqOffRange (colιM S i) (cfgK (CompiledEC.extC S i z)
      x.1)
      (cfgK (CompiledEC.extC S i z') y.1) ↔ x.1 = y.1 := by
    intro z z'
    rw [ws_eq_iff (CompiledEC.extC S i z) (CompiledEC.extC S i z')]
    constructor
    · intro hO c q hq
      exact hO (c, q) fun b hb => hq i (congrArg Prod.snd hb).symm
    · rintro hw ⟨c, q⟩ hnot
      by_cases hq : ∃ k, q = dq k
      · obtain ⟨k, rfl⟩ := hq
        have hck : ¬(c ∈ S ∧ k = i) := fun h => hnot ⟨c, h.1⟩ (by simp [colιM, h.2])
        change cfgK _ x.1 (c, dq k) = cfgK _ y.1 (c, dq k)
        rw [cfgK_dq, cfgK_dq]
        simp [CompiledEC.extC, hck]
      · push Not at hq
        exact hw c q hq
  ext z z'
  simp only [kCol, kSl, of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, liftI]
  by_cases h : x.1 = y.1
  · rw [ite_eq_left ((hoff z z').2 h), ite_eq_left h, hcomp, hcomp, mul_comm]
  · rw [ite_eq_right fun h' => h ((hoff z z').1 h'), ite_eq_right h, zero_mul, zero_mul]

/-- **Slices of the locations of a column**: anything if faulty, the column gate if ideal. -/
theorem kSl_mem_colG (S : Finset (Fin a))
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) {X : Matrix ((Fin a × MQ → F2) × R) ((Fin a × MQ → F2) × R) ℂ}
    (hX : ∀ e e' : R, Matrix.IsSupportedOn (X := fun _ : Fin a × MQ => F2) (esl e e' X)
      (S ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A, X = liftI (colιM S i) (V i) ⊗ₖ A) (x y : (Fin a → MemTower.QSpec.WSM) × R)
      :
    kSl x y X ∈ Submodule.span ℂ (colG S V Fs i) := by
  rw [kSl_eq_column hX]
  by_cases hi : i ∈ Fs
  · exact Submodule.subset_span ⟨_, Or.inl hi, rfl⟩
  · obtain ⟨A, rfl⟩ := hid hi
    rw [kCol_ideal, CompiledEC.placeOn_update_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Or.inr rfl, rfl⟩)

/-- **The transversal gadgets on the columns of a list**: the column gate `V i` on the good
columns of the list, anything on its faulty columns, the identity on the other columns. -/
def lstG (S : Finset (Fin a)) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) (l : List (Fin 7)) :
    Set (Matrix (Fin a → Fin 7 → F2) (Fin a → Fin 7 → F2) ℂ) :=
  {M | ∃ W : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ,
    (∀ i, i ∉ l → W i = 1) ∧ (∀ i ∈ l, i ∉ Fs → W i = V i) ∧
      M = placeOn (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2) W)}

/-- A transversal gadget on the columns of a list followed by an operator of a further column
is a transversal gadget on the columns of the longer list. -/
theorem lstG_mul_colG (S : Finset (Fin a))
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    {j : Fin 7} {l : List (Fin 7)} (hj : j ∉ l) :
    lstG S V Fs l * colG S V Fs j ⊆ lstG S V Fs (j :: l) := by
  rintro _ ⟨_, ⟨W, hW1, hW2, rfl⟩, _, ⟨K, hK, rfl⟩, rfl⟩
  refine ⟨Function.update W j K, fun i hi => ?_, fun i hi hiF => ?_, ?_⟩
  · rw [List.mem_cons, not_or] at hi
    rw [Function.update_of_ne hi.1]
    exact hW1 i hi.2
  · by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact hK.resolve_left hiF
    · rw [Function.update_of_ne hij]
      exact hW2 i ((List.mem_cons.1 hi).resolve_left hij) hiF
  · change placeOn _ _ * placeOn _ _ = _
    rw [← placeOn_mul, QCode.transversalOp_mul]
    congr 2
    funext i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self, hW1 i hj, Matrix.one_mul]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij, Matrix.mul_one]

/-- **The slices of the Kraus operators of a gadget of seven column locations** lie in the span
of the transversal gadgets: the location `i` acts on the column `i` of the blocks of `S`, as the
column gate `V i` if it is not faulty. -/
theorem kSl_pOp_mem [Fintype R] [DecidableEq R] (S : Finset (Fin a))
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) {Mm Out : Type}
    {C : CMCircuit 5 (Fin a × MQ → F2) Mm Out} {F : Finset (Fin 7)} (r : C.ViewRealization R F)
    (hloc : ∀ (i : Fin 7) m k (e e' : R), Matrix.IsSupportedOn (X := fun _ : Fin a × MQ => F2)
      (esl e e' (r.op i (C.gate i m) k)) (S ×ˢ {dq i}))
    (hgate : ∀ (i : Fin 7) m o, C.gate i m o = liftI (colιM S i) (V i))
    (s : Mm) (p : r.PIdx (List.finRange 7)) (x y : (Fin a → MemTower.QSpec.WSM) × R) :
    kSl x y (r.pOp (List.finRange 7) s p) ∈ Submodule.span ℂ (partG S V F 7) := by
  have key : ∀ l : List (Fin 7), l.Nodup → ∀ (m : Mm) (q : r.PIdx l) (x y : (Fin a →
    MemTower.QSpec.WSM) × R),
      kSl x y (r.pOp l m q) ∈ Submodule.span ℂ (lstG S V F l) := by
    intro l
    induction l with
    | nil =>
      intro _ m q x y
      change kSl x y 1 ∈ _
      rw [kSl_one]
      refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi List.not_mem_nil, ?_⟩)
      rw [QCode.transversalOp_one, placeOn_one]
    | cons j l ih =>
      intro hl m q x y
      rw [List.nodup_cons] at hl
      change kSl x y (r.pOp l _ q.2 * r.op j (C.gate j m) q.1) ∈ _
      rw [kSl_mul]
      refine Submodule.sum_mem _ fun z _ => ?_
      have h1 := ih hl.2 (C.upd j m (r.outc j (C.gate j m) q.1)) q.2 x z
      have h2 := kSl_mem_colG S V F j (hloc j m q.1) (fun hj => ?_) z y
      · have h3 := Submodule.mul_mem_mul h1 h2
        rw [Submodule.span_mul_span] at h3
        exact Submodule.span_mono (lstG_mul_colG S V F hl.1) h3
      · obtain ⟨A, hA, -⟩ := r.ideal j hj m
        exact ⟨A q.1, (hA q.1).trans (congrArg (· ⊗ₖ A q.1) (hgate j m _))⟩
  refine Submodule.span_mono (fun M hM => ?_) (key _ (List.nodup_finRange 7) s p x y)
  obtain ⟨W, -, hW2, rfl⟩ := hM
  exact ⟨W, fun i hi => absurd i.isLt (by omega), fun i _ hi => hW2 i (List.mem_finRange i) hi,
    rfl⟩

end Slices


/-- **The gadget of the Hadamard is fault tolerant** (Gottesman, Definitions 10.10, 10.11). -/
theorem steane_had (p : (alphabet u).P (SSh.had : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.had : SSh u) p := by
  have : Unique ((alphabet u).O (SSh.had : SSh u)) := inferInstanceAs (Unique Unit)
  apply Kit.gadFTAt_of_isGaMB (t := 1) (steaneKit u) SSh.had p
  intro R _ _ F r hloc e e' s pth
  refine isGaMB_steaneCode (Matrix.isSupportedOn_univ _) fun w w' => ?_
  rw [of_esl_eq_kSl]
  have h7 : ∀ i : Fin 7, fin7 i.val = i := fun i => Fin.ext (fin7_val_of_lt i.isLt)
  set c0 : {c // c ∈ ({0} : Finset (Fin 1))} := ⟨0, Finset.mem_singleton_self 0⟩
  have hU : (Matrix.placeOn (X := fun _ => Fin 1 → F2) ({0} : Finset (Fin 1))
      (place1 c0 (Clifford.hadamard (0 : Fin 1)))).submatrix (eFQ (Fin 1)) (eFQ (Fin 1)) =
      place1 (0 : Fin 1) hadM := by
    rw [placeOn_single, place1_submatrix_eFQ, hadamard_submatrix_eF]
  have key := isGaMB_sCodeF (isGaMB_of_mem_span_partG ({0} : Finset (Fin 1))
    (fun _ => place1 c0 hadM) (fun _ => unitary_place1 c0 hadM_unitary)
    (hU_single 0 hadM _ hU_hadM) F
    (kSl_pOp_mem (a := 1) {0} _ r (fun i m k e e' => (hloc i m k e e').mono ?_)
      (fun i m o => ?_) s pth (w, e) (w', e')))
  · rw [hU, show ({0} : Finset (Fin 1)) = univ by decide] at key
    exact key
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    change ((0 : Fin 1), dq (fin7 i.val)) ∈ _
    rw [h7]
    exact mem_product.2 ⟨mem_singleton_self _, mem_singleton_self _⟩
  · refine (lift_gate_shOf (u := u) (gq SSh.had i.val) (injOK_gq _ _) (cxNe_gq _ _) (p, unc m)
      o).trans (Eq.trans ?_ (liftI_place1 (colιM_injective _ i) c0 hadM).symm)
    change place1 ((0 : Fin 1), dq (fin7 i.val)) hadM = place1 ((0 : Fin 1), dq i) hadM
    rw [h7]

/-- **The gadget of the `CNOT` is fault tolerant.** -/
theorem steane_cx (p : (alphabet u).P (SSh.cx : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.cx : SSh u) p := by
  have : Unique ((alphabet u).O (SSh.cx : SSh u)) := inferInstanceAs (Unique Unit)
  apply Kit.gadFTAt_of_isGaMB (t := 1) (steaneKit u) SSh.cx p
  intro R _ _ F r hloc e e' s pth
  refine isGaMB_steaneCode (Matrix.isSupportedOn_univ _) fun w w' => ?_
  rw [of_esl_eq_kSl]
  have h7 : ∀ i : Fin 7, fin7 i.val = i := fun i => Fin.ext (fin7_val_of_lt i.isLt)
  set a : {c // c ∈ Stab.pairBlocks (0 : Fin 2) 1} := ⟨0, Stab.mem_pairBlocks_left 0 1⟩
  set b : {c // c ∈ Stab.pairBlocks (0 : Fin 2) 1} := ⟨1, Stab.mem_pairBlocks_right 0 1⟩
  have hab : a ≠ b := fun h => absurd (congrArg Subtype.val h) (by decide)
  have key := isGaMB_sCodeF (isGaMB_of_mem_span_partG (Stab.pairBlocks (0 : Fin 2) 1)
    (fun _ => Stab.blkCX a b F2) (fun _ => Stab.blkCX_unitary ZModModule.add_self hab)
    (Stab.blkCX_mul_encoder DepthOne.sFrame DepthOne.sFrame_zbar DepthOne.sFrame_xbar
      DepthOne.sZero hab) F
    (kSl_pOp_mem (a := 2) _ _ r (fun i m k e e' => (hloc i m k e e').mono ?_)
      (fun i m o => ?_) s pth (w, e) (w', e')))
  · rw [show (Matrix.placeOn (X := fun _ => Fin 1 → F2) (Stab.pairBlocks (0 : Fin 2) 1)
        (Stab.blkCX a b (Fin 1 → F2))) = Stab.cxL (0 : Fin 2) 1 from rfl,
      QSpec.cxL_submatrix (show (0 : Fin 2) ≠ 1 by decide),
      show Stab.pairBlocks (0 : Fin 2) 1 = univ by decide] at key
    exact key
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    have hj : ∀ j : Fin 2, (![((0 : Fin 2), dq (fin7 i.val)), ((1 : Fin 2), dq (fin7 i.val))] :
        Fin 2 → Fin 2 × MQ) j ∈ Stab.pairBlocks (0 : Fin 2) 1 ×ˢ {dq i} := by
      intro j
      rw [h7]
      fin_cases j <;> simp
    exact hj j
  · have hc : liftI (colιM (Stab.pairBlocks (0 : Fin 2) 1) i) (Stab.blkCX a b F2) =
        cxQ ((0 : Fin 2), dq i) ((1 : Fin 2), dq i) := by
      rw [← QSpec.cxQ_eq_blkCX, liftI_cxQ (colιM_injective _ i)]
      rfl
    refine (lift_gate_shOf (u := u) (gq SSh.cx i.val) (injOK_gq _ _) (cxNe_gq _ _) (p, unc m)
      o).trans (Eq.trans ?_ hc.symm)
    change cxQ ((0 : Fin 2), dq (fin7 i.val)) ((1 : Fin 2), dq (fin7 i.val)) =
      cxQ ((0 : Fin 2), dq i) ((1 : Fin 2), dq i)
    rw [h7]

/-- **The gadget of a Pauli is fault tolerant.** -/
theorem steane_pauli (p : (alphabet u).P (SSh.pauli : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.pauli : SSh u) p := by
  obtain ⟨px, pz⟩ := p
  have : Unique ((alphabet u).O (SSh.pauli : SSh u)) := inferInstanceAs (Unique Unit)
  apply Kit.gadFTAt_of_isGaMB (t := 1) (steaneKit u) SSh.pauli (px, pz)
  intro R _ _ F r hloc e e' s pth
  refine isGaMB_steaneCode (Matrix.isSupportedOn_univ _) fun w w' => ?_
  rw [of_esl_eq_kSl]
  have h7 : ∀ i : Fin 7, fin7 i.val = i := fun i => Fin.ext (fin7_val_of_lt i.isLt)
  set c0 : {c // c ∈ ({0} : Finset (Fin 1))} := ⟨0, Finset.mem_singleton_self 0⟩
  have key := isGaMB_sCodeF (isGaMB_of_mem_span_partG ({0} : Finset (Fin 1))
    (fun _ => place1 c0 (xzMat px pz)) (fun _ => unitary_place1 c0 (conjTranspose_xzMat_mul_self px
      pz))
    (hU_single 0 _ _ (hU_pauliM px pz)) F
    (kSl_pOp_mem (a := 1) {0} _ r (fun i m k e e' => (hloc i m k e e').mono ?_)
      (fun i m o => ?_) s pth (w, e) (w', e')))
  · rw [placeOn_single, place1_submatrix_eFQ, pauliL_submatrix_eF,
      show ({0} : Finset (Fin 1)) = univ by decide] at key
    exact key
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    change ((0 : Fin 1), dq (fin7 i.val)) ∈ _
    rw [h7]
    exact mem_product.2 ⟨mem_singleton_self _, mem_singleton_self _⟩
  · refine (lift_gate_shOf (u := u) (gq SSh.pauli i.val) (injOK_gq _ _) (cxNe_gq _ _)
      ((px, pz), unc m) o).trans (Eq.trans ?_ (liftI_place1 (colιM_injective _ i) c0 _).symm)
    change place1 ((0 : Fin 1), dq (fin7 i.val)) (xzMat px pz) =
      place1 ((0 : Fin 1), dq i) (xzMat px pz)
    rw [h7]

/-- **The gadget of a phase is fault tolerant.** -/
theorem steane_phase (p : (alphabet u).P (SSh.phase : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.phase : SSh u) p := by
  have : Unique ((alphabet u).O (SSh.phase : SSh u)) := inferInstanceAs (Unique Unit)
  obtain ⟨c, rfl⟩ : ∃ c : ZMod 4, c = p := ⟨p, rfl⟩
  apply Kit.gadFTAt_of_isGaMB (t := 1) (steaneKit u) SSh.phase c
  intro R _ _ F r hloc e e' s pth
  refine isGaMB_steaneCode (Matrix.isSupportedOn_univ _) fun w w' => ?_
  rw [of_esl_eq_kSl]
  have h7 : ∀ i : Fin 7, fin7 i.val = i := fun i => Fin.ext (fin7_val_of_lt i.isLt)
  set c0 : {c // c ∈ ({0} : Finset (Fin 1))} := ⟨0, Finset.mem_singleton_self 0⟩
  have key := isGaMB_sCodeF (isGaMB_of_mem_span_partG ({0} : Finset (Fin 1))
    (fun _ => place1 c0 (phaseM (-c)))
    (fun _ => unitary_place1 c0 (phaseM_unitary (-c)))
    (hU_single 0 _ _ (hU_phaseM c)) F
    (kSl_pOp_mem (a := 1) {0} _ r (fun i m k e e' => (hloc i m k e e').mono ?_)
      (fun i m o => ?_) s pth (w, e) (w', e')))
  · rw [placeOn_single, place1_submatrix_eFQ, phaseL_submatrix_eF,
      show ({0} : Finset (Fin 1)) = univ by decide] at key
    exact key
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    change ((0 : Fin 1), dq (fin7 i.val)) ∈ _
    rw [h7]
    exact mem_product.2 ⟨mem_singleton_self _, mem_singleton_self _⟩
  · refine (lift_gate_shOf (u := u) (gq SSh.phase i.val) (injOK_gq _ _) (cxNe_gq _ _) (c, unc m)
      o).trans (Eq.trans ?_ (liftI_place1 (colιM_injective _ i) c0 _).symm)
    change place1 ((0 : Fin 1), dq (fin7 i.val)) (phaseM (-c)) =
      place1 ((0 : Fin 1), dq i) (phaseM (-c))
    rw [h7]

end SteaneKit

end HilbertMB
