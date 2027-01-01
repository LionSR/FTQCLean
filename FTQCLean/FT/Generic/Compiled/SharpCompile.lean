/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.InjLevel
import FTQCLean.FT.Generic.CoherentNoise.Confined

/-!
# Confined final states under one level of the Steane code

Gottesman, Sections 14.4 and 15.8.3. A realization of the compiled circuit is, after the *-decoder
of the blocks, a realization of the original circuit whose faults are confined to the bad extended
rectangles (Lemma 14.5, `HilbertMB.MemTower.QSpec.exists_simI`). This file states the relation for
the final states, not only for the outcome distributions, and derives that common subspaces for the
final states of the original circuit, with one outcome law, give such subspaces for the compiled
circuit: a vector on the qubits of the blocks and their workspaces is good if, for every
configuration of the workspaces and every syndrome, the logical part of the decoded vector is good.

The injections of magic states are included; the locations of their encoders are fragile
(`HilbertMB.MemTower.QSpec.badSetI`).

## Main statements

* `HilbertMB.MemTower.QSpec.exists_simI_state`: **Lemma 14.5 for the final states**.
* `HilbertMB.MemTower.QSpec.SharpOn.compile`: the outcome law passes to the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Sections 14.4.2 and 15.8.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ### The decoder on vectors -/

/-- **The register of the compiled circuit** as the workspaces of the blocks and their data
qubits. -/
def asmE (Q : Type) : (Q → QSpec.WSM) × (Q → Fin 7 → F2) ≃ (Q × MQ → F2) where
  toFun p := fun x => ((eqM Unit) (p.2 x.1, (p.1 x.1, ()))).1 x.2
  invFun σ := (fun q => ((eqM Unit).symm (fun y => σ (q, y), ())).2.1,
    fun q => ((eqM Unit).symm (fun y => σ (q, y), ())).1)
  left_inv p := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · exact congrArg (fun z => z.2.1) ((eqM Unit).symm_apply_apply (p.2 q, (p.1 q, ())))
    · exact congrArg (fun z => z.1) ((eqM Unit).symm_apply_apply (p.2 q, (p.1 q, ())))
  right_inv σ := by
    funext x
    exact congrFun (congrArg Prod.fst ((eqM Unit).apply_symm_apply (fun y => σ (x.1, y), ()))) x.2

omit [Fintype Q] [DecidableEq Q] in
/-- The Hamming decodings of the data qubits. -/
theorem memDecQ_asmE (p : (Q → QSpec.WSM) × (Q → Fin 7 → F2)) :
    memDecQ (asmE Q p) = fun q => decodeBit (p.2 q) :=
  rfl

/-- **The decoded vector at a configuration of the workspaces and at a syndrome**, on the logical
register. -/
noncomputable def decVec (w : Q → QSpec.WSM) (κ : Q → κS → F2) :
    ((Q × MQ → F2) → ℂ) →ₗ[ℂ] ((Q → F2) → ℂ) :=
  (LinearMap.funLeft ℂ ℂ fun x => (x, κ)) ∘ₗ (sCodeF.gDec Q).mulVecLin ∘ₗ
    LinearMap.funLeft ℂ ℂ fun y => asmE Q (w, y)

theorem decVec_apply (w : Q → QSpec.WSM) (κ : Q → κS → F2) (v : (Q × MQ → F2) → ℂ) (x : Q → F2) :
    decVec w κ v x = (sCodeF.gDec Q *ᵥ fun y => v (asmE Q (w, y))) (x, κ) :=
  rfl

/-- **The good vectors of the compiled circuit**: at every configuration of the workspaces and every
syndrome the logical part of the decoded vector is good at the decoded memory. -/
noncomputable def decSub (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) (m : Q × MQ → F2) :
    Submodule ℂ ((Q × MQ → F2) → ℂ) :=
  ⨅ (w : Q → QSpec.WSM) (κ : Q → κS → F2), (E (memDecQ m)).comap (decVec w κ)

theorem mem_decSub {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} {m : Q × MQ → F2}
    {v : (Q × MQ → F2) → ℂ} : v ∈ decSub E m ↔ ∀ w κ, decVec w κ v ∈ E (memDecQ m) := by
  simp only [decSub, Submodule.mem_iInf, Submodule.mem_comap]

/-- **The transversal readout of superpositions** (Gottesman, Section 12.3): the Gram form of two
vectors on the words of the data qubits with the Hamming decodings `x` is, summed over the
syndromes, the Gram form of the decoded vectors at the logical readout `x`. -/
theorem sum_star_mul_decode (a b : (Q → Fin 7 → F2) → ℂ) (x : Q → F2) :
    ∑ y with (fun q => decodeBit (y q)) = x, star (a y) * b y =
      ∑ κ, star ((sCodeF.gDec Q *ᵥ a) (x, κ)) * (sCodeF.gDec Q *ᵥ b) (x, κ) := by
  have h := sum_sCodeF_conj x (vecMulVec b (star a))
  have h1 : sCodeF.gDec Q * vecMulVec b (star a) * (sCodeF.gDec Q)ᴴ =
      vecMulVec (sCodeF.gDec Q *ᵥ b) (star (sCodeF.gDec Q *ᵥ a)) := by
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rw [h1] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr (filter_congr fun y _ => funext_iff) fun y _ => ?_
    rw [vecMulVec_apply, Pi.star_apply, mul_comm]
  · exact sum_congr rfl fun κ _ => by rw [vecMulVec_apply, Pi.star_apply, mul_comm]

/-- The Gram form of two vectors of the compiled circuit on a set of decoded readouts, through the
decoded vectors. -/
theorem sum_star_mul_decVec {Out : Type} [DecidableEq Out] (rd : (Q → F2) → Out) (o : Out)
    (v v' : (Q × MQ → F2) → ℂ) :
    ∑ σ with rd (memDecQ σ) = o, star (v σ) * v' σ =
      ∑ w, ∑ κ, ∑ x with rd x = o, star (decVec w κ v x) * decVec w κ v' x := by
  rw [sum_filter, ← (asmE Q).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  simp only [decVec_apply]
  simp_rw [← sum_star_mul_decode]
  rw [← sum_filter_fiber (fun (y : Q → Fin 7 → F2) q => decodeBit (y q)) rd o
    fun y => star (v (asmE Q (w, y))) * v' (asmE Q (w, y)), sum_filter]
  rfl

namespace QSpec

variable {n : ℕ} {Out : Type} (A : QSpec Q n Out)

/-- **The outcome law passes to the good vectors of the compiled circuit.** -/
theorem HasLaw.decSub [DecidableEq Out] {A : QSpec Q n Out}
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} {τ : Out → ℝ} (h : A.HasLaw E τ) :
    A.compile.HasLaw (MemTower.decSub E) τ := by
  intro m v hv v' hv' o
  have h1 := sum_star_mul_decVec (A.read (memDecQ m)) o v v'
  have h2 := sum_star_mul_decVec (fun _ => ()) () v v'
  simp only [filter_true] at h2
  refine h1.trans ?_
  rw [h2, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun κ _ => h _ _ (mem_decSub.1 hv w κ) _ (mem_decSub.1 hv' w κ) o

/-! ### Lemma 14.5 for the final states -/

section State

set_option synthInstance.maxSize 256

/-- **Lemma 14.5 for the final states** (Gottesman, Section 14.4.2): a realization of the compiled
circuit with faults `F'` is simulated by a realization of the circuit with faults in `badSetI F'`
whose final state is, at every memory, the decoded final state, summed over the memories with this
decoded memory. -/
theorem exists_simI_state {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    ∃ r0 : A.circuit.ViewLocalRealization A.blk (Sb Eb) (A.badSetI F'),
      r0.toViewRealization.toRealization.state (n + 2) = fun d => Wd Q e₀ *
        fibreSum memDecQ (r.toViewRealization.toRealization.state (A.nc + 2)) d * (Wd Q e₀)ᴴ := by
  classical
  have hsub : ∀ j, j ∉ A.badSetI F' → j ∉ A.badSet F' := fun j hj h =>
    hj (mem_union_left _ h)
  let G : ∀ j, j ∉ A.badSetI F' → CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose
  have hG : ∀ j hj, (G j hj).Pf =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose_spec
  refine ⟨CMCircuit.simView (A.decRect e₀ r (A.procCut F')) (A.badSetI F') G (env0 r.env)
    (env0_psd r.env_psd) (env0_trace r.env_trace), ?_⟩
  refine (CMCircuit.simView_state (ρ0 := A.rho0 r) (A.decRect e₀ r (A.procCut F'))
    (A.badSetI F') G rfl (fun j hj d => by
      rw [hG j hj]
      exact gFilt_mul_eq _ _ _ _ fun b hb => A.leadInv Eb e₀ F' r j (hsub j hj) b hb d)
      (n + 2)).trans ?_
  rw [A.state_decRect e₀ r (A.procCut F') (n + 2), A.rawState_final r (A.procCut F'),
    ← A.fibreSum_state_final (A.procCut F') r]

/-- **The decoder of the blocks with their environments, column by column**, is `decVec` at the
configuration of the environments. -/
theorem Wd_mul_apply {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) {γ : Type}
    (R : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) γ ℂ) (x : Q → F2) (w : Q → WSM)
    (κ : Q → κS → F2) (e : Q × MQ → Eb) (c : γ) :
    (Wd Q e₀ * R) (x, fun q => (κ q, (w q, fun y => e (q, y)))) c =
      decVec w κ (fun σ => R (σ, e) c) x := by
  rw [decVec_apply, Matrix.mul_apply, ← (blkM Q Eb).sum_comp]
  simp only [Wd, submatrix_apply, id, Equiv.symm_apply_apply, gDec_envExt, kroneckerMap_apply]
  rw [← (BlockCode.pairEquiv Q (Fin 7 → F2) (EM Eb)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single fun q => (w q, fun y => e (q, y))]
  · rw [Matrix.one_apply, ite_eq_left (by rfl), mul_one]
    rfl
  · intro b _ hb
    rw [Matrix.one_apply, ite_eq_right (fun h => hb h.symm), mul_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- If the logical parts of the columns of the decoded state are in a subspace, so are the decoded
vectors of the columns of the state. -/
theorem decVec_mem_of_conj {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {R : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    {E : Submodule ℂ ((Q → F2) → ℂ)}
    (h : ∀ s z, (fun x => (Wd Q e₀ * R * (Wd Q e₀)ᴴ) (x, s) z) ∈ E) (w : Q → WSM)
    (κ : Q → κS → F2) (e : Q × MQ → Eb) (c : (Q × MQ → F2) × (Q × MQ → Eb)) :
    decVec w κ (fun σ => R (σ, e) c) ∈ E := by
  have he : decVec w κ (fun σ => R (σ, e) c) = ∑ z, Wd Q e₀ z c • fun x =>
      (Wd Q e₀ * R * (Wd Q e₀)ᴴ) (x, fun q => (κ q, (w q, fun y => e (q, y)))) z := by
    funext x
    rw [← Wd_mul_apply e₀ R x w κ e c]
    conv_lhs => rw [← Matrix.mul_one (Wd Q e₀ * R), ← Wd_isometry Q e₀, ← Matrix.mul_assoc,
      Matrix.mul_apply]
    rw [Finset.sum_apply]
    exact sum_congr rfl fun z _ => mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (h _ z)

end State

/-- **The outcome law passes to the compiled circuit** (Gottesman, Lemma 14.5): a fault path is good
if its bad extended rectangles form a good fault path. -/
theorem SharpOn.compile [Nonempty Q] [DecidableEq Out] {A : QSpec Q n Out}
    {𝒢 : Set (Finset (Fin (n + 2)))} {τ : Out → ℝ} (h : A.SharpOn 𝒢 τ) :
    A.compile.SharpOn {Φ | A.badSetI Φ ∈ 𝒢} τ := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨MemTower.decSub E, hE.decSub, fun Φ hΦ r m e z => mem_decSub.2 fun w κ => ?_⟩
  obtain ⟨f⟩ := Matrix.nonempty_of_trace_eq_one _ r.real.toViewRealization.env_trace
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let e₀ : EM r.Eb := (0, fun _ => f (q₀, dq 0))
  obtain ⟨r0, h0⟩ := A.exists_simI_state e₀ r.real
  let R := r.real.toViewRealization.toRealization.state (A.nc + 2)
  have h3 : ∀ e' z', (fun σ => fibreSum memDecQ R (memDecQ m) (σ, e') z') ∈
      (E (memDecQ m)).comap (decVec w κ) := fun e' z' =>
    decVec_mem_of_conj e₀ (fun s z => (congrArg (fun ρ => (fun x => ρ (memDecQ m) (x, s) z) ∈
      E (memDecQ m)) h0).mp (h _ hΦ ⟨Sb r.Eb, r0⟩ (memDecQ m) s z)) w κ e' z'
  exact col_mem_of_sum (ι := Q × MQ → F2) (A := R) (i := m) (fun m' _ =>
      r.real.toViewRealization.toRealization.posSemidef_state (A.nc + 2) m') h3
    (mem_filter.2 ⟨mem_univ m, rfl⟩) e z

end QSpec

end MemTower

end HilbertMB
