/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessConverse

/-!
# Reading one of two outputs in each coordinate

A product extension produces a pair of systems per site. Select the
first or second independently at each coordinate. The configuration
space seen by two selectors in common has dimension `d^a`, where `a`
counts agreements between selectors, regardless of the channel input.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {K X A B : Type} [Fintype A]

/-- Trace the first component in a specified decomposition of the output. -/
def readout (e : X ≃ A × B) (Ω : KrausFamily K X) : KrausFamily K B :=
  ⟨A × Ω.Index,fun j => (Ω.op j.2).submatrix (fun b => e.symm (j.1,b)) id⟩

variable [Fintype K]

theorem map_readout (e : X ≃ A × B) (Ω : KrausFamily K X) (ρ : Matrix K K ℂ) (b b' : B) :
    (readout e Ω).map ρ b b' = ∑ a, Ω.map ρ (e.symm (a,b)) (e.symm (a,b')) := by
  simp only [KrausFamily.map_apply,Matrix.sum_apply,readout,Matrix.mul_apply,submatrix_apply,
    conjTranspose_apply,Fintype.sum_prod_type,id]

variable [Fintype B]

theorem energy_readout [DecidableEq K] (e : X ≃ A × B) (Ω : KrausFamily K X) (D : KrausFamily B K) :
    entFidelity (D.comp (readout e Ω)).map =
      vecNormSq (apply e D (input Ω)) / (Fintype.card K : ℝ) ^ 2 := by
  rw [entFidelity_map]
  congr 1
  change (∑ p : D.Index × A × Ω.Index,
    Complex.normSq (D.op p.1 * ((readout e Ω).op p.2)).trace) = _
  simp only [Fintype.sum_prod_type,vecNormSq_eq_sum_norm_sq,Complex.sq_norm,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,readout,submatrix_apply,id,apply,input]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]

variable {ι β : Type}

/-- `false` selects the first output, `true` selects the second.
The discarded configuration comes first in the result. -/
def select (β : Type) (s : ι → Bool) : (ι → β × β) ≃ (ι → β) × (ι → β) where
  toFun x := (fun i => if s i then (x i).1 else (x i).2,
    fun i => if s i then (x i).2 else (x i).1)
  invFun p i := if s i then (p.1 i,p.2 i) else (p.2 i,p.1 i)
  left_inv x := by funext i; cases h : s i <;> simp [h]
  right_inv p := by
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [h]

/-- Sites on which the two selectors agree. -/
abbrev Same (s t : ι → Bool) := {i // s i = t i}

/-- Sites on which the two selectors see disjoint outputs. -/
abbrev Different (s t : ι → Bool) := {i // s i ≠ t i}

def selectionRegions (β : Type) (s t : ι → Bool) :
    Regions (select β s) (select β t) (Different s t → β) (Different s t → β)
      (Same s t → β) (Same s t → β) where
  lostLeft := (Equiv.piEquivPiSubtypeProd (fun i => s i = t i) (fun _ => β)).symm
  lostRight := (Equiv.piEquivPiSubtypeProd (fun i => s i = t i) (fun _ => β)).symm
  seenLeft := (Equiv.piEquivPiSubtypeProd (fun i => s i = t i) (fun _ => β)).symm
  seenRight := (Equiv.piEquivPiSubtypeProd (fun i => s i = t i) (fun _ => β)).symm
  agree y u w v := by
    apply Prod.ext <;> funext i <;>
      simp only [select,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
        Equiv.piEquivPiSubtypeProd_symm_apply] <;>
      split_ifs <;> grind

section Products

variable [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [Fintype β]

/-- Each selector sees the product of its one-site marginals. -/
theorem pi_readout {s : ι → Bool} {Γ : ι → KrausFamily α (β × β)} {N : ι → KrausFamily α β}
    (h : ∀ i ρ b b', ∑ c, (Γ i).map ρ (if s i then (c, b) else (b, c))
      (if s i then (c, b') else (b', c)) = (N i).map ρ b b') :
    (readout (select β s) (KrausFamily.pi Γ)).map = (KrausFamily.pi N).map := by
  classical
  refine IndependentNoise.linearMap_ext_single fun x x' => ?_
  ext b b'
  rw [map_readout,Matrix.single_one_eq_piKron,KrausFamily.map_pi_piKron,
    KrausFamily.map_pi_piKron]
  simp only [select,Equiv.coe_fn_symm_mk,piKron_apply,← h]
  exact (Fintype.prod_sum fun i (c : β) => (Γ i).map (Matrix.single (x i) (x' i) 1)
    (if s i then (c, b i) else (b i,c)) (if s i then (c, b' i) else (b' i,c))).symm

theorem pi_readout_comp {s : ι → Bool} {Γ : ι → KrausFamily α (β × β)}
    {N : ι → KrausFamily α β} (enc : KrausFamily K (ι → α))
    (h : ∀ i ρ b b', ∑ c, (Γ i).map ρ (if s i then (c, b) else (b, c))
      (if s i then (c, b') else (b', c)) = (N i).map ρ b b') :
    (readout (select β s) ((KrausFamily.pi Γ).comp enc)).map =
      ((KrausFamily.pi N).comp enc).map := by
  refine LinearMap.ext fun ρ => ?_
  rw [KrausFamily.map_comp,← pi_readout h]
  ext b b'
  simp only [map_readout,KrausFamily.map_comp]

end Products

section Padding

variable {α : Type} [Fintype α] [DecidableEq β]

/-- Append a fixed output on the second register. -/
def pad (G : KrausFamily α β) (z : β) : KrausFamily α (β × β) :=
  ⟨G.Index,fun j => Matrix.of fun b x => if b.2 = z then G.op j b.1 x else 0⟩

theorem pad_apply (G : KrausFamily α β) (z b c b' : β) (ρ : Matrix α α ℂ) :
    (pad G z).map ρ (b,c) (b',c) = if c = z then G.map ρ b b' else 0 := by
  by_cases hc : c = z <;> simp [KrausFamily.map_apply,Matrix.sum_apply,pad,
    Matrix.mul_apply,conjTranspose_apply,hc]

variable [Fintype β]

theorem pad_left (G : KrausFamily α β) (z b b' : β) (ρ : Matrix α α ℂ) :
    ∑ c, (pad G z).map ρ (b,c) (b',c) = G.map ρ b b' := by simp [pad_apply]

omit [Fintype α] in
theorem pad_tp [Finite α] [DecidableEq α] {G : KrausFamily α β} (hG : G.IsTP) (z : β) :
    (pad G z).IsTP := by
  let := Fintype.ofFinite α
  rw [KrausFamily.isTP_iff_forall_trace_map]
  intro ρ
  rw [← KrausFamily.trace_map hG ρ]
  simp only [trace,diag_apply,Fintype.sum_prod_type,pad_left]

end Padding

end

end Capacity.Access
