/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessEnergy

/-!
# Pairwise recovery with overlapping access

Two decoders act on possibly overlapping subsets of one physical system.
For each fixed configuration on their shared sites, orthogonality of
the Kraus columns controls the overlap of the two lifted vectors. Summing
over that configuration costs the dimension of the common subsystem.
There is no factor for sites accessible to only one decoder.
-/

open Finset
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {A A' B B' X K S U V W Y : Type}

/-- Arithmetic mean form of the bound on an inner product. -/
theorem bracket_le [Fintype X] (f g : X → ℂ) :
    ‖bracket f g‖ ≤ (vecNormSq f + vecNormSq g) / 2 := by
  rw [vecNormSq_eq_sum_norm_sq, vecNormSq_eq_sum_norm_sq, ← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul,Complex.norm_conj]
  linarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

private theorem regroup [Fintype U] [Fintype V] [Fintype X] (f : U → X → ℂ) (g : V → X → ℂ) :
    ∑ u, ∑ v, ∑ x, f u x * conj (g v x) =
      bracket (fun x => ∑ u, f u x) (fun x => ∑ v, g v x) := by
  simp only [bracket,map_sum,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset X))]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

variable [Fintype K] [DecidableEq B] [DecidableEq B']
  {D : KrausFamily B K} {E : KrausFamily B' K}

/-- Contract over the sites visible to exactly one receiver, keeping
the common configuration fixed. -/
theorem overlap_slice [Fintype U] [Fintype V] (hd : D.IsTP) (he : E.IsTP)
    (a : U → B') (b : V → B) (ha : Function.Injective a) (hb : Function.Injective b)
    (z : U → D.Index → ℂ) (w : V → E.Index → ℂ) :
    ‖∑ u, ∑ v, ∑ i, (∑ j, conj (D.op j i (b v)) * z u j) *
      conj (∑ k, conj (E.op k i (a u)) * w v k)‖ ≤
      ((∑ u, ∑ j, ‖z u j‖ ^ 2) + ∑ v, ∑ k, ‖w v k‖ ^ 2) / 2 := by
  let T := D.Index × E.Index × K
  let f (u : U) (p : T) := E.op p.2.1 p.2.2 (a u) * z u p.1
  let g (v : V) (p : T) := D.op p.1 p.2.2 (b v) * w v p.2.1
  have hz : vecNormSq (fun p => ∑ u, f u p) = ∑ u, ∑ j, ‖z u j‖ ^ 2 := by
    simp only [vecNormSq_eq_sum_norm_sq,T]
    rw [Fintype.sum_prod_type,sum_comm (s := (univ : Finset U))]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    exact isometry he a ha (fun u => z u j)
  have hw : vecNormSq (fun p => ∑ v, g v p) = ∑ v, ∑ k, ‖w v k‖ ^ 2 := by
    simp only [vecNormSq_eq_sum_norm_sq,T]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s := (univ : Finset V))]
    exact sum_congr rfl fun k _ => isometry hd b hb (fun v => w v k)
  have hcell (u : U) (v : V) :
      ∑ i, (∑ j, conj (D.op j i (b v)) * z u j) *
        conj (∑ k, conj (E.op k i (a u)) * w v k) =
      ∑ p, f u p * conj (g v p) := by
    simp only [map_sum,sum_mul,mul_sum,T,Fintype.sum_prod_type]
    rw [sum_comm]
    rw [sum_comm (s := (univ : Finset D.Index))]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [f,g,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [hcell,regroup,← hz,← hw]
  exact bracket_le _ _

/-- The four regions of a pair of splits. `Y` is lost in both,
`U` and `V` in just one, and `W` is accessible in both. -/
structure Regions (e : X ≃ A × B) (f : X ≃ A' × B') (U V W Y : Type) where
  lostLeft : Y × U ≃ A
  lostRight : Y × V ≃ A'
  seenLeft : W × V ≃ B
  seenRight : W × U ≃ B'
  agree : ∀ y u w v, f (e.symm (lostLeft (y,u),seenLeft (w,v))) =
    (lostRight (y,v),seenRight (w,u))

variable {e : X ≃ A × B} {f : X ≃ A' × B'} (H : Regions e f U V W Y)
  [Fintype S] [Fintype W] [Finite Y] [Finite U] [Finite V] [Fintype X]

include H in
theorem overlap_pull [Fintype A] [Fintype A'] (hd : D.IsTP) (he : E.IsTP)
    (z : S × A × D.Index → ℂ) (r : S × A' × E.Index → ℂ) :
    ‖bracket (pull e D z) (pull f E r)‖ ≤ Fintype.card W * ((vecNormSq z + vecNormSq r) / 2) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let := Fintype.ofEquiv _ H.seenLeft
  have one (s : S) :
      ‖∑ x, ∑ i, pull e D z (s,x,i) * conj (pull f E r (s,x,i))‖ ≤
        Fintype.card W * (((∑ a, ∑ j, ‖z (s,a,j)‖ ^ 2) + ∑ b, ∑ k, ‖r (s,b,k)‖ ^ 2) / 2) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp H.lostLeft,Fintype.sum_prod_type]
    conv_lhs =>
      arg 1
      arg 2
      ext y
      arg 2
      ext u
      rw [← Equiv.sum_comp H.seenLeft,Fintype.sum_prod_type]
    rw [← Equiv.sum_comp H.lostLeft (fun a => ∑ j, ‖z (s,a,j)‖ ^ 2),
      ← Equiv.sum_comp H.lostRight (fun a => ∑ k, ‖r (s,a,k)‖ ^ 2),
      Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib,sum_div,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← card_univ,← sum_const]
    refine sum_le_sum fun w _ => ?_
    simp only [pull, e.apply_symm_apply,H.agree]
    exact overlap_slice hd he (fun u => H.seenRight (w,u)) (fun v => H.seenLeft (w,v))
      (fun _ _ h => (Prod.mk.inj (H.seenRight.injective h)).2)
      (fun _ _ h => (Prod.mk.inj (H.seenLeft.injective h)).2)
      (fun u j => z (s,H.lostLeft (y,u),j)) (fun v k => r (s,H.lostRight (y,v),k))
  simp only [bracket,vecNormSq_eq_sum_norm_sq,Fintype.sum_prod_type]
  rw [← sum_add_distrib,sum_div,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun s _ => one s)

variable [Fintype B] [Fintype B']

include H in
/-- **Overlap costs only the shared dimension.** The input may be
a purification with an arbitrary environment. -/
theorem response_overlap (hd : D.IsTP) (he : E.IsTP) (u : S × X × K → ℂ) :
    ‖bracket (response e D u) (response f E u)‖ ≤
      Fintype.card W * (Fintype.card K * vecNormSq u) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let := Fintype.ofEquiv _ H.lostLeft
  let := Fintype.ofEquiv _ H.lostRight
  refine (overlap_pull H hd he (apply e D u) (apply f E u)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith only [apply_energy e hd u,apply_energy f he u]

end

end Capacity.Access
