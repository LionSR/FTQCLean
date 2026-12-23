/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedHybrid
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedReadout

/-!
# Propagation of one local channel identity through a Kraus circuit

The four compared channels can carry different environment labels.
The equality is on matrix units, hence on superoperators, including
off-diagonal inputs. A tensor product preserves it when at most one
factor uses the selected physical occurrence. Serial composition has
the same requirement.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.SignedClock

noncomputable section

/-- If the selected occurrence is outside this subcircuit, all four
amplitudes agree. Otherwise they obey the specified difference. -/
structure Entry (P : Prop) (δ : ℝ) (u : Mode → ℂ) : Prop where
  diff : u .actual - u .ideal = (δ : ℂ) * (u .plus - u .minus)
  fixed : ¬P → ∀ t, u t = u .ideal

variable {P Q : Prop} {δ : ℝ} {u v : Mode → ℂ}

theorem Entry.const (P : Prop) (δ : ℝ) (c : ℂ) : Entry P δ (fun _ => c) :=
  ⟨by simp, fun _ _ => rfl⟩

theorem Entry.extend (h : Entry P δ u) (hp : P → Q) : Entry Q δ u :=
  ⟨h.diff, fun hn => h.fixed (mt hp hn)⟩

theorem Entry.sum {J : Type} (S : Finset J) (f : J → Mode → ℂ)
    (h : ∀ i ∈ S, Entry P δ (f i)) : Entry P δ (fun t => ∑ i ∈ S, f i t) := by
  constructor
  · rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).diff
  · exact fun hn t => sum_congr rfl fun i hi => (h i hi).fixed hn t

theorem Entry.mul (hu : Entry P δ u) (hv : Entry Q δ v) (hd : P → ¬Q) :
    Entry (P ∨ Q) δ (fun t => u t * v t) := by
  constructor
  · by_cases hp : P
    · simp only [hv.fixed (hd hp)]
      rw [← sub_mul, ← sub_mul, hu.diff, mul_assoc]
    · simp only [hu.fixed hp]
      rw [← mul_sub, ← mul_sub, hv.diff]
      ring
  · intro hn t
    rw [hu.fixed (mt Or.inl hn), hv.fixed (mt Or.inr hn)]

theorem Entry.product {J : Type} [Fintype J] {L : J → Prop} (f : J → Mode → ℂ)
    (h : ∀ j, Entry (L j) δ (f j))
    (hd : ∀ i j, L i → L j → i = j) :
    Entry (∃ i, L i) δ (fun t => ∏ i, f i t) := by
  classical
  by_cases hh : ∃ i, L i
  · obtain ⟨i, hi⟩ := hh
    let c := ∏ j ∈ univ.erase i, f j .ideal
    have he (t : Mode) : ∏ j, f j t = f i t * c := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      refine congrArg (f i t * ·) (prod_congr rfl fun j hj => ?_)
      exact (h j).fixed (fun hj' => (mem_erase.mp hj).1 (hd j i hj' hi)) t
    simp only [he]
    exact ((h i).mul (Entry.const False δ c) (fun _ => id)).extend (fun _ => ⟨i, hi⟩)
  · have he (t : Mode) : ∏ i, f i t = ∏ i, f i .ideal :=
      prod_congr rfl fun i _ => (h i).fixed (fun hi => hh ⟨i, hi⟩) t
    exact ⟨by rw [he .actual, he .plus, he .minus]; simp, fun _ => he⟩

variable {X Y Z : Type} [Fintype X] [DecidableEq X]

/-- Matrix-unit response, with the original input and output types. -/
def Response (P : Prop) (δ : ℝ) (K : Mode → KrausFamily X Y) : Prop :=
  ∀ x x' y y', Entry P δ (fun t => (K t).map (Matrix.single x x' 1) y y')

theorem map_entries (K : KrausFamily X Y) (ρ : Matrix X X ℂ) (y y' : Y) :
    K.map ρ y y' = ∑ x, ∑ x', ρ x x' * K.map (Matrix.single x x' 1) y y' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [show Matrix.single x x' (ρ x x') = ρ x x' • Matrix.single x x' (1 : ℂ) by simp,
    map_smul]
  rfl

theorem Response.const (P : Prop) (δ : ℝ) (K : KrausFamily X Y) :
    Response P δ (fun _ => K) := fun _ _ _ _ => Entry.const _ _ _

variable {K : Mode → KrausFamily X Y}

theorem Response.extend (h : Response P δ K) (hp : P → Q) : Response Q δ K :=
  fun _ _ _ _ => (h _ _ _ _).extend hp

theorem Response.output (h : Response P δ K) (ρ : Matrix X X ℂ) (y y' : Y) :
    Entry P δ (fun t => (K t).map ρ y y') := by
  simp only [map_entries _ ρ]
  apply Entry.sum _ _ fun x _ => ?_
  apply Entry.sum _ _ fun x' _ => ?_
  exact ((Entry.const False δ (ρ x x')).mul (h x x' y y') False.elim).extend
    (Or.resolve_left · id)

theorem Response.comp [Fintype Y] [DecidableEq Y] {L : Mode → KrausFamily Y Z}
    (h : Response P δ K) (g : Response Q δ L) (hd : P → ¬Q) :
    Response (P ∨ Q) δ (fun t => (L t).comp (K t)) := by
  intro x x' z z'
  simp only [KrausFamily.map_comp, map_entries (L _) ((K _).map _)]
  apply Entry.sum _ _ fun y _ => ?_
  apply Entry.sum _ _ fun y' _ => ?_
  exact (h x x' y y').mul (g y y' z z') hd

theorem Response.reindex {U V : Type} [Fintype U] [DecidableEq U] (h : Response P δ K)
    (a : U ≃ X) (b : V ≃ Y) :
    Response P δ (fun t => (K t).reindex a b) := by
  intro x x' y y'
  have he := h (a x) (a x') (b y) (b y')
  simp only [KrausFamily.map_matrixUnit_apply] at he ⊢
  exact he

theorem pi_entry {J : Type} [Fintype J] [DecidableEq J] (D : J → KrausFamily X Y)
    (x x' : J → X) (y y' : J → Y) :
    (KrausFamily.pi D).map (Matrix.single x x' 1) y y' =
      ∏ i, (D i).map (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
  simp only [KrausFamily.map_matrixUnit_apply]
  change (∑ j : ∀ i, (D i).Index, (∏ i, (D i).op (j i) (y i) (x i)) *
    star (∏ i, (D i).op (j i) (y' i) (x' i))) = _
  simp only [star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => (D i).op j (y i) (x i) *
    star ((D i).op j (y' i) (x' i))).symm

theorem Response.parallel {J : Type} [Fintype J] [DecidableEq J] {L : J → Prop}
    (D : J → Mode → KrausFamily X Y) (h : ∀ j, Response (L j) δ (D j))
    (hd : ∀ i j, L i → L j → i = j) :
    Response (∃ i, L i) δ (fun t => KrausFamily.pi (fun i => D i t)) := by
  intro x x' y y'
  simp only [pi_entry]
  exact Entry.product _ (fun j => h j (x j) (x' j) (y j) (y' j)) hd

theorem Response.readout [Fintype Y] {O : Type} [DecidableEq O] (h : Response P δ K)
    (ρ : Matrix X X ℂ) (read : Y → O) :
    let out t := SupportedChannel.born read ((K t).map ρ)
    out .actual - out .ideal = δ • (out .plus - out .minus) := by
  intro out
  funext o
  have he := (Entry.sum (univ.filter fun y => read y = o)
    (fun y t => (K t).map ρ y y) (fun y _ => h.output ρ y y)).diff
  simpa only [out, SupportedChannel.born, SupportedChannel.mass, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re he

end

end FTQCLean.AharonovBenOr.SignedClock
