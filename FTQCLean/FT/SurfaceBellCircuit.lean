/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceCodeExtractionThreshold

/-!
# The physical Bell terminal

We use two blocks of encoded ancillas. The first transversal CNOT
creates a Bell resource, and the second couples the input to that
resource. The first two blocks are consumed. The third remains live.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Pauli branches and scalar multiples

A branch comparison allows a zero scalar. All probabilities will be
recovered from the physical completeness relations and the orthogonal
ideal records, without assuming a ray has unit norm.
-/

section Scale

open CodeGrowth (W W_mul_W)

variable {A B C : Type}

def Scales (M N : Matrix A B ℂ) : Prop := ∃ c : ℂ, M = c • N

namespace Scales

@[refl] theorem refl (M : Matrix A B ℂ) : Scales M M := ⟨1, (one_smul ..).symm⟩

theorem of_eq {M N : Matrix A B ℂ} (e : M = N) : Scales M N := e ▸ refl _

theorem trans {M N L : Matrix A B ℂ} (h : Scales M N) (g : Scales N L) :
    Scales M L := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := g
  exact ⟨c * d, smul_smul ..⟩

theorem times [Fintype B] {M N : Matrix A B ℂ} {K L : Matrix B C ℂ}
    (h : Scales M N) (g : Scales K L) : Scales (M * K) (N * L) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := g
  exact ⟨c * d, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem right [Fintype B] {M N : Matrix A B ℂ} (h : Scales M N) (K : Matrix B C ℂ) :
    Scales (M * K) (N * K) := h.times (refl _)

theorem left [Fintype A] {M N : Matrix A B ℂ} (h : Scales M N) (K : Matrix C A ℂ) :
    Scales (K * M) (K * N) := (refl _).times h

instance : Trans (@Scales A B) (@Scales A B) (@Scales A B) := ⟨trans⟩

end Scales

abbrev Mask (I : Type) := (I → F2) × (I → F2)
abbrev Op (I : Type) := Matrix (I → F2) (I → F2) ℂ

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def pa (e : Mask I) := W e.1 e.2

@[simp] theorem pa_zero : pa (0 : Mask I) = 1 := CodeGrowth.W_zero

theorem pa_apply (e : Mask I) (y x : I → F2) :
    pa e y x = if y = x + e.1 then F2.sign ℂ (e.2 ⬝ᵥ x) else 0 := by
  rw [pa, W, zph_eq, Matrix.mul_diagonal, CodeGrowth.shift_apply']
  split <;> simp

theorem pa_iso (e : Mask I) : (pa e)ᴴ * pa e = 1 := by
  rw [pa, W, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (shift _)ᴴ,
    shift, pauli_isometry, Matrix.one_mul]
  exact pauli_isometry _

theorem pa_mul (a b : Mask I) : Scales (pa a * pa b) (pa (a + b)) :=
  ⟨_, W_mul_W ..⟩

theorem pa_comm (a b : Mask I) : Scales (pa a * pa b) (pa b * pa a) := by
  rw [pa, pa, W_mul_W, W_mul_W, add_comm b.1, add_comm b.2]
  exact ⟨F2.sign ℂ (a.2 ⬝ᵥ b.1) * F2.sign ℂ (b.2 ⬝ᵥ a.1), by
    rw [smul_smul, mul_assoc, F2.sign_mul_self, mul_one]⟩

theorem pa_twice (a : Mask I) : Scales (pa a * pa a) 1 := by
  have h : a + a = 0 := Prod.ext (F2.vec_add_self _) (F2.vec_add_self _)
  simpa only [h, pa_zero] using pa_mul a a

theorem pa_split (a b : Mask I) : Scales (pa (a + b)) (pa a * pa b) :=
  ⟨F2.sign ℂ (a.2 ⬝ᵥ b.1), by rw [pa, pa, pa, W_mul_W, smul_smul, F2.sign_mul_self, one_smul]; rfl⟩

end Scale

/-!
## Three physical blocks and the two transversal couplings

The slots are the incoming data, an encoded plus block and an encoded
zero block. The first coupling adds the second word to the third.
The next adds the first word to the second. Both are products of
disjoint CNOTs with an idle on the third wire of each triple.
-/

section Wires

abbrev Triple (I : Type) := (I → F2) × (I → F2) × (I → F2)
abbrev Marks (I : Type) := Triple I × Triple I

variable {I : Type}

def create (x : Triple I) : Triple I := (x.1, x.2.1, x.2.2 + x.2.1)
def consume (x : Triple I) : Triple I := (x.1, x.2.1 + x.1, x.2.2)

theorem create_inv : Function.Involutive (create (I := I)) := by
  intro x
  simp [create, add_assoc, F2.vec_add_self]

theorem consume_inv : Function.Involutive (consume (I := I)) := by
  intro x
  simp [consume, add_assoc, F2.vec_add_self]

def carryFirst (e : Marks I) : Marks I :=
  (create e.1, e.2.1, e.2.2.1 + e.2.2.2, e.2.2.2)

def carryNext (e : Marks I) : Marks I :=
  (consume e.1, e.2.1 + e.2.2.1, e.2.2.1, e.2.2.2)

variable [Fintype I] [DecidableEq I]

def pairing (z x : Triple I) :=
  z.1 ⬝ᵥ x.1 + z.2.1 ⬝ᵥ x.2.1 + z.2.2 ⬝ᵥ x.2.2

noncomputable def signed {V : Type} [DecidableEq V] (p : V → V) (f : V → F2) :
    Matrix V V ℂ := Matrix.of fun y x => if y = p x then F2.sign ℂ (f x) else 0

theorem signed_iso {V : Type} [Fintype V] [DecidableEq V] {p : V → V}
    (hp : Function.Injective p) (f : V → F2) : (signed p f)ᴴ * signed p f = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have r (u : F2) : star (F2.sign ℂ u) = F2.sign ℂ u := by simp [F2.sign]
  simp only [signed, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star,
    r, star_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, hp.eq_iff]
  by_cases h : x = y <;> simp [h, Ne.symm, F2.sign_mul_self]

theorem signed_right {A V : Type} [Fintype V] [DecidableEq V] (M : Matrix A V ℂ)
    (p : V → V) (f : V → F2) (y : A) (x : V) :
    (M * signed p f) y x = M y (p x) * F2.sign ℂ (f x) := by
  simp [signed, Matrix.mul_apply, mul_ite]

noncomputable def perm (p : Triple I → Triple I) := signed p 0
noncomputable def faults (e : Marks I) := signed (· + e.1) (pairing e.2)

theorem faults_iso (e : Marks I) : (faults e)ᴴ * faults e = 1 :=
  signed_iso (fun _ _ => add_right_cancel) _

theorem faults_add (e f : Marks I) :
    Scales (faults e * faults f) (faults (e + f)) := by
  refine ⟨F2.sign ℂ (pairing e.2 f.1), ?_⟩
  ext y x
  have he : pairing e.2 (x + f.1) + pairing f.2 x =
      pairing e.2 f.1 + pairing (e + f).2 x := by
    simp only [pairing, Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
    abel
  rw [faults, faults, signed_right, Matrix.smul_apply, smul_eq_mul, faults]
  simp only [signed, Matrix.of_apply, Prod.fst_add, add_assoc, add_comm f.1 e.1,
    ite_mul, zero_mul, mul_ite, mul_zero, ← sign_add, he]

theorem first_propagate (e : Marks I) :
    perm create * faults e = faults (carryFirst e) * perm create := by
  ext y x
  have h : create (x + e.1) = create x + create e.1 := by
    simp only [create, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_add_add_comm]
  have k : pairing (carryFirst e).2 (create x) = pairing e.2 x := by
    simp only [carryFirst, create, pairing, add_dotProduct, dotProduct_add]
    rw [← add_assoc (e.2.1 ⬝ᵥ x.1) (e.2.2.1 ⬝ᵥ x.2.1), add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
  rw [perm, faults, signed_right, signed_right]
  simp only [faults, signed, Matrix.of_apply, h, k, Pi.zero_apply]
  simp [F2.sign, carryFirst]
  split <;> simp_all only [↓reduceIte]

theorem next_propagate (e : Marks I) :
    perm consume * faults e = faults (carryNext e) * perm consume := by
  ext y x
  have h : consume (x + e.1) = consume x + consume e.1 := by
    simp only [consume, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_add_add_comm]
  have k : pairing (carryNext e).2 (consume x) = pairing e.2 x := by
    simp only [carryNext, consume, pairing, add_dotProduct, dotProduct_add]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [perm, faults, signed_right, signed_right]
  simp only [faults, signed, Matrix.of_apply, h, k, Pi.zero_apply]
  simp [F2.sign, carryNext]

end Wires

/-!
## Preparation and destructive Bell measurement

The two recorded words are the computational readout of the second
block and the Hadamard readout of the first. The third block survives.
These operations are complete on arbitrary inputs to the three blocks.
-/

section Reads

open HierarchyTeleportation CodeDeformation

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def loadPair (u v : (I → F2) → ℂ) :
    Matrix (Triple I) (I → F2) ℂ := Matrix.of fun y x =>
  if y.1 = x then u y.2.1 * v y.2.2 else 0

theorem load_iso {u v : (I → F2) → ℂ} (hu : mass u = 1) (hv : mass v = 1) :
    (loadPair u v)ᴴ * loadPair u v = 1 := by
  ext x y
  have h1 : ∑ i, star (u i) * u i = 1 := by
    simpa only [hu, Complex.ofReal_one, dotProduct, Pi.star_apply] using (mass_complex u).symm
  have h2 : ∑ i, star (v i) * v i = 1 := by
    simpa only [hv, Complex.ofReal_one, dotProduct, Pi.star_apply] using (mass_complex v).symm
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · by_cases h : y = x
    · subst y
      rw [ite_eq_left rfl, Fintype.sum_prod_type]
      simp only [loadPair, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte,
        star_mul']
      have aux (a b : ℂ) : star a * star b * (a * b) = star a * a * (star b * b) := by ring
      simp only [aux, ← Finset.mul_sum, h2, mul_one, h1]
    · simp [loadPair, h, Ne.symm h]
  · intro i _ hi
    simp [loadPair, hi]
  · simp

noncomputable def read (r : Mask I) : Matrix (I → F2) (Triple I) ℂ :=
  Matrix.of fun b x =>
    if x.2.1 = r.1 ∧ x.2.2 = b then hadamardAll r.2 x.1 else 0

theorem read_mul {A : Type} (r : Mask I) (M : Matrix (Triple I) A ℂ)
    (b : I → F2) (x : A) :
    (read r * M) b x = ∑ d, hadamardAll r.2 d * M (d, r.1, b) x := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, read, ite_mul, ite_and]

theorem read_tp : Kraus.IsTP (read (I := I)) := by
  unfold Kraus.IsTP
  ext x y
  have h (i j : I → F2) : ∑ u, star (hadamardAll u i) * hadamardAll u j =
      if i = j then 1 else 0 := by
    have he : (hadamardAll : Op I)ᴴ * hadamardAll = 1 := by
      rw [CodeDeformation.conjTranspose_hadamardAll, hadamardAll_mul_self]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrArg (fun M => M i j) he
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_eq_single y.2.1]
  · by_cases ha : x.2.1 = y.2.1
    · by_cases hb : x.2.2 = y.2.2
      · have hh : x = y ↔ x.1 = y.1 :=
          ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e (Prod.ext ha hb)⟩
        simpa [Matrix.mul_apply, read, ha, hb, hh, mul_ite] using h x.1 y.1
      · have hh : x ≠ y := fun e => hb (congrArg (fun t : Triple I => t.2.2) e)
        simp [Matrix.mul_apply, read, ha, hb, hh, mul_ite]
    · have hh : x ≠ y := fun e => ha (congrArg (fun t : Triple I => t.2.1) e)
      simp [Matrix.mul_apply, read, ha, hh]
  · intro i _ hi
    simp [Matrix.mul_apply, read, Ne.symm hi]
  · simp

end Reads

/-!
## The surviving Pauli and the error seen by the decoder

These masks are functions of the draw alone. Neither is communicated to
the controller. The calculation is a matrix identity up to a scalar and
so also applies in the presence of an untouched reference.
-/

section Residual

open HierarchyTeleportation CodeDeformation
open Memory.Extraction (move_flip)

variable {I : Type} [Fintype I] [DecidableEq I]

def residual (e : Marks I) : Mask I := (e.1.2.2, e.2.2.2)

def incoming (e : Marks I) : Mask I := (e.1.2.1, e.2.1)

theorem pa_left {A : Type} (e : Mask I) (M : Matrix (I → F2) A ℂ) (y : I → F2) (x : A) :
    (pa e * M) y x = F2.sign ℂ (e.2 ⬝ᵥ (y + e.1)) * M (y + e.1) x := by
  simp [Matrix.mul_apply, pa_apply, move_flip y, ite_mul]

theorem pa_right {A : Type} (M : Matrix A (I → F2) ℂ) (e : Mask I) (y : A) (x : I → F2) :
    (M * pa e) y x = M y (x + e.1) * F2.sign ℂ (e.2 ⬝ᵥ x) := by
  simp [Matrix.mul_apply, pa_apply, mul_ite]

omit [DecidableEq I] in
theorem hsign (x y : I → F2) :
    hadamardAll x y =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card I) : ℝ) : ℂ)⁻¹ * F2.sign ℂ (x ⬝ᵥ y) :=
  hadamardAll_apply x y

theorem read_faults (r : Mask I) (e : Marks I) :
    Scales (read r * faults e) (pa (residual e) * read (r + incoming e)) := by
  refine ⟨F2.sign ℂ (r.2 ⬝ᵥ e.1.1 + e.2.2.1 ⬝ᵥ (r.1 + e.1.2.1)), ?_⟩
  ext b x
  rw [faults, signed_right, Matrix.smul_apply, smul_eq_mul, pa_left]
  have h (d a : I → F2) : d + a = r.1 ↔ d = r.1 + a :=
    eq_comm.trans (move_flip r.1 d a)
  have k (d a : I → F2) : d + a = b ↔ d = b + a :=
    eq_comm.trans (move_flip b d a)
  simp only [read, Matrix.of_apply, Prod.fst_add, Prod.snd_add, h, k,
    incoming, residual, hsign]
  split
  · next hab =>
    rw [← hab.1, ← hab.2, add_dotProduct, dotProduct_add, pairing]
    simp only [sign_add]
    ring
  · simp

end Residual

/-!
## A noisy encoded teleportation terminal

The four layers are preparation, Bell preparation CNOTs, Bell measurement
CNOTs and destructive readout. One more Pauli mark belongs to the layer
implementing the classically computed final correction. No live wire is
measured after that layer.
-/

section Circuit

theorem iso_mul {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C]
    {M : Matrix A B ℂ} {N : Matrix B C ℂ}
    (hm : Mᴴ * M = 1) (hn : Nᴴ * N = 1) : (M * N)ᴴ * (M * N) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hm,
    Matrix.one_mul, hn]

structure Draw (I : Type) where
  prep : Marks I
  first : Marks I
  next : Marks I
  readout : Marks I
  feedback : Mask I

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def clean (u v : (I → F2) → ℂ) (r : Mask I) : Op I :=
  read r * perm consume * perm create * loadPair u v

namespace Draw

variable (f : Draw I)

def total : Marks I :=
  f.readout + (f.next + carryNext (f.first + carryFirst f.prep))

def arrive : Mask I := incoming f.total

def release : Mask I := f.feedback + residual f.total

noncomputable def prepare (u v : (I → F2) → ℂ) :=
  faults f.readout * (faults f.next * (perm consume *
    (faults f.first * (perm create * faults f.prep)))) * loadPair u v

noncomputable def measure (u v : (I → F2) → ℂ) (r : Mask I) := read r * f.prepare u v

theorem measure_tp {u v : (I → F2) → ℂ} (hu : mass u = 1) (hv : mass v = 1) :
    Kraus.IsTP (f.measure u v) :=
  tp_after read_tp (iso_mul (iso_mul (faults_iso _)
    (iso_mul (faults_iso _) (iso_mul (signed_iso consume_inv.injective 0)
      (iso_mul (faults_iso _) (iso_mul (signed_iso create_inv.injective 0)
        (faults_iso _)))))) (load_iso hu hv))

theorem prepare_scale (u v : (I → F2) → ℂ) :
    Scales (f.prepare u v) (faults f.total * (perm consume * perm create) * loadPair u v) := by
  unfold prepare total
  rw [first_propagate, ← Matrix.mul_assoc (faults f.first)]
  apply Scales.right
  refine ((Scales.left (Scales.left (Scales.left
    ((faults_add f.first (carryFirst f.prep)).right _) _) _) _)).trans ?_
  rw [← Matrix.mul_assoc (perm consume), next_propagate, Matrix.mul_assoc (faults _),
    ← Matrix.mul_assoc (faults f.next)]
  refine (((faults_add _ _).right _).left _).trans ?_
  rw [← Matrix.mul_assoc]
  exact (faults_add ..).right _

theorem measure_scale (u v : (I → F2) → ℂ) (r : Mask I) :
    Scales (f.measure u v r) (pa (residual f.total) * clean u v (r + f.arrive)) := by
  refine ((f.prepare_scale u v).left (read r)).trans ?_
  simp only [clean, arrive, ← Matrix.mul_assoc]
  exact ((read_faults r f.total).right _).right _ |>.right _

end Draw

end Circuit

end LatticeSurgery.Seam.Parallel.Bell
