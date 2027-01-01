/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Shifts

/-!
# Lemma 15.7: the logical shifts on a vector with the symmetries of the code

On a vector that the flips of a block by the stabilizers of the code multiply by the signs of
their pairing with a word `f` (the frame of the block), the logical shift of the block with
the frame estimate `e` (`QHam.blockShift`) is one flip by a representative of the logical
operator, with the sign of its pairing with `f` and the sign of the decoded bit of `e + f`
(`QHam.blockShift_eq_lift`). So is the product of the logical shifts of several blocks of a
compatible family (`QHam.BlockFam.sh_eq_lift`). With it, the statement that the logical image
of a spacetime stabilizer fixes a fault run (the field `fix` of `QHam.StarShiftB`) becomes a
statement about one lift of the stabilizer through chosen representatives.

## Main definitions

* `QHam.BlockFam.flL`: the flips of a list of blocks by chosen representatives.
* `QHam.BlockFam.sgL`: the sign of these flips.

## Main statements

* `QHam.blockShift_eq_lift`: one block.
* `QHam.BlockFam.shL_eq_lift`, `QHam.BlockFam.sh_eq_lift`: a list and a set of blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4.2 (the \*-decoder); Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

variable {X : Type}

/-- The square of the sign of a pairing is `1`. -/
theorem pairing_mul_self (u b : W7) : pairing u b * pairing u b = 1 := by
  unfold pairing
  split_ifs <;> rfl

/-- **The logical shift of a block on a vector with the symmetries of the code**: if the
flips of the block by the stabilizers of the code multiply `η` by the signs of their pairing
with a frame `f` that the flips do not change, the logical shift of the block with the frame
estimate `e` is, for any representative `o`, the flip by `o` with the sign of its pairing with
`f` and the sign of the decoded bit of `e + f`. -/
theorem blockShift_eq_lift [Fintype X] {fl : W7 → X → X} {e f : X → W7} (hfl : IsFlipAction fl)
    (hf : ∀ u p, f (fl u p) = f p) {η : X → ℂ}
    (hη : ∀ d : W7, Exact d false → ∀ p, (pairing d (f p) : ℂ) * η (fl d p) = η p)
    (o : Option (Fin 7)) (p : X) :
    blockShift fl e η p = (if dec (e p + f p) then -1 else 1) *
      ((pairing (oddRep o) (f p) : ℂ) * η (fl (oddRep o) p)) := by
  have key := blockShift_add_word hfl hf hη (e p + f p) p
  have e1 : ∀ o', shiftCoef o' (f p + (e p + f p)) = shiftCoef o' (e p) := fun o' => by
    rw [add_left_comm, bvec_add_self, add_zero]
  simp only [e1] at key
  rw [blockShift_apply, key, blockShift_apply]
  congr 1
  have hg : ∀ o', (pairing (oddRep o') (f p) : ℂ) * η (fl (oddRep o') p) =
      (pairing (oddRep o) (f p) : ℂ) * η (fl (oddRep o) p) := by
    intro o'
    have hd := hη _ (oddRep_add_exact o' o) (fl (oddRep o) p)
    rw [hf, ← hfl.2, add_assoc, bvec_add_self, add_zero] at hd
    rw [← hd, ← mul_assoc, ← Int.cast_mul, pairing_add_left, mul_left_comm, pairing_mul_self,
      mul_one]
  have hsum := congrArg (Int.cast : ℤ → ℂ) sum_starWt
  push_cast at hsum
  calc ∑ o', shiftCoef o' (f p) * η (fl (oddRep o') p)
      = ∑ o', (starWt o' : ℂ) / 4 *
          ((pairing (oddRep o) (f p) : ℂ) * η (fl (oddRep o) p)) := by
        refine sum_congr rfl fun o' _ => ?_
        rw [← hg o']
        simp only [shiftCoef]
        push_cast
        ring
    _ = (pairing (oddRep o) (f p) : ℂ) * η (fl (oddRep o) p) := by
        rw [← sum_mul, ← sum_div, hsum]
        ring

namespace BlockFam

variable {ι : Type}

/-- The product of the logical shifts of a list of blocks. -/
noncomputable def shL [Fintype X] (F : BlockFam X ι) (is : List ι) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (is.map fun i => blockShift (F.fl i) (F.e i)).foldr (fun A B => A ∘ₗ B) LinearMap.id

/-- The logical shift of a set of blocks is the product along the list of the set. -/
theorem sh_eq_shL [Fintype X] [Fintype ι] (F : BlockFam X ι) (t : ι → Bool) :
    F.sh t = F.shL (univ.filter fun i => t i = true).toList :=
  rfl

/-- **The flips of a list of blocks by chosen representatives** of the logical operator. -/
def flL (F : BlockFam X ι) (o : ι → Option (Fin 7)) (is : List ι) (p : X) : X :=
  is.foldr (fun i q => F.fl i (oddRep (o i)) q) p

/-- **The sign of the flips of a list of blocks by chosen representatives** in the frames `f`:
for every block, the sign of the pairing of its representative with its frame and the sign of
the decoded bit of the sum of its frame estimate and its frame. -/
def sgL (F : BlockFam X ι) (f : ι → X → W7) (o : ι → Option (Fin 7)) (is : List ι) (p : X) :
    ℂ :=
  (is.map fun i => (if dec (F.e i p + f i p) then -1 else 1) *
    (pairing (oddRep (o i)) (f i p) : ℂ)).prod

/-- The flips of a list of blocks commute with the flips of a block. -/
theorem flL_fl {F : BlockFam X ι} (hF : F.IsOk) (o : ι → Option (Fin 7)) (is : List ι) (i : ι)
    (u : W7) (p : X) : F.flL o is (F.fl i u p) = F.fl i u (F.flL o is p) := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    change F.fl j _ (F.flL o is (F.fl i u p)) = F.fl i u (F.fl j _ (F.flL o is p))
    rw [ih, hF.comm]

/-- The flips of a list of blocks do not change a function that no flip changes. -/
theorem apply_flL {F : BlockFam X ι} {Y : Type} {g : X → Y} (hg : ∀ j u p, g (F.fl j u p) = g p)
    (o : ι → Option (Fin 7)) (is : List ι) (p : X) : g (F.flL o is p) = g p := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    change g (F.fl j _ (F.flL o is p)) = g p
    rw [hg, ih]

/-- The sign of the flips of a list of blocks is not changed by a flip. -/
theorem sgL_fl {F : BlockFam X ι} (hF : F.IsOk) {f : ι → X → W7}
    (hf : ∀ i j u p, f i (F.fl j u p) = f i p) (o : ι → Option (Fin 7))
    (is : List ι) (i : ι) (u : W7) (p : X) : F.sgL f o is (F.fl i u p) = F.sgL f o is p := by
  simp only [sgL, hF.est, hf]

/-- **The product of the logical shifts of a list of blocks on a vector with the symmetries of
the code**: if, for every block of the list, the flips by the stabilizers of the code multiply
`η` by the signs of their pairing with the frame `f` of the block, and no flip changes a frame,
the product of the logical shifts is the flip of all the blocks by any chosen representatives,
with its sign. -/
theorem shL_eq_lift [Fintype X] {F : BlockFam X ι} (hF : F.IsOk) {f : ι → X → W7}
    (hf : ∀ i j u p, f i (F.fl j u p) = f i p)
    (o : ι → Option (Fin 7)) {η : X → ℂ} (is : List ι)
    (hη : ∀ i ∈ is, ∀ d : W7, Exact d false → ∀ p,
      (pairing d (f i p) : ℂ) * η (F.fl i d p) = η p) (p : X) :
    F.shL is η p = F.sgL f o is p * η (F.flL o is p) := by
  induction is generalizing p with
  | nil => simp [shL, sgL, flL]
  | cons i is ih =>
    have ih' := ih fun j hj => hη j (List.mem_cons_of_mem _ hj)
    have hζ : ∀ d : W7, Exact d false → ∀ q,
        (pairing d (f i q) : ℂ) * F.shL is η (F.fl i d q) = F.shL is η q := by
      intro d hd q
      rw [ih', ih', sgL_fl hF hf, flL_fl hF, mul_left_comm,
        ← apply_flL (g := f i) (hf i) o is q, hη i List.mem_cons_self d hd]
    change blockShift (F.fl i) (F.e i) (F.shL is η) p = _
    rw [blockShift_eq_lift (hF.flip i) (hf i i) hζ (o i) p, ih', sgL_fl hF hf, flL_fl hF]
    change _ = ((if dec (F.e i p + f i p) then -1 else 1) *
      (pairing (oddRep (o i)) (f i p) : ℂ) * F.sgL f o is p) *
        η (F.fl i (oddRep (o i)) (F.flL o is p))
    ring

/-- **The logical shift of a set of blocks on a vector with the symmetries of the code** is
the flip of the blocks of the set by any chosen representatives, with its sign. -/
theorem sh_eq_lift [Fintype X] [Fintype ι] {F : BlockFam X ι} (hF : F.IsOk) (t : ι → Bool)
    {f : ι → X → W7} (hf : ∀ i j u p, f i (F.fl j u p) = f i p)
    (o : ι → Option (Fin 7)) {η : X → ℂ}
    (hη : ∀ i, t i = true → ∀ d : W7, Exact d false → ∀ p,
      (pairing d (f i p) : ℂ) * η (F.fl i d p) = η p) (p : X) :
    F.sh t η p = F.sgL f o (univ.filter fun i => t i = true).toList p *
      η (F.flL o (univ.filter fun i => t i = true).toList p) :=
  shL_eq_lift hF hf o _ (fun i hi => hη i (by simpa using hi)) p

end BlockFam

end QHam
