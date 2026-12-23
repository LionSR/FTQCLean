/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumNetwork

/-!
# Unknown quantum data through the affine network

The input boundary is the ideal repetition isometry. The output
majorities are extracted coherently, with only the XOR residual left
in the environment. Every individual good Kraus operator is a scalar
multiple of the same ideal *linear* map, also on off-diagonal inputs.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {n m t r k : ℕ}

def encode (r : ℕ) (x : Data n m) : State n m r := fun i => Labels.constant (x i) r

theorem encode_near (x : Data n m) : Near k (encode r x) x := fun _ => close_constant _ _

theorem encode_injective (hm : 0 < m) : Function.Injective (encode (n := n) (m := m) r) := by
  have he (x : Data n m) : decode (encode r x) = x :=
    Labels.majority_array (k := 0) (by omega) _ _ (encode_near x)
  exact Function.LeftInverse.injective (g := decode) he

theorem slide_encode (x y : Data n m) :
    slide (delta x y) (encode r x) = encode r y := by
  have aux (a b : Bool) :
      shift (m := m) (b ^^ a) (Labels.constant a r) = Labels.constant b r := by
    induction r with
    | zero => cases a <;> cases b <;> rfl
    | succ r ih => exact funext fun _ => ih
  exact funext fun i => aux _ _

theorem slide_delta (x y : Data n m) (z : State n m r) :
    slide (delta x y) (slide x z) = slide y z := by
  have aux (a b : Bool) (v : Labels m r) :
      shift (b ^^ a) (shift a v) = shift b v := by
    clear z
    induction r with
    | zero => cases a <;> cases b <;> cases v <;> rfl
    | succ r ih => exact funext fun i => ih (v i)
  exact funext fun i => aux (x i) (y i) (z i)

def residual (u : State n m r) : State n m r := slide (decode u) u

theorem residual_inj (x y : State n m r) (h : decode x = decode y)
    (hu : residual x = residual y) : x = y := by
  unfold residual at hu
  rw [h] at hu
  exact (slide_involutive _).injective hu

def encoder (n r : ℕ) (hm : 0 < m) :=
  embed (⟨encode r, encode_injective hm⟩ : Data n m ↪ State n m r)

def decoder (n m r : ℕ) :=
  tagged (decode : State n m r → Data n m) residual residual_inj

def transmit (hm : 0 < m) (K : KrausFamily (State n m r) (State n m r)) :=
  (decoder n m r).channel.comp (K.comp (encoder n r hm).channel)

theorem transmit_tp (hm : 0 < m) {K : KrausFamily (State n m r) (State n m r)}
    (h : K.IsTP) : (transmit hm K).IsTP :=
  (decoder n m r).tp.comp (h.comp (encoder n r hm).tp)

theorem transmit_entry (hm : 0 < m) (K : KrausFamily (State n m r) (State n m r))
    (z : State n m r) (j : K.Index) (a : (encoder n r hm).channel.Index) (y x : Data n m) :
    (transmit hm K).op (z, j, a) y x =
      if y = decode (slide y z) then K.op j (slide y z) (encode r x) else 0 := by
  let V := (encoder n r hm).channel.op a
  let A := (decoder n m r).channel.op z
  have he (u : State n m r) : (K.op j * V) u x = K.op j u (encode r x) := by
    change (∑ t, K.op j u t * (if t = encode r x then (1 : ℂ) else 0)) = _
    simp
  change (A * (K.op j * V)) y x = _
  rw [Matrix.mul_apply, sum_eq_single (slide y z)]
  · rw [he]
    change (if y = decode (slide y z) ∧ z = residual (slide y z) then (1 : ℂ) else 0) * _ = _
    by_cases h : y = decode (slide y z)
    · have h' : z = residual (slide y z) := by
        unfold residual
        rw [← h, slide_involutive y z]
      rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h, zero_mul]
  · intro u _ hu
    have h : ¬(y = decode u ∧ z = residual u) := by
      rintro ⟨rfl, rfl⟩
      exact hu (slide_involutive (decode u) u).symm
    change (if y = decode u ∧ z = residual u then (1 : ℂ) else 0) * _ = _
    rw [ite_eq_right h, zero_mul]
  · simp

def exactMatrix (g : Data n m → Data n m) : Matrix (Data n m) (Data n m) ℂ :=
  Matrix.of fun y x => if y = g x then 1 else 0

def logical (p : Program n m t) := KrausFamily.single (exactMatrix (computeProgram p))

theorem logical_tp (p : Program n m t) (h : Reversible p) : (logical p).IsTP :=
  (embed ⟨computeProgram p, compute_inj h⟩).tp

/-- On good events no environment label distinguishes two logical
basis columns. This is stronger than correct marginal output bits. -/
theorem proportional (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r)
    (hf : ∀ a i, Labels.Sparse k (F a i)) :
    let K := (execute p F (fun a => plant (d a))).channel
    ∀ j : (transmit (by omega : 0 < m) K).Index, ∃ c : ℂ,
      (transmit (by omega : 0 < m) K).op j = c • exactMatrix (computeProgram p) := by
  intro K
  rintro ⟨z, j, a⟩
  change State n m r at z
  let x₀ : Data n m := fun _ => false
  let g := computeProgram p
  let c := K.op j (slide (g x₀) z) (encode r x₀)
  have he (x : Data n m) : K.op j (slide (g x) z) (encode r x) = c := by
    have hx := execute_cov hp F d x₀ x j (slide (g x₀) z) (encode r x₀)
    dsimp only [g] at hx
    rw [slide_encode, slide_delta] at hx
    exact hx
  have hs (x : Data n m) (u : State n m r) (h : K.op j u (encode r x) ≠ 0) :
      decode u = g x :=
    Labels.majority_array (k := k) (by omega) _ _
      (((execute p F (fun a => plant (d a))).support j _ _ h).near hm hf (encode_near x))
  refine ⟨c, ?_⟩
  ext y x
  refine (transmit_entry (by omega) K z j a y x).trans ?_
  rw [Matrix.smul_apply, exactMatrix, Matrix.of_apply, smul_eq_mul]
  change (if y = decode (slide y z) then K.op j (slide y z) (encode r x) else 0) =
    c * (if y = g x then 1 else 0)
  by_cases hv : K.op j (slide y z) (encode r x) = 0
  · by_cases hy : y = g x
    · subst y
      rw [he] at hv
      simp [hv, he]
    · simp [hv, hy]
  · rw [hs x _ hv]
    by_cases hy : y = g x
    · subst y
      simp [he]
    · simp [hy]

end

end FTQCLean.AharonovBenOr.Repetition.Quantum
