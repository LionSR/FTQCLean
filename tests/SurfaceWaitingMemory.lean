import FTQCLean.FT.Surface.Register.Thresholds.Waiting

/-!
Why the waiting budget matters. The protected idle preserves even
an entangled spectator. An unprotected patch can suffer
a horizontal logical X at each wait. Put weight p^(m+1) on a whole
string in one round, independently across rounds. This is p-local
stochastic on the physical locations. Compute the exact output
distance on the encoded zero state after W such opportunities.
-/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceUniversal PatchRegister

namespace SurfaceWaitingMemoryTest

variable {n m W : ℕ}

open scoped Kronecker in
example {R : Type} [Fintype R] [DecidableEq R] (f : Memory.Fault m m)
    {i j : Fin n} (ne : i ≠ j) (good : ¬ f.Fails)
    (ρ : Matrix (SurfReg n m × R) (SurfReg n m × R) ℂ)
    (herm : ρ.IsHermitian) (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m) :
    (∑ t, (f.applyGate .idle i j t ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
      (f.applyGate .idle i j t ⊗ₖ (1 : Matrix R R ℂ))ᴴ) = ρ := by
  simpa [Memory.Fault.applyGate, Memory.Gate.ideal, Memory.Gate.matrix, onPatch_one,
    Matrix.one_kronecker_one] using (f.resolves ne good).channel () ρ herm enc

private def row (m : ℕ) := univ.filter fun q => surfaceXLog m q ≠ 0

private theorem row_card (m : ℕ) : (row m).card = m + 1 := by
  let c : Fin (m + 1) → SurfaceQubit m := fun x => .inl (0, x)
  have inj : Function.Injective c := by intro x y h; simpa [c] using h
  have he : row m = univ.image c := by
    ext z
    rw [row, mem_filter]
    rcases z with ⟨x, y⟩ | z
    · simp [surfaceXLog, c, eq_comm]
    · simp [surfaceXLog, c]
  rw [he, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private def path (m : ℕ) (Φ : Finset (Fin W)) := Φ ×ˢ row m

private noncomputable def weight (m : ℕ) (p : ℝ) (Φ : Finset (Fin W)) : ℝ :=
  faultWeight (fun _ => p ^ (m + 1)) Φ

private theorem local_noise (m W : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLocalStochastic (fiberWeight (path (W := W) m) (weight m p)) (fun _ => p) := by
  have pos (Φ : Finset (Fin W)) : 0 ≤ weight m p Φ :=
    faultWeight_nonneg (fun _ => pow_nonneg hp _) (fun _ => pow_le_one₀ hp hp') Φ
  refine ⟨fun S => sum_nonneg (fun Φ _ => pos Φ), ?_, ?_⟩
  · simpa [weight, sum_faultWeight] using
      sum_fiberWeight_filter (path (W := W) m) (weight m p) (fun _ => True)
  intro S
  rw [sum_fiberWeight_filter, prod_const]
  let T := S.image Prod.fst
  have projection {Φ : Finset (Fin W)} (h : S ⊆ path m Φ) : T ⊆ Φ := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (h hz)).1
  by_cases h : ∃ Φ, S ⊆ path m Φ
  · obtain ⟨Φ, hΦ⟩ := h
    have incl : S ⊆ T ×ˢ row m := fun z hz =>
      mem_product.mpr ⟨mem_image_of_mem _ hz, (mem_product.mp (hΦ hz)).2⟩
    have card := card_le_card incl
    rw [card_product, row_card] at card
    calc
      _ ≤ ∑ Φ with T ⊆ Φ, weight m p Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun Φ _ _ => pos Φ)
        exact fun Φ h => mem_filter.mpr ⟨mem_univ _, projection (mem_filter.mp h).2⟩
      _ = p ^ (T.card * (m + 1)) := by
        unfold weight
        rw [sum_faultWeight_superset, prod_const, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_of_le_one hp hp' card
  · push Not at h
    simp only [h, filter_false, sum_empty]
    positivity

private noncomputable def state (m k : ℕ) :=
  Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) ^ k *ᵥ (surfaceLogicalBlock m).ket 0

private theorem state_eq (m k : ℕ) : state m k = (surfaceLogicalBlock m).ket k := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state, pow_succ', ← Matrix.mulVec_mulVec, ← state, ih, Nat.cast_succ]
    exact (surfaceLogicalBlock m).logX_mulVec_ket _

private noncomputable def read (m k : ℕ) (b : F2) :=
  ∑ z with Readout.rawBit z = b, Complex.normSq (state m k z)

private theorem read_eq (m k : ℕ) (b : F2) : read m k b = if (k : F2) = b then 1 else 0 := by
  rw [read, state_eq]
  split_ifs with h
  · rw [h, Register.Logical.ket_fiber]
  · apply sum_eq_zero
    intro z hz
    rw [Register.Logical.ket_zero_of_ne _ _ (by rwa [(mem_filter.mp hz).2]), map_zero]

private theorem sign_bit (k : ℕ) :
    (-1 : ℝ) ^ k = if (k : F2) = 0 then 1 else -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    rcases F2.eq_zero_or_eq_one (k : F2) with h | h <;> simp [h, F2.add_self]

private theorem signed_sum (m W : ℕ) (p : ℝ) :
    ∑ Φ : Finset (Fin W), (-1 : ℝ) ^ Φ.card * weight m p Φ =
      (1 - 2 * p ^ (m + 1)) ^ W := by
  let q := p ^ (m + 1)
  have e := Finset.prod_add (s := (univ : Finset (Fin W))) (fun _ => -q) (fun _ => 1 - q)
  rw [prod_const, card_univ, Fintype.card_fin, show -q + (1 - q) = 1 - 2 * q by ring,
    powerset_univ] at e
  rw [← show 1 - 2 * q = 1 - 2 * p ^ (m + 1) from rfl, e]
  refine sum_congr rfl fun Φ _ => ?_
  rw [weight, faultWeight, prod_const, prod_const, prod_const, prod_const]
  rw [show (univ : Finset (Fin W)) \ Φ = Φᶜ from rfl, neg_eq_neg_one_mul, mul_pow]
  unfold q
  ring

private noncomputable def output (m W : ℕ) (p : ℝ) (b : F2) :=
  ∑ Φ : Finset (Fin W), weight m p Φ * read m Φ.card b

example (m W : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLocalStochastic (fiberWeight (path (W := W) m) (weight m p)) (fun _ => p) ∧
      statDist (output m W p) (read m 0) = (1 - (1 - 2 * p ^ (m + 1)) ^ W) / 2 := by
  refine ⟨local_noise m W hp hp', ?_⟩
  have norm : output m W p 0 + output m W p 1 = 1 := by
    rw [output, output, ← sum_add_distrib, ← sum_faultWeight (fun _ : Fin W => p ^ (m + 1))]
    refine sum_congr rfl fun Φ _ => ?_
    rcases F2.eq_zero_or_eq_one (Φ.card : F2) with h | h <;> simp [weight, read_eq, h]
  have signed : output m W p 0 - output m W p 1 = (1 - 2 * p ^ (m + 1)) ^ W := by
    rw [output, output, ← sum_sub_distrib, ← signed_sum]
    refine sum_congr rfl fun Φ _ => ?_
    rcases F2.eq_zero_or_eq_one (Φ.card : F2) with h | h <;> simp [read_eq, sign_bit, h]
  have pos : 0 ≤ output m W p 1 := by
    refine sum_nonneg fun Φ _ => mul_nonneg
      (faultWeight_nonneg (fun _ => pow_nonneg hp _) (fun _ => pow_le_one₀ hp hp') Φ) ?_
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [statDist, show ∀ f : F2 → ℝ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  simp only [read_eq, Nat.cast_zero, ↓reduceIte, zero_ne_one, sub_zero,
    abs_of_nonpos (show output m W p 0 - 1 ≤ 0 by linarith), abs_of_nonneg pos]
  linarith

end SurfaceWaitingMemoryTest
