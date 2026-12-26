/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Explicit

/-!
# Cultivation from an arbitrary input

`VerifiedCat.full_distance` starts from an ideal code state. Here the input is arbitrary: the data
qubits may be in any state, prepared by any noisy injection and growth. One *round* measures every
stabilizer generator and then the logical operator `M = H_XY^{⊗ n}`, each with a cat verified once.
We prove that `d` rounds with fewer than `d` faults in all never let a wrong state pass the ideal
decoder (`VerifiedCat.noisy_full_distance`, `VerifiedCat.colorCode_cultivation`).

The argument is short. Some round has no fault. Its outcomes project the state, whatever it was,
onto the code and onto the `+1` eigenvector of `M` there, which is the encoded magic state. From
then on `full_distance` applies.

The faults of the preparation are not counted, since the input is arbitrary, so the theorem covers
every way to prepare and to grow the state before the rounds on the final code. It does not say that
rounds at smaller sizes reduce the number of rounds needed at the final size. The growth in
arXiv:2409.17595 is designed for that purpose and is not analysed here.

## Main definitions

* `VerifiedCat.AnyCheck`: a check together with the type of its parities.
* `VerifiedCat.Rounds`: runs of checks with different parities.

## Main statements

* `VerifiedCat.rounds_full_distance`: `VerifiedCat.full_distance` for such runs.
* `VerifiedCat.noisy_full_distance`: `d` rounds on an arbitrary input.
* `VerifiedCat.colorCode_cultivation`: the color codes, with real `T` gates.
-/

open Matrix

namespace VerifiedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Checks with different sets of parities -/

/-- A check with the type of its verified parities. -/
structure AnyCheck (ι : Type) [DecidableEq ι] where
  /-- The type of the parities. -/
  E : Type
  [fin : Fintype E]
  [dec : DecidableEq E]
  /-- The check. -/
  check : Check ι E

attribute [instance] AnyCheck.fin AnyCheck.dec

/-- `Rounds cs s v w`: the checks `cs` run one after the other on data in the state `v`, with `s`
faulty locations in all, and some outcome of the measurements leaves the data in the state `w`. -/
inductive Rounds : List (AnyCheck ι) → ℕ → ((ι → F2) → ℂ) → ((ι → F2) → ℂ) → Prop
  | nil (v) : Rounds [] 0 v v
  | cons {c : AnyCheck ι} {cs s s' K v w} (m : ι ⊕ c.E → F2) :
      c.check.Run c.check.circuit s K → Rounds cs s' (slice (K *ᵥ input v) m) w →
        Rounds (c :: cs) (s + s') v w

theorem Rounds.exists_append {cs cs' : List (AnyCheck ι)} {s : ℕ} {v w : (ι → F2) → ℂ}
    (h : Rounds (cs ++ cs') s v w) :
    ∃ s₁ s₂ u, s = s₁ + s₂ ∧ Rounds cs s₁ v u ∧ Rounds cs' s₂ u w := by
  induction cs generalizing s v with
  | nil => exact ⟨0, s, v, (zero_add s).symm, .nil v, h⟩
  | cons c cs ih =>
    cases h with
    | cons m hK h =>
      obtain ⟨s₁, s₂, u, rfl, h1, h2⟩ := ih h
      exact ⟨_, s₂, u, (add_assoc _ _ _).symm, .cons m hK h1, h2⟩

/-- **The full distance with one verification**, for checks with different sets of parities. -/
theorem rounds_full_distance {S : StabCode ι} (hk : S.numLogical = 1) {d : ℕ} (hd : S.DistGE d)
    {gens : Set (Symp ι F2)} (hgens : S.hat = Submodule.span F2 gens) {cs : List (AnyCheck ι)}
    (hcs : ∀ c ∈ cs, c.check.VerifiedFor gens) {ψ w : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) {s : ℕ} (hs : s < d)
    (hrun : Rounds cs s ψ w) :
    ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  have hW : ∀ {cs : List (AnyCheck ι)} {s : ℕ} {v w : (ι → F2) → ℂ}, Rounds cs s v w →
      (∀ c ∈ cs, c.check.VerifiedFor gens) →
      (∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) →
      ∃ W : Finset ι, W.card ≤ s ∧ ∀ W', W ⊆ W' → ∀ C : Finset ι, Disjoint C W' →
        (∀ x : ι → F2, (∀ u v, u ∉ W' → v ∉ W' →
          (∃ g ∈ gens, u ∈ Symp.support g ∧ v ∈ Symp.support g ∧ u ≠ v) → x u = x v) →
            ∃ β, ∀ q ∈ C, x q = β) → v ∈ reach Cᶜ ψ → w ∈ reach Cᶜ ψ := by
    intro cs s v w hrun
    induction hrun with
    | nil v => exact fun _ _ => ⟨∅, le_rfl, fun _ _ _ _ _ h => h⟩
    | @cons c cs s s' K v w m hK _ ih =>
      intro hver heig
      obtain ⟨W₁, hW₁, hK₁⟩ := hK.exists_runOn
      obtain ⟨W₂, hW₂, h₂⟩ := ih (fun c' h => hver c' (List.mem_cons_of_mem _ h))
        fun c' h => heig c' (List.mem_cons_of_mem _ h)
      obtain ⟨z, hz⟩ := heig c List.mem_cons_self
      refine ⟨W₁ ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hC hv => ?_⟩
      refine h₂ W' (Finset.union_subset_right hW') C hCW hC ?_
      refine c.check.slice_mem_reach hCW (hK₁.mono (Finset.union_subset_left hW'))
        (fun x hx => ?_) hz hv m
      have hpair : ∀ u v, u ∉ W' → v ∉ W' → c.check.Paired u v → x u = x v := by
        rintro u v hu hv ⟨e, he | he⟩
        · simpa [he] using hx e (by simpa [he] using hu) (by simpa [he] using hv)
        · simpa [he] using (hx e (by simpa [he] using hv) (by simpa [he] using hu)).symm
      rcases hver c List.mem_cons_self with h | h
      · obtain ⟨β, hβ⟩ := hC x fun u v hu hv ⟨g, hg, hug, hvg, hne⟩ =>
          hpair u v hu hv (h g hg u hug v hvg hne)
        exact ⟨β, fun q hq _ => hβ q hq⟩
      · by_cases hne : ∃ q₀ ∈ C, q₀ ∈ c.check.supp
        · obtain ⟨q₀, hq₀, hs₀⟩ := hne
          refine ⟨x q₀, fun q hq hqs => ?_⟩
          by_cases hqq : q = q₀
          · rw [hqq]
          · exact hpair q q₀ (Finset.disjoint_left.1 hCW hq) (Finset.disjoint_left.1 hCW hq₀)
              (h q hqs q₀ hs₀ hqq)
        · exact ⟨0, fun q hq hqs => absurd ⟨q, hq, hqs⟩ hne⟩
  obtain ⟨W, hWs, hW⟩ := hW hrun hcs heig
  obtain ⟨C, hCW, hCe, hC⟩ := StabCode.exists_logicalRegion hk hgens
    (G := fun u v => ∃ g ∈ gens, u ∈ Symp.support g ∧ v ∈ Symp.support g ∧ u ≠ v)
    (fun g hg u hu v hv hne => ⟨g, hg, hu, hv, hne⟩)
    (StabCode.correctsErasure_of_card_lt hd (hWs.trans_lt hs))
  obtain ⟨O, hO, rfl⟩ := hW W subset_rfl C hCW hC (self_mem_reach _ _)
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2) Cᶜ) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨z, hz⟩ := hdet hO
  exact ⟨z, fun φ hφ => hz φ hφ ψ hψ⟩

/-! ### An arbitrary input -/

/-- Among more rounds than faults, some round has no fault. -/
theorem exists_clean_round {round : List (AnyCheck ι)} {ψ : (ι → F2) → ℂ}
    (hproj : ∀ v w, Rounds round 0 v w → ∃ z : ℂ, w = z • ψ) {r : ℕ} :
    ∀ {s : ℕ} {v w : (ι → F2) → ℂ}, s < r → Rounds (List.replicate r round).flatten s v w →
      ∃ (r' s' : ℕ) (z : ℂ), s' ≤ s ∧
        Rounds (List.replicate r' round).flatten s' (z • ψ) w := by
  induction r with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    intro s v w hs hrun
    rw [List.replicate_succ, List.flatten_cons] at hrun
    obtain ⟨s₁, s₂, u, rfl, h1, h2⟩ := hrun.exists_append
    rcases Nat.eq_zero_or_pos s₁ with rfl | hpos
    · obtain ⟨z, rfl⟩ := hproj v u h1
      exact ⟨r, s₂, z, by omega, h2⟩
    · obtain ⟨r', s', z, hs', h⟩ := ih (by omega) h2
      exact ⟨r', s', z, by omega, h⟩

/-- **`d` rounds make up for an arbitrary input.** Let a round of checks with verified cats project,
when it has no fault, every state onto the line of the code state `ψ`. Then `r ≥ d` rounds with
fewer than `d` faults in all, on any input, leave for every outcome a data state whose projection
onto the code is a multiple of `ψ`. -/
theorem noisy_full_distance {S : StabCode ι} (hk : S.numLogical = 1) {d : ℕ} (hd : S.DistGE d)
    {gens : Set (Symp ι F2)} (hgens : S.hat = Submodule.span F2 gens) {round : List (AnyCheck ι)}
    (hcs : ∀ c ∈ round, c.check.VerifiedFor gens) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ round, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ)
    (hproj : ∀ v w, Rounds round 0 v w → ∃ z : ℂ, w = z • ψ) {r s : ℕ} (hr : d ≤ r) (hs : s < d)
    {v w : (ι → F2) → ℂ} (hrun : Rounds (List.replicate r round).flatten s v w) :
    ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  obtain ⟨r', s', z, hs', h⟩ := exists_clean_round hproj (hs.trans_le hr) hrun
  have hmem : ∀ c ∈ (List.replicate r' round).flatten, c ∈ round := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    rwa [List.eq_of_mem_replicate hl] at hcl
  obtain ⟨z', hz'⟩ := rounds_full_distance hk hd hgens (fun c hc => hcs c (hmem c hc))
    (S.codeSpace.smul_mem z hψ) (fun c hc => by
      obtain ⟨y, hy⟩ := heig c (hmem c hc)
      exact ⟨y, by rw [Matrix.mulVec_smul, hy, smul_comm]⟩) (hs'.trans_lt hs) h
  exact ⟨z' * z, fun φ hφ => by rw [hz' φ hφ, dotProduct_smul, smul_eq_mul, mul_assoc]⟩

/-! ### Rounds without faults -/

/-- Without faults, the check leaves data in the state `v` in a multiple of `v + M v`. -/
def AnyCheck.Ideal (c : AnyCheck ι) : Prop :=
  ∀ K v m, c.check.Run c.check.circuit 0 K →
    ∃ a : ℂ, slice (K *ᵥ input v) m = a • (v + c.check.measured *ᵥ v)

theorem Check.Run.eq_ideal {E : Type*} [Fintype E] [DecidableEq E] {c : Check ι E}
    {l : List (Loc ι E)} {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : c.Run l 0 K) :
    K = c.ideal l := by
  generalize hs : 0 = s at h
  induction h with
  | nil => rfl
  | ok ℓ _ ih => rw [ih hs, Check.ideal]
  | fault => exact absurd hs (Nat.succ_ne_zero _).symm

theorem Check.measured_mul_self {E : Type*} [DecidableEq E] (c : Check ι E) :
    c.measured * c.measured = 1 := by
  rw [Check.measured, piKron_mul, funext fun q => c.factor_mul_self q]
  exact piKron_one

/-- Checks without faults preserve the eigenvectors of commuting operators. -/
theorem Rounds.fixed_of_commute {cs : List (AnyCheck ι)} (hid : ∀ c ∈ cs, c.Ideal)
    {v w : (ι → F2) → ℂ} (h : Rounds cs 0 v w) {G : Matrix (ι → F2) (ι → F2) ℂ}
    (hG : ∀ c ∈ cs, Commute G c.check.measured) (hv : G *ᵥ v = v) : G *ᵥ w = w := by
  generalize hs : 0 = s at h
  induction h with
  | nil => exact hv
  | @cons c cs s s' K v w m hK _ ih =>
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
    refine ih (fun c' h => hid c' (List.mem_cons_of_mem _ h))
      (fun c' h => hG c' (List.mem_cons_of_mem _ h)) ?_ rfl
    obtain ⟨a, ha⟩ := hid c List.mem_cons_self K v m hK
    rw [ha, Matrix.mulVec_smul, Matrix.mulVec_add, hv, Matrix.mulVec_mulVec,
      (hG c List.mem_cons_self).eq, ← Matrix.mulVec_mulVec, hv]

/-- Commuting checks without faults leave a common `+1` eigenvector. -/
theorem Rounds.fixed {cs : List (AnyCheck ι)} (hid : ∀ c ∈ cs, c.Ideal)
    (hcomm : ∀ c ∈ cs, ∀ c' ∈ cs, Commute c.check.measured c'.check.measured)
    {v w : (ι → F2) → ℂ} (h : Rounds cs 0 v w) :
    ∀ c ∈ cs, c.check.measured *ᵥ w = w := by
  generalize hs : 0 = s at h
  induction h with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | @cons c cs s s' K v w m hK h ih =>
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · refine h.fixed_of_commute (fun c' h => hid c' (List.mem_cons_of_mem _ h))
        (fun c'' h => hcomm _ List.mem_cons_self c'' (List.mem_cons_of_mem _ h)) ?_
      obtain ⟨a, ha⟩ := hid _ List.mem_cons_self K v m hK
      rw [ha, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Check.measured_mul_self, Matrix.one_mulVec, add_comm]
    · exact ih (fun c' h => hid c' (List.mem_cons_of_mem _ h))
        (fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) rfl
        c' hc'

/-! ### One round on a color code -/

section Color

open Cultivation

variable {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

section Std

variable {κ : Type} [Fintype κ] [LinearOrder κ]

/-- The explicit check of `∏_{q ∈ T} U_q X_q U_q†` with a cat on the qubits `T`, grown from the
least of them, in which every pair in a common set of `P` is verified. -/
noncomputable def patCheck (T : Finset κ) (hT : T.Nonempty) (P : Finset (Finset κ))
    (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) : AnyCheck κ where
  E := Pairs P
  check := Check.std U hU (fun e => e.val) 0 (T.min' hT)
    (T.erase (T.min' hT)).toList
    (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) T
    (fun q hq => by by_cases h : q = T.min' hT <;> simp [h, hq])
    Finset.univ.toList (Finset.nodup_toList _) (fun e => by simp)

section

variable {T : Finset κ} {hT : T.Nonempty} {P : Finset (Finset κ)}
  {U : κ → Matrix F2 F2 ℂ} {hU : ∀ q, U q * (U q)ᴴ = 1}

theorem patCheck_measured : (patCheck T hT P U hU).check.measured =
    piKron fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1 := rfl

theorem patCheck_paired {f : Finset κ} (hf : f ∈ P) {u v : κ} (hu : u ∈ f) (hv : v ∈ f)
    (huv : u ≠ v) : (patCheck T hT P U hU).check.Paired u v := by
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨⟨(u, v), h, f, hf, hu, hv⟩, Or.inl rfl⟩
  · exact ⟨⟨(v, u), h, f, hf, hv, hu⟩, Or.inr rfl⟩

theorem patCheck_ideal (hP : ∀ f ∈ P, f ⊆ T) : (patCheck T hT P U hU).Ideal := by
  intro K v m hK
  rw [hK.eq_ideal]
  have hmem : ∀ q ∈ T, q ∈ T.min' hT :: (T.erase (T.min' hT)).toList := fun q hq => by
    by_cases h : q = T.min' hT <;> simp [h, hq]
  obtain ⟨a, -, ha⟩ := Check.std_ideal U hU (fun e : Pairs P => e.val) 0
    (T.min' hT) (T.erase (T.min' hT)).toList
    (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) T hmem Finset.univ.toList
    (Finset.nodup_toList _) (fun e => by simp) fun e => by
      obtain ⟨f, hf, h1, h2⟩ := e.property.2
      exact ⟨hmem _ (hP f hf h1), hmem _ (hP f hf h2)⟩
  have h1 := ha v m
  simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_smul] at h1
  exact ⟨_, h1⟩

end

end Std

/-- `VerifiedCat.patCheck` with the same gate on every qubit. -/
noncomputable def stdCheck (T : Finset (Fin n)) (hT : T.Nonempty) (P : Finset (Finset (Fin n)))
    (U : Matrix F2 F2 ℂ) (hU : U * Uᴴ = 1) : AnyCheck (Fin n) :=
  patCheck T hT P (fun _ => U) fun _ => hU

variable {T : Finset (Fin n)} {hT : T.Nonempty} {P : Finset (Finset (Fin n))}
  {U : Matrix F2 F2 ℂ} {hU : U * Uᴴ = 1}

theorem stdCheck_measured : (stdCheck T hT P U hU).check.measured =
    piKron fun q => if q ∈ T then U * xpow 1 * Uᴴ else 1 := rfl

theorem stdCheck_paired {f : Finset (Fin n)} (hf : f ∈ P) {u v : Fin n} (hu : u ∈ f) (hv : v ∈ f)
    (huv : u ≠ v) : (stdCheck T hT P U hU).check.Paired u v :=
  patCheck_paired hf hu hv huv

theorem stdCheck_ideal (hP : ∀ f ∈ P, f ⊆ T) : (stdCheck T hT P U hU).Ideal :=
  patCheck_ideal hP

theorem sqrt_inv_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  have h : star ((√2 : ℂ)⁻¹) = (√2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext i j
  simp only [hadamard, conjTranspose_apply, Matrix.of_apply, and_comm]
  split_ifs
  · rw [star_neg, h]
  · exact h

theorem hadamard_unitary : hadamard * hadamardᴴ = 1 := by
  rw [hadamard_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    norm_num [hadamard, sqrt_inv_mul_self]

/-- `H X H = Z`. -/
theorem hadamard_conj : hadamard * xpow 1 * hadamardᴴ =
    Matrix.of fun i j => if i = j then (-1 : ℂ) ^ i.val else 0 := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  have x00 : xpow 1 0 0 = 0 := by simp [xpow]
  have x01 : xpow 1 0 1 = 1 := by simp [xpow]
  have x10 : xpow 1 1 0 = 1 := by simp [xpow, h2]
  have x11 : xpow 1 1 1 = 0 := by simp [xpow, h2]
  rw [hadamard_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, F2.sum_eq, Matrix.mul_apply, Matrix.mul_apply, F2.sum_eq,
    F2.sum_eq]
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    norm_num [hadamard, x00, x01, x10, x11, sqrt_inv_mul_self, ZMod.val_one]

/-- The product of `X` over a set is the matrix of a Pauli operator. -/
theorem piKron_X {κ : Type} [Fintype κ] [DecidableEq κ] (f : Finset κ) :
    piKron (fun q => if q ∈ f then (1 : Matrix F2 F2 ℂ) * xpow 1 * 1ᴴ else 1) =
      Pauli.toMatrix (Pauli.ofX (colorIndicator f)) := by
  ext t s
  rw [Pauli.toMatrix_apply, piKron_apply]
  have hq : ∀ q, (if q ∈ f then (1 : Matrix F2 F2 ℂ) * xpow 1 * 1ᴴ else 1 :
      Matrix F2 F2 ℂ) (t q) (s q) = if t q = s q + colorIndicator f q then 1 else 0 := by
    intro q
    by_cases h : q ∈ f
    · have : s q = t q + 1 ↔ t q = s q + 1 := by
        constructor <;> intro h <;> rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simp [h, xpow, this]
    · simp [h, Matrix.one_apply]
  simp only [hq, Fintype.prod_boole]
  have : (∀ q, t q = s q + colorIndicator f q) ↔ t = s + colorIndicator f := funext_iff.symm
  simp only [this]
  simp

/-- The product of `Z` over a set is the matrix of a Pauli operator. -/
theorem piKron_Z {κ : Type} [Fintype κ] [DecidableEq κ] (f : Finset κ) :
    piKron (fun q => if q ∈ f then hadamard * xpow 1 * hadamardᴴ else 1) =
      Pauli.toMatrix (Pauli.ofZ (colorIndicator f)) := by
  have hsgn : ∀ (g : Finset κ) (s : κ → F2),
      ∏ q ∈ g, (-1 : ℂ) ^ (s q).val = (-1) ^ (∑ q ∈ g, s q).val := by
    intro g s
    induction g using Finset.induction_on with
    | empty => simp
    | insert a g ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      rcases F2.eq_zero_or_eq_one (s a) with h | h <;>
        rcases F2.eq_zero_or_eq_one (∑ q ∈ g, s q) with h' | h' <;>
        simp [h, h', ZMod.val_one, show (1 : F2) + 1 = 0 from rfl]
  ext t s
  rw [Pauli.toMatrix_apply, piKron_apply]
  by_cases hts : t = s
  · subst hts
    have h1 : ∏ q, (if q ∈ f then hadamard * xpow 1 * hadamardᴴ else 1 :
        Matrix F2 F2 ℂ) (t q) (t q) = ∏ q ∈ f, (-1 : ℂ) ^ (t q).val := by
      rw [← Finset.prod_subset (Finset.subset_univ f)]
      · exact Finset.prod_congr rfl fun q hq => by simp [hq, hadamard_conj]
      · intro q _ hq
        simp [hq]
    have h2 : colorIndicator f ⬝ᵥ t = ∑ q ∈ f, t q := by simp [dotProduct]
    rw [h1, hsgn]
    simp [h2]
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 hts
    rw [Finset.prod_eq_zero (Finset.mem_univ q)]
    · simp [hts]
    · by_cases h : q ∈ f <;> simp [h, hadamard_conj, hq]

variable (K : ColorComplex2D (Fin n) Φ)

/-- One round: the `X` and the `Z` check of every face, and then `H_XY^{⊗ n}` with real `T` gates.
Each cat is verified once: on all pairs of the face, and on all pairs in a common face. -/
noncomputable def colorRound (hne : ∀ f, (K.face f).Nonempty)
    (hn : (Finset.univ : Finset (Fin n)).Nonempty) : List (AnyCheck (Fin n)) :=
  Finset.univ.toList.map (fun f => stdCheck (K.face f) (hne f) {K.face f} 1 (by simp)) ++
    (Finset.univ.toList.map
      (fun f => stdCheck (K.face f) (hne f) {K.face f} hadamard hadamard_unitary) ++
      [stdCheck Finset.univ hn (Finset.univ.image K.face) tGate tGate_unitary])

/-- **Cultivation in a color code from an arbitrary input.** On a self-dual, doubly even color code
with one logical qubit, an odd number of qubits and distance at least `d`, run at least `d` rounds
of all stabilizer measurements and the check of `H_XY^{⊗ n}`, with real `T` gates and each cat
verified once, on data in any state `v`. If fewer than `d` locations are faulty, then for every
outcome the
projection of the data onto the code is a multiple of the encoded magic state. -/
theorem colorCode_cultivation (hDE : K.toCSSCode.IsDoublyEven) (hodd : Odd n)
    (hk : K.toStabCode.numLogical = 1) {d : ℕ} (hd : K.toStabCode.DistGE d)
    (hne : ∀ f, (K.face f).Nonempty) (hn : (Finset.univ : Finset (Fin n)).Nonempty) {r s : ℕ}
    (hr : d ≤ r) (hs : s < d) {v w : (Fin n → F2) → ℂ}
    (hrun : Rounds (List.replicate r (colorRound K hne hn)).flatten s v w) :
    ∃ z : ℂ, ∀ φ ∈ K.toStabCode.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ magic K.toCSSCode) := by
  have hψ : magic K.toCSSCode ∈ K.toStabCode.codeSpace :=
    Submodule.add_mem _ (CSSCode.cosetState_mem_codeSpace (Submodule.zero_mem _))
      (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace
        (one_mem_dual_C_Z K.toCSSCode K.isSelfDual hDE)))
  have hgenby := CSSCode.ofCheck_isGeneratedBy K.checkMatrix K.checkMatrix
    K.checkMatrix_mul_transpose_eq_zero
  have hX : ∀ f, Pauli.ofX (colorIndicator (K.face f)) ∈ K.toStabCode := fun f =>
    hgenby.mem (Sum.inl f)
  have hZ : ∀ f, Pauli.ofZ (colorIndicator (K.face f)) ∈ K.toStabCode := fun f =>
    hgenby.mem (Sum.inr f)
  have hT : (stdCheck Finset.univ hn (Finset.univ.image K.face) tGate
      tGate_unitary).check.measured = hxyN (Fin n) := by
    rw [stdCheck_measured, hxyN]
    congr 1
    funext q
    simp [tGate_conj]
  -- the stabilizer checks
  let st : List (AnyCheck (Fin n)) :=
    Finset.univ.toList.map (fun f => stdCheck (K.face f) (hne f) {K.face f} 1 (by simp)) ++
      Finset.univ.toList.map
        (fun f => stdCheck (K.face f) (hne f) {K.face f} hadamard hadamard_unitary)
  have hround : colorRound K hne hn =
      st ++ [stdCheck Finset.univ hn (Finset.univ.image K.face) tGate tGate_unitary] := by
    rw [colorRound, ← List.append_assoc]
  have hst : ∀ c ∈ st, c.Ideal ∧ (∀ gens, c.check.VerifiedFor gens) ∧
      ∃ Q ∈ K.toStabCode, c.check.measured = Pauli.toMatrix Q := by
    intro c hc
    have hver : ∀ (f : Φ) (U : Matrix F2 F2 ℂ) (hU : U * Uᴴ = 1) (gens : Set (Symp (Fin n) F2)),
        (stdCheck (K.face f) (hne f) {K.face f} U hU).check.VerifiedFor gens := fun f U hU gens =>
      Or.inr fun u hu v hv huv => stdCheck_paired (Finset.mem_singleton_self _) hu hv huv
    have hide : ∀ (f : Φ) (U : Matrix F2 F2 ℂ) (hU : U * Uᴴ = 1),
        (stdCheck (K.face f) (hne f) {K.face f} U hU).Ideal := fun f U hU =>
      stdCheck_ideal fun g hg => (Finset.mem_singleton.1 hg).subset
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    · exact ⟨hide _ _ _, hver _ _ _, _, hX f, piKron_X _⟩
    · exact ⟨hide _ _ _, hver _ _ _, _, hZ f, piKron_Z _⟩
  have hidT : (stdCheck Finset.univ hn (Finset.univ.image K.face) tGate tGate_unitary).Ideal :=
    stdCheck_ideal fun g _ => Finset.subset_univ g
  -- a round without faults projects onto the magic state
  have hproj : ∀ v w, Rounds (colorRound K hne hn) 0 v w →
      ∃ z : ℂ, w = z • magic K.toCSSCode := by
    intro v w h
    rw [hround] at h
    obtain ⟨s₁, s₂, u, h0, h1, h2⟩ := h.exists_append
    obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by omega
    have hfix := h1.fixed (fun c hc => (hst c hc).1) fun c hc c' hc' => by
      obtain ⟨-, -, Q, hQ, hcQ⟩ := hst c hc
      obtain ⟨-, -, Q', hQ', hcQ'⟩ := hst c' hc'
      rw [hcQ, hcQ']
      exact (K.toStabCode.commute hQ hQ').map Pauli.toMatrix
    have hu : u ∈ K.toStabCode.codeSpace := by
      refine hgenby.mem_codeSpace_iff.2 ?_
      rintro (f | f)
      · have := hfix _ (List.mem_append_left _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rwa [show (stdCheck (K.face f) (hne f) {K.face f} 1 (by simp)).check.measured = _ from
          piKron_X _] at this
      · have := hfix _ (List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rwa [show (stdCheck (K.face f) (hne f) {K.face f} hadamard
          hadamard_unitary).check.measured = _ from piKron_Z _] at this
    generalize hs2 : 0 = s₂ at h2
    cases h2 with
    | @cons _ _ s s' K' _ _ m hK h =>
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
      cases h
      obtain ⟨a, ha⟩ := hidT K' u m hK
      have hp := proj_mulVec_eq_smul_magic K.toCSSCode K.isSelfDual hDE
        (by rwa [Fintype.card_fin]) hk hu
      have h2 : u + hxyN (Fin n) *ᵥ u = (2 : ℂ) • (GaugeFixing.proj (hxyN (Fin n)) *ᵥ u) := by
        rw [GaugeFixing.proj, smul_mulVec, add_mulVec, one_mulVec, smul_smul]
        norm_num
      rw [ha, hT, h2, hp, smul_smul, smul_smul]
      exact ⟨_, rfl⟩
  have hall : ∀ c ∈ colorRound K hne hn, c.check.VerifiedFor (faceGens K) ∧
      ∃ z : ℂ, c.check.measured *ᵥ magic K.toCSSCode = z • magic K.toCSSCode := by
    intro c hc
    rw [hround] at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨-, hv, Q, hQ, hcQ⟩ := hst c hc
      exact ⟨hv _, 1, by rw [hcQ, one_smul]; exact StabCode.mem_codeSpace.1 hψ Q hQ⟩
    · obtain rfl := List.mem_singleton.1 hc
      refine ⟨Or.inl fun g hg u hu v hv huv => ?_, 1, ?_⟩
      · obtain ⟨f, hf, hgf⟩ := support_faceGens K hg
        exact stdCheck_paired hf (hgf hu) (hgf hv) huv
      · rw [hT, one_smul, magic, Matrix.mulVec_add, Matrix.mulVec_smul,
          hxyN_mulVec_cosetState_zero K.toCSSCode hDE,
          hxyN_mulVec_cosetState_one K.toCSSCode hDE, smul_smul, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_smul, add_comm]
  exact noisy_full_distance hk hd (hat_eq_span_faceGens K) (fun c hc => (hall c hc).1) hψ
    (fun c hc => (hall c hc).2) hproj hr hs hrun

end Color

end VerifiedCat
