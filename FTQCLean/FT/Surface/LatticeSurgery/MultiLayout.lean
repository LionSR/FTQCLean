/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.AncillaMerge

/-!
# A certified multi-patch Pauli product measurement for every number of patches and distance

Litinski (arXiv:1808.02892, §2, Fig. 5 and App. A) measures `Z̄₀ ⋯ Z̄_R` of `R + 1` surface-code
patches in one step: an ancilla region along the `Z̄` boundaries is prepared in `|+⟩`, the checks
of the merged patch are measured (the product of the new checks is the measured operator), and
the ancilla is read in the `X` basis to split the patches off again.
`FTQCLean.FT.Surface.LatticeSurgery.MultiProtocol` certifies this with the round checker of
`FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation`, by a kernel computation, at two concrete sizes.
This file proves the certificate (`CodeDeformation.ProtocolOK`) for every number of patches and
every distance.

The two rounds of the merge and their certificate, from commutation relations alone, are in
`FTQCLean.FT.Surface.LatticeSurgery.AncillaMerge`; the relations of the planar layout are proved
here.

## The planar layout

`R + 1` patches `surfaceCode m` are stacked; the right columns of the patches carry their `Z̄`
(`surfaceZLogRight`), `(R + 1)(m + 1)` boundary qubits in all, numbered `g = (m + 1) p + r`
(`LatticeSurgery.bIdx`). Along them runs a strip of `R (m + 1) + m` qubits (`stripLen`), strip
qubit `a` between boundary qubits `a` and `a + 1`. The seam check at boundary qubit `g` is `Z` on
it and on the strip qubits `g - 1` and `g` (`stackSZ`, `stackSA`, via `stripAnc`); the `X` check
`(i, m)` of the right column of patch `p` is extended by the strip qubit between its two boundary
qubits (`stackAX`). The tracked pair is `X̄_j X̄_{j'}` for any two patches `j < j'` (the top rows,
joined during the merge by the strip qubits from patch `j` to patch `j'`) and `Z̄_{k₀}` for any
`k₀`.

## Main results

* `LatticeSurgery.stripProtocol_ok`: **`ProtocolOK` for every `R` and `m`.**
* `LatticeSurgery.stripProtocol_measurement`: every state of the initial stage goes, branch by
  branch, to a state of the final stage on which `Z̄₀ ⋯ Z̄_R` acts by its sign (the measured
  value), with `X̄_j X̄_{j'}` and `Z̄_{k₀}` carried through up to the frame;
  `LatticeSurgery.stripProtocol_nonvacuous`: some branch survives on every nonzero input.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892, §2
(Fig. 5, "Pauli product measurements") and App. A; C. Horsman et al., arXiv:1111.4022, §3.

## Scope

**Scope restriction (one tracked logical pair, `Z̄` boundaries):** the deformation framework tracks
one `X`-type and one `Z`-type logical representative (`X̄_j X̄_{j'}`, `Z̄_{k₀}`); the patches are
stacked with the strip along their `Z̄` boundaries, so the measured product is `Z̄₀ ⋯ Z̄_R` of all
patches (a sub-product is the same layout on fewer patches; mixed `X`/`Z` products and the twist
of the `Y` measurement are not treated); faults are not modelled.
-/

open Matrix FTQCLean.Cert

namespace LatticeSurgery

open CodeDeformation

/-! ### Arithmetic of the strip -/

/-- Uniqueness of the block decomposition `M a + i` with `i < M`. -/
theorem eq_of_mul_add_eq {M a b i r : ℕ} (hi : i < M) (hr : r < M)
    (h : M * a + i = M * b + r) : a = b := by
  have hM : 0 < M := by omega
  have h1 := congrArg (· / M) h
  simp only [Nat.mul_add_div hM, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hr, add_zero] at h1
  exact h1

/-- Picking the entry `t` out of a sum over `Fin n`. -/
theorem sum_fin_ite_val_eq (n t : ℕ) (f : ℕ → F2) :
    ∑ a : Fin n, (if (a : ℕ) = t then f a else 0) = if t < n then f t else 0 := by
  by_cases ht : t < n
  · rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp [ht]
    · intro b _ hb
      have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero fun b _ => by
      have : (b : ℕ) ≠ t := fun h => ht (h ▸ b.isLt)
      simp [this]]
    simp [ht]

/-- The overlap of a vector on the strip with the strip part of the `g`-th seam check: its
entries at the strip qubits `g - 1` and `g`. -/
theorem dotProduct_stripAnc (n : ℕ) (f : ℕ → F2) (g : Fin (n + 1)) :
    (fun a : Fin n => f a) ⬝ᵥ stripAnc n g =
      (if 0 < (g : ℕ) ∧ (g : ℕ) - 1 < n then f ((g : ℕ) - 1) else 0) +
        if (g : ℕ) < n then f g else 0 := by
  simp only [dotProduct, stripAnc, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq n g f]
  congr 1
  by_cases h : 0 < (g : ℕ)
  · have h1 : ∀ a : Fin n, (if (a : ℕ) + 1 = g then f a else 0) =
        if (a : ℕ) = (g : ℕ) - 1 then f a else 0 := fun a => by
      by_cases ha : (a : ℕ) + 1 = g
      · rw [ite_eq_left ha, ite_eq_left (show (a : ℕ) = (g : ℕ) - 1 by omega)]
      · simp [ha, show (a : ℕ) ≠ (g : ℕ) - 1 by omega]
    rw [Finset.sum_congr rfl fun a _ => h1 a, sum_fin_ite_val_eq]
    simp [h]
  · rw [Finset.sum_eq_zero fun a _ => by
      have : (a : ℕ) + 1 ≠ g := by omega
      simp [this]]
    simp [h]

/-- The parity count along the strip: the indicator of `[A, B)` read at the two strip qubits
next to the boundary qubit `g` gives `[g = A] + [g = B]`. -/
theorem strip_interval_parity (n A B g : ℕ) (hAB : A < B) (hB : B ≤ n) (hg : g ≤ n) :
    ((if 0 < g ∧ g - 1 < n then (if A ≤ g - 1 ∧ g - 1 < B then 1 else 0) else 0) +
        if g < n then (if A ≤ g ∧ g < B then 1 else 0) else (0 : F2)) =
      (if g = A then 1 else 0) + if g = B then 1 else 0 := by
  split_ifs <;> first | rfl | omega


/-! ### The planar layout: a stack of patches and a strip -/

section Stack

variable {R m : ℕ}

/-- The data qubits of `R + 1` patches `surfaceCode m`. -/
abbrev StackQubit (R m : ℕ) : Type := Fin (R + 1) × SurfaceQubit m

/-- A vector on patch `p`, zero on the other patches. -/
def onPatch (p : Fin (R + 1)) (v : SurfaceQubit m → F2) : StackQubit R m → F2 :=
  fun x => if x.1 = p then v x.2 else 0

/-- Vectors on different patches have zero overlap. -/
theorem onPatch_dotProduct (p p' : Fin (R + 1)) (v w : SurfaceQubit m → F2) :
    onPatch p v ⬝ᵥ onPatch p' w = if p = p' then v ⬝ᵥ w else 0 := by
  simp only [dotProduct, onPatch, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = p'
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

/-- `onPatch` commutes with sums. -/
theorem onPatch_sum {ι : Type*} (s : Finset ι) (p : Fin (R + 1)) (f : ι → SurfaceQubit m → F2) :
    onPatch p (∑ i ∈ s, f i) = ∑ i ∈ s, onPatch p (f i) := by
  funext x
  simp only [onPatch, Finset.sum_apply]
  split_ifs <;> simp

variable (R m) in
/-- The number of strip qubits: one between any two consecutive boundary qubits of the right
columns of the stacked patches. -/
def stripLen : ℕ := R * (m + 1) + m

variable (R m) in
/-- The boundary qubit `(p, r)` (row `r` of the right column of patch `p`) as the `g`-th boundary
qubit along the strip, `g = (m + 1) p + r`. -/
def bIdx : Fin (R + 1) × Fin (m + 1) ≃ Fin (stripLen R m + 1) :=
  finProdFinEquiv.trans (finCongr (by simp only [stripLen]; ring))

/-- The position of a boundary qubit along the strip. -/
theorem bIdx_val (x : Fin (R + 1) × Fin (m + 1)) :
    (bIdx R m x : ℕ) = x.2 + (m + 1) * x.1 := by
  simp [bIdx]

/-- The offset of patch `p` along the strip. -/
theorem mul_le_stripLen (p : Fin (R + 1)) : (m + 1) * (p : ℕ) ≤ R * (m + 1) := by
  rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

/-- The strip qubit between rows `i` and `i + 1` of the right column of patch `p`. -/
def ancIdx (p : Fin (R + 1)) (i : Fin m) : Fin (stripLen R m) :=
  ⟨(m + 1) * p + i, by have := mul_le_stripLen (m := m) p; simp only [stripLen]; omega⟩

variable (R m) in
/-- The `X` checks of the patches. -/
def stackGX (x : Fin (R + 1) × (Fin m × Fin (m + 1))) : StackQubit R m → F2 :=
  onPatch x.1 fun q => hgpHX (openRepCheck m) (openRepCheck m) x.2 q

variable (R m) in
/-- The strip part of the merged `X` checks: the check `(i, m)` on the right column of patch `p`
is extended by the strip qubit between its two boundary qubits. -/
def stackAX (x : Fin (R + 1) × (Fin m × Fin (m + 1))) : Fin (stripLen R m) → F2 :=
  if x.2.2 = Fin.last m then Pi.single (ancIdx x.1 x.2.1) 1 else 0

variable (R m) in
/-- The `Z` checks of the patches. -/
def stackGZ (x : Fin (R + 1) × (Fin (m + 1) × Fin m)) : StackQubit R m → F2 :=
  onPatch x.1 fun q => hgpHZ (openRepCheck m) (openRepCheck m) x.2 q

variable (R m) in
/-- The patch part of the seam check at the boundary qubit `(p, r)`. -/
def stackSZ (x : Fin (R + 1) × Fin (m + 1)) : StackQubit R m → F2 :=
  onPatch x.1 (Pi.single (Sum.inl (x.2, Fin.last m)) 1)

variable (R m) in
/-- The strip part of the seam check at the boundary qubit `(p, r)`. -/
def stackSA (x : Fin (R + 1) × Fin (m + 1)) : Fin (stripLen R m) → F2 :=
  stripAnc (stripLen R m) (bIdx R m x)

variable (R m) in
/-- The measured product `Z̄₀ ⋯ Z̄_R`. -/
def stackZProd : StackQubit R m → F2 := ∑ p, onPatch p (surfaceZLogRight m)

variable (m) in
/-- The tracked `X̄_j X̄_{j'}`: the top rows of patches `j` and `j'`. -/
def stackXL (j j' : Fin (R + 1)) : StackQubit R m → F2 :=
  onPatch j (surfaceXLog m) + onPatch j' (surfaceXLog m)

variable (m) in
/-- The strip part of the representative of `X̄_j X̄_{j'}` during the merge: the strip qubits
from the boundary of patch `j` to that of patch `j'`. -/
def stackXA (j j' : Fin (R + 1)) : Fin (stripLen R m) → F2 :=
  fun a => if (m + 1) * (j : ℕ) ≤ a ∧ (a : ℕ) < (m + 1) * j' then 1 else 0

/-- The checks of `surfaceCode m` commute. -/
theorem hgpHX_dotProduct_hgpHZ (x : Fin m × Fin (m + 1)) (y : Fin (m + 1) × Fin m) :
    (fun q => hgpHX (openRepCheck m) (openRepCheck m) x q) ⬝ᵥ
      (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) = 0 := by
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck m) (openRepCheck m)) x) y
  simpa [Matrix.mul_apply, dotProduct] using h

/-- `X̄` of `surfaceCode m` commutes with the `Z` checks. -/
theorem surfaceXLog_dotProduct_hgpHZ (y : Fin (m + 1) × Fin m) :
    surfaceXLog m ⬝ᵥ (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) = 0 := by
  have h := surfaceXLog_mem_dual_C_Z m
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at h
  have := congrFun h y
  rw [Matrix.mulVec, Pi.zero_apply] at this
  rw [dotProduct_comm]
  exact this

/-- The checks of the stacked patches commute. -/
theorem stack_hxz (x : Fin (R + 1) × (Fin m × Fin (m + 1)))
    (y : Fin (R + 1) × (Fin (m + 1) × Fin m)) : stackGX R m x ⬝ᵥ stackGZ R m y = 0 := by
  rw [stackGX, stackGZ, onPatch_dotProduct, hgpHX_dotProduct_hgpHZ, ite_self]

/-- `X̄_j X̄_{j'}` commutes with the `Z` checks of the patches. -/
theorem stack_hlz (j j' : Fin (R + 1)) (y : Fin (R + 1) × (Fin (m + 1) × Fin m)) :
    stackXL m j j' ⬝ᵥ stackGZ R m y = 0 := by
  rw [stackXL, stackGZ, add_dotProduct, onPatch_dotProduct, onPatch_dotProduct,
    surfaceXLog_dotProduct_hgpHZ, ite_self, ite_self, add_zero]

/-- The merged `X` checks commute with the seam checks. -/
theorem stack_hxs (x : Fin (R + 1) × (Fin m × Fin (m + 1))) (y : Fin (R + 1) × Fin (m + 1)) :
    stackGX R m x ⬝ᵥ stackSZ R m y + stackAX R m x ⬝ᵥ stackSA R m y = 0 := by
  obtain ⟨p, i, c⟩ := x
  obtain ⟨p', r⟩ := y
  simp only [stackGX, stackSZ, stackAX, stackSA, onPatch_dotProduct, dotProduct_single,
    mul_one, hgpHX_apply_inl]
  by_cases hc : c = Fin.last m
  · subst hc
    simp only [↓reduceIte, single_dotProduct, one_mul, stripAnc, bIdx_val, ancIdx,
      openRepCheck, Matrix.of_apply]
    by_cases hp : p = p'
    · subst hp
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    · have h1 : ¬ (m + 1) * (p : ℕ) + i + 1 = r + (m + 1) * p' := fun h =>
        hp (Fin.ext (eq_of_mul_add_eq (i := (i : ℕ) + 1) (r := r) (by omega) r.isLt
          (by omega)))
      have h2 : ¬ (m + 1) * (p : ℕ) + i = r + (m + 1) * p' := fun h =>
        hp (Fin.ext (eq_of_mul_add_eq (i := (i : ℕ)) (r := r) (by omega) r.isLt
          (by omega)))
      simp [hp, h1, h2]
  · simp [hc]

/-- The merged representative of `X̄_j X̄_{j'}` (with its path along the strip) commutes with
the seam checks. -/
theorem stack_hls (j j' : Fin (R + 1)) (hj : j < j') (y : Fin (R + 1) × Fin (m + 1)) :
    stackXL m j j' ⬝ᵥ stackSZ R m y + stackXA m j j' ⬝ᵥ stackSA R m y = 0 := by
  obtain ⟨p', r⟩ := y
  have hA : (r : ℕ) + (m + 1) * p' = (m + 1) * j ↔ j = p' ∧ (r : ℕ) = 0 := by
    constructor
    · intro h
      have e := eq_of_mul_add_eq (M := m + 1) (a := p') (b := j) (i := r) (r := 0) r.isLt
        (by omega) (by omega)
      refine ⟨Fin.ext e.symm, ?_⟩
      rw [e] at h; omega
    · rintro ⟨rfl, h⟩; omega
  have hB : (r : ℕ) + (m + 1) * p' = (m + 1) * j' ↔ j' = p' ∧ (r : ℕ) = 0 := by
    constructor
    · intro h
      have e := eq_of_mul_add_eq (M := m + 1) (a := p') (b := j') (i := r) (r := 0) r.isLt
        (by omega) (by omega)
      refine ⟨Fin.ext e.symm, ?_⟩
      rw [e] at h; omega
    · rintro ⟨rfl, h⟩; omega
  have hAB : (m + 1) * (j : ℕ) < (m + 1) * j' := Nat.mul_lt_mul_of_pos_left hj (by omega)
  have hBn : (m + 1) * (j' : ℕ) ≤ stripLen R m := by
    have := mul_le_stripLen (m := m) j'; simp only [stripLen]; omega
  have hpar := strip_interval_parity (stripLen R m) _ _ _ hAB hBn
    (Nat.lt_succ_iff.1 (bIdx R m (p', r)).isLt)
  have key := dotProduct_stripAnc (stripLen R m)
    (fun t : ℕ => if (m + 1) * (j : ℕ) ≤ t ∧ t < (m + 1) * j' then (1 : F2) else 0)
    (bIdx R m (p', r))
  rw [show stackXA m j j' ⬝ᵥ stackSA R m (p', r) = _ from key, hpar, bIdx_val]
  clear key hpar
  simp only [hA, hB, stackXL, stackSZ, add_dotProduct, onPatch_dotProduct, dotProduct_single,
    mul_one, surfaceXLog, Sum.elim_inl, Fin.ext_iff, Fin.val_zero]
  have hne : (j : ℕ) ≠ j' := Fin.val_ne_of_ne hj.ne
  by_cases h1 : (j : ℕ) = p' <;> by_cases h2 : (j' : ℕ) = p' <;> by_cases h3 : (r : ℕ) = 0 <;>
    simp only [h1, h2, h3, true_and, and_true, ite_true, ite_false] <;> first | omega | decide

/-- Every strip qubit occurs in exactly two seam checks. -/
theorem stack_hsa : ∑ x, stackSA R m x = 0 :=
  (Equiv.sum_comp (bIdx R m) (stripAnc (stripLen R m))).trans (sum_stripAnc_eq_zero _)

/-- The seam checks multiply to `Z̄₀ ⋯ Z̄_R` on the patches. -/
theorem stack_hsz : ∑ x, stackSZ R m x = stackZProd R m := by
  rw [stackZProd, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [stackSZ]
  rw [← onPatch_sum]
  congr 1
  funext q
  rcases q with ⟨r', c'⟩ | q
  · by_cases hc : c' = Fin.last m
    · subst hc
      simp [surfaceZLogRight, Finset.sum_apply, Pi.single_apply]
    · simp [surfaceZLogRight, Finset.sum_apply, hc]
  · simp [surfaceZLogRight, Finset.sum_apply]

end Stack


/-! ### The certified protocol for every number of patches and every distance -/

section StripProtocol

variable (R m : ℕ)

/-- The qubits of the layout: the data qubits of the `R + 1` patches and the strip. -/
abbrev StripQubit : Type := StackQubit R m ⊕ Fin (stripLen R m)

variable {R m}

/-- The initial stage: the checks of the `R + 1` patches, `X` on every strip qubit, the tracked
`X̄_j X̄_{j'}` and `Z̄_{k₀}`. -/
noncomputable abbrev stripStage0 (j j' k₀ : Fin (R + 1)) :
    Stage (Fintype.card (StripQubit R m)) :=
  mStage0 (stackGX R m) (stackGZ R m) (stackXL m j j') (onPatch k₀ (surfaceZLogRight m))

/-- The protocol: the merged `Z` checks, then `X` on every strip qubit. -/
noncomputable def stripProtocol (j j' k₀ : Fin (R + 1)) :
    Protocol (Fintype.card (StripQubit R m)) :=
  mProtocol (stackGX R m) (stackAX R m) (stackGZ R m) (stackSZ R m) (stackSA R m) (stackXL m j j')
    (stackXA m j j') (onPatch k₀ (surfaceZLogRight m)) (stackZProd R m)

/-- **The multi-patch strip protocol is certified for every number of patches and every
distance.** -/
theorem stripProtocol_ok {j j' : Fin (R + 1)} (hj : j < j') (k₀ : Fin (R + 1)) :
    ProtocolOK (stripStage0 (m := m) j j' k₀) (stripProtocol j j' k₀) :=
  mProtocol_ok _ _ _ _ _ _ _ _ _ stack_hxz stack_hxs (stack_hlz j j') (stack_hls j j' hj)
    stack_hsa stack_hsz

/-- The branch of the strip protocol for the outcome words `o i` of its two rounds. -/
noncomputable def stripBranch (j j' k₀ : Fin (R + 1)) (o : ℕ → ℕ → F2) :
    Matrix (Fin (Fintype.card (StripQubit R m)) → F2) (Fin (Fintype.card (StripQubit R m)) → F2)
      ℂ :=
  protoBranch (stripProtocol j j' k₀) o

/-- The final stage: the checks of the patches, `X` on every strip qubit, and the measured
`Z̄₀ ⋯ Z̄_R` as the last `Z` generator. -/
noncomputable abbrev stripStage2 (j j' k₀ : Fin (R + 1)) :
    Stage (Fintype.card (StripQubit R m)) :=
  mStage2 (stackGX R m) (stackGZ R m) (stackXL m j j') (onPatch k₀ (surfaceZLogRight m))
    (stackZProd R m)

/-- **The certified multi-patch Pauli product measurement for every number of patches and every
distance** (Litinski, arXiv:1808.02892, §2, Fig. 5 and App. A). For `R + 1` patches
`surfaceCode m`, any two of them `j < j'` and any `k₀`: for every frame `σ` of the initial stage
and every record of outcomes `o` there are final signs `σ'` and frame bits `ε`, computed from the
classical data alone, such that every state of the initial stage goes to a state of the final
stage, on which `Z̄₀ ⋯ Z̄_R` acts by the sign `σ' false |PZ|` (the measured value), while
`X̄_j X̄_{j'}` and `Z̄_{k₀}`, which commute with the measured product, act after the protocol as
before it, up to the frame. -/
theorem stripProtocol_measurement {j j' : Fin (R + 1)} (hj : j < j') (k₀ : Fin (R + 1))
    (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2),
      ∀ ψ : (Fin (Fintype.card (StripQubit R m)) → F2) → ℂ,
        InStage (stripStage0 j j' k₀) σ ψ →
          InStage (stripStage2 j j' k₀) σ' (stripBranch j j' k₀ o *ᵥ ψ) ∧
          op false (tv (Sum.elim (stackZProd R m) 0)) *ᵥ (stripBranch j j' k₀ o *ᵥ ψ) =
            F2.sign ℂ (σ' false (Fintype.card (Fin (R + 1) × (Fin (m + 1) × Fin m)))) •
              (stripBranch j j' k₀ o *ᵥ ψ) ∧
          op true (tv (Sum.elim (stackXL m j j') 0)) *ᵥ (stripBranch j j' k₀ o *ᵥ ψ) =
            F2.sign ℂ (ε true) • (stripBranch j j' k₀ o *ᵥ
              (op true (tv (Sum.elim (stackXL m j j') 0)) *ᵥ ψ)) ∧
          op false (tv (Sum.elim (onPatch k₀ (surfaceZLogRight m)) 0)) *ᵥ
              (stripBranch j j' k₀ o *ᵥ ψ) =
            F2.sign ℂ (ε false) • (stripBranch j j' k₀ o *ᵥ
              (op false (tv (Sum.elim (onPatch k₀ (surfaceZLogRight m)) 0)) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := mProtocol_measurement _ _ _ _ _ _ _ _ _ stack_hxz stack_hxs
    (stack_hlz j j') (stack_hls j j' hj) stack_hsa stack_hsz σ o
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2.1, (h ψ hψ).2.2 true,
    (h ψ hψ).2.2 false⟩⟩

/-- Some branch of the strip protocol survives on every nonzero input. -/
theorem stripProtocol_nonvacuous (j j' k₀ : Fin (R + 1))
    {ψ : (Fin (Fintype.card (StripQubit R m)) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, stripBranch j j' k₀ o *ᵥ ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hψ

end StripProtocol

end LatticeSurgery
