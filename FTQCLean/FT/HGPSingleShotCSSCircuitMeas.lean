/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCSSCircuitGates
import FTQCLean.FT.HGPSingleShotMeasCSS

/-!
# Transversal CNOT circuits with transversal measurements under circuit noise, both sectors

This file extends `FTQCLean.FT.HGPSingleShotCSSCircuitGates` with transversal measurements of
blocks. After `m.1` rounds the circuit measures block `m.2` transversally. It decodes the outcome,
corrected by the Pauli frame of the block, with the decoder `decS₁` of one block from its perfect
syndrome (`CircMeasError`). The data plus the frame after `m.1 ≤ T` rounds is the phenomenological
residual of the faults (`SingleShotCirc.dataG_add_frameG`), so a wrong measured outcome of the
circuit is a wrong measured outcome `SingleShotBlocks.MeasError` of its faults.

## Main statements

* `SingleShotCirc.circMeasError_iff`: a wrong measured outcome of the circuit is `MeasError` of
  its faults.
* `SingleShotCirc.prob_composite_meas_eq`: under composite faults, the logical error or a wrong
  measured outcome of the circuit has the probability of the phenomenological event under the
  induced law of the faults.
* `SingleShotCSS.hgp_css_circuit_blocks_gates_meas_threshold`: the same for one code `H` with
  the expansion key at width `W`; the existential below instantiates it on Gallager codes.
* `SingleShotCSS.exists_hgp_css_circuit_blocks_gates_meas_threshold`: the circuit with gates and
  measurements on blocks of `hgp H H` under composite circuit noise, both sectors.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCirc

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ]
  [DecidableEq Q] {S T : ℕ} (HX : Matrix κ Q F2) (τ : β × κ → β × Q → Fin S)
  (L : ℕ → (β × Q → F2) → β × Q → F2)

/-- A **wrong measured outcome of the circuit**: block `m.2` is measured after `m.1` rounds, and
its data corrected by the frame and then by the decoder `decS₁` of one block ends outside `Sb`. -/
def CircMeasError (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : ℕ × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) : Prop :=
  blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
    (decS₁ (HX *ᵥ blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2)).2 ∉ Sb

noncomputable instance (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : ℕ × β) :
    DecidablePred (CircMeasError (S := S) (T := T) HX τ L Sb decS decS₁ m) :=
  Classical.decPred _

/-- **A wrong measured outcome of the circuit is a wrong measured outcome of its faults**, for a
measurement after `m.1 ≤ T` rounds. -/
theorem circMeasError_iff (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (Sb : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) {m : ℕ × β} (hm : m.1 ≤ T)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) :
    CircMeasError HX τ L Sb decS decS₁ m x ↔
      MeasError HX Sb decS L decS₁ m (faults (bdiag HX) τ x) := by
  unfold CircMeasError MeasError
  rw [dataG_add_frameG (bdiag HX) τ L hadd decS x m.1 hm]

/-- Under composite faults, **the logical error or a wrong measured outcome of the circuit** has
the probability of the logical error or a wrong measured outcome of the rounds with gates under
the induced law of the faults. -/
theorem prob_composite_meas_eq (hadd : ∀ t u v, L t (u + v) = L t u + L t v) {Λ : Type*}
    [Fintype Λ] (eff : Λ → Finset (ExtLoc (β × Q) (β × κ) S T)) (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (Meas : Finset (ℕ × β))
    (hMeas : ∀ m ∈ Meas, m.1 ≤ T) (w : Finset Λ → ℝ)
    (ad : Finset Λ → (ExtLoc (β × Q) (β × κ) S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag HX) τ L (bstab Sb) decS
          (restrictTo (ω.biUnion eff) x) ∨
        ∃ m ∈ Meas, CircMeasError HX τ L Sb decS decS₁ m (restrictTo (ω.biUnion eff) x)
        then w ω * ad ω x else 0) =
      ∑ Φ with (LogicalErrorG (bdiag HX) (bstab Sb) decS L Φ ∨
          ∃ m ∈ Meas, MeasError HX Sb decS L decS₁ m Φ),
        inducedWeight w ad (fun ω x => faults (bdiag HX) τ (restrictTo (ω.biUnion eff) x)) Φ := by
  classical
  rw [sum_inducedWeight_filter]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  refine or_congr ?_ (exists_congr fun m => and_congr_right fun hm => ?_)
  · unfold CircLogicalErrorG LogicalErrorG
    rw [circFinalG_eq (bdiag HX) τ L hadd]
  · exact circMeasError_iff HX τ L hadd Sb decS decS₁ (hMeas m hm) _

end SingleShotCirc

namespace SingleShotCSS

section Sector

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- The logical error or a wrong measured outcome of the phase-flip sector of the circuit is that
of the bit-flip sector of the rounds with gates under the relabelled law of its faults. -/
theorem prob_compositeZ_meas_eq {S T : ℕ} (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) (τ : β × (ι × κ) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (Meas : Finset (ℕ × β))
    (hMeas : ∀ m ∈ Meas, m.1 ≤ T) {Λ : Type*} [Fintype Λ]
    (eff : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T)) (w : Finset Λ → ℝ)
    (ad : Finset Λ → (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHZ H H)) τ (fun s => blin (Ms s))
          (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (restrictTo (ω.biUnion eff) x) ∨
        ∃ m ∈ Meas, CircMeasError (hgpHZ H H) τ (fun s => blin (Ms s)) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS₁) m
          (restrictTo (ω.biUnion eff) x)
        then w ω * ad ω x else 0) =
      ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ ∨
          ∃ m ∈ Meas, MeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
        inducedWeight w ad
          (fun ω x => faults (bdiag (hgpHZ H H)) τ (restrictTo (ω.biUnion eff) x))
          ((eF (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι))).symm.finsetCongr Φ) := by
  rw [prob_composite_meas_eq _ _ _ (fun s => blin_add (Ms s)) eff _ _ _ Meas hMeas,
    sum_meas_blocksZ_eq]

end Sector

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits with transversal measurements on blocks of the hypergraph product
of one code under circuit noise, both Pauli sectors** (Fawzi–Grospellier–Leverrier, Theorem 1
with Section 2, per code). Let `H` have column and row weights at most `r`, let the
small-set-flip decoder of `hgp H H` satisfy the expansion key at width `W`, and let `hgp H H` have
`Z`-distance at least `W`. Take the circuit of `hgp_css_circuit_blocks_gates_threshold`, together
with transversal measurements of block `m.2` after `m.1 ≤ T` rounds for `m ∈ Meas`, decoded with
the decoder `decS₁` of one block (relabelled for the second sector). If the physical faults are
local stochastic with rate `p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and
do anything (a joint kernel `ad`), then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong
measured outcome or a final logical error, in either sector, has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`. -/
theorem hgp_css_circuit_blocks_gates_meas_threshold {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T s K' : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (β : Type*) [Fintype β]
    [DecidableEq β] (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (Meas : Finset (ℕ × β)) (hMeas : ∀ m ∈ Meas, m.1 ≤ T)
    (τX : β × (κ × ι) → β × Qb κ ι → Fin S) (τZ : β × (ι × κ) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hpX : p ≤ pcompGate r a d S s K')
    (hpZ : p ≤ pcompGate r d a S s K')
    (ad : Finset Λ → (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) ×
      (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
            (bstab (stab H)) decS (restrictTo (ω.biUnion effX) x.1) ∨
          ∃ m ∈ Meas, CircMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
            decS₁ m (restrictTo (ω.biUnion effX) x.1)) ∨
        (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
            (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
            (restrictTo (ω.biUnion effZ) x.2) ∨
          ∃ m ∈ Meas, CircMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
            (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
            (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
            (restrictTo (ω.biUnion effZ) x.2))
        then w ω * ad ω x else 0) ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  classical
  obtain ⟨hrateX, hKpX⟩ := compRate_le_pthGate (d := d) hr ha1 hs1 hK1 hp0 hpX
  obtain ⟨hrateZ, _⟩ := compRate_le_pthGate (d := a) hr hd1 hs1 hK1 hp0 hpZ
  -- The marginal kernels of the two sectors.
  set adX : Finset Λ → (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) → ℝ :=
    fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset Λ → (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) → ℝ :=
    fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type]
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type_right]
  set PX : (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) → Finset Λ → Prop := fun y ω =>
    CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s)) (bstab (stab H)) decS
        (restrictTo (ω.biUnion effX) y) ∨
      ∃ m ∈ Meas, CircMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS decS₁ m
        (restrictTo (ω.biUnion effX) y) with hPX
  set PZ : (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) → Finset Λ → Prop := fun y ω =>
    CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
        (restrictTo (ω.biUnion effZ) y) ∨
      ∃ m ∈ Meas, CircMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
        (restrictTo (ω.biUnion effZ) y) with hPZ
  -- The union bound.
  have hsplit : ∀ ω, ∑ x, (if PX x.1 ω ∨ PZ x.2 ω then w ω * ad ω x else 0) ≤
      ∑ x, (if PX x ω then w ω * adX ω x else 0) +
      ∑ y, (if PZ y ω then w ω * adZ ω y else 0) := by
    intro ω
    rw [← sum_ite_fst w ad (fun x => PX x ω) ω, ← sum_ite_snd w ad (fun y => PZ y ω) ω,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (had0 ω x))
  refine (sum_le_sum fun ω _ => hsplit ω).trans ?_
  rw [sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · simp only [hPX]
    rw [prob_composite_meas_eq _ _ _ (fun s => blin_add (Ms s)) effX _ _ _ Meas hMeas]
    exact hgp_blocks_gates_meas_threshold hr hkey hdist hcn hrn ht1 ht β Ms ha1 hd1 ha hd Meas
      hMeas decS hdecS decS₁ hdecS₁
      (isLocalStochastic_compositeFaults (bdiag (hgpHX H H)) τX effX
        (fun j => card_row_bdiag_le (card_row_hgpHX_le hcn hrn) j)
        (fun q => card_nbr_bdiag_le (card_nbr_hgpHX_le hcn hrn) q)
        hs1 hsX hKX hw hX0 hX1 hp0 hKpX) fun _ => hrateX
  · simp only [hPZ]
    rw [prob_compositeZ_meas_eq β (fun s => (Ms s)ᵀ) τZ decS decS₁ Meas hMeas effZ]
    exact hgp_blocks_gates_meas_threshold hr hkey hdist hcn hrn ht1 ht β (fun s => (Ms s)ᵀ) hd1
      ha1 (fun s i => hd s i) (fun s j => ha s j) Meas hMeas decS hdecS decS₁ hdecS₁
      (isLocalStochastic_equiv (isLocalStochastic_compositeFaults (bdiag (hgpHZ H H)) τZ effZ
        (fun j => card_row_bdiag_le (fun j' => hammingNorm_row_hgpHZ_le hcn hrn j') j)
        (fun q => card_nbr_bdiag_le (fun q' => hammingNorm_col_hgpHZ_le hcn hrn q') q)
        hs1 hsZ hKZ hw hZ0 hZ1 hp0 hKpX) _) fun _ => hrateZ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits with transversal measurements on blocks of hypergraph-product
codes under circuit noise, both Pauli sectors.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.

Take the circuit of `exists_hgp_css_circuit_blocks_gates_threshold`, together with transversal
measurements of block `m.2` after `m.1 ≤ T` rounds for `m ∈ Meas`, decoded with the decoder
`decS₁` of one block (relabelled for the second sector). If the physical faults are local
stochastic with rate `p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do
anything (a joint kernel `ad`), then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a wrong
measured outcome or a final logical error, in either sector, has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`. -/
theorem exists_hgp_css_circuit_blocks_gates_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c)
    (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (ℕ × β)), (∀ m ∈ Meas, m.1 ≤ T) →
      ∀ (τX : BX β c b r → BQ β c b r → Fin S) (τZ : BZ β c b r → BQ β c b r → Fin S)
        (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : (KX c b r → F2) → (KX c b r → F2) × (QG c b r → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (effX : Λ → Finset (ExtLoc (BQ β c b r) (BX β c b r) S T))
        (effZ : Λ → Finset (ExtLoc (BQ β c b r) (BZ β c b r) S T)),
        (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
      ∀ (w : Finset Λ → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcompGate r a d S s K' →
        p ≤ pcompGate r d a S s K' →
      ∀ (ad : Finset Λ → (ExtLoc (BQ β c b r) (BX β c b r) S T → F2) ×
          (ExtLoc (BQ β c b r) (BZ β c b r) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
                (bstab (stab H)) decS (restrictTo (ω.biUnion effX) x.1) ∨
              ∃ m ∈ Meas, CircMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
                decS₁ m (restrictTo (ω.biUnion effX) x.1)) ∨
            (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
                (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                  (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
                (restrictTo (ω.biUnion effZ) x.2) ∨
              ∃ m ∈ Meas, CircMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
                (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                  (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
                (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
                (restrictTo (ω.biUnion effZ) x.2))
            then w ω * ad ω x else 0) ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
            #Meas * (2 * (Fintype.card (QG c b r ⊕ KX c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun S t T s K' ht1 ht hs1 hK1 β _ _ Ms a d ha1 hd1
    ha hd Meas hMeas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w p hw hp0
    hpX hpZ ad had0 had1 => hgp_css_circuit_blocks_gates_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht hs1
      hK1 β Ms ha1 hd1 ha hd Meas hMeas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ
      hw hp0 hpX hpZ ad had0 had1⟩

end SingleShotCSS
