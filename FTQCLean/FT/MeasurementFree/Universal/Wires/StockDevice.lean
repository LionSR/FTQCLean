/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.CoolingDevice

/-!
# A circuit without measurement on a stock of ancillas (Section 15.4.3)

Gottesman, Section 15.4.3, dephasing noise: the state `|0⟩` is not changed by the noise, so all
ancillas that a computation needs can be prepared at the beginning and wait until they are used.
Used ancillas cannot be reset, so every ancilla is used once, and the number of ancillas is the
number of time steps for every wire.

This file runs a circuit without measurement on such a stock. The noise of every qubit is any
channel that does not change the state `|0⟩`, which includes dephasing. The circuit is the one on
the pool of registers of `FTQCLean.FT.MeasurementFree.Universal.Wires.CoolingDevice`, with one
register of one qubit for every wire and every time step, whose gates while it waits are the
identity. The preparations at the beginning are noisy: the preparation of an ancilla is any channel
close to the one that replaces the qubit by `|0⟩`. The wires are in an arbitrary joint state.

## Main definitions

* `NonUnitalQubit.prepZero`: the channel that replaces a qubit by `|0⟩`.
* `NonUnitalQubit.regsAt`: the registers at the disposal of some wires in a time step.

## Main statements

* `NonUnitalQubit.exists_piMap_regFams`: a register that waits is the identity on ancillas in `|0⟩`.
* `HilbertMB.WSpec.exists_stockCircuit`: **the outcome distribution of the circuit on the stock**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 15.4.3, 15.8.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open BravyiKoenig (IsLayer layerMat)
open HilbertMB.SteaneCh (liftI_one)
open scoped Kronecker ComplexOrder

namespace NonUnitalQubit

/-! ### The preparation of `|0⟩` -/

/-- **The preparation of `|0⟩` in place of the state of a qubit.** -/
def prepZero : KrausFamily (ZMod 2) (ZMod 2) := discardPrep (ZMod 2) (Pi.single 0 1)

theorem prepZero_isTP : prepZero.IsTP := discardPrep_isTP (by simp [Pi.single_apply])

theorem map_prepZero (X : QubitMat) : prepZero.map X = X.trace • single 0 0 1 :=
  map_discardPrep_single 0 X

/-- A channel that does not change `|0⟩` does nothing after a preparation of `|0⟩`. -/
theorem comp_map_prepZero {φ : QubitMat →ₗ[ℂ] QubitMat} (h : φ (single 0 0 1) = single 0 0 1) :
    φ ∘ₗ prepZero.map = prepZero.map :=
  LinearMap.ext fun X => by rw [LinearMap.comp_apply, map_prepZero, map_smul, h]

theorem map_prepZero_idem : prepZero.map ∘ₗ prepZero.map = prepZero.map :=
  comp_map_prepZero (by rw [map_prepZero, trace_single_eq_same, one_smul])

/-- The reset of the root of a register of one qubit is the preparation of `|0⟩`. -/
theorem map_resetRoot_zero :
    (resetRoot 0).map = (KrausFamily.pi fun _ : CIdx 0 => prepZero).map := by
  refine linearMap_ext_single fun x y => ?_
  rw [map_pi_eq_piMap, piMap_single, KrausFamily.map_apply]
  ext σ τ
  have h1 : ∀ s : Bits 0, ∀ z : Bits 0, s = Function.update z (root 0) 0 ↔ s (root 0) = 0 := by
    intro s z
    refine ⟨fun h => by rw [h, Function.update_self], fun h => funext fun i => ?_⟩
    cases i
    exact h.trans (Function.update_self (root 0) 0 z).symm
  have h2 : ∀ a : ZMod 2, ((resetRoot 0).op a * single x y 1 * ((resetRoot 0).op a)ᴴ :
      QubitOp (CIdx 0))
      σ τ = (if σ (root 0) = 0 ∧ x (root 0) = a then 1 else 0) *
        if τ (root 0) = 0 ∧ y (root 0) = a then 1 else 0 := by
    intro a
    rw [Matrix.mul_apply, sum_eq_single y (fun z _ hz => by
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, zero_mul]) fun h => absurd (mem_univ _) h,
      Matrix.mul_single_apply_same, mul_one, conjTranspose_apply]
    simp only [resetRoot, of_apply, KrausFamily.star_ite_one_zero, h1]
  rw [Matrix.sum_apply, piKron_apply]
  refine (sum_congr rfl fun (a : ZMod 2) _ => h2 a).trans ?_
  have h3 : ∏ q : CIdx 0, prepZero.map (single (x q) (y q) 1) (σ q) (τ q) =
      prepZero.map (single (x (root 0)) (y (root 0)) 1) (σ (root 0)) (τ (root 0)) :=
    Fintype.prod_unique (ι := Unit) _
  rw [h3, map_prepZero, Matrix.smul_apply, single_apply]
  change ∑ a : ZMod 2, _ = _
  by_cases hs : σ (root 0) = 0 <;> by_cases ht : τ (root 0) = 0 <;>
    by_cases hx : x (root 0) = y (root 0)
  all_goals simp [hs, ht, hx, eq_comm]

section Device

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The reset of the root of a placed register of one qubit. -/
theorem map_placeFam_resetRoot_zero (κ : CIdx 0 ↪ ι) :
    (placeFam κ (resetRoot 0)).map = (noiseOn (fun _ => prepZero) (univ.map κ)).map := by
  rw [map_placeFam, map_resetRoot_zero, ← map_placeFam]
  exact map_placeFam_pi κ fun _ => prepZero

/-- A product of channels that act on every qubit on its own and do nothing to `|0⟩` is such a
channel. -/
theorem exists_piMap_seqFam : ∀ {Fs : List (KrausFamily (ι → ZMod 2) (ι → ZMod 2))},
    (∀ F ∈ Fs, ∃ φ : ι → QubitMat →ₗ[ℂ] QubitMat, F.map = piMap φ ∧ ∀ q, φ q ∘ₗ prepZero.map
      = prepZero.map) →
      ∃ φ : ι → QubitMat →ₗ[ℂ] QubitMat, (seqFam Fs).map = piMap φ ∧
        ∀ q, φ q ∘ₗ prepZero.map = prepZero.map
  | [], _ => ⟨fun _ => LinearMap.id, map_single_one.trans piMap_id.symm, fun _ =>
      LinearMap.id_comp _⟩
  | F :: Fs, h => by
    obtain ⟨φ, hφ, hφ0⟩ := h F List.mem_cons_self
    obtain ⟨ψ, hψ, hψ0⟩ := exists_piMap_seqFam fun F' hF' => h F' (List.mem_cons_of_mem _ hF')
    refine ⟨fun q => φ q ∘ₗ ψ q, ?_, fun q => by rw [LinearMap.comp_assoc, hψ0, hφ0]⟩
    rw [← piMap_comp, ← hφ, ← hψ]
    exact LinearMap.ext fun X => KrausFamily.map_comp _ _ X

variable {W : Type} [Fintype W] [DecidableEq W] {N L m T : ℕ} {S : Fin m → Finset W}
  {τ : Fin m → ℕ} {lg : Fin m → BravyiKoenig.Gate (CoolQ W N L)}
  {u : W → Fin (N + 1) → ℕ → Matrix.unitaryGroup (Bits L) ℂ}
  {K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)}

/-- **The registers wait**: with the identity as the gates of the registers and a noise that does
not change `|0⟩`, the steps of the registers act on every qubit on its own and do nothing to
`|0⟩`. -/
theorem exists_piMap_regFams (hu : ∀ v p i, u v p i = 1)
    (hK0 : ∀ q, (K q).map (single 0 0 1) = single 0 0 1) (j : Fin m) :
    ∃ φ : CoolQ W N L → QubitMat →ₗ[ℂ] QubitMat,
      (seqFam (regFams T S τ lg u K j)).map = piMap φ ∧
        ∀ q, φ q ∘ₗ prepZero.map = prepZero.map := by
  refine exists_piMap_seqFam fun F hF => ?_
  obtain ⟨v, -, p, t, rfl⟩ := mem_regFams hF
  have h1 : (regGate u v p t).mat = 1 := by
    change SteaneCh.liftI _ (u _ _ _).val = 1
    rw [hu]
    exact liftI_one _
  refine ⟨fun q => if q ∈ (regGate u v p t).supp then (K q).map else LinearMap.id, ?_, fun q => ?_⟩
  · rw [map_gateNoise, h1, map_single_one, LinearMap.comp_id, map_noiseOn]
  · beta_reduce
    split_ifs
    · exact comp_map_prepZero (hK0 q)
    · exact LinearMap.id_comp _

/-- **The registers at the disposal of the wires `A` in the time step `t`.** -/
def regsAt (A : Finset W) (t : ℕ) : Finset (CoolQ W N L) :=
  (A ×ˢ ({phase N t} : Finset (Fin (N + 1))) ×ˢ (univ : Finset (CIdx L))).map
    ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype W] [DecidableEq W] in
theorem mem_regsAt {A : Finset W} {t : ℕ} {x : CoolQ W N L} :
    x ∈ regsAt A t ↔ ∃ v ∈ A, ∃ c, x = Sum.inr (v, phase N t, c) := by
  rw [regsAt, mem_map]
  constructor
  · rintro ⟨⟨v, p, c⟩, h, rfl⟩
    obtain ⟨hv, hp⟩ := mem_product.1 h
    obtain rfl := mem_singleton.1 (mem_product.1 hp).1
    exact ⟨v, hv, c, rfl⟩
  · rintro ⟨v, hv, c, rfl⟩
    exact ⟨(v, phase N t, c), mem_product.2 ⟨hv, mem_product.2 ⟨mem_singleton_self _,
      mem_univ c⟩⟩, rfl⟩

omit [Fintype W] [DecidableEq W] in
/-- Different time steps up to `N` have different registers. -/
theorem phase_injOn {s t : ℕ} (hs : s < N + 1) (ht : t < N + 1) (h : phase N s = phase N t) :
    s = t := by
  have h1 : s % (N + 1) = t % (N + 1) := Fin.ext_iff.1 h
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h1

/-- **The registers of a location are not touched before**, if there is one register for every time
step. -/
theorem segFam_supported_compl_regsAt (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j))
    (h1 : ∀ j, τ j < N + 1) (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
    {i j : Fin m} (hij : j < i) (k : (segFam (N + 1) S τ lg u K j).Index) :
    ((segFam (N + 1) S τ lg u K j).op k).IsSupportedOn (regsAt (S i) (τ i))ᶜ := by
  refine seqFam_forall (p := fun M => M.IsSupportedOn (regsAt (S i) (τ i))ᶜ)
    (isSupportedOn_one _) (fun _ _ hA hB => hA.mul hB) (fun F hF k => ?_) k
  rcases List.mem_cons.1 hF with rfl | hF
  · refine (gateNoise_supported _ k).mono fun x hx => mem_compl.2 fun hx' => ?_
    obtain ⟨v, hv, c, rfl⟩ := mem_regsAt.1 hx'
    rw [hlg] at hx
    obtain ⟨hv', hp⟩ := inr_mem_useSites.1 hx
    exact (h2 j i v hij hv' hv).ne' (phase_injOn (h1 i) (h1 j) hp)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hF
    obtain ⟨v, hv, p, t, -, -, hf, rfl⟩ := mem_regSeg.1 he
    refine (gateNoise_supported _ k).mono fun x hx => mem_compl.2 fun hx' => ?_
    obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
    obtain ⟨v', hv', c', h⟩ := mem_regsAt.1 hx'
    obtain ⟨rfl, rfl, -⟩ : v = v' ∧ p = phase N (τ i) ∧ c = c' := by simpa using h
    have h3 := h2 j i v hij hv hv'
    rcases hf.2.1 with h4 | h4
    · exact h3.ne (phase_injOn (h1 j) (h1 i) h4)
    · have := h1 i
      omega

/-- **The stock**: the preparations of the registers of the locations are the preparations of all
registers, if there is one register for every wire and every time step. -/
theorem prod_noiseOn_regsAt (h1 : ∀ j, τ j < N + 1)
    (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < N + 1, ∃ j, w ∈ S j ∧ τ j = s)
    (B : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)) :
    (List.ofFn fun i : Fin m =>
      ((noiseOn B (regsAt (S i.rev) (τ i.rev))).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod =
      (noiseOn B (regQ W N L)).map := by
  have key := List.prod_ofFn_rev_biUnion
    (f := fun A => ((noiseOn B A).map : Module.End ℂ (QubitOp (CoolQ W N L)))) (noiseOn_empty B)
    (fun A A' h => (noiseOn_union B h).symm) (fun i : Fin m => regsAt (S i) (τ i))
    fun i j hij => ?_
  · rw [key]
    refine congrArg (fun A => (noiseOn B A).map) (Finset.ext fun x => ?_)
    rw [mem_biUnion]
    rcases x with w | ⟨v, p, c⟩
    · refine iff_of_false ?_ (inl_notMem_regQ w)
      rintro ⟨i, -, h⟩
      obtain ⟨v, -, c, h⟩ := mem_regsAt.1 h
      exact Sum.inl_ne_inr h
    · refine iff_of_true ?_ (inr_mem_regQ _)
      obtain ⟨j, hj, h⟩ := h3 v p p.isLt
      refine ⟨j, mem_univ j, mem_regsAt.2 ⟨v, hj, c, ?_⟩⟩
      rw [h, show phase N (p : ℕ) = p from Fin.ext (Nat.mod_eq_of_lt p.isLt)]
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, hv, c, rfl⟩ := mem_regsAt.1 hx
    obtain ⟨v', hv', c', h⟩ := mem_regsAt.1 hx'
    obtain ⟨rfl, hp, -⟩ : v = v' ∧ phase N (τ i) = phase N (τ j) ∧ c = c' := by simpa using h
    have h4 := phase_injOn (h1 i) (h1 j) hp
    rcases lt_or_gt_of_ne hij with h5 | h5
    · exact (h2 i j v h5 hv hv').ne h4
    · exact (h2 j i v h5 hv' hv).ne h4.symm

end Device

end NonUnitalQubit

namespace HilbertMB

open HilbertStrip SteaneCh DepthOne NonUnitalQubit

variable {W Out : Type} [Fintype W] [DecidableEq W] [Fintype Out] [DecidableEq Out] {n : ℕ}

/-- **A circuit without measurement on a stock of ancillas** (Gottesman, Section 15.4.3, dephasing
noise, with Section 15.8.3). Let the locations of a circuit without measurement have time steps
`τ j < T`, `T = N + 1`, such that every wire is in exactly one location in every time step, in the
order of the locations, and let every location be a unitary gate or erase its wire. Let the fault
paths that change the outcome distribution `τ₀`, with any faults at an initial set `I` of locations,
have the cost `κ < 1` at rates of at least `5 δ` for every wire of a location outside `I`.

Then there are `T` layers `Ls` of gates on the wires and on `T` ancillas for every wire, of a size
that does not depend on the length of the circuit, with the following property. Let the noise `K q`
of every qubit `q` be a channel within `δ` of the identity that does not change the state `|0⟩`. At
the beginning every ancilla `q` is prepared in the state `|0⟩` by a channel `B q` within `δ` of the
preparation of `|0⟩`, after which the ancillas are not reset; the wires are in any joint state. Then
all qubits run through the layers `Ls`, the noise `K q` acts on every qubit `q` after every layer,
and the wires are read, the measurement of the wire `q` after a channel `M q` within `δ` of the
identity. The outcome distribution is within `κ` of `τ₀`. -/
theorem WSpec.exists_stockCircuit (Ws : WSpec W n Out) {N : ℕ} {τ : Fin (n + 2) → ℕ}
    (h1 : ∀ j, τ j < N + 1)
    (h2 : ∀ j j' w, j < j' → w ∈ Ws.supp j → w ∈ Ws.supp j' → τ j < τ j')
    (h3 : ∀ w, ∀ s < N + 1, ∃ j, w ∈ Ws.supp j ∧ τ j = s)
    (hloc : ∀ j, IsUnitaryLoc (Ws.kind j) ∨ IsEraseLoc (Ws.kind j)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, (Ws.supp j).card ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {I : Finset (Fin (n + 2))} (hI : Ws.IsInitial I) {ρ : Fin (n + 2) → ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ j) (hρ : ∀ j ∉ I, (Ws.supp j).card * (5 * δ) ≤ ρ j)
    {τ₀ : Out → ℝ} {κ : ℝ} (hκ : CohClose Ws.noisy I τ₀ ρ κ) (hκ1 : κ < 1) :
    ∃ Ls : List (List (BravyiKoenig.Gate (CoolQ W N 0))), Ls.length = N + 1 ∧
      (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ k * 2) ∧
      ∀ K : CoolQ W N 0 → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (K q).IsTP) →
        (∀ q, (K q).map (single 0 0 1) = single 0 0 1) →
        (∀ q, diamondNorm ((K q).map - LinearMap.id) ≤ δ) →
      ∀ B : CoolQ W N 0 → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (B q).IsTP) →
        (∀ q, diamondNorm ((B q).map - prepZero.map) ≤ δ) →
      ∀ M : CoolQ W N 0 → KrausFamily (ZMod 2) (ZMod 2), (∀ q, (M q).IsTP) →
        (∀ q, diamondNorm ((M q).map - LinearMap.id) ≤ δ) →
        ∀ σ : QubitOp (CoolQ W N 0), σ.PosSemidef → σ.trace = 1 →
          ∑ o, |poolOut Ws.read ((noiseOn M (wireQ univ)).map ((noisyRun K (Ls.map layerMat)).map
            ((noiseOn B (regQ W N 0)).map σ))) o - τ₀ o| ≤ κ := by
  obtain ⟨lg, hlg, hLs, h⟩ := Ws.exists_poolCircuit (L := 0) h1 h2 h3 hloc hk1 hk
    (fun _ _ _ => 1) hδ0 (η := 2 * δ) (by positivity) hI hρ0
    (fun j hj => le_of_eq_of_le (by ring) (hρ j hj)) hκ hκ1
  refine ⟨_, by rw [coolLayers, List.length_map, List.length_range], hLs,
    fun K hK hK0 hδ B hB hBδ M hM hMδ σ hσ hσ1 => ?_⟩
  have h4 := h K hK hδ (fun j => noiseOn B (regsAt (Ws.supp j) (τ j))) (fun j => noiseOn_isTP hB _)
    (fun j i => (noiseOn_supported B _ i).mono fun x hx => ?_)
    (fun i j hij => map_commute_of_disjoint (noiseOn_supported B _)
      (segFam_supported_compl_regsAt hlg h1 h2 hij) disjoint_compl_right)
    (fun j q _ hq => ?_) M hM hMδ σ hσ hσ1
  · rwa [prod_noiseOn_regsAt h1 h2 h3 B] at h4
  · obtain ⟨v, hv, c, rfl⟩ := mem_regsAt.1 hx
    exact mem_inter.2 ⟨inr_mem_regQ _, inr_mem_blockQ.2 hv⟩
  · -- the ancilla of an erasing location
    obtain ⟨φ, hφ, hφ0⟩ := exists_piMap_regFams (T := N + 1) (S := Ws.supp) (τ := τ) (lg := lg)
      (u := fun _ _ _ => 1) (fun _ _ _ => rfl) hK0 j
    set x : CoolQ W N 0 := Sum.inr (q, phase N (τ j), root 0) with hx
    have hA : (regsAt (Ws.supp j) (τ j) : Finset (CoolQ W N 0)) = {x} := by
      ext y
      rw [mem_regsAt, mem_singleton, hq]
      constructor
      · rintro ⟨v, hv, c, rfl⟩
        rw [mem_singleton.1 hv]
        rfl
      · rintro rfl
        exact ⟨q, mem_singleton_self q, root 0, rfl⟩
    have hA' : univ.map (regEmb q (phase N (τ j)) : CIdx 0 ↪ CoolQ W N 0) = {x} := by
      rw [← hA, hq]
      ext y
      rw [mem_map_regEmb, mem_regsAt]
      simp only [mem_singleton, exists_eq_left]
    have hs : ∀ F : CoolQ W N 0 → KrausFamily (ZMod 2) (ZMod 2),
        (noiseOn F {x}).map = onSite x (F x).map := fun F => by
      rw [map_noiseOn, onSite]
      refine congrArg piMap (funext fun y => ?_)
      by_cases hy : y = x
      · rw [hy, ite_eq_left (mem_singleton_self x), Function.update_self]
      · rw [ite_eq_right (by rwa [mem_singleton]), Function.update_of_ne hy]
    rw [map_placeFam_resetRoot_zero, hA', hA, hφ]
    set r := (noiseOn (fun _ : CoolQ W N 0 => prepZero) {x}).map with hr
    have hr0 : r ∘ₗ piMap φ ∘ₗ r = piMap φ ∘ₗ r := by
      rw [hr, map_noiseOn, piMap_comp, piMap_comp]
      refine congrArg piMap (funext fun y => ?_)
      by_cases hy : y ∈ ({x} : Finset (CoolQ W N 0))
      · rw [ite_eq_left hy, hφ0, map_prepZero_idem]
      · rw [ite_eq_right hy, LinearMap.id_comp]
    have h5 : piMap φ ∘ₗ (noiseOn B {x}).map - r ∘ₗ piMap φ ∘ₗ (noiseOn B {x}).map =
        (piMap φ - r ∘ₗ piMap φ) ∘ₗ onSite x ((B x).map - prepZero.map) := by
      rw [← onSite_sub, ← hs B, ← hs fun _ => prepZero, ← hr, LinearMap.comp_sub,
        LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, hr0,
        sub_self, sub_zero]
    rw [h5]
    have h6 : diamondNorm (piMap φ - r ∘ₗ piMap φ) ≤ 2 := by
      have h7 : (seqFam (regFams (N + 1) Ws.supp τ lg (fun _ _ _ => 1) K j)).IsTP :=
        regFams_isTP hK j
      have h8 : r ∘ₗ piMap φ = ((noiseOn (fun _ => prepZero) {x}).comp
          (seqFam (regFams (N + 1) Ws.supp τ lg (fun _ _ _ => 1) K j))).map := by
        rw [hr, ← hφ]
        exact (LinearMap.ext fun X => KrausFamily.map_comp _ _ X).symm
      rw [h8, ← hφ]
      exact diamondNorm_map_sub_map_le_two h7 ((noiseOn_isTP (fun _ => prepZero_isTP) _).comp h7)
    exact (diamondNorm_comp_le _ _).trans (mul_le_mul h6 ((diamondNorm_onSite_le x _).trans (hBδ x))
      (diamondNorm_nonneg _) zero_le_two)

end HilbertMB
