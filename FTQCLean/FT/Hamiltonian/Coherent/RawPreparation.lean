/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.AdversarialCP
import FTQCLean.FT.Threshold.Noise.ChargedNoise
import FTQCLean.FT.Tower.Coherent.QubitBathOps

/-!
# Noisy preparation of the raw magic states

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.4: the magic states
that enter distillation are prepared at noisy physical locations. The scheduled tower with its
factories (`QHam.jlevelW`) starts from raw states `|T⟩` on its register qubits, each present from
a wait location, the first location on its qubit. This file adds the preparation locations: right
before the first location on the register qubit of a raw state, an operator `W r` of this qubit
and the bath acts, the identity without fault and any isometry with a fault. So a faulty
preparation prepares any state of the qubit, correlated with the environment in any way.

An operator that acts on the qubits of a location right before it is a part of this location: the
product is an operator of the qubits of the location, its cell and the bath
(`QCoh.IsLocalFault.mul_qloc`). So the noise with the preparations is a noise of the class treated
before, a preparation charged to the first location on its qubit, and a rate at most `p` at every
location becomes a rate at most `2 p`.

## Main definitions

* `QCoh.QNoise.before`, `QFF.FFNoise.before`: a coherent noise with operators performed right
  before the locations.
* `QFF.IsPrepOp`: the operators of a faulty preparation.
* `QHam.cpNoisyPrep`: the level `n` of the scheduled tower with its factories and noisy
  preparations of the raw magic states, as a `NoisyCircuit`.

## Main statements

* `QHam.exists_cpNoisy_of_prep`: adversarial noise of rate `p` on `QHam.cpNoisyPrep` has the
  outcome distribution of adversarial noise of rate `2 p` on `QHam.cpNoisy`.
-/

open Matrix Finset
open scoped InnerProductSpace

/-! ### Operators right before a location -/

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type} {D : STower.Circuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- A sum over a finite type of operators of a location is a faulty part. -/
theorem IsLocalFault.of_sum {x : D.L × Op D.Q} {J : Type*} [Fintype J]
    {M : J → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (E : J → Bool → H →L[ℂ] H)
    (hM : ∀ i b, IsLocalMat (opSupp x.2) (M i b)) :
    IsLocalFault D x (∑ i, slotOp x.1 (M i) (E i)) :=
  ⟨Fintype.card J, fun i => M ((Fintype.equivFin J).symm i),
    fun i => E ((Fintype.equivFin J).symm i), fun _ => hM _,
    ((Fintype.equivFin J).symm.sum_comp fun i => slotOp x.1 (M i) (E i)).symm⟩

/-- The sum of two faulty parts of a location. -/
theorem IsLocalFault.add {x : D.L × Op D.Q} {B B' : CoherentTower.Op (Cfg D.L D.Q) H}
    (h : IsLocalFault D x B) (h' : IsLocalFault D x B') : IsLocalFault D x (B + B') := by
  obtain ⟨n, M, E, hM, rfl⟩ := h
  obtain ⟨n', M', E', hM', rfl⟩ := h'
  have h := IsLocalFault.of_sum (D := D) (x := x) (J := Fin n ⊕ Fin n') (M := Sum.elim M M')
    (Sum.elim E E') fun i => by rcases i with i | i <;> [exact hM i; exact hM' i]
  rwa [Fintype.sum_sum_type] at h

/-- The ideal part of a location, up to a sign, is an operator of its qubits, its cell and the
bath. -/
theorem isLocalFault_ideal (x : D.L × Op D.Q) (A : Bool → H →L[ℂ] H) :
    IsLocalFault D x (slotOp x.1 (idealK D x) A) := by
  have h := IsLocalFault.of_sum (D := D) (x := x) (J := Unit) (M := fun _ => idealK D x)
    (fun _ => A) fun _ b => isLocalMat_skraus _ _ _ _ x.2 b
  rwa [univ_unique, sum_singleton] at h

/-- The negative of a faulty part. -/
theorem IsLocalFault.neg {x : D.L × Op D.Q} {B : CoherentTower.Op (Cfg D.L D.Q) H}
    (h : IsLocalFault D x B) : IsLocalFault D x (-B) := by
  obtain ⟨n, M, E, hM, rfl⟩ := h
  refine ⟨n, M, fun i b => -E i b, hM, ?_⟩
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext Ψ p
  simp only [_root_.neg_apply, PiLp.neg_apply, slotOp_apply, smul_neg, sum_neg_distrib]

/-- **An operator of a location after an operator of qubits and bath.** -/
theorem slotOp_mul_qbOp {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H)
    (M' : Matrix (Q → F2) (Q → F2) ℂ) (E' : H →L[ℂ] H) :
    slotOp l M E * qbOp L M' E' = slotOp l (fun b => M b * M') fun b => E b * E' := by
  ext Ψ p
  rw [mul_apply_eq_comp, slotOp_apply, slotOp_apply]
  simp only [qbOp_apply, map_sum, map_smul, smul_sum, Matrix.mul_apply, sum_smul, smul_smul,
    mul_apply_eq_comp]
  exact sum_comm

/-- **An operator on the qubits of a location and the bath, right before the location, is a part of
the location.** -/
theorem IsLocalFault.mul_qloc {x : D.L × Op D.Q} {B W : CoherentTower.Op (Cfg D.L D.Q) H}
    (hB : IsLocalFault D x B) (hW : W ∈ qloc D.L H (opSupp x.2)) : IsLocalFault D x (B * W) := by
  obtain ⟨n, M, E, hM, rfl⟩ := hB
  obtain ⟨W, hW', rfl⟩ := mem_qloc.mp hW
  have h := IsLocalFault.of_sum (D := D) (x := x)
    (J := Fin n × ↥(supF (opSupp x.2) ×ˢ supF (opSupp x.2)))
    (M := fun j b => M j.1 b * unitM (opSupp x.2) j.2.val.1 j.2.val.2)
    (fun j b => E j.1 b * W j.2.val.1 j.2.val.2)
    fun j b => (hM j.1 b).mul (isLocalMat_unitM _ _ _)
  rw [Fintype.sum_prod_type] at h
  rw [qbW_eq_sum hW', ← sum_product', sum_mul_sum]
  refine (congrArg (IsLocalFault D x) (sum_congr rfl fun i _ => ?_)).mpr h
  rw [← sum_coe_sort]
  exact sum_congr rfl fun j _ => slotOp_mul_qbOp _ _ _ _ _

/-- An operator on qubits and bath leaves the register alone. -/
theorem qbW_apply_eq_zero {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {S : Finset Q} {W : CoherentTower.Op (Cfg L Q) H} (hW : W ∈ qloc L H S) {l : L}
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) (p : Cfg L Q)
    (hp : p.1 l = true) : W Ψ p = 0 := by
  obtain ⟨W, -, rfl⟩ := mem_qloc.mp hW
  rw [qbW_apply]
  exact sum_eq_zero fun y _ => by rw [hΨ (p.1, y) hp, map_zero]

namespace QNoise

variable {q q' : ℝ}

/-- **Coherent noise with operators `W l` right before the locations**, on their qubits and the
bath, with the ideal parts `G'` and amplitudes at most `q'`. -/
noncomputable def before (N : QNoise D H q) (W G' : D.L → CoherentTower.Op (Cfg D.L D.Q) H)
    (hW : ∀ x ∈ D.prog, W x.1 ∈ qloc D.L H (opSupp x.2)) (hW1 : ∀ l, ‖W l‖ ≤ 1)
    (hG : ∀ x ∈ D.prog, ∃ A : Bool → H →L[ℂ] H, G' x.1 = slotOp x.1 (idealK D x) A)
    (hq : ∀ l, ‖N.V l * W l - G' l‖ ≤ q') : QNoise D H q' where
  V l := N.V l * W l
  G := G'
  norm_V_le l := (norm_mul_le _ _).trans
    ((mul_le_mul (N.norm_V_le l) (hW1 l) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  ideal := hG
  local_fault x hx := by
    obtain ⟨A, hA⟩ := N.ideal x hx
    obtain ⟨A', hA'⟩ := hG x hx
    have h := (N.local_fault x hx).add (hA ▸ isLocalFault_ideal x A)
    rw [sub_add_cancel] at h
    rw [sub_eq_add_neg]
    exact (h.mul_qloc (hW x hx)).add (hA' ▸ (isLocalFault_ideal x A').neg)
  norm_sub_le := hq

end QNoise

end QCoh

/-! ### Preparations before the first locations of a register -/

namespace QFF

open QCoh CSSTower HTower STower CoherentTower MTower MInj QHam

section Op

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The operators of a preparation of the qubit `q`**: the isometries of the qubit `q` and the
bath, the identity on the register and on the other qubits. -/
def IsPrepOp (q : Q) (W : CoherentTower.Op (Cfg L Q) H) : Prop :=
  W ∈ qloc L H {q} ∧ ∀ Ψ, ‖W Ψ‖ = ‖Ψ‖

end Op

section Off

variable {L X : Type*} [DecidableEq L] {S : Finset L} {G : L → X} {l : L}

/-- The operators `G` at the locations outside `S`, zero at those of `S`. -/
def offSites [Zero X] (S : Finset L) (G : L → X) (l : L) : X :=
  if l ∈ S then 0 else G l

/-- An operator before a location of `S` leaves a contraction, and none is there before a location
outside `S`. -/
theorem norm_mul_sub_offSites_le [NormedRing X] {V W : X} (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (h1 : l ∉ S → W = 1) (h : ‖V - G l‖ ≤ 1) : ‖V * W - offSites S G l‖ ≤ 1 := by
  unfold offSites
  split_ifs with hl
  · rw [sub_zero]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hV hW (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · rwa [h1 hl, mul_one]

/-- Outside `S` nothing changes. -/
theorem mul_eq_offSites [Ring X] {V W : X} (hl : l ∉ S) (h1 : W = 1) (h : V = G l) :
    V * W = offSites S G l := by
  rw [offSites, ite_eq_right hl, h1, mul_one, h]

/-- The operators outside `S` keep the equalities of `G`. -/
theorem offSites_congr [Zero X] {G' : L → X} (h : G l = G' l) :
    offSites S G l = offSites S G' l := by
  rw [offSites, offSites, h]

end Off

/-- The ideal parts `G`, and zero at the locations of `S`: an ideal part again. -/
theorem exists_offSites_ideal {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Finset L} {l : L}
    {G : L → CoherentTower.Op (Cfg L Q) H} {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} {J : Type*}
    {e : J → Bool → H →L[ℂ] H} (h0 : ∃ j, e j = 0) (h : ∃ j, G l = slotOp l K (e j)) :
    ∃ j, offSites S G l = slotOp l K (e j) := by
  unfold offSites
  split_ifs
  · obtain ⟨j, hj⟩ := h0
    refine ⟨j, ?_⟩
    rw [hj]
    ext Ψ p
    simp [slotOp_apply]
  · exact h

/-- **Coherent noise with feed-forward and operators `W l` right before the locations**, with the
ideal parts `G'`. -/
noncomputable def FFNoise.before {Out : Type} {A : FCircuit Out} {lv : ILevel A} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q q' : ℝ} (N : FFNoise lv H q)
    (W : lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (G' : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hW : ∀ x ∈ lv.B.prog, W x.1 ∈ qloc lv.B.L H (opSupp x.2)) (hW1 : ∀ l, ‖W l‖ ≤ 1)
    (hG : ∀ κ, ∀ x ∈ lv.B.prog, ∃ E : Bool → H →L[ℂ] H,
      G' κ x.1 = slotOp x.1 (idealK (lv.slice κ) x) E)
    (hq : ∀ κ l, ‖(N.N κ).V l * W l - G' κ l‖ ≤ q')
    (hc : ∀ κ κ' l, (N.N κ).G l = (N.N κ').G l → G' κ l = G' κ' l) : FFNoise lv H q' where
  N κ := (N.N κ).before W (G' κ) hW hW1 (hG κ) (hq κ)
  causal κ κ' l h := by
    obtain ⟨h1, h2⟩ := N.causal κ κ' l h
    exact ⟨congrArg (· * W l) h1, hc κ κ' l h2⟩

section Site

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {lv : JLevel A R}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The preparations of a register as operators right before its first locations**: `W r` before
the first location on the register qubit `r`, nothing before the other locations. -/
noncomputable def siteOp (lv : JLevel A R) (W : R → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :
    lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  Function.extend lv.wl W fun _ => 1

variable {W : R → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H}

omit [Fintype R] [DecidableEq R] in
/-- A property of the identity and of the preparations holds before every location. -/
theorem siteOp_induction {P : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H → Prop}
    (hs : Function.Injective lv.wl) (h1 : P 1) (l : lv.B.L) (hW : ∀ r, lv.wl r = l → P (W r)) :
    P (siteOp lv W l) := by
  by_cases h : ∃ r, lv.wl r = l
  · obtain ⟨r, rfl⟩ := h
    rw [siteOp, hs.extend_apply]
    exact hW r rfl
  · rwa [siteOp, Function.extend_apply' _ _ _ h]

omit [Fintype R] [DecidableEq R] in
/-- The preparations act on the qubits of the first locations. -/
theorem siteOp_mem (hg : LateMagic.JGood A lv) (hW : ∀ r, IsPrepOp (lv.ι r) (W r)) :
    ∀ x ∈ lv.B.prog, siteOp lv W x.1 ∈ qloc lv.B.L H (opSupp x.2) := fun x hx => by
  refine siteOp_induction (P := (· ∈ qloc lv.B.L H (opSupp x.2))) hg.wlinj (one_mem _) x.1
    fun r hr => ?_
  obtain ⟨P1, P2, hP, -⟩ := hg.first r
  have hm : (lv.wl r, Op.wait (lv.ι r)) ∈ lv.B.prog := by simp [hP]
  have e : (lv.wl r, Op.wait (lv.ι r)) = x := List.inj_on_of_nodup_map lv.B.nodup hm hx hr
  subst e
  exact (hW r).1

omit [Fintype R] [DecidableEq R] in
/-- The preparations are isometries. -/
theorem norm_siteOp_apply (hg : LateMagic.JGood A lv) (hW : ∀ r, IsPrepOp (lv.ι r) (W r))
    (l : lv.B.L) : ∀ Ψ, ‖siteOp lv W l Ψ‖ = ‖Ψ‖ :=
  siteOp_induction (P := fun U => ∀ Ψ, ‖U Ψ‖ = ‖Ψ‖) hg.wlinj (fun _ => rfl) l fun r _ => (hW r).2

omit [Fintype R] [DecidableEq R] in
/-- The preparations are contractions. -/
theorem norm_siteOp_le (hg : LateMagic.JGood A lv) (hW : ∀ r, IsPrepOp (lv.ι r) (W r))
    (l : lv.B.L) : ‖siteOp lv W l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => by
    rw [norm_siteOp_apply hg hW, one_mul]

omit [Fintype R] [DecidableEq R] in
/-- The operators at the locations without a faulty preparation are the identity. -/
theorem siteOp_eq_one (hs : Function.Injective lv.wl) {T : Finset R} (hW : ∀ r, r ∉ T → W r = 1)
    {l : lv.B.L} (hl : l ∉ T.image lv.wl) : siteOp lv W l = 1 :=
  siteOp_induction (P := (· = 1)) hs rfl l fun r hr =>
    hW r fun hT => hl (hr ▸ mem_image_of_mem _ hT)

variable {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **Coherent noise with preparations of the register qubits**: before the first location on the
register qubit `r`, the operator `W r` of this qubit and the bath, with zero ideal parts at the
first locations of the qubits in `T`. -/
noncomputable def FFNoise.prepare (N : FFNoise (lv.toI σ) H 1)
    (hg : LateMagic.JGood A lv) (T : Finset R) (W : R → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hW : ∀ r, IsPrepOp (lv.ι r) (W r) ∧ (r ∉ T → W r = 1)) : FFNoise (lv.toI σ) H 1 :=
  N.before (siteOp lv W) (fun κ => offSites (L := lv.B.L) (T.image lv.wl) (N.N κ).G)
    (siteOp_mem hg fun r => (hW r).1) (norm_siteOp_le hg fun r => (hW r).1)
    (fun κ y hy => exists_offSites_ideal (e := fun E => E) ⟨0, rfl⟩ ((N.N κ).ideal y hy))
    (fun κ l => norm_mul_sub_offSites_le ((N.N κ).norm_V_le l)
      (norm_siteOp_le hg (fun r => (hW r).1) l)
      (siteOp_eq_one hg.wlinj fun r => (hW r).2) ((N.N κ).norm_sub_le l))
    fun _ _ _ h => offSites_congr h

/-- The noise with preparations keeps the norm if the noise does. -/
theorem FFNoise.prepare_isIsometric {N : FFNoise (lv.toI σ) H 1} (hg : LateMagic.JGood A lv)
    {T : Finset R} {W : R → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H}
    (hW : ∀ r, IsPrepOp (lv.ι r) (W r) ∧ (r ∉ T → W r = 1)) {κ : A.C.L → Bool}
    (h : (N.N κ).IsIsometric) : ((N.prepare hg T W hW).N κ).IsIsometric := fun l Ψ hΨ => by
  have h1 : ∀ p : Cfg lv.B.L lv.B.Q, p.1 l = true → siteOp lv W l Ψ p = 0 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (lv.B.complete l)
    exact qbW_apply_eq_zero (siteOp_mem hg (fun r => (hW r).1) x hx) hΨ
  exact (h l (siteOp lv W l Ψ) h1).trans (norm_siteOp_apply hg (fun r => (hW r).1) l Ψ)

/-- **A realization with faulty preparations of the register qubits in `T`**: before the first
location on the register qubit `r`, the operator `W r` of this qubit and the bath, the identity
for `r ∉ T`. Its faults are those of the realization and the first locations of `T`. -/
noncomputable def CPReal.before {Φ : Finset (lv.toI σ).B.L} (x : CPReal (lv.toI σ) H Φ)
    (hg : LateMagic.JGood A lv) (T : Finset R)
    (W : R → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hW : ∀ r, IsPrepOp (lv.ι r) (W r) ∧ (r ∉ T → W r = 1)) :
    CPReal (lv.toI σ) H (Φ ∪ T.image lv.wl : Finset lv.B.L) :=
  ⟨(x.val.1.prepare hg T W hW, x.val.2), x.property.1, fun κ =>
    ⟨FFNoise.prepare_isIsometric hg hW (x.property.2 κ).1,
      fun y hy => exists_offSites_ideal (e := fun E _ => E) ⟨0, rfl⟩ ((x.property.2 κ).2.1 y hy),
      fun l hl => mul_eq_offSites (fun h => hl (mem_union_right _ h))
        (siteOp_eq_one hg.wlinj (fun r => (hW r).2) fun h => hl (mem_union_right _ h))
        ((x.property.2 κ).2.2 l fun h => hl (mem_union_left _ h))⟩⟩

end Site

end QFF

/-! ### The scheduled tower with noisy preparations of its raw magic states -/

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower MTower MInj QFF DistillTower

universe u

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
  {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)]

/-- **The realizations of a fault path `Φ` of the level `n` with noisy preparations of its raw magic
states**: those of the level (`QFF.CPReal`) and an operator for every preparation, an isometry of
the qubit and the bath, the identity for the preparations that are not in `Φ`. -/
abbrev CPPrepReal (S : 𝓜) (n : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : Finset ((SMagic.lvn S n).B.L ⊕ (Rm × (Fac.depth r).Lv))) :=
  {x : CPReal (SMagic.lvn S n) H Φ.toLeft ×
      (Rm × (Fac.depth r).Lv → CoherentTower.Op (Cfg (jlevelW S n).B.L (jlevelW S n).B.Q) H) //
    ∀ i, IsPrepOp ((jlevelW S n).ι i) (x.2 i) ∧ (i ∉ Φ.toRight → x.2 i = 1)}

/-- **A realization with noisy preparations as one without**: every preparation is performed as a
part of the first location on its qubit. -/
noncomputable def CPPrepReal.merge {S : 𝓜} {n : ℕ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Φ : Finset ((SMagic.lvn S n).B.L ⊕ (Rm × (Fac.depth r).Lv))}
    (x : CPPrepReal S n H Φ) : CPReal (SMagic.lvn S n) H (chargePath (jlevelW S n).wl Φ) :=
  CPReal.before x.val.1 (SMagic.jgood_levelW S n) Φ.toRight x.val.2 x.property

/-- **The level `n` of the scheduled tower with its factories and noisy preparations of its raw
magic states**, as a noisy circuit in the sense of Definition 14.1: the locations are those of the
level and one preparation for every raw state, right before the first location on its qubit. A
faulty preparation leaves any state of the qubit, correlated with the bath in any way; one without
fault leaves the state `|T⟩`. -/
noncomputable def cpNoisyPrep {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    NoisyCircuit.{0, 0, u} ((SMagic.lvn S n).B.L ⊕ (Rm × (Fac.depth r).Lv)) Out where
  Real Φ := CPPrepReal S n H Φ
  out x := (cpNoisy hS n H).out (CPPrepReal.merge x)
  ideal := A.adaptLaw (embed M.ι sigmaT)
  isProbDist_out x := (cpNoisy hS n H).isProbDist_out (CPPrepReal.merge x)
  isProbDist_ideal := (cpNoisy hS n H).isProbDist_ideal
  out_empty x := (cpNoisy hS n H).out_eq_ideal (CPPrepReal.merge x) (chargePath_empty _)

/-- **Noisy preparations charged to the first locations on their qubits**: an adversarial local
stochastic noise on the level with its preparations as one on the level with raw states `|T⟩`. -/
noncomputable def cpChargePrep {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {I : Type*}
    [Fintype I] (ν : AdvNoise (cpNoisyPrep hS n H) I) : AdvNoise (cpNoisy hS n H) I :=
  AdvNoise.charge (N₁ := cpNoisyPrep hS n H) (N₀ := cpNoisy hS n H)
    (Sum.elim id (jlevelW S n).wl) (chargePath (jlevelW S n).wl)
    (exists_of_mem_chargePath (jlevelW S n).wl) (fun _ x => CPPrepReal.merge x) ν

/-- **Noisy preparations of the raw magic states are faults of the first locations** (Gottesman,
Section 13.4 with Definition 14.1): an adversarial local stochastic noise with rates at most `p`
on the level with its preparations has the outcome distribution of one with rates at most `2 p` on
the level with raw states `|T⟩`. -/
theorem exists_cpNoisy_of_prep {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {I : Type*}
    [Fintype I] (ν : AdvNoise (cpNoisyPrep hS n H) I) {p : ℝ} (hp : 0 ≤ p)
    (hν : ∀ l, ν.rate l ≤ p) :
    ∃ ν' : AdvNoise (cpNoisy hS n H) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ 2 * p :=
  ⟨cpChargePrep hS n ν, rfl,
    AdvNoise.charge_rate_elim_le (SMagic.jgood_levelW S n).wlinj ν hp hν⟩

end QHam
