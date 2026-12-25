/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShotLocal
import FTQCLean.Classical.LDPC.FlipDecoder
import FTQCLean.FT.Counting.FractionPeierls

/-!
# Single-shot small-set-flip decoding of random errors

The single-shot theorem `SingleShot.round` needs the error to be small, of weight below the
distance. Random errors of constant rate are not small. The decoder still corrects them, because
it acts on each cluster of errors separately and the clusters are small with high probability
(Fawzi–Grospellier–Leverrier, Section 5).

The **cluster graph** (`clusterGraph`) has the qubits and the checks as vertices. Two qubits are
adjacent if they share a check or a generator; a qubit and a check are adjacent if the check acts
on the qubit. Faults are qubit errors and syndrome errors, a set `Φ` of vertices. Take a stopped
run of the decoder from the observed syndrome. Its support `X` consists of the faults and the
qubits of its flips. Each connected component `Y` of `X` behaves as if it were alone
(`SingleShot.cluster_round`). Its flips weigh at most `2 K` times its syndrome, so
`|Y| ≤ M |Y ∩ Φ|` with `M = (1 + 2 K)(1 + Δ)` (`card_le_of_sep`): the components contain a
constant fraction of faults.

`decodes_of_noFracCluster`: **if no connected set of at least `t` vertices contains a fraction
`1/M` of faults, and `(1 + 2 K (Δ + 1)) t ≤ W`, then every stopped run leaves a residual within
`20 K |D|` of the stabilizers**, whatever the total number of faults.

`prob_fails_le`: under local stochastic noise of rate `p ≤ q^M` with `2 e Δ_G q < 1`, where
`Δ_G` bounds the degree of the cluster graph, the probability that some stopped run fails is at
most `(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Section 5 (with the residual bounded in weight, not
shown to be local stochastic).
-/

open Finset Matrix Relation SingleShot

namespace SingleShotPerc

variable {κ Q ι : Type*}

/-! ### The cluster graph -/

/-- Adjacency in the cluster graph. -/
def tAdj (HX : Matrix κ Q F2) (G : ι → Finset Q) : Q ⊕ κ → Q ⊕ κ → Prop
  | .inl q, .inl q' => q ≠ q' ∧ ((∃ k, HX k q ≠ 0 ∧ HX k q' ≠ 0) ∨ ∃ i, q ∈ G i ∧ q' ∈ G i)
  | .inl q, .inr k => HX k q ≠ 0
  | .inr k, .inl q => HX k q ≠ 0
  | .inr _, .inr _ => False

/-- **The cluster graph**: qubits sharing a check or a generator are adjacent, and so are a check
and the qubits it acts on. -/
def clusterGraph (HX : Matrix κ Q F2) (G : ι → Finset Q) : SimpleGraph (Q ⊕ κ) where
  Adj := tAdj HX G
  symm := ⟨fun u v h => by
    rcases u with q | k <;> rcases v with q' | k' <;> simp only [tAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.imp (fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩) fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by rcases u with q | k <;> simp [tAdj] at h⟩

variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

theorem adj_inl_inl_of_check {q q' : Q} (hne : q ≠ q') {k : κ} (h : HX k q ≠ 0)
    (h' : HX k q' ≠ 0) : (clusterGraph HX G).Adj (.inl q) (.inl q') :=
  ⟨hne, Or.inl ⟨k, h, h'⟩⟩

theorem adj_inl_inl_of_gen {q q' : Q} (hne : q ≠ q') {i : ι} (h : q ∈ G i) (h' : q' ∈ G i) :
    (clusterGraph HX G).Adj (.inl q) (.inl q') :=
  ⟨hne, Or.inr ⟨i, h, h'⟩⟩

theorem adj_inl_inr {q : Q} {k : κ} (h : HX k q ≠ 0) :
    (clusterGraph HX G).Adj (.inl q) (.inr k) := h

theorem adj_inr_inl {q : Q} {k : κ} (h : HX k q ≠ 0) :
    (clusterGraph HX G).Adj (.inr k) (.inl q) := h

/-! ### Connected components of a finite set -/

section Components

variable {V : Type*} (Γ : SimpleGraph V)

/-- The connected component of `u` in the subgraph induced on `X`. -/
noncomputable def componentOf (X : Finset V) (u : V) : Finset V :=
  open Classical in
  X.filter fun v => ∃ hu : u ∈ X, ∃ hv : v ∈ X, (Γ.induce (X : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

variable {Γ}

theorem mem_componentOf {X : Finset V} {u v : V} :
    v ∈ componentOf Γ X u ↔
      ∃ hu : u ∈ X, ∃ hv : v ∈ X, (Γ.induce (X : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [componentOf, mem_filter]
  exact ⟨fun h => h.2, fun ⟨hu, hv, hr⟩ => ⟨hv, hu, hv, hr⟩⟩

theorem self_mem_componentOf {X : Finset V} {u : V} (hu : u ∈ X) : u ∈ componentOf Γ X u :=
  mem_componentOf.2 ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

theorem componentOf_subset (X : Finset V) (u : V) : componentOf Γ X u ⊆ X := by
  classical
  exact filter_subset _ _

theorem reachable_induce_componentOf {X : Finset V} {u : V} (hu : u ∈ X) {a b : (X : Set V)}
    (ha : (Γ.induce (X : Set V)).Reachable ⟨u, hu⟩ a) (W : (Γ.induce (X : Set V)).Walk a b) :
    (Γ.induce (componentOf Γ X u : Set V)).Reachable
      ⟨a.val, mem_componentOf.2 ⟨hu, a.property, ha⟩⟩
      ⟨b.val, mem_componentOf.2 ⟨hu, b.property, ha.trans ⟨W⟩⟩⟩ := by
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy W' ih =>
    have hy : (Γ.induce (X : Set V)).Reachable ⟨u, hu⟩ y := ha.trans hxy.reachable
    have hstep : (Γ.induce (componentOf Γ X u : Set V)).Adj
        ⟨x.val, mem_componentOf.2 ⟨hu, x.property, ha⟩⟩
        ⟨y.val, mem_componentOf.2 ⟨hu, y.property, hy⟩⟩ := hxy
    exact hstep.reachable.trans (ih hy)

theorem isConnectedFinset_componentOf {X : Finset V} {u : V} (hu : u ∈ X) :
    Γ.IsConnectedFinset (componentOf Γ X u) := by
  have : Nonempty (componentOf Γ X u : Set V) := ⟨⟨u, self_mem_componentOf hu⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨_, haS, ⟨Wa⟩⟩ := mem_componentOf.1 a.property
  obtain ⟨_, hbS, ⟨Wb⟩⟩ := mem_componentOf.1 b.property
  have hra :=
    reachable_induce_componentOf hu (SimpleGraph.Reachable.refl (⟨u, hu⟩ : (X : Set V))) Wa
  have hrb :=
    reachable_induce_componentOf hu (SimpleGraph.Reachable.refl (⟨u, hu⟩ : (X : Set V))) Wb
  exact hra.symm.trans hrb

variable (Γ) in
/-- `Y` is a union of components of `X`: no edge joins `Y` to the rest of `X`. -/
def Sep (X Y : Finset V) : Prop :=
  Y ⊆ X ∧ ∀ u ∈ Y, ∀ v ∈ X, v ∉ Y → ¬ Γ.Adj u v

theorem sep_self (X : Finset V) : Sep Γ X X := ⟨subset_rfl, fun _ _ _ hv hvY => absurd hv hvY⟩

theorem Sep.mem {X Y : Finset V} (h : Sep Γ X Y) {u v : V} (hu : u ∈ Y) (hv : v ∈ X)
    (hadj : Γ.Adj u v) : v ∈ Y := by
  by_contra hvY
  exact h.2 u hu v hv hvY hadj

theorem Sep.mem' {X Y : Finset V} (h : Sep Γ X Y) {u v : V} (hu : u ∈ Y) (hv : v ∈ X)
    (hadj : Γ.Adj v u) : v ∈ Y := h.mem hu hv hadj.symm

theorem sep_componentOf (X : Finset V) (u : V) : Sep Γ X (componentOf Γ X u) := by
  refine ⟨componentOf_subset X u, fun x hx y hyX hy hadj => hy ?_⟩
  obtain ⟨huS, hxS, hux⟩ := mem_componentOf.1 hx
  have hadj' : (Γ.induce (X : Set V)).Adj ⟨x, hxS⟩ ⟨y, hyX⟩ := hadj
  exact mem_componentOf.2 ⟨huS, hyX, hux.trans hadj'.reachable⟩

theorem Sep.componentOf_subset {X Y : Finset V} (h : Sep Γ X Y) {u : V} (hu : u ∈ Y) :
    componentOf Γ X u ⊆ Y := by
  intro w hw
  obtain ⟨huX, hwX, ⟨W⟩⟩ := mem_componentOf.1 hw
  suffices ∀ {a b : (X : Set V)}, (Γ.induce (X : Set V)).Walk a b → a.val ∈ Y → b.val ∈ Y from
    this W hu
  intro a b W
  induction W with
  | nil => exact id
  | @cons x y z hxy W' ih => exact fun hx => ih (h.mem hx y.property hxy)

theorem Sep.sdiff [DecidableEq V] {X Y C : Finset V} (hY : Sep Γ X Y) (hC : Sep Γ X C) :
    Sep Γ X (Y \ C) := by
  refine ⟨sdiff_subset.trans hY.1, fun u hu v hvX hv hadj => ?_⟩
  rw [mem_sdiff] at hu
  rw [mem_sdiff, not_and, not_not] at hv
  by_cases hvY : v ∈ Y
  · exact hu.2 (hC.mem' (hv hvY) (hY.1 hu.1) hadj)
  · exact hvY (hY.mem hu.1 hvX hadj)

end Components

/-! ### Faults and the support of a run -/

/-- The qubit error of the fault set `Φ`. -/
def errQ [DecidableEq Q] (Φ : Finset (Q ⊕ κ)) : Q → F2 := fun q => if q ∈ Φ.toLeft then 1 else 0

/-- The syndrome error of the fault set `Φ`. -/
def errC [DecidableEq κ] (Φ : Finset (Q ⊕ κ)) : κ → F2 := fun k => if k ∈ Φ.toRight then 1 else 0

theorem errQ_ne_zero [DecidableEq Q] {Φ : Finset (Q ⊕ κ)} {q : Q} : errQ Φ q ≠ 0 ↔ .inl q ∈ Φ := by
  unfold errQ; split_ifs with h <;> simp_all

theorem errC_ne_zero [DecidableEq κ] {Φ : Finset (Q ⊕ κ)} {k : κ} : errC Φ k ≠ 0 ↔ .inr k ∈ Φ := by
  unfold errC; split_ifs with h <;> simp_all

/-- The qubits touched by the flips of a list. -/
def flips [Fintype Q] (L : List (Q → F2)) : Finset Q := univ.filter fun q => ∃ F ∈ L, F q ≠ 0

/-- The support of a run: the faults and the qubits of the flips. -/
def supp [Fintype Q] [DecidableEq Q] (Φ : Finset (Q ⊕ κ)) (L : List (Q → F2)) : Finset (Q ⊕ κ) :=
  (Φ.toLeft ∪ flips L).disjSum Φ.toRight

theorem inl_mem_supp [Fintype Q] [DecidableEq Q] {Φ : Finset (Q ⊕ κ)} {L : List (Q → F2)} {q : Q} :
    .inl q ∈ supp Φ L ↔ .inl q ∈ Φ ∨ ∃ F ∈ L, F q ≠ 0 := by
  simp [supp, flips]

theorem inr_mem_supp [Fintype Q] [DecidableEq Q] {Φ : Finset (Q ⊕ κ)} {L : List (Q → F2)} {k : κ} :
    .inr k ∈ supp Φ L ↔ .inr k ∈ Φ := by
  simp [supp]

theorem subset_supp [Fintype Q] [DecidableEq Q] (Φ : Finset (Q ⊕ κ)) (L : List (Q → F2)) :
    Φ ⊆ supp Φ L := by
  rintro (q | k) h
  · exact inl_mem_supp.2 (Or.inl h)
  · exact inr_mem_supp.2 h

theorem card_flips_le [Fintype Q] (L : List (Q → F2)) : #(flips L) ≤ (L.map hammingNorm).sum := by
  classical
  induction L with
  | nil => simp [flips]
  | cons F L ih =>
    have : flips (F :: L) ⊆ univ.filter (F · ≠ 0) ∪ flips L := by
      intro q hq
      simp only [flips, mem_filter, mem_univ, true_and, List.mem_cons, exists_eq_or_imp] at hq
      rcases hq with h | h
      · exact mem_union_left _ (by simpa using h)
      · exact mem_union_right _ (by simpa [flips] using h)
    calc #(flips (F :: L)) ≤ hammingNorm F + #(flips L) :=
          (card_le_card this).trans (card_union_le _ _)
      _ ≤ _ := by simp only [List.map_cons, List.sum_cons]; omega

theorem _root_.SingleShot.Run.small [Fintype κ] [Fintype Q] {s : κ → F2} {L : List (Q → F2)}
    (h : Run HX G K s L) :
    ∀ F ∈ L, SmallSetFlip.Small G F := by
  induction h with
  | nil => simp
  | cons s F L hF _ ih =>
    intro F' hF'
    rcases List.mem_cons.1 hF' with rfl | h
    · exact hF.1
    · exact ih F' h

theorem exists_of_mulVec_ne_zero [Fintype Q] {F : Q → F2} {k : κ} (h : (HX *ᵥ F) k ≠ 0) :
    ∃ q, HX k q ≠ 0 ∧ F q ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h (Finset.sum_eq_zero fun q _ => ?_)
  change HX k q * F q = 0
  by_cases hq : HX k q = 0
  · rw [hq, zero_mul]
  · rw [h' q hq, mul_zero]

/-! ### One separated cluster -/

section Cluster

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]

variable {Φ : Finset (Q ⊕ κ)} {L : List (Q → F2)} {Y : Finset (Q ⊕ κ)}

/-- The checks seen by a cluster: its own checks and the checks of its qubits. -/
noncomputable def nbhd (HX : Matrix κ Q F2) (Y : Finset (Q ⊕ κ)) : Finset κ :=
  open Classical in univ.filter fun k => k ∈ Y.toRight ∨ ∃ q ∈ Y.toLeft, HX k q ≠ 0

omit [Fintype Q] [DecidableEq Q] in
theorem mem_nbhd {k : κ} :
    k ∈ nbhd HX Y ↔ .inr k ∈ Y ∨ ∃ q, .inl q ∈ Y ∧ HX k q ≠ 0 := by
  simp [nbhd]

/-- The flips of a cluster: those meeting its qubits. -/
def PY (Y : Finset (Q ⊕ κ)) (F : Q → F2) : Prop := ∃ q ∈ Y.toLeft, F q ≠ 0

instance (Y : Finset (Q ⊕ κ)) : DecidablePred (PY Y) := fun _ => by
  unfold PY; infer_instance

/-- A qubit of the support outside the cluster is not seen by the checks of the cluster. -/
theorem zero_of_sep (hY : Sep (clusterGraph HX G) (supp Φ L) Y) {q : Q}
    (hq : .inl q ∈ supp Φ L) (hqY : .inl q ∉ Y) {k : κ} (hk : k ∈ nbhd HX Y) : HX k q = 0 := by
  by_contra h
  rcases mem_nbhd.1 hk with hk | ⟨q', hq', hk⟩
  · exact hqY (hY.mem hk hq (adj_inr_inl h))
  · have hne : q' ≠ q := fun h' => hqY (h' ▸ hq')
    exact hqY (hY.mem hq' hq (adj_inl_inl_of_check hne hk h))

omit [Fintype κ] [DecidableEq κ] in
/-- A flip meeting a cluster lies in it. -/
theorem mem_of_flip (hY : Sep (clusterGraph HX G) (supp Φ L) Y) {F : Q → F2} (hFL : F ∈ L)
    (hF : SmallSetFlip.Small G F) {q₀ q : Q} (hq₀ : .inl q₀ ∈ Y) (h₀ : F q₀ ≠ 0) (hq : F q ≠ 0) :
    .inl q ∈ Y := by
  by_cases hne : q₀ = q
  · exact hne ▸ hq₀
  obtain ⟨i, hi⟩ := hF.2
  exact hY.mem hq₀ (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩))
    (adj_inl_inl_of_gen hne (hi q₀ h₀) (hi q hq))

theorem hP (hY : Sep (clusterGraph HX G) (supp Φ L) Y) (hsmall : ∀ F ∈ L, SmallSetFlip.Small G F) :
    ∀ F ∈ L, PY Y F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ nbhd HX Y := by
  rintro F hFL ⟨q₀, hq₀, h₀⟩ k hk
  obtain ⟨q, hkq, hq⟩ := exists_of_mulVec_ne_zero hk
  exact mem_nbhd.2 (Or.inr ⟨q, mem_of_flip hY hFL (hsmall F hFL) (mem_toLeft.1 hq₀) h₀ hq, hkq⟩)

theorem hnP (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    ∀ F ∈ L, ¬ PY Y F → ∀ k ∈ nbhd HX Y, (HX *ᵥ F) k = 0 := by
  intro F hFL hPF k hk
  by_contra h
  obtain ⟨q, hkq, hq⟩ := exists_of_mulVec_ne_zero h
  have hqY : .inl q ∉ Y := fun h' => hPF ⟨q, mem_toLeft.2 h', hq⟩
  exact hkq (zero_of_sep hY (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩)) hqY hk)

theorem heR : ∀ k, (HX *ᵥ res Y.toLeft (errQ Φ)) k ≠ 0 → k ∈ nbhd HX Y := by
  intro k hk
  obtain ⟨q, hkq, hq⟩ := exists_of_mulVec_ne_zero hk
  exact mem_nbhd.2 (Or.inr ⟨q, mem_toLeft.1 (res_ne_zero hq).1, hkq⟩)

theorem heRc (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    ∀ k ∈ nbhd HX Y, (HX *ᵥ res Y.toLeftᶜ (errQ Φ)) k = 0 := by
  intro k hk
  by_contra h
  obtain ⟨q, hkq, hq⟩ := exists_of_mulVec_ne_zero h
  obtain ⟨hqR, hq'⟩ := res_ne_zero hq
  rw [mem_compl, mem_toLeft] at hqR
  exact hkq (zero_of_sep hY (inl_mem_supp.2 (Or.inl (errQ_ne_zero.1 hq'))) hqR hk)

theorem res_nbhd_errC (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    res (nbhd HX Y) (errC Φ) = res Y.toRight (errC Φ) := by
  funext k
  by_cases hk : k ∈ Y.toRight
  · have : k ∈ nbhd HX Y := mem_nbhd.2 (Or.inl (mem_toRight.1 hk))
    rw [res_apply_of_mem this, res_apply_of_mem hk]
  · rw [res_apply_of_notMem hk]
    by_cases hD : errC Φ k = 0
    · by_cases hN : k ∈ nbhd HX Y
      · rw [res_apply_of_mem hN, hD]
      · rw [res_apply_of_notMem hN]
    · have hkX : .inr k ∈ supp Φ L := inr_mem_supp.2 (errC_ne_zero.1 hD)
      by_cases hN : k ∈ nbhd HX Y
      · exfalso
        rcases mem_nbhd.1 hN with hN | ⟨q, hq, hkq⟩
        · exact hk (mem_toRight.2 hN)
        · exact hk (mem_toRight.2 (hY.mem hq hkX (adj_inl_inr hkq)))
      · rw [res_apply_of_notMem hN]

omit [Fintype κ] in
theorem hammingNorm_res_errQ (Y : Finset (Q ⊕ κ)) :
    hammingNorm (res Y.toLeft (errQ Φ)) = #(Y ∩ Φ).toLeft := by
  unfold hammingNorm
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and, toLeft_inter, mem_inter, mem_toLeft]
  constructor
  · intro h; obtain ⟨h1, h2⟩ := res_ne_zero h; exact ⟨mem_toLeft.1 h1, errQ_ne_zero.1 h2⟩
  · rintro ⟨h1, h2⟩; rwa [res_apply_of_mem (mem_toLeft.2 h1), errQ_ne_zero]

omit [Fintype Q] in
theorem hammingNorm_res_errC (Y : Finset (Q ⊕ κ)) :
    hammingNorm (res Y.toRight (errC Φ)) = #(Y ∩ Φ).toRight := by
  unfold hammingNorm
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, toRight_inter, mem_inter, mem_toRight]
  constructor
  · intro h; obtain ⟨h1, h2⟩ := res_ne_zero h; exact ⟨mem_toRight.1 h1, errC_ne_zero.1 h2⟩
  · rintro ⟨h1, h2⟩; rwa [res_apply_of_mem (mem_toRight.2 h1), errC_ne_zero]

/-- The restricted run of a cluster. -/
theorem run_res (hY : Sep (clusterGraph HX G) (supp Φ L) Y)
    (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L) :
    Run HX G K (HX *ᵥ res Y.toLeft (errQ Φ) + res Y.toRight (errC Φ)) (L.filter (PY Y)) := by
  have h0 : res (nbhd HX Y) (HX *ᵥ errQ Φ + errC Φ) =
      HX *ᵥ res Y.toLeft (errQ Φ) + res Y.toRight (errC Φ) := by
    conv_lhs => rw [← res_add_res_compl Y.toLeft (errQ Φ)]
    rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hY), add_zero,
      res_nbhd_errC hY]
  have := hrun.restrict (PY Y) (hP hY hrun.small) (hnP hY)
  rwa [h0] at this

variable {Δ : ℕ}

/-- **Clusters contain a constant fraction of faults.** A union `Y` of components of the
support of a run has `|Y| ≤ (1 + 2 K)(1 + Δ) |Y ∩ Φ|`, where `Δ` bounds the column weights. -/
theorem card_le_of_sep (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hY : Sep (clusterGraph HX G) (supp Φ L) Y) (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L) :
    #Y ≤ (1 + 2 * K) * (1 + Δ) * #(Y ∩ Φ) := by
  have hsum := (run_res hY hrun).sum_le
  set a := #(Y ∩ Φ).toLeft
  set b := #(Y ∩ Φ).toRight
  have hs : hammingNorm (HX *ᵥ res Y.toLeft (errQ Φ) + res Y.toRight (errC Φ)) ≤ Δ * a + b := by
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ (hammingNorm_res_errC Y).le)
    exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans
      (Nat.mul_le_mul_left Δ (hammingNorm_res_errQ Y).le)
  have hR : #Y.toLeft ≤ a + ((L.filter (PY Y)).map hammingNorm).sum := by
    have : Y.toLeft ⊆ (Y ∩ Φ).toLeft ∪ flips (L.filter (PY Y)) := by
      intro q hq
      rw [mem_toLeft] at hq
      rcases inl_mem_supp.1 (hY.1 hq) with h | ⟨F, hFL, hFq⟩
      · exact mem_union_left _ (mem_toLeft.2 (mem_inter.2 ⟨hq, h⟩))
      · refine mem_union_right _ ?_
        simp only [flips, mem_filter, mem_univ, true_and, List.mem_filter]
        exact ⟨F, ⟨hFL, by simpa using ⟨q, mem_toLeft.2 hq, hFq⟩⟩, hFq⟩
    exact (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_flips_le _) _))
  have hT : #Y.toRight = b := by
    congr 1
    ext k
    simp only [mem_toRight, toRight_inter, mem_inter]
    exact ⟨fun h => ⟨h, inr_mem_supp.1 (hY.1 h)⟩, fun h => h.1⟩
  have hab : #(Y ∩ Φ) = a + b := (card_toLeft_add_card_toRight).symm
  have hY' : #Y = #Y.toLeft + #Y.toRight := (card_toLeft_add_card_toRight).symm
  have h2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hs)
  have h3 : #Y.toLeft ≤ a + K * (2 * (Δ * a + b)) := by omega
  have key : (1 + 2 * K) * (1 + Δ) * (a + b) =
      (a + K * (2 * (Δ * a + b)) + b) + (Δ * a + 2 * K * a + Δ * b + 2 * K * Δ * b) := by ring
  rw [hab, hY', hT, key]
  omega


/-- **Single-shot decoding of one separated cluster.** If the cluster `Y` is small,
`(1 + 2 K (Δ + 1)) |Y| < W`, the cluster's part of the residual is within `20 K` times the
cluster's syndrome error of `S`. -/
theorem cluster_res [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hY : Sep (clusterGraph HX G) (supp Φ L) Y) (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L)
    (hterm : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)))
    (hsmall : (1 + 2 * K * (Δ + 1)) * #Y < W) :
    ∃ y ∈ S, hammingNorm (res Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) ≤
      20 * K * hammingNorm (res Y.toRight (errC Φ)) := by
  have ha := hammingNorm_res_errQ (Φ := Φ) Y
  have hb := hammingNorm_res_errC (Φ := Φ) Y
  have hab : #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight ≤ #Y :=
    card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
  have hs : hammingNorm (HX *ᵥ res Y.toLeft (errQ Φ) + res (nbhd HX Y) (errC Φ)) ≤
      Δ * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight := by
    rw [res_nbhd_errC hY]
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hb.le)
    exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left Δ ha.le)
  have hsm : hammingNorm (res Y.toLeft (errQ Φ)) +
      K * (2 * hammingNorm (HX *ᵥ res Y.toLeft (errQ Φ) + res (nbhd HX Y) (errC Φ))) < W := by
    refine lt_of_le_of_lt ?_ hsmall
    have h2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hs)
    have h3 := Nat.mul_le_mul_left (1 + 2 * K * (Δ + 1)) hab
    have key : (1 + 2 * K * (Δ + 1)) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) =
        #(Y ∩ Φ).toLeft + K * (2 * (Δ * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight)) +
          (#(Y ∩ Φ).toRight + 2 * K * #(Y ∩ Φ).toLeft + 2 * K * Δ * #(Y ∩ Φ).toRight) := by
      ring
    rw [key] at h3
    omega
  have := cluster_round hS0 hdist hkey hrun hterm Y.toLeft (nbhd HX Y) (PY Y)
    (hP hY hrun.small) (hnP hY) heR (heRc hY) hsm
  rwa [res_nbhd_errC hY] at this

end Cluster

/-! ### Combining the clusters -/

theorem sum_filter_split {M : Type*} [AddCommMonoid M] (L : List M) (p a b : M → Prop)
    [DecidablePred p] [DecidablePred a] [DecidablePred b] (h : ∀ x ∈ L, p x ↔ a x ∨ b x)
    (hab : ∀ x ∈ L, ¬ (a x ∧ b x)) :
    (L.filter p).sum = (L.filter a).sum + (L.filter b).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hab y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    have hx' := hab x List.mem_cons_self
    by_cases ha : a x
    · have hb : ¬ b x := fun hb => hx' ⟨ha, hb⟩
      have hp : p x := hx.2 (Or.inl ha)
      simp [hp, ha, hb, ih', add_assoc]
    · by_cases hb : b x
      · have hp : p x := hx.2 (Or.inr hb)
        simp [hp, ha, hb, ih', add_left_comm]
      · have hp : ¬ p x := fun hp => (hx.1 hp).elim ha hb
        simp [hp, ha, hb, ih']

section Combine

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]

omit [Fintype κ] [Fintype Q] [DecidableEq κ] in
theorem res_union {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) (s : α → F2) :
    res (A ∪ B) s = res A s + res B s := by
  funext k
  by_cases hA : k ∈ A
  · have hB : k ∉ B := disjoint_left.1 h hA
    simp [res, hA, hB]
  · by_cases hB : k ∈ B <;> simp [res, hA, hB]

omit [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] in
theorem hammingNorm_res_union {α : Type*} [Fintype α] [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) (s : α → F2) :
    hammingNorm (res (A ∪ B) s) = hammingNorm (res A s) + hammingNorm (res B s) := by
  have h1 := hammingNorm_add_add_two_mul_ov (res A s) (res B s)
  have h0 : ov (res A s) (res B s) = 0 := by
    unfold ov
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro k - ⟨hA, hB⟩
    exact disjoint_left.1 h (res_ne_zero hA).1 (res_ne_zero hB).1
  rw [res_union h, ← h1, h0, mul_zero, add_zero]

variable {Φ : Finset (Q ⊕ κ)} {L : List (Q → F2)} {Δ : ℕ}

/-- **Induction on the clusters.** Write `x_Y` for the data error and the flips on the qubits of
`Y`. If a property holds for the empty set, is additive over disjoint sets, and holds for
`x_C + y` with some `y ∈ S` for every component `C` of the support of a run, then it holds for
`x_Y + y` with some `y ∈ S` for every union `Y` of components. -/
theorem exists_mem_of_components {S : Submodule F2 (Q → F2)} {s : κ → F2}
    {R : Finset (Q ⊕ κ) → (Q → F2) → Prop} (hrun : Run HX G K s L) (h0 : R ∅ 0)
    (hadd : ∀ A B x y, Disjoint A B → R A x → R B y → R (A ∪ B) (x + y))
    (hcomp : ∀ v ∈ supp Φ L, ∃ y ∈ S, R (componentOf (clusterGraph HX G) (supp Φ L) v)
      (res (componentOf (clusterGraph HX G) (supp Φ L) v).toLeft (errQ Φ) +
        (L.filter (PY (componentOf (clusterGraph HX G) (supp Φ L) v))).sum + y))
    (Y : Finset (Q ⊕ κ)) (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    ∃ y ∈ S, R Y (res Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · refine ⟨0, S.zero_mem, ?_⟩
    have h1 : res (∅ : Finset (Q ⊕ κ)).toLeft (errQ Φ) = 0 := res_eq_zero (by simp)
    have h2 : L.filter (PY (∅ : Finset (Q ⊕ κ))) = [] :=
      List.filter_eq_nil_iff.2 fun F _ => by simp [PY]
    rw [h1, h2]
    simpa using h0
  set C := componentOf (clusterGraph HX G) (supp Φ L) v
  have hCY : C ⊆ Y := hY.componentOf_subset hv
  have hC : Sep (clusterGraph HX G) (supp Φ L) C := sep_componentOf _ _
  have hvC : v ∈ C := self_mem_componentOf (hY.1 hv)
  have hY' := hY.sdiff hC
  obtain ⟨y₁, hy₁, h₁⟩ := hcomp v (hY.1 hv)
  obtain ⟨y₂, hy₂, h₂⟩ := ih (Y \ C) (sdiff_ssubset hCY ⟨v, hvC⟩) hY'
  have hdisj : Disjoint C (Y \ C) := disjoint_sdiff
  have hYeq : Y = C ∪ (Y \ C) := (union_sdiff_of_subset hCY).symm
  have hL : Disjoint C.toLeft (Y \ C).toLeft := by
    rw [disjoint_left]; intro q h1 h2
    exact disjoint_left.1 hdisj (mem_toLeft.1 h1) (mem_toLeft.1 h2)
  have hYL : Y.toLeft = C.toLeft ∪ (Y \ C).toLeft := by rw [← toLeft_union, ← hYeq]
  have hsplit : (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY (Y \ C))).sum := by
    refine sum_filter_split L _ _ _ (fun F _ => ?_) (fun F hFL => ?_)
    · simp only [PY, hYL, mem_union]
      constructor
      · rintro ⟨q, hq | hq, hFq⟩
        · exact Or.inl ⟨q, hq, hFq⟩
        · exact Or.inr ⟨q, hq, hFq⟩
      · rintro (⟨q, hq, hFq⟩ | ⟨q, hq, hFq⟩)
        · exact ⟨q, Or.inl hq, hFq⟩
        · exact ⟨q, Or.inr hq, hFq⟩
    · rintro ⟨⟨q, hq, hFq⟩, ⟨q', hq', hFq'⟩⟩
      have := mem_of_flip hC hFL (hrun.small F hFL) (mem_toLeft.1 hq) hFq hFq'
      exact disjoint_left.1 hdisj this (mem_toLeft.1 hq')
  refine ⟨y₁ + y₂, S.add_mem hy₁ hy₂, ?_⟩
  have heq : res Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (y₁ + y₂) =
      (res C.toLeft (errQ Φ) + (L.filter (PY C)).sum + y₁) +
        (res (Y \ C).toLeft (errQ Φ) + (L.filter (PY (Y \ C))).sum + y₂) := by
    rw [hsplit, hYL, res_union hL]
    abel
  rw [heq]
  have := hadd _ _ _ _ hdisj h₁ h₂
  rwa [← hYeq] at this

/-- **Combining the clusters.** If every component of the support of a stopped run is small, every
union `Y` of components has its part of the residual within `20 K` times its syndrome error of
`S`. -/
theorem combine [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L)
    (hterm : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)))
    (hcomp : ∀ v ∈ supp Φ L,
      (1 + 2 * K * (Δ + 1)) * #(componentOf (clusterGraph HX G) (supp Φ L) v) < W)
    (Y : Finset (Q ⊕ κ)) (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    ∃ y ∈ S, hammingNorm (res Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) ≤
      20 * K * hammingNorm (res Y.toRight (errC Φ)) := by
  refine exists_mem_of_components (R := fun Y x => hammingNorm x ≤
    20 * K * hammingNorm (res Y.toRight (errC Φ))) hrun (by simp) (fun A B x y hAB hx hy => ?_)
    (fun v hv => cluster_res hS0 hdist hkey hcol (sep_componentOf _ _) hrun hterm (hcomp v hv)) Y hY
  have hR : Disjoint A.toRight B.toRight := by
    rw [disjoint_left]; intro k h1 h2
    exact disjoint_left.1 hAB (mem_toRight.1 h1) (mem_toRight.1 h2)
  rw [toRight_union, hammingNorm_res_union hR, mul_add]
  exact (hammingNorm_add_le _ _).trans (Nat.add_le_add hx hy)

/-- **Single-shot decoding of errors with small clusters.** Let `Δ` bound the column weights and
`M = (1 + 2 K)(1 + Δ)`. Suppose no connected set `C` of at least `t` vertices of the cluster
graph contains a fraction `1/M` of faults (`M |C ∩ Φ| < |C|`), and `(1 + 2 K (Δ + 1)) t ≤ W`.
Then every stopped run of the decoder from the noisy syndrome of the faults leaves a residual
within `20 K |D|` of `S`, however many faults there are. -/
theorem decodes_of_noFracCluster [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (hΦ : ∀ C : Finset (Q ⊕ κ), t ≤ #C → (clusterGraph HX G).IsConnectedFinset C →
      (1 + 2 * K) * (1 + Δ) * #(C ∩ Φ) < #C)
    (s : (κ → F2) × (Q → F2))
    (hrun : ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) s)
    (hterm : Terminal HX G K s) :
    ∃ y ∈ S, hammingNorm (errQ Φ + s.2 + y) ≤ 20 * K * hammingNorm (errC Φ) := by
  obtain ⟨L, hL, rfl⟩ := exists_run_of_reflTransGen hrun
  have hterm' : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)) :=
    fun F hF => hterm F hF
  have hcomp : ∀ v ∈ supp Φ L,
      (1 + 2 * K * (Δ + 1)) * #(componentOf (clusterGraph HX G) (supp Φ L) v) < W := by
    intro v hv
    have hle := card_le_of_sep hcol (sep_componentOf (Γ := clusterGraph HX G) (supp Φ L) v) hL
    have hlt : #(componentOf (clusterGraph HX G) (supp Φ L) v) < t := by
      by_contra h
      push Not at h
      have := hΦ _ h (isConnectedFinset_componentOf hv)
      omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by positivity)) ht
  obtain ⟨y, hy, hle⟩ := combine hS0 hdist hkey hcol hL hterm' hcomp (supp Φ L)
    (sep_self _)
  have h1 : res (supp Φ L).toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h2 : res (supp Φ L).toRight (errC Φ) = errC Φ :=
    res_eq_self fun k hk => mem_toRight.2 ((subset_supp Φ L) (errC_ne_zero.1 hk))
  have h3 : L.filter (PY (supp Φ L)) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h
      push Not at h
      exact (hL.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩)), hq⟩
  rw [h1, h2, h3] at hle
  exact ⟨y, hy, by simpa [add_assoc] using hle⟩

variable (HX G K) in
/-- **Failure of the decoder** on the faults `Φ`: some stopped run from their noisy syndrome
leaves a residual farther than `20 K |D|` from `S`. -/
def Fails (S : Submodule F2 (Q → F2)) (Φ : Finset (Q ⊕ κ)) : Prop :=
  ∃ s, ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) s ∧ Terminal HX G K s ∧
    ∀ y ∈ S, 20 * K * hammingNorm (errC Φ) < hammingNorm (errQ Φ + s.2 + y)

noncomputable instance (S : Submodule F2 (Q → F2)) : DecidablePred (Fails HX G K S) :=
  Classical.decPred _

/-- **Single-shot decoding of random errors** (Fawzi–Grospellier–Leverrier, Section 5, with the
residual bounded in weight). Faults `Φ` (qubit errors and syndrome errors) follow a local
stochastic distribution `w` of rate `p ≤ q^M`, `M = (1 + 2 K)(1 + Δ)`, where `Δ` bounds the
column weights and `Δ_G ≥ 1` the degrees of the cluster graph, with `2 e Δ_G q < 1`. Let
`1 ≤ t` and `(1 + 2 K (Δ + 1)) t ≤ W`. Then the probability that the decoder fails, i.e. some
stopped run leaves a residual farther than `20 K |D|` from `S`, is at most
`(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`. -/
theorem prob_fails_le [Finite ι] {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    [DecidableRel (clusterGraph HX G).Adj]
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    {w : Finset (Q ⊕ κ) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ ((1 + 2 * K) * (1 + Δ)))
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1) :
    ∑ Φ with Fails HX G K S Φ, w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G)
      (M := (1 + 2 * K) * (1 + Δ))
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG hΔG1 ht1 h hp0
      hq0 hq1 hpq hr)
  intro Φ hΦ
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨s, hrun, hterm, hfar⟩ := hΦ
  by_contra hno
  push Not at hno
  obtain ⟨y, hy, hle⟩ := decodes_of_noFracCluster hS0 hdist hkey hcol ht
    (fun C hC hconn => hno C hC hconn) s hrun hterm
  exact absurd (hfar y hy) (not_lt.2 hle)

end Combine

/-! ### Degrees of the cluster graph -/

section Degree

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

omit [DecidableEq κ] [DecidableEq ι] in
/-- **Degree bound for the cluster graph.** If every qubit is in at most `Δ` checks and `γ`
generators, every check acts on at most `ρ` qubits and every generator has at most `σ` qubits,
every vertex of the cluster graph has at most `Δ ρ + γ σ + Δ + ρ` neighbours. -/
theorem card_neighborFinset_le [DecidableRel (clusterGraph HX G).Adj] {Δ ρ γ σ : ℕ}
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (hrow : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ ρ)
    (hgen : ∀ q, #(univ.filter (q ∈ G ·)) ≤ γ) (hsize : ∀ i, #(G i) ≤ σ) (v : Q ⊕ κ) :
    ((clusterGraph HX G).neighborFinset v).card ≤ Δ * ρ + γ * σ + Δ + ρ := by
  classical
  rcases v with q | k
  · have hsub : (clusterGraph HX G).neighborFinset (.inl q) ⊆
        (((FlipDecoder.nbr HX q).biUnion fun k => univ.filter (HX k · ≠ 0)).map
            Function.Embedding.inl ∪
          ((univ.filter (q ∈ G ·)).biUnion G).map Function.Embedding.inl) ∪
          (FlipDecoder.nbr HX q).map Function.Embedding.inr := by
      rintro (q' | k) h
      · rw [SimpleGraph.mem_neighborFinset] at h
        obtain ⟨-, ⟨k, hk, hk'⟩ | ⟨i, hi, hi'⟩⟩ := h
        · refine mem_union_left _ (mem_union_left _ (mem_map.2 ⟨q', ?_, rfl⟩))
          exact mem_biUnion.2 ⟨k, by simpa [FlipDecoder.nbr] using hk, by simpa using hk'⟩
        · refine mem_union_left _ (mem_union_right _ (mem_map.2 ⟨q', ?_, rfl⟩))
          exact mem_biUnion.2 ⟨i, by simpa using hi, hi'⟩
      · rw [SimpleGraph.mem_neighborFinset] at h
        exact mem_union_right _ (mem_map.2 ⟨k, by
          simpa [FlipDecoder.nbr] using (show HX k q ≠ 0 from h), rfl⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_map]
    have h1 := (card_union_le (((FlipDecoder.nbr HX q).biUnion fun k =>
        univ.filter (HX k · ≠ 0)).map (Function.Embedding.inl : Q ↪ Q ⊕ κ))
      (((univ.filter (q ∈ G ·)).biUnion G).map (Function.Embedding.inl : Q ↪ Q ⊕ κ)))
    rw [card_map, card_map] at h1
    have h2 : #((FlipDecoder.nbr HX q).biUnion fun k => univ.filter (HX k · ≠ 0)) ≤ Δ * ρ :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ ρ fun k _ => hrow k).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right ρ (hcol q)))
    have h3 : #((univ.filter (q ∈ G ·)).biUnion G) ≤ γ * σ :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ σ fun i _ => hsize i).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right σ (hgen q)))
    have h4 := hcol q
    omega
  · have hsub : (clusterGraph HX G).neighborFinset (.inr k) ⊆
        (univ.filter (HX k · ≠ 0)).map Function.Embedding.inl := by
      rintro (q | k') h
      · rw [SimpleGraph.mem_neighborFinset] at h
        exact mem_map.2 ⟨q, by simpa using (show HX k q ≠ 0 from h), rfl⟩
      · rw [SimpleGraph.mem_neighborFinset] at h
        exact h.elim
    refine (card_le_card hsub).trans ?_
    rw [card_map]
    have := hrow k
    omega

end Degree

end SingleShotPerc
