/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBoundExtra

/-!
# Entanglement-breaking percolation: fixed-schedule coupling and unconditional memory bounds

This file proves Theorem `thm:coupling` and Corollary `cor:memory` of
`docs/new-results/percolation-upper-bounds.tex`, discharging the coupling hypothesis `hΛ` of
`PercolationUpperBound.MultiGraph.re_entFid_le_of_coupling` (`docs/assumptions.md`).

* `PercolationUpperBound.FixedSchedule`, `FixedScheduleCircuit`: finite-dimensional circuits
  with a fixed schedule of `k`-qubit instruments, fresh qubit preparations/resets, mid-circuit
  measurements, arbitrary classical feedforward, independent wire noise
  `N_e = a_e M_e + (1 - a_e) E_e` (`E_e` measure-and-prepare), and an arbitrary classically
  controlled decoder.
* `FixedScheduleCircuit.storageChannel_eq_sum_faultWeight`,
  `FixedScheduleCircuit.storageChannelGiven_isMeasurePrepare_of_not_reaches`,
  `FixedScheduleCircuit.storageChannel_coupling`: full proof of Theorem `thm:coupling` via
  bipartite PSD factorization across the full-graph open cluster of the input vertex.
* `FixedScheduleCircuit.re_entFid_le`, `FixedScheduleCircuit.avgFid_le`,
  `FixedScheduleCircuit.pauli_re_entFid_le`,
  `FixedScheduleCircuit.exists_diamondNorm_sub_eb_le`: unconditional `F_e`, `F_avg`, and
  diamond-norm memory bounds with **no** coupling hypothesis.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

/-! ### Part 5: Fixed-schedule coupling (Theorem `thm:coupling`) and unconditional memory bounds -/

section Coupling

/-- A fixed schedule on physical qubits `Q` running for time steps `t = 0, 1, ..., T`:
at each step `t`, the qubits are partitioned into `numGates t` locations, and `inputQubit` is
the physical qubit holding the input state at time `0`. -/
structure FixedSchedule (Q : Type) (T : ℕ) where
  /-- Number of locations at each time step `t : Fin (T + 1)`. -/
  numGates : Fin (T + 1) → ℕ
  /-- Which location at time `t` touches qubit `q`. -/
  gate : (t : Fin (T + 1)) → Q → Fin (numGates t)
  /-- The input qubit at time `0`. -/
  inputQubit : Q

namespace FixedSchedule

variable {Q : Type} [Fintype Q] {T : ℕ} (S : FixedSchedule Q T)

/-- Vertices of the gate graph: `(t, g)` with `t : Fin (T + 1)` and `g : Fin (numGates t)`. -/
abbrev Vert := Σ t : Fin (T + 1), Fin (S.numGates t)

/-- The gate graph `G`: edges are wire segments `(t, q) : Fin T × Q` from `(t, gate t q)` to
`(t + 1, gate (t + 1) q)`. -/
def gateGraph : MultiGraph S.Vert (Fin T × Q) where
  src e := ⟨e.1.castSucc, S.gate e.1.castSucc e.2⟩
  dst e := ⟨e.1.succ, S.gate e.1.succ e.2⟩

/-- The time of a vertex `(t, g)` is `t : ℤ`. -/
def timeFn : S.Vert → ℤ := fun v => (v.1 : ℤ)

/-- The input vertex `(0, gate 0 inputQubit)`. -/
def inputVertex : S.Vert := ⟨0, S.gate 0 S.inputQubit⟩

omit [Fintype Q] in
theorem timeLipschitz_gateGraph : S.gateGraph.TimeLipschitz S.timeFn := by
  intro ⟨t, q⟩
  simp only [gateGraph, timeFn, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  omega

/-- If every location touches at most `k` qubits, every vertex of `gateGraph` has degree at most
`2 k`. -/
theorem card_incSet_gateGraph_le {k : ℕ}
    (hk : ∀ t g, (univ.filter fun q : Q => S.gate t q = g).card ≤ k) (v : S.Vert) :
    (S.gateGraph.incSet v).card ≤ 2 * k := by
  classical
  obtain ⟨t, g⟩ := v
  have hsub : S.gateGraph.incSet ⟨t, g⟩ ⊆
      (univ.filter fun e : Fin T × Q => S.gateGraph.src e = ⟨t, g⟩) ∪
      (univ.filter fun e : Fin T × Q => S.gateGraph.dst e = ⟨t, g⟩) := by
    intro e he
    simp only [MultiGraph.incSet, mem_filter, mem_univ, true_and, mem_union] at he ⊢
    exact he
  have hsrc : (univ.filter fun e : Fin T × Q => S.gateGraph.src e = ⟨t, g⟩).card ≤ k := by
    calc (univ.filter fun e : Fin T × Q => S.gateGraph.src e = ⟨t, g⟩).card
        ≤ ((univ.filter fun e : Fin T × Q => S.gateGraph.src e = ⟨t, g⟩).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          rintro ⟨t₁, q₁⟩ h₁ ⟨t₂, q₂⟩ h₂ (hq : q₁ = q₂)
          have ht₁ : t₁.castSucc = t := congrArg Sigma.fst (mem_filter.mp h₁).2
          have ht₂ : t₂.castSucc = t := congrArg Sigma.fst (mem_filter.mp h₂).2
          exact Prod.ext (Fin.castSucc_injective T (ht₁.trans ht₂.symm)) hq
      _ ≤ (univ.filter fun q : Q => S.gate t q = g).card := by
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨⟨t', q'⟩, he, rfl⟩ := mem_image.mp hq
          have hEq := (mem_filter.mp he).2
          have ht : t'.castSucc = t := congrArg Sigma.fst hEq
          subst ht
          have hg : S.gate t'.castSucc q' = g := eq_of_heq (Sigma.mk.inj hEq).2
          exact mem_filter.mpr ⟨mem_univ _, hg⟩
      _ ≤ k := hk t g
  have hdst : (univ.filter fun e : Fin T × Q => S.gateGraph.dst e = ⟨t, g⟩).card ≤ k := by
    calc (univ.filter fun e : Fin T × Q => S.gateGraph.dst e = ⟨t, g⟩).card
        ≤ ((univ.filter fun e : Fin T × Q => S.gateGraph.dst e = ⟨t, g⟩).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          rintro ⟨t₁, q₁⟩ h₁ ⟨t₂, q₂⟩ h₂ (hq : q₁ = q₂)
          have ht₁ : t₁.succ = t := congrArg Sigma.fst (mem_filter.mp h₁).2
          have ht₂ : t₂.succ = t := congrArg Sigma.fst (mem_filter.mp h₂).2
          exact Prod.ext (Fin.succ_injective T (ht₁.trans ht₂.symm)) hq
      _ ≤ (univ.filter fun q : Q => S.gate t q = g).card := by
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨⟨t', q'⟩, he, rfl⟩ := mem_image.mp hq
          have hEq := (mem_filter.mp he).2
          have ht : t'.succ = t := congrArg Sigma.fst hEq
          subst ht
          have hg : S.gate t'.succ q' = g := eq_of_heq (Sigma.mk.inj hEq).2
          exact mem_filter.mpr ⟨mem_univ _, hg⟩
      _ ≤ k := hk t g
  calc (S.gateGraph.incSet ⟨t, g⟩).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * k := by omega

/-- Reachability from `inputVertex` in the full gate graph using only open edges `Φ`. -/
def InCluster (Φ : Finset (Fin T × Q)) (v : S.Vert) : Prop :=
  ∃ l, S.gateGraph.Valid S.inputVertex l ∧ (∀ e ∈ l, e ∈ Φ) ∧
    S.gateGraph.endpoint S.inputVertex l = v

/-- The set of qubits at time `t` whose location lies in the open cluster of `inputVertex`. -/
noncomputable def activeSet (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) : Finset Q := by
  classical
  exact univ.filter fun q => S.InCluster Φ ⟨t, S.gate t q⟩

theorem mem_activeSet (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) (q : Q) :
    q ∈ S.activeSet Φ t ↔ S.InCluster Φ ⟨t, S.gate t q⟩ := by
  classical
  simp [activeSet]

theorem inputQubit_mem_activeSet_zero (Φ : Finset (Fin T × Q)) :
    S.inputQubit ∈ S.activeSet Φ 0 := by
  rw [mem_activeSet]
  exact ⟨[], trivial, by simp, rfl⟩

theorem mem_activeSet_of_gate_eq (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) {q₁ q₂ : Q}
    (h : S.gate t q₁ = S.gate t q₂) :
    q₁ ∈ S.activeSet Φ t ↔ q₂ ∈ S.activeSet Φ t := by
  simp only [mem_activeSet, h]

/-- An open wire `(t, q) ∈ Φ` never crosses between `activeSet Φ t` and its complement:
`q ∈ activeSet Φ t.castSucc ↔ q ∈ activeSet Φ t.succ`. -/
theorem mem_activeSet_iff_of_mem {Φ : Finset (Fin T × Q)} {t : Fin T} {q : Q}
    (he : (t, q) ∈ Φ) :
    q ∈ S.activeSet Φ t.castSucc ↔ q ∈ S.activeSet Φ t.succ := by
  simp only [mem_activeSet, InCluster]
  have hne : S.gateGraph.src (t, q) ≠ ⟨t.succ, S.gate t.succ q⟩ := by
    intro h
    have := congrArg (fun v => v.1.val) h
    simp [gateGraph] at this
  constructor
  · rintro ⟨l, hval, hΦ, hend⟩
    refine ⟨l ++ [(t, q)], ?_, ?_, ?_⟩
    · rw [S.gateGraph.valid_append, hend]
      exact ⟨hval, Or.inl rfl, trivial⟩
    · intro e he'
      rcases List.mem_append.mp he' with h1 | h2
      · exact hΦ e h1
      · simp only [List.mem_singleton] at h2; rwa [h2]
    · rw [S.gateGraph.endpoint_append, hend]
      simp [MultiGraph.endpoint, MultiGraph.other, gateGraph]
  · rintro ⟨l, hval, hΦ, hend⟩
    refine ⟨l ++ [(t, q)], ?_, ?_, ?_⟩
    · rw [S.gateGraph.valid_append, hend]
      exact ⟨hval, Or.inr rfl, trivial⟩
    · intro e he'
      rcases List.mem_append.mp he' with h1 | h2
      · exact hΦ e h1
      · simp only [List.mem_singleton] at h2; rwa [h2]
    · rw [S.gateGraph.endpoint_append, hend]
      simp only [MultiGraph.endpoint, List.foldl_cons, List.foldl_nil, MultiGraph.other,
        hne, ↓reduceIte]
      rfl

/-- If the open cluster of `inputVertex` does not reach time `T`, then `activeSet Φ (Fin.last T)`
is empty. -/
theorem activeSet_last_eq_empty_of_not_reaches {Φ : Finset (Fin T × Q)}
    (hnot : ¬ S.gateGraph.ReachesTime S.timeFn S.inputVertex (T : ℤ) Φ) :
    S.activeSet Φ (Fin.last T) = ∅ := by
  ext q
  simp only [mem_activeSet, notMem_empty, iff_false]
  rintro ⟨l, hval, hΦ, hend⟩
  apply hnot
  refine ⟨l, hval, hΦ, ?_⟩
  rw [hend]
  simp [timeFn]

end FixedSchedule

/-! #### Local register maps, block extension `id_R ⊗ ·`, and bipartite PSD invariance -/

section LocalOps

variable {Q : Type}

/-- Matrices on the `Q` physical qubits. -/
abbrev QMat (Q : Type) := Matrix (Q → Fin 2) (Q → Fin 2) ℂ

/-- Matrices on `R × Q` (reference qubit `Fin 2` and physical qubits `Q`). -/
abbrev RegMat (Q : Type) := Matrix (Fin 2 × (Q → Fin 2)) (Fin 2 × (Q → Fin 2)) ℂ

/-- Lift a linear map `Φ : QMat Q →ₗ[ℂ] Matrix β β ℂ` to `id_R ⊗ Φ` acting on `R × Q`. -/
def extR {β : Type} (Φ : QMat Q →ₗ[ℂ] Matrix β β ℂ) :
    RegMat Q →ₗ[ℂ] Matrix (Fin 2 × β) (Fin 2 × β) ℂ where
  toFun ρ := Matrix.of fun p q => Φ (Matrix.of fun x y => ρ (p.1, x) (q.1, y)) p.2 q.2
  map_add' ρ₁ ρ₂ := by
    ext p q
    change Φ (Matrix.of fun x y => (ρ₁ + ρ₂) (p.1, x) (q.1, y)) p.2 q.2 =
      Φ (Matrix.of fun x y => ρ₁ (p.1, x) (q.1, y)) p.2 q.2 +
      Φ (Matrix.of fun x y => ρ₂ (p.1, x) (q.1, y)) p.2 q.2
    have hblk :
        (Matrix.of fun x y => (ρ₁ + ρ₂) (p.1, x) (q.1, y)) =
          (Matrix.of fun x y => ρ₁ (p.1, x) (q.1, y)) +
          (Matrix.of fun x y => ρ₂ (p.1, x) (q.1, y)) := by ext x y; rfl
    rw [hblk, map_add]; rfl
  map_smul' c ρ := by
    ext p q
    change Φ (Matrix.of fun x y => (c • ρ) (p.1, x) (q.1, y)) p.2 q.2 =
      c * Φ (Matrix.of fun x y => ρ (p.1, x) (q.1, y)) p.2 q.2
    have hblk :
        (Matrix.of fun x y => (c • ρ) (p.1, x) (q.1, y)) =
          c • (Matrix.of fun x y => ρ (p.1, x) (q.1, y)) := by ext x y; rfl
    rw [hblk, map_smul]; rfl

theorem extR_apply {β : Type} (Φ : QMat Q →ₗ[ℂ] Matrix β β ℂ) (ρ : RegMat Q)
    (r r' : Fin 2) (a b : β) :
    extR Φ ρ (r, a) (r', b) = Φ (Matrix.of fun x y => ρ (r, x) (r', y)) a b := rfl

theorem extR_comp {β : Type} (Ψ : QMat Q →ₗ[ℂ] Matrix β β ℂ)
    (Φ : QMat Q →ₗ[ℂ] QMat Q) (ρ : RegMat Q) :
    extR (Ψ.comp Φ) ρ = extR Ψ (extR Φ ρ) := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [extR_apply, LinearMap.comp_apply]
  congr 1

theorem extR_add {β : Type} (Φ Ψ : QMat Q →ₗ[ℂ] Matrix β β ℂ) (ρ : RegMat Q) :
    extR (Φ + Ψ) ρ = extR Φ ρ + extR Ψ ρ := by
  ext ⟨r, a⟩ ⟨r', b⟩; simp [extR_apply]

theorem extR_smul {β : Type} (c : ℂ) (Φ : QMat Q →ₗ[ℂ] Matrix β β ℂ) (ρ : RegMat Q) :
    extR (c • Φ) ρ = c • extR Φ ρ := by
  ext ⟨r, a⟩ ⟨r', b⟩; simp [extR_apply]

theorem extR_sum {ι β : Type} (s : Finset ι)
    (Φ : ι → QMat Q →ₗ[ℂ] Matrix β β ℂ) (ρ : RegMat Q) :
    extR (∑ i ∈ s, Φ i) ρ = ∑ i ∈ s, extR (Φ i) ρ := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp [extR_apply, LinearMap.sum_apply, Matrix.sum_apply]

/-- Finite sums of positive semidefinite matrices are positive semidefinite. -/
theorem posSemidef_finset_sum {α ι : Type*}
    {s : Finset ι} {M : ι → Matrix α α ℂ} (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hM a (mem_insert_self a s)).add (ih fun i hi => hM i (mem_insert_of_mem hi))

variable [Fintype Q] [DecidableEq Q]

/-- Lift an operator `K` acting on a subset `S ⊆ Q` of qubits to `QMat Q`. -/
def liftQ (S : Finset Q)
    (K : Matrix ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2) ℂ) : QMat Q :=
  Matrix.of fun x y =>
    if ∀ q, q ∉ S → x q = y q then K (fun q => x q.val) (fun q => y q.val) else 0

/-- Linear map of a Kraus family `K` supported on qubit subset `S ⊆ Q` on `QMat Q`. -/
noncomputable def gateMapQ (S : Finset Q)
    (K : KrausFamily ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2)) :
    QMat Q →ₗ[ℂ] QMat Q where
  toFun ρ := ∑ k : K.Index, liftQ S (K.op k) * ρ * (liftQ S (K.op k))ᴴ
  map_add' ρ₁ ρ₂ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [Finset.smul_sum]

/-- Lift a 1-qubit operator `M : M2` acting on qubit `q` to `QMat Q`. -/
def lift1Q (q : Q) (M : M2) : QMat Q :=
  Matrix.of fun x y => if ∀ i, i ≠ q → x i = y i then M (x q) (y q) else 0

/-- Linear map of a 1-qubit Kraus family `K` on qubit `q`. -/
noncomputable def kraus1MapQ (q : Q) (K : KrausFamily (Fin 2) (Fin 2)) :
    QMat Q →ₗ[ℂ] QMat Q where
  toFun ρ := ∑ k : K.Index, lift1Q q (K.op k) * ρ * (lift1Q q (K.op k))ᴴ
  map_add' ρ₁ ρ₂ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [Finset.smul_sum]

/-- Linear map of a 1-qubit measure-and-prepare branch `(F, σ)` on qubit `q`. -/
def mp1MapQ (q : Q) (F σ : M2) : QMat Q →ₗ[ℂ] QMat Q where
  toFun ρ := Matrix.of fun x y =>
    (∑ a : Fin 2, ∑ b : Fin 2, F b a * ρ (Function.update x q a) (Function.update y q b)) *
      σ (x q) (y q)
  map_add' ρ₁ ρ₂ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  map_smul' c ρ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ a : Fin 2, ∑ b : Fin 2,
        F b a * (c * ρ (Function.update x q a) (Function.update y q b)) =
        c * ∑ a : Fin 2, ∑ b : Fin 2,
          F b a * ρ (Function.update x q a) (Function.update y q b) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => by ring
    rw [h]; ring

/-- Linear map of a 1-qubit EB channel `E = ∑ j, Tr(F_j ·) σ_j` on qubit `q`. -/
def eb1MapQ {J : Type} [Fintype J] (q : Q) (F σ : J → M2) : QMat Q →ₗ[ℂ] QMat Q :=
  ∑ j : J, mp1MapQ q (F j) (σ j)

/-- Helper: bijection restricting `z : Q → Fin 2` to `S` when `z` agrees with `x` outside `S`. -/
private theorem sum_filter_outside_eq (S : Finset Q) (x : Q → Fin 2)
    (f : (Q → Fin 2) → ℂ) :
    ∑ z : Q → Fin 2, (if ∀ q, q ∉ S → x q = z q then f z else 0) =
      ∑ u : {q // q ∈ S} → Fin 2, f (fun q => if h : q ∈ S then u ⟨q, h⟩ else x q) := by
  let extX : ({q // q ∈ S} → Fin 2) → (Q → Fin 2) :=
    fun u q => if h : q ∈ S then u ⟨q, h⟩ else x q
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij' extX (fun z q => z q.val) ?_ ?_ ?_ ?_ ?_).symm
  · intro u _
    refine mem_filter.mpr ⟨mem_univ _, fun q hq => ?_⟩
    simp [extX, hq]
  · intro z _; exact mem_univ _
  · intro u _
    funext ⟨q, hq⟩; simp [extX, hq]
  · intro z hz
    have hEq := (mem_filter.mp hz).2
    funext q
    by_cases hq : q ∈ S
    · simp [extX, hq]
    · simp [extX, hq, hEq q hq]
  · intro u _; rfl

/-- Coordinate formula for `liftQ S K * ρ * (liftQ S K)ᴴ`. -/
theorem liftQ_sandwich_apply (S : Finset Q)
    (K : Matrix ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2) ℂ) (ρ : QMat Q)
    (x x' : Q → Fin 2) :
    (liftQ S K * ρ * (liftQ S K)ᴴ) x x' =
      ∑ u : {q // q ∈ S} → Fin 2, ∑ v : {q // q ∈ S} → Fin 2,
        K (fun i => x i.val) u *
          ρ (fun i => if h : i ∈ S then u ⟨i, h⟩ else x i)
            (fun i => if h : i ∈ S then v ⟨i, h⟩ else x' i) *
          star (K (fun i => x' i.val) v) := by
  have h1 : ∀ y : Q → Fin 2,
      (liftQ S K * ρ) x y =
        ∑ u : {q // q ∈ S} → Fin 2,
          K (fun i => x i.val) u *
            ρ (fun i => if h : i ∈ S then u ⟨i, h⟩ else x i) y := fun y => by
    simp only [Matrix.mul_apply, liftQ, Matrix.of_apply, ite_mul, zero_mul]
    rw [sum_filter_outside_eq S x
      (fun z => K (fun i => x i.val) (fun i => z i.val) * ρ z y)]
    refine sum_congr rfl fun u _ => ?_
    have hu : (fun i : {q // q ∈ S} => if h : i.val ∈ S then u ⟨i.val, h⟩ else x i.val) = u := by
      funext ⟨i, hi⟩; simp [hi]
    rw [hu]
  let A := liftQ S K * ρ
  change (A * (liftQ S K)ᴴ) x x' = _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, liftQ, Matrix.of_apply,
    apply_ite star, star_zero, mul_ite, mul_zero]
  rw [sum_filter_outside_eq S x'
    (fun z => A x z * star (K (fun i => x' i.val) (fun i => z i.val)))]
  rw [Finset.sum_congr (s₁ := univ) rfl fun v _ => by
    change (liftQ S K * ρ) x _ * _ = _
    rw [h1, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hv :
      (fun i : {q // q ∈ S} => if h : i.val ∈ S then v ⟨i.val, h⟩ else x' i.val) = v := by
    funext ⟨i, hi⟩; simp [hi]
  rw [hv]

/-- Trace of `liftQ S K` effect equals the lifted effect on `QMat Q`. -/
theorem sum_liftQ_conjTranspose_mul {ι : Type} [Fintype ι] (S : Finset Q)
    (K : ι → Matrix ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2) ℂ)
    (hTP : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (liftQ S (K i))ᴴ * liftQ S (K i) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, liftQ,
    Matrix.of_apply, apply_ite star, star_zero]
  have hswap : ∀ i : ι,
      ∑ z : Q → Fin 2,
        (if ∀ q, q ∉ S → z q = x q then star (K i (fun q => z q.val) (fun q => x q.val)) else 0) *
        (if ∀ q, q ∉ S → z q = y q then K i (fun q => z q.val) (fun q => y q.val) else 0) =
      if ∀ q, q ∉ S → x q = y q then
        ((K i)ᴴ * K i) (fun q => x q.val) (fun q => y q.val)
      else 0 := fun i => by
    by_cases hxy : ∀ q, q ∉ S → x q = y q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      have hcond : ∀ z : Q → Fin 2,
          (if ∀ q, q ∉ S → z q = x q then
            star (K i (fun q => z q.val) (fun q => x q.val)) else 0) *
          (if ∀ q, q ∉ S → z q = y q then
            K i (fun q => z q.val) (fun q => y q.val) else 0) =
          if ∀ q, q ∉ S → x q = z q then
            star (K i (fun q => z q.val) (fun q => x q.val)) *
              K i (fun q => z q.val) (fun q => y q.val)
          else 0 := fun z => by
        by_cases hzx : ∀ q, q ∉ S → x q = z q
        · have h1 : ∀ q, q ∉ S → z q = x q := fun q hq => (hzx q hq).symm
          have h2 : ∀ q, q ∉ S → z q = y q := fun q hq => (h1 q hq).trans (hxy q hq)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true hzx)]
        · have h1 : ¬ ∀ q, q ∉ S → z q = x q := fun h => hzx fun q hq => (h q hq).symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul,
            ite_eq_right_of_eq_false _ _ (eq_false hzx)]
      rw [Finset.sum_congr (s₁ := univ) rfl fun z _ => hcond z]
      rw [sum_filter_outside_eq S x
        (fun z => star (K i (fun q => z q.val) (fun q => x q.val)) *
          K i (fun q => z q.val) (fun q => y q.val))]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine sum_congr rfl fun u _ => ?_
      have hu :
          (fun q : {q // q ∈ S} =>
            if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val) = u := by
        funext ⟨q, hq⟩; simp [hq]
      rw [hu]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ q, q ∉ S → z q = x q
      · have h2 : ¬ ∀ q, q ∉ S → z q = y q :=
          fun h2 => hxy fun q hq => (h1 q hq).symm.trans (h2 q hq)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  trans (∑ i : ι,
      if ∀ q, q ∉ S → x q = y q then
        ((K i)ᴴ * K i) (fun q => x q.val) (fun q => y q.val)
      else 0)
  · exact sum_congr rfl fun i _ => hswap i
  by_cases hxy : ∀ q, q ∉ S → x q = y q
  · rw [Finset.sum_congr (s₁ := univ) rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true hxy)]
    have hsum := congrFun (congrFun hTP (fun q => x q.val)) (fun q => y q.val)
    simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
    rw [hsum]
    by_cases heq : x = y
    · subst heq; simp
    · have hne : (fun q : {q // q ∈ S} => x q.val) ≠ (fun q : {q // q ∈ S} => y q.val) := by
        intro h
        apply heq
        funext q
        by_cases hq : q ∈ S
        · exact congrFun h ⟨q, hq⟩
        · exact hxy q hq
      simp [heq, hne]
  · rw [Finset.sum_congr (s₁ := univ) rfl fun i _ => ite_eq_right_of_eq_false _ _ (eq_false hxy),
      Finset.sum_const_zero]
    have hne : x ≠ y := fun h => hxy fun q _ => congrFun h q
    simp [hne]

/-- `kraus1MapQ q K` preserves trace when `K.IsTP`. -/
theorem trace_kraus1MapQ {q : Q} {K : KrausFamily (Fin 2) (Fin 2)} (hK : K.IsTP) (ρ : QMat Q) :
    (kraus1MapQ q K ρ).trace = ρ.trace := by
  have h1 : ∑ k : K.Index, (lift1Q q (K.op k))ᴴ * lift1Q q (K.op k) = 1 := by
    let e : ({i // i ∈ ({q} : Finset Q)} → Fin 2) ≃ Fin 2 :=
      { toFun := fun f => f ⟨q, mem_singleton_self q⟩
        invFun := fun a _ => a
        left_inv := fun f => by
          funext ⟨i, hi⟩
          have : i = q := mem_singleton.mp hi
          subst this; rfl
        right_inv := fun _ => rfl }
    have hlift : ∀ M : M2, lift1Q q M = liftQ {q} (M.submatrix e e) := fun M => by
      ext x y; simp [lift1Q, liftQ, e]
    simp_rw [hlift]
    refine sum_liftQ_conjTranspose_mul {q} (fun k => (K.op k).submatrix e e) ?_
    ext u v
    have hTP := congrFun (congrFun hK (e u)) (e v)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply] at hTP ⊢
    have hsum : ∀ k : K.Index,
        ∑ w : {i // i ∈ ({q} : Finset Q)} → Fin 2,
          star (K.op k (e w) (e u)) * K.op k (e w) (e v) =
        ∑ w : Fin 2, star (K.op k w (e u)) * K.op k w (e v) := fun k =>
      Equiv.sum_comp e (fun w => star (K.op k w (e u)) * K.op k w (e v))
    simp_rw [hsum]
    rw [hTP]
    simp [e.apply_eq_iff_eq]
  calc (kraus1MapQ q K ρ).trace
      = ∑ k : K.Index, (lift1Q q (K.op k) * ρ * (lift1Q q (K.op k))ᴴ).trace := by
        rw [kraus1MapQ, LinearMap.coe_mk, AddHom.coe_mk, trace_sum]
    _ = ∑ k : K.Index, (((lift1Q q (K.op k))ᴴ * lift1Q q (K.op k)) * ρ).trace :=
        sum_congr rfl fun k _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ k : K.Index, (lift1Q q (K.op k))ᴴ * lift1Q q (K.op k)) * ρ).trace := by
        rw [Matrix.sum_mul, trace_sum]
    _ = ρ.trace := by rw [h1, Matrix.one_mul]

/-- `eb1MapQ q F σ` preserves trace when `∑ j, F j = 1` and each `σ j` has trace `1`. -/
theorem trace_eb1MapQ {J : Type} [Fintype J] {q : Q} {F σ : J → M2}
    (hF1 : ∑ j, F j = 1) (hσ : ∀ j, (σ j).trace = 1) (ρ : QMat Q) :
    (eb1MapQ q F σ ρ).trace = ρ.trace := by
  simp only [eb1MapQ, LinearMap.sum_apply, trace_sum]
  have hterm : ∀ j : J,
      (mp1MapQ q (F j) (σ j) ρ).trace =
        ∑ x : Q → Fin 2, ∑ b : Fin 2,
          F j b (x q) * ρ x (Function.update x q b) := fun j => by
    simp only [mp1MapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    let e : (Q → Fin 2) ≃ ({i // i ≠ q} → Fin 2) × Fin 2 :=
      { toFun := fun x => (fun i => x i.val, x q)
        invFun := fun p i => if h : i = q then p.2 else p.1 ⟨i, h⟩
        left_inv := fun x => by funext i; by_cases h : i = q <;> simp [h]
        right_inv := fun ⟨y, c⟩ => Prod.ext
          (by funext ⟨i, hi⟩; simp [hi])
          (by simp) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hupd : ∀ (y : {i // i ≠ q} → Fin 2) (c a : Fin 2),
        Function.update (e.symm (y, c)) q a = e.symm (y, a) := fun y c a => by
      funext i
      by_cases hi : i = q <;> simp [e, hi]
    have hinner : ∀ y : {i // i ≠ q} → Fin 2,
        ∑ c : Fin 2,
          (∑ a : Fin 2, ∑ b : Fin 2,
            F j b a * ρ (Function.update (e.symm (y, c)) q a)
              (Function.update (e.symm (y, c)) q b)) * σ j (e.symm (y, c) q) (e.symm (y, c) q) =
        ∑ a : Fin 2, ∑ b : Fin 2,
          F j b a * ρ (e.symm (y, a)) (e.symm (y, b)) := fun y => by
      have hq : ∀ c : Fin 2, e.symm (y, c) q = c := fun c => by simp [e]
      simp_rw [hupd, hq, ← Finset.mul_sum]
      have htr : ∑ c : Fin 2, σ j c c = 1 := hσ j
      rw [htr, mul_one]
    rw [Finset.sum_congr (s₁ := univ) rfl fun y _ => hinner y]
    rw [show (∑ y : {i // i ≠ q} → Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
          F j b a * ρ (e.symm (y, a)) (e.symm (y, b))) =
        ∑ p : ({i // i ≠ q} → Fin 2) × Fin 2,
          ∑ b : Fin 2, F j b p.2 * ρ (e.symm p) (e.symm (p.1, b)) from
      (Fintype.sum_prod_type (fun p : ({i // i ≠ q} → Fin 2) × Fin 2 =>
        ∑ b : Fin 2, F j b p.2 * ρ (e.symm p) (e.symm (p.1, b)))).symm]
    rw [← Equiv.sum_comp e.symm
      (fun x : Q → Fin 2 => ∑ b : Fin 2, F j b (x q) * ρ x (Function.update x q b))]
    refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
    have hq : e.symm p q = p.2 := by simp [e]
    rw [hq, hupd p.1 p.2 b]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have h1 : ∀ b : Fin 2, (∑ j : J, F j b (x q)) = if b = x q then 1 else 0 := fun b => by
    have h := congrFun (congrFun hF1 b) (x q)
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  simp_rw [h1, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- A matrix `ρ` on `R × Q` is a PSD product across `(R ∪ A)` vs `Aᶜ`. -/
def IsSplitPSD (A : Finset Q) (ρ : RegMat Q) : Prop :=
  ∃ (ωL : Matrix (Fin 2 × ({q // q ∈ A} → Fin 2)) (Fin 2 × ({q // q ∈ A} → Fin 2)) ℂ)
    (ωR : Matrix ({q // q ∉ A} → Fin 2) ({q // q ∉ A} → Fin 2) ℂ),
    ωL.PosSemidef ∧ ωR.PosSemidef ∧
    ∀ r x r' x',
      ρ (r, x) (r', x') =
        ωL (r, fun q => x q.val) (r', fun q => x' q.val) *
          ωR (fun q => x q.val) (fun q => x' q.val)

omit [Fintype Q] [DecidableEq Q] in
/-- Every `IsSplitPSD A ρ` matrix is itself `PosSemidef` on `R × Q`. -/
theorem IsSplitPSD.posSemidef {A : Finset Q} {ρ : RegMat Q} (h : IsSplitPSD A ρ) :
    ρ.PosSemidef := by
  obtain ⟨ωL, ωR, hL, hR, hEq⟩ := h
  let e : Fin 2 × (Q → Fin 2) → (Fin 2 × ({q // q ∈ A} → Fin 2)) × ({q // q ∉ A} → Fin 2) :=
    fun p => ((p.1, fun q => p.2 q.val), fun q => p.2 q.val)
  have hsub : ρ = (ωL ⊗ₖ ωR).submatrix e e := by
    ext ⟨r, x⟩ ⟨r', x'⟩
    exact hEq r x r' x'
  rw [hsub]
  exact (hL.kronecker hR).submatrix e

/-- **Base case:** the initial Bell state on `(R, q₀)` tensored with fresh states on `Q \ {q₀}`
satisfies `IsSplitPSD A` whenever `q₀ ∈ A`. -/
theorem isSplitPSD_initBell {q₀ : Q} {initState : Q → M2}
    (hinit : ∀ q, q ≠ q₀ → (initState q).PosSemidef) {A : Finset Q} (hq₀ : q₀ ∈ A) :
    IsSplitPSD A (Matrix.of fun p p' : Fin 2 × (Q → Fin 2) =>
      (if p.1 = p.2 q₀ ∧ p'.1 = p'.2 q₀ then (1 : ℂ) else 0) *
        ∏ q ∈ univ.erase q₀, initState q (p.2 q) (p'.2 q)) := by
  -- Helper: finite product of PSD 2×2 matrices on a subset `S ⊆ Q` is PSD
  have hprodPSD : ∀ (S : Finset Q), (∀ q ∈ S, (initState q).PosSemidef) →
      (Matrix.of fun (u v : {q // q ∈ S} → Fin 2) =>
        ∏ q : {q // q ∈ S}, initState q.val (u q) (v q)).PosSemidef := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        have h1 : (Matrix.of fun (u v : {q // q ∈ (∅ : Finset Q)} → Fin 2) =>
            ∏ q : {q // q ∈ (∅ : Finset Q)}, initState q.val (u q) (v q)) = 1 := by
          ext u v
          have huv : u = v := by funext ⟨q, hq⟩; exact (notMem_empty q hq).elim
          subst huv; simp
        rw [h1]
        exact Matrix.PosSemidef.one
    | insert a s ha ih =>
        intro hs
        have hsub : (Matrix.of fun (u v : {q // q ∈ insert a s} → Fin 2) =>
              ∏ q : {q // q ∈ insert a s}, initState q.val (u q) (v q)) =
            ((initState a) ⊗ₖ
              (Matrix.of fun (u v : {q // q ∈ s} → Fin 2) =>
                ∏ q : {q // q ∈ s}, initState q.val (u q) (v q))).submatrix
              (fun u : {q // q ∈ insert a s} → Fin 2 =>
                (u ⟨a, mem_insert_self a s⟩,
                  fun q => u ⟨q.val, mem_insert_of_mem q.property⟩))
              (fun u : {q // q ∈ insert a s} → Fin 2 =>
                (u ⟨a, mem_insert_self a s⟩,
                  fun q => u ⟨q.val, mem_insert_of_mem q.property⟩)) := by
          ext u v
          simp only [Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply]
          have hL : (∏ q : {q // q ∈ insert a s}, initState q.val (u q) (v q)) =
              ∏ q ∈ insert a s,
                if h : q ∈ insert a s then initState q (u ⟨q, h⟩) (v ⟨q, h⟩) else 1 := by
            rw [← Finset.prod_coe_sort (insert a s)]
            refine prod_congr rfl fun q _ => by simp [q.property]
          rw [hL, Finset.prod_insert ha, dite_eq_left (mem_insert_self a s)]
          congr 1
          rw [← Finset.prod_coe_sort s]
          refine prod_congr rfl fun q _ => by
            simp [mem_insert_of_mem q.property]
        rw [hsub]
        exact ((hs a (mem_insert_self a s)).kronecker
          (ih fun q hq => hs q (mem_insert_of_mem hq))).submatrix _
  -- Construct `ωL` (Bell state on `(R, q₀)` tensored with `A \ {q₀}`) and `ωR` (on `Aᶜ`)
  let bellMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.vecMulVec bellVec (star bellVec)
  have hbellPSD : bellMat.PosSemidef := Matrix.posSemidef_vecMulVec_self_star bellVec
  let ωLrest : Matrix ({q // q ∈ A.erase q₀} → Fin 2) ({q // q ∈ A.erase q₀} → Fin 2) ℂ :=
    Matrix.of fun u v => ∏ q : {q // q ∈ A.erase q₀}, initState q.val (u q) (v q)
  have hωLrest : ωLrest.PosSemidef := hprodPSD (A.erase q₀) fun q hq => hinit q (ne_of_mem_erase hq)
  let eL : Fin 2 × ({q // q ∈ A} → Fin 2) → (Fin 2 × Fin 2) × ({q // q ∈ A.erase q₀} → Fin 2) :=
    fun p => ((p.1, p.2 ⟨q₀, hq₀⟩), fun q => p.2 ⟨q.val, mem_of_mem_erase q.property⟩)
  let ωL := (bellMat ⊗ₖ ωLrest).submatrix eL eL
  let ωR : Matrix ({q // q ∉ A} → Fin 2) ({q // q ∉ A} → Fin 2) ℂ :=
    Matrix.of fun u v => ∏ q : {q // q ∉ A}, initState q.val (u q) (v q)
  have hωR : ωR.PosSemidef := by
    let eR : ({q // q ∉ A} → Fin 2) → ({q // q ∈ Aᶜ} → Fin 2) :=
      fun u q => u ⟨q.val, mem_compl.mp q.property⟩
    have hEq : ωR = (Matrix.of fun (u v : {q // q ∈ Aᶜ} → Fin 2) =>
        ∏ q : {q // q ∈ Aᶜ}, initState q.val (u q) (v q)).submatrix eR eR := by
      ext u v
      simp only [ωR, Matrix.of_apply, Matrix.submatrix_apply, eR]
      refine (Fintype.prod_equiv (Equiv.subtypeEquivRight fun q => (mem_compl).symm)
        (fun q : {q // q ∉ A} => initState q.val (u q) (v q))
        (fun q : {q // q ∈ Aᶜ} => initState q.val (u ⟨q.val, mem_compl.mp q.property⟩)
          (v ⟨q.val, mem_compl.mp q.property⟩)) fun _ => rfl)
    rw [hEq]
    exact (hprodPSD Aᶜ fun q hq => hinit q fun h => (mem_compl.mp hq) (h ▸ hq₀)).submatrix eR
  refine ⟨ωL, ωR, (hbellPSD.kronecker hωLrest).submatrix eL, hωR, fun r x r' x' => ?_⟩
  simp only [ωL, ωLrest, ωR, bellMat, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    eL, Matrix.vecMulVec_apply, Pi.star_apply, bellVec, apply_ite star, star_one, star_zero]
  have hbell_ent :
      (if r = x q₀ ∧ r' = x' q₀ then (1 : ℂ) else 0) =
        (if r = x q₀ then 1 else 0) * (if r' = x' q₀ then 1 else 0) := by
    split_ifs <;> simp_all
  rw [hbell_ent, mul_assoc ((if r = x q₀ then (1 : ℂ) else 0) * (if r' = x' q₀ then 1 else 0))]
  congr 1
  have hsplit : univ.erase q₀ = A.erase q₀ ∪ Aᶜ := by
    ext q
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
    by_cases hq : q ∈ A
    · simp [hq]
    · have hne : q ≠ q₀ := fun h => hq (h ▸ hq₀)
      simp [hq, hne]
  have hdisj : Disjoint (A.erase q₀) Aᶜ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (mem_compl.mp h2) (mem_of_mem_erase h1)
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · exact (Finset.prod_coe_sort (A.erase q₀) (fun q => initState q (x q) (x' q))).symm
  · rw [← Finset.prod_coe_sort Aᶜ (fun q => initState q (x q) (x' q))]
    exact (Fintype.prod_equiv (Equiv.subtypeEquivRight fun q => (mem_compl).symm)
      (fun q : {q // q ∉ A} => initState q.val (x q.val) (x' q.val))
      (fun q : {q // q ∈ Aᶜ} => initState q.val (x q.val) (x' q.val)) fun _ => rfl).symm

/-- **Gate step invariance (inside `A` or outside `A`):** a Kraus family supported on `S`
preserves `IsSplitPSD A` whenever `S ⊆ A` or `Disjoint S A`. -/
theorem isSplitPSD_extR_gateMapQ {A S : Finset Q}
    (K : KrausFamily ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2))
    (hSA : S ⊆ A ∨ Disjoint S A) {ρ : RegMat Q} (hρ : IsSplitPSD A ρ) :
    IsSplitPSD A (extR (gateMapQ S K) ρ) := by
  obtain ⟨ωL, ωR, hL, hR, hEq⟩ := hρ
  rcases hSA with hsub | hdisj
  · -- Gate acts wholly inside `A`
    let liftL : K.Index → Matrix (Fin 2 × ({q // q ∈ A} → Fin 2))
        (Fin 2 × ({q // q ∈ A} → Fin 2)) ℂ := fun k =>
      Matrix.of fun p p' =>
        if p.1 = p'.1 ∧ ∀ q : {q // q ∈ A}, q.val ∉ S → p.2 q = p'.2 q then
          K.op k (fun q => p.2 ⟨q.val, hsub q.property⟩) (fun q => p'.2 ⟨q.val, hsub q.property⟩)
        else 0
    refine ⟨∑ k : K.Index, liftL k * ωL * (liftL k)ᴴ, ωR,
      posSemidef_finset_sum fun k _ => hL.mul_mul_conjTranspose_same (liftL k), hR,
      fun r x r' x' => ?_⟩
    simp only [extR_apply, gateMapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [liftQ_sandwich_apply]
    have hmulL :
        (liftL k * ωL * (liftL k)ᴴ) (r, fun q => x q.val) (r', fun q => x' q.val) =
        ∑ u : {q // q ∈ S} → Fin 2, ∑ v : {q // q ∈ S} → Fin 2,
          K.op k (fun i => x i.val) u *
            ωL (r, fun q : {q // q ∈ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val)
               (r', fun q : {q // q ∈ A} => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val) *
            star (K.op k (fun i => x' i.val) v) := by
      have h1 : ∀ (y : {q // q ∈ A} → Fin 2),
          (liftL k * ωL) (r, fun q => x q.val) (r', y) =
            ∑ u : {q // q ∈ S} → Fin 2,
              K.op k (fun i => x i.val) u *
                ωL (r, fun q : {q // q ∈ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val)
                  (r', y) := fun y => by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftL, Matrix.of_apply]
        rw [Finset.sum_eq_single r]
        · simp only [true_and, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          let extA : ({q // q ∈ S} → Fin 2) → ({q // q ∈ A} → Fin 2) :=
            fun u q => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val
          refine (Finset.sum_nbij' extA (fun z q => z ⟨q.val, hsub q.property⟩)
            ?_ ?_ ?_ ?_ ?_).symm
          · intro u _; refine mem_filter.mpr ⟨mem_univ _, fun q hq => by simp [extA, hq]⟩
          · intro z _; exact mem_univ _
          · intro u _; funext ⟨q, hq⟩; simp [extA, hq]
          · intro z hz
            have h' := (mem_filter.mp hz).2
            funext ⟨q, hq⟩
            by_cases hs : q ∈ S
            · simp [extA, hs]
            · simp [extA, hs, h' ⟨q, hq⟩ hs]
          · intro u _; simp [extA]
        · intro r₀ _ hr₀
          refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hr₀]
        · simp
      let A_L := liftL k * ωL
      change (A_L * (liftL k)ᴴ) (r, fun q => x q.val) (r', fun q => x' q.val) = _
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, liftL,
        Matrix.of_apply, apply_ite star, star_zero, mul_ite, mul_zero]
      rw [Finset.sum_eq_single r']
      · simp only [true_and]
        rw [← Finset.sum_filter]
        let extA' : ({q // q ∈ S} → Fin 2) → ({q // q ∈ A} → Fin 2) :=
          fun v q => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val
        rw [(Finset.sum_nbij' extA' (fun z q => z ⟨q.val, hsub q.property⟩)
          (fun v _ => mem_filter.mpr ⟨mem_univ _, fun q hq => by simp [extA', hq]⟩)
          (fun _ _ => mem_univ _)
          (fun v _ => by funext ⟨q, hq⟩; simp [extA', hq])
          (fun z hz => by
            have h' := (mem_filter.mp hz).2
            funext ⟨q, hq⟩
            by_cases hs : q ∈ S
            · simp [extA', hs]
            · simp [extA', hs, h' ⟨q, hq⟩ hs])
          (fun v _ => rfl)).symm]
        rw [Finset.sum_congr (s₁ := univ) rfl fun v _ => by
          change (liftL k * ωL) (r, fun q => x q.val) (r', extA' v) * _ = _
          rw [h1, Finset.sum_mul]]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        have hv : (fun q : {q // q ∈ S} => extA' v ⟨q.val, hsub q.property⟩) = v := by
          funext ⟨q, hq⟩; simp [extA', hq]
        rw [hv]
      · intro r₀ _ hr₀
        refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hr₀]
      · intro h; exact (h (mem_univ _)).elim
    rw [hmulL, Finset.sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [Matrix.of_apply, hEq]
    have hRout : (fun q : {q // q ∉ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val) =
        fun q => x q.val := by
      funext ⟨q, hq⟩; have hs : q ∉ S := fun h => hq (hsub h); simp [hs]
    have hRout' : (fun q : {q // q ∉ A} => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val) =
        fun q => x' q.val := by
      funext ⟨q, hq⟩; have hs : q ∉ S := fun h => hq (hsub h); simp [hs]
    rw [hRout, hRout']
    ring
  · -- Gate acts wholly outside `A` (`S ⊆ Aᶜ`)
    have hsubC : ∀ q, q ∈ S → q ∉ A := fun q hq => Finset.disjoint_left.mp hdisj hq
    let liftR : K.Index → Matrix ({q // q ∉ A} → Fin 2) ({q // q ∉ A} → Fin 2) ℂ := fun k =>
      Matrix.of fun y y' =>
        if ∀ q : {q // q ∉ A}, q.val ∉ S → y q = y' q then
          K.op k (fun q => y ⟨q.val, hsubC q.val q.property⟩)
            (fun q => y' ⟨q.val, hsubC q.val q.property⟩)
        else 0
    refine ⟨ωL, ∑ k : K.Index, liftR k * ωR * (liftR k)ᴴ, hL,
      posSemidef_finset_sum fun k _ => hR.mul_mul_conjTranspose_same (liftR k),
      fun r x r' x' => ?_⟩
    simp only [extR_apply, gateMapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [liftQ_sandwich_apply]
    have hmulR :
        (liftR k * ωR * (liftR k)ᴴ) (fun q => x q.val) (fun q => x' q.val) =
        ∑ u : {q // q ∈ S} → Fin 2, ∑ v : {q // q ∈ S} → Fin 2,
          K.op k (fun i => x i.val) u *
            ωR (fun q : {q // q ∉ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val)
               (fun q : {q // q ∉ A} => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val) *
            star (K.op k (fun i => x' i.val) v) := by
      have h1 : ∀ (y : {q // q ∉ A} → Fin 2),
          (liftR k * ωR) (fun q => x q.val) y =
            ∑ u : {q // q ∈ S} → Fin 2,
              K.op k (fun i => x i.val) u *
                ωR (fun q : {q // q ∉ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val) y :=
        fun y => by
          simp only [Matrix.mul_apply, liftR, Matrix.of_apply, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          let extC : ({q // q ∈ S} → Fin 2) → ({q // q ∉ A} → Fin 2) :=
            fun u q => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val
          refine (Finset.sum_nbij' extC (fun z q => z ⟨q.val, hsubC q.val q.property⟩)
            (fun u _ => mem_filter.mpr ⟨mem_univ _, fun q hq => by simp [extC, hq]⟩)
            (fun _ _ => mem_univ _)
            (fun u _ => by funext ⟨q, hq⟩; simp [extC, hq])
            (fun z hz => by
              have h' := (mem_filter.mp hz).2
              funext ⟨q, hq⟩
              by_cases hs : q ∈ S
              · simp [extC, hs]
              · simp [extC, hs, h' ⟨q, hq⟩ hs])
            (fun u _ => by simp [extC])).symm
      let A_R := liftR k * ωR
      change (A_R * (liftR k)ᴴ) (fun q => x q.val) (fun q => x' q.val) = _
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, liftR, Matrix.of_apply,
        apply_ite star, star_zero, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      let extC' : ({q // q ∈ S} → Fin 2) → ({q // q ∉ A} → Fin 2) :=
        fun v q => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val
      rw [(Finset.sum_nbij' extC' (fun z q => z ⟨q.val, hsubC q.val q.property⟩)
        (fun v _ => mem_filter.mpr ⟨mem_univ _, fun q hq => by simp [extC', hq]⟩)
        (fun _ _ => mem_univ _)
        (fun v _ => by funext ⟨q, hq⟩; simp [extC', hq])
        (fun z hz => by
          have h' := (mem_filter.mp hz).2
          funext ⟨q, hq⟩
          by_cases hs : q ∈ S
          · simp [extC', hs]
          · simp [extC', hs, h' ⟨q, hq⟩ hs])
        (fun v _ => rfl)).symm]
      rw [Finset.sum_congr (s₁ := univ) rfl fun v _ => by
        change (liftR k * ωR) (fun q => x q.val) (extC' v) * _ = _
        rw [h1, Finset.sum_mul]]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have hv : (fun q : {q // q ∈ S} => extC' v ⟨q.val, hsubC q.val q.property⟩) = v := by
        funext ⟨q, hq⟩; simp [extC', hq]
      rw [hv]
    rw [hmulR, Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Matrix.of_apply, hEq]
    have hLin : (fun q : {q // q ∈ A} => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q.val) =
        fun q => x q.val := by
      funext ⟨q, hq⟩; have hs : q ∉ S := fun h => hsubC q h hq; simp [hs]
    have hLin' : (fun q : {q // q ∈ A} => if h : q.val ∈ S then v ⟨q.val, h⟩ else x' q.val) =
        fun q => x' q.val := by
      funext ⟨q, hq⟩; have hs : q ∉ S := fun h => hsubC q h hq; simp [hs]
    rw [hLin, hLin']
    ring

/-- **Open wire invariance:** a 1-qubit Kraus family on qubit `q` preserves `IsSplitPSD A`. -/
theorem isSplitPSD_extR_kraus1MapQ {A : Finset Q} (q : Q) (K : KrausFamily (Fin 2) (Fin 2))
    {ρ : RegMat Q} (hρ : IsSplitPSD A ρ) :
    IsSplitPSD A (extR (kraus1MapQ q K) ρ) := by
  let e : ({i // i ∈ ({q} : Finset Q)} → Fin 2) ≃ Fin 2 :=
    { toFun := fun f => f ⟨q, mem_singleton_self q⟩
      invFun := fun a _ => a
      left_inv := fun f => by
        funext ⟨i, hi⟩
        have : i = q := mem_singleton.mp hi
        subst this; rfl
      right_inv := fun _ => rfl }
  let K' : KrausFamily ({i // i ∈ ({q} : Finset Q)} → Fin 2)
      ({i // i ∈ ({q} : Finset Q)} → Fin 2) :=
    ⟨K.Index, fun k => (K.op k).submatrix e e⟩
  have heq : kraus1MapQ q K = gateMapQ {q} K' := by
    apply LinearMap.ext; intro X
    simp only [kraus1MapQ, gateMapQ, LinearMap.coe_mk, AddHom.coe_mk]
    refine sum_congr rfl fun k _ => ?_
    have h1 : lift1Q q (K.op k) = liftQ {q} (K'.op k) := by
      ext x y; simp [lift1Q, liftQ, K', e]
    rw [h1]
  rw [heq]
  have hSA : ({q} : Finset Q) ⊆ A ∨ Disjoint ({q} : Finset Q) A := by
    by_cases hq : q ∈ A
    · exact Or.inl (singleton_subset_iff.mpr hq)
    · exact Or.inr (disjoint_singleton_left.mpr hq)
  exact isSplitPSD_extR_gateMapQ K' hSA hρ

/-- Contracting one `Fin 2` index of a PSD matrix `ω` against a PSD `2 × 2` matrix `F` yields
a PSD matrix. -/
private theorem posSemidef_contractF {α : Type*} [Finite α]
    {ω : Matrix (α × Fin 2) (α × Fin 2) ℂ} (hω : ω.PosSemidef)
    {F : M2} (hF : F.PosSemidef) :
    (Matrix.of fun i j : α => ∑ a : Fin 2, ∑ b : Fin 2, F b a * ω (i, a) (j, b)).PosSemidef := by
  cases nonempty_fintype α
  classical
  let S : M2 := CFC.sqrt F
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hSS : Sᴴ * S = F := by
    rw [hS_herm]
    exact CFC.sqrt_mul_sqrt_self F hF.nonneg
  let L : Fin 2 → Matrix α (α × Fin 2) ℂ := fun c =>
    Matrix.of fun i p => if i = p.1 then S c p.2 else 0
  have hEq :
      (Matrix.of fun i j : α => ∑ a : Fin 2, ∑ b : Fin 2, F b a * ω (i, a) (j, b)) =
        ∑ c : Fin 2, L c * ω * (L c)ᴴ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, L, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite,
      mul_zero]
    have hL : ∀ c : Fin 2,
        ∑ x : α, ∑ b : Fin 2,
          (if j = x then
            (∑ y : α, ∑ a : Fin 2, (if i = y then S c a * ω (y, a) (x, b) else 0)) * star (S c b)
          else 0) =
        ∑ a : Fin 2, ∑ b : Fin 2, (star (S c b) * S c a) * ω (i, a) (j, b) := fun c => by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hinner : ∀ b : Fin 2,
            (∑ y : α, ∑ a : Fin 2, (if i = y then S c a * ω (y, a) (j, b) else 0)) *
              star (S c b) =
            ∑ a : Fin 2, (star (S c b) * S c a) * ω (i, a) (j, b) := fun b => by
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Finset.sum_mul]
            refine sum_congr rfl fun a _ => by ring
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact (h (mem_univ _)).elim
        rw [Finset.sum_congr (s₁ := univ) rfl fun b _ => hinner b]
        exact Finset.sum_comm
      · intro x _ hx; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hx]
      · intro h; exact (h (mem_univ _)).elim
    rw [Finset.sum_congr (s₁ := univ) rfl fun c _ => hL c]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hFba := congrFun (congrFun hSS b) a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hFba.symm
  rw [hEq]
  exact posSemidef_finset_sum fun c _ => hω.mul_mul_conjTranspose_same (L c)

omit [Fintype Q] in
/-- **Cut wire invariance:** applying a 1-qubit measure-and-prepare branch `(F, σ)` on qubit `q`
maps `IsSplitPSD A` to `IsSplitPSD A'` for **any** `A'` that agrees with `A` outside `{q}`. -/
theorem isSplitPSD_extR_mp1MapQ [Finite Q] {A A' : Finset Q} {q : Q}
    (hagree : ∀ i, i ≠ q → (i ∈ A ↔ i ∈ A')) {F σ : M2} (hF : F.PosSemidef) (hσ : σ.PosSemidef)
    {ρ : RegMat Q} (hρ : IsSplitPSD A ρ) :
    IsSplitPSD A' (extR (mp1MapQ q F σ) ρ) := by
  obtain ⟨ωL, ωR, hL, hR, hEq⟩ := hρ
  -- Step 1: contract `q` out of whichever side (`A` or `Aᶜ`) contains it, producing a split
  -- across `(R ∪ (A \ {q}))` vs `(Q \ (A ∪ {q}))` with `q` detached.
  have hstep1 :
      ∃ (M_L : Matrix (Fin 2 × ({i // i ∈ A.erase q} → Fin 2))
          (Fin 2 × ({i // i ∈ A.erase q} → Fin 2)) ℂ)
        (M_R : Matrix ({i // i ∉ insert q A} → Fin 2) ({i // i ∉ insert q A} → Fin 2) ℂ),
        M_L.PosSemidef ∧ M_R.PosSemidef ∧
        ∀ r x r' x',
          (∑ a : Fin 2, ∑ b : Fin 2,
            F b a * ρ (r, Function.update x q a) (r', Function.update x' q b)) =
          M_L (r, fun i => x i.val) (r', fun i => x' i.val) *
            M_R (fun i => x i.val) (fun i => x' i.val) := by
    by_cases hq : q ∈ A
    · -- Contract `q` from `ωL`
      let eL : (Fin 2 × ({i // i ∈ A.erase q} → Fin 2)) × Fin 2 →
          Fin 2 × ({i // i ∈ A} → Fin 2) :=
        fun p => (p.1.1, fun i =>
          if h : i.val = q then p.2 else p.1.2 ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩)
      let ωL' := ωL.submatrix eL eL
      have hL' : ωL'.PosSemidef := hL.submatrix eL
      let M_L : Matrix (Fin 2 × ({i // i ∈ A.erase q} → Fin 2))
          (Fin 2 × ({i // i ∈ A.erase q} → Fin 2)) ℂ :=
        Matrix.of fun u v => ∑ a : Fin 2, ∑ b : Fin 2, F b a * ωL' (u, a) (v, b)
      have hML : M_L.PosSemidef := posSemidef_contractF hL' hF
      let eR : ({i // i ∉ insert q A} → Fin 2) → ({i // i ∉ A} → Fin 2) :=
        fun u i => u ⟨i.val, fun h => by
          rcases mem_insert.mp h with rfl | h'
          · exact i.property hq
          · exact i.property h'⟩
      refine ⟨M_L, ωR.submatrix eR eR, hML, hR.submatrix eR, fun r x r' x' => ?_⟩
      simp only [M_L, ωL', Matrix.of_apply, Matrix.submatrix_apply, Finset.sum_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hEq, mul_assoc (F b a)]
      refine congrArg (F b a * ·) (congrArg₂ (· * ·) ?_ ?_)
      · exact congrArg₂ ωL
          (Prod.ext rfl (by funext ⟨i, hi⟩; by_cases h : i = q <;> simp [eL, h]))
          (Prod.ext rfl (by funext ⟨i, hi⟩; by_cases h : i = q <;> simp [eL, h]))
      · exact congrArg₂ ωR
          (by funext ⟨i, hi⟩; have hne : i ≠ q := fun h => hi (h ▸ hq); simp [eR, hne])
          (by funext ⟨i, hi⟩; have hne : i ≠ q := fun h => hi (h ▸ hq); simp [eR, hne])
    · -- Contract `q` from `ωR`
      let eR : ({i // i ∉ insert q A} → Fin 2) × Fin 2 → ({i // i ∉ A} → Fin 2) :=
        fun p i => if h : i.val = q then p.2 else
          p.1 ⟨i.val, fun h' => by
            rcases mem_insert.mp h' with rfl | h''
            · exact h rfl
            · exact i.property h''⟩
      let ωR' := ωR.submatrix eR eR
      have hR' : ωR'.PosSemidef := hR.submatrix eR
      let M_R : Matrix ({i // i ∉ insert q A} → Fin 2) ({i // i ∉ insert q A} → Fin 2) ℂ :=
        Matrix.of fun u v => ∑ a : Fin 2, ∑ b : Fin 2, F b a * ωR' (u, a) (v, b)
      have hMR : M_R.PosSemidef := posSemidef_contractF hR' hF
      let eL : Fin 2 × ({i // i ∈ A.erase q} → Fin 2) → Fin 2 × ({i // i ∈ A} → Fin 2) :=
        fun p => (p.1, fun i =>
          p.2 ⟨i.val, mem_erase.mpr ⟨fun h => hq (h ▸ i.property), i.property⟩⟩)
      refine ⟨ωL.submatrix eL eL, M_R, hL.submatrix eL, hMR, fun r x r' x' => ?_⟩
      simp only [M_R, ωR', Matrix.of_apply, Matrix.submatrix_apply, Finset.mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hEq, mul_left_comm]
      refine congrArg₂ (· * ·) ?_ (congrArg (F b a * ·) ?_)
      · exact congrArg₂ ωL
          (Prod.ext rfl (by
            funext ⟨i, hi⟩; have hne : i ≠ q := fun h => hq (h ▸ hi); simp [eL, hne]))
          (Prod.ext rfl (by
            funext ⟨i, hi⟩; have hne : i ≠ q := fun h => hq (h ▸ hi); simp [eL, hne]))
      · exact congrArg₂ ωR
          (by funext ⟨i, hi⟩; by_cases h : i = q <;> simp [eR, h])
          (by funext ⟨i, hi⟩; by_cases h : i = q <;> simp [eR, h])
  -- Step 2: attach `σ` on qubit `q` into whichever side (`A'` or `A'ᶜ`) contains `q`
  obtain ⟨M_L, M_R, hML, hMR, h1⟩ := hstep1
  by_cases hq' : q ∈ A'
  · let eL' : Fin 2 × ({i // i ∈ A'} → Fin 2) →
        (Fin 2 × ({i // i ∈ A.erase q} → Fin 2)) × Fin 2 :=
      fun p => ((p.1, fun i => p.2 ⟨i.val, (hagree i.val (ne_of_mem_erase i.property)).mp
        (mem_of_mem_erase i.property)⟩), p.2 ⟨q, hq'⟩)
    let eR' : ({i // i ∉ A'} → Fin 2) → ({i // i ∉ insert q A} → Fin 2) :=
      fun u i => u ⟨i.val, fun h' => by
        have hne : i.val ≠ q := fun h => i.property (by rw [h]; exact mem_insert_self q A)
        exact i.property (mem_insert_of_mem ((hagree i.val hne).mpr h'))⟩
    refine ⟨(M_L ⊗ₖ σ).submatrix eL' eL', M_R.submatrix eR' eR',
      (hML.kronecker hσ).submatrix eL', hMR.submatrix eR', fun r x r' x' => ?_⟩
    simp only [extR_apply, mp1MapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.submatrix_apply, kroneckerMap_apply, eL', eR']
    rw [h1 r x r' x']
    ring
  · let eL' : Fin 2 × ({i // i ∈ A'} → Fin 2) → Fin 2 × ({i // i ∈ A.erase q} → Fin 2) :=
      fun p => (p.1, fun i => p.2 ⟨i.val, (hagree i.val (ne_of_mem_erase i.property)).mp
        (mem_of_mem_erase i.property)⟩)
    let eR' : ({i // i ∉ A'} → Fin 2) → ({i // i ∉ insert q A} → Fin 2) × Fin 2 :=
      fun u => (fun i => u ⟨i.val, fun h' => by
        have hne : i.val ≠ q := fun h => i.property (by rw [h]; exact mem_insert_self q A)
        exact i.property (mem_insert_of_mem ((hagree i.val hne).mpr h'))⟩, u ⟨q, hq'⟩)
    refine ⟨M_L.submatrix eL' eL', (M_R ⊗ₖ σ).submatrix eR' eR',
      hML.submatrix eL', (hMR.kronecker hσ).submatrix eR', fun r x r' x' => ?_⟩
    simp only [extR_apply, mp1MapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.submatrix_apply, kroneckerMap_apply, eL', eR']
    rw [h1 r x r' x']
    ring

/-- When `A = ∅`, applying a decoder `D : KrausFamily (Q → Fin 2) (Fin 2)` via `extR D.map`
to an `IsSplitPSD ∅ ρ` state yields a single PSD Kronecker product `W_R ⊗ₖ W_out`. -/
theorem extR_decoder_of_isSplitPSD_empty (D : KrausFamily (Q → Fin 2) (Fin 2))
    {ρ : RegMat Q} (hρ : IsSplitPSD ∅ ρ) :
    ∃ WR Wout : M2, WR.PosSemidef ∧ Wout.PosSemidef ∧
      extR D.map ρ = WR ⊗ₖ Wout := by
  obtain ⟨ωL, ωR, hL, hR, hEq⟩ := hρ
  let nilFn : {q // q ∈ (∅ : Finset Q)} → Fin 2 := fun q => (notMem_empty q.val q.property).elim
  let eL : Fin 2 → Fin 2 × ({q // q ∈ (∅ : Finset Q)} → Fin 2) := fun r => (r, nilFn)
  let WR : M2 := ωL.submatrix eL eL
  have hWR : WR.PosSemidef := hL.submatrix eL
  let eR : (Q → Fin 2) → ({q // q ∉ (∅ : Finset Q)} → Fin 2) := fun x q => x q.val
  let WQ : QMat Q := ωR.submatrix eR eR
  have hWQ : WQ.PosSemidef := hR.submatrix eR
  let Wout : M2 := D.map WQ
  have hWout : Wout.PosSemidef := by
    rw [show Wout = ∑ k : D.Index, D.op k * WQ * (D.op k)ᴴ from rfl]
    exact posSemidef_finset_sum fun k _ => hWQ.mul_mul_conjTranspose_same (D.op k)
  refine ⟨WR, Wout, hWR, hWout, ?_⟩
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [extR_apply, kroneckerMap_apply, WR, Wout, WQ, KrausFamily.map_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, eL, eR, Finset.mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Matrix.of_apply, hEq]
  have hnil₁ : (fun q : {q // q ∈ (∅ : Finset Q)} => x q.val) = nilFn := by
    funext ⟨q, hq⟩; exact (notMem_empty q hq).elim
  have hnil₂ : (fun q : {q // q ∈ (∅ : Finset Q)} => y q.val) = nilFn := by
    funext ⟨q, hq⟩; exact (notMem_empty q hq).elim
  rw [hnil₁, hnil₂]
  ring

end LocalOps

/-! #### Fixed-schedule quantum circuit with fresh qubits, measurements, feedforward, and noise -/

/-- A fixed-schedule quantum circuit on physical qubits `Q` over time steps `0, 1, ..., T`,
with fresh initial states, arbitrary classically-controlled multi-qubit instruments at each
location, independent wire noise `N_e = openProb e • M_e + (1 - openProb e) • E_e` with `E_e`
measure-and-prepare (including fresh preparations/resets via `openProb e = 0`), and an arbitrary
classically-controlled decoder at time `T` (`docs/new-results/percolation-upper-bounds.tex`,
Definition `def:model`). -/
structure FixedScheduleCircuit (Q : Type) [Fintype Q] [DecidableEq Q] (T : ℕ) where
  /-- The fixed space-time gate schedule. -/
  sched : FixedSchedule Q T
  /-- Classical outcome type of each gate instrument. -/
  Out : Type
  [fintypeOut : Fintype Out]
  /-- Index type of the measure-and-prepare branches on cut wires. -/
  EBIdx : Type
  [fintypeEB : Fintype EBIdx]
  /-- Initial state of every qubit other than `sched.inputQubit`. -/
  initState : Q → M2
  hinit : ∀ q, q ≠ sched.inputQubit → IsState (initState q)
  /-- Remainder channel `M_e` on wire segment `(t, q)`. -/
  remNoise : Fin T → Q → KrausFamily (Fin 2) (Fin 2)
  hremTP : ∀ t q, (remNoise t q).IsTP
  /-- Measure-and-prepare POVM `F_{e, j}` and prepared states `σ_{e, j}` on wire `(t, q)`. -/
  ebF : Fin T → Q → EBIdx → M2
  ebSigma : Fin T → Q → EBIdx → M2
  hebF_psd : ∀ t q j, (ebF t q j).PosSemidef
  hebF_sum : ∀ t q, ∑ j, ebF t q j = 1
  hebSigma_state : ∀ t q j, IsState (ebSigma t q j)
  /-- Open probability `a_e ∈ [0, 1]` on wire segment `e = (t, q)`. -/
  openProb : Fin T × Q → ℝ
  hopen0 : ∀ e, 0 ≤ openProb e
  hopen1 : ∀ e, openProb e ≤ 1
  /-- Quantum instrument at location `(t, g)` given all earlier measurement outcomes `hist`. -/
  gateInst : (t : Fin (T + 1)) → List Out → (g : Fin (sched.numGates t)) → Out →
    KrausFamily ({q // q ∈ univ.filter fun q => sched.gate t q = g} → Fin 2)
      ({q // q ∈ univ.filter fun q => sched.gate t q = g} → Fin 2)
  hgateTP : ∀ t hist g, ∑ y : Out, (gateInst t hist g y).effect = 1
  /-- Classically-controlled decoder at time `T` given the full classical measurement record. -/
  decoder : List Out → KrausFamily (Q → Fin 2) (Fin 2)
  hdecTP : ∀ hist, (decoder hist).IsTP

attribute [instance] FixedScheduleCircuit.fintypeOut FixedScheduleCircuit.fintypeEB

namespace FixedScheduleCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : ℕ} (C : FixedScheduleCircuit Q T)

/-- Qubit subset touched by location `(t, g)`. -/
def gateSupport (t : Fin (T + 1)) (g : Fin (C.sched.numGates t)) : Finset Q :=
  univ.filter fun q => C.sched.gate t q = g

/-- Embed input state `ρ : M2` onto `sched.inputQubit` and fresh states onto all other qubits. -/
def initEmbed : M2 →ₗ[ℂ] QMat Q where
  toFun ρ := Matrix.of fun x y =>
    ρ (x C.sched.inputQubit) (y C.sched.inputQubit) *
      ∏ q ∈ univ.erase C.sched.inputQubit, C.initState q (x q) (y q)
  map_add' ρ₁ ρ₂ := by ext x y; simp [add_mul]
  map_smul' c ρ := by ext x y; simp [mul_assoc]

theorem trace_initEmbed (ρ : M2) : (C.initEmbed ρ).trace = ρ.trace := by
  let q₀ := C.sched.inputQubit
  let e : (Q → Fin 2) ≃ Fin 2 × ({q // q ∈ univ.erase q₀} → Fin 2) :=
    { toFun := fun x => (x q₀, fun q => x q.val)
      invFun := fun p q => if h : q = q₀ then p.1 else p.2 ⟨q, mem_erase.mpr ⟨h, mem_univ q⟩⟩
      left_inv := fun x => by funext q; by_cases h : q = q₀ <;> simp [h]
      right_inv := fun ⟨a, y⟩ => Prod.ext
        (by simp)
        (by funext ⟨q, hq⟩; simp [ne_of_mem_erase hq]) }
  simp only [initEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 2,
      ∑ y : {q // q ∈ univ.erase q₀} → Fin 2,
        ρ (e.symm (a, y) q₀) (e.symm (a, y) q₀) *
          ∏ q ∈ univ.erase q₀, C.initState q (e.symm (a, y) q) (e.symm (a, y) q) =
      ρ a a := fun a => by
    have hq₀ : ∀ y, e.symm (a, y) q₀ = a := fun _ => by simp [e]
    simp_rw [hq₀, ← Finset.mul_sum]
    have hprod :
        ∑ y : {q // q ∈ univ.erase q₀} → Fin 2,
          ∏ q ∈ univ.erase q₀, C.initState q (e.symm (a, y) q) (e.symm (a, y) q) = 1 := by
      have hrewrite : ∀ y : {q // q ∈ univ.erase q₀} → Fin 2,
          ∏ q ∈ univ.erase q₀, C.initState q (e.symm (a, y) q) (e.symm (a, y) q) =
            ∏ q : {q // q ∈ univ.erase q₀}, C.initState q.val (y q) (y q) := fun y => by
        rw [← Finset.prod_coe_sort (univ.erase q₀)]
        refine prod_congr rfl fun q _ => ?_
        have hne : q.val ≠ q₀ := ne_of_mem_erase q.property
        simp [e, hne]
      rw [Finset.sum_congr rfl fun y _ => hrewrite y]
      have hps :
          (∑ y : {q // q ∈ univ.erase q₀} → Fin 2,
            ∏ q : {q // q ∈ univ.erase q₀}, C.initState q.val (y q) (y q)) =
          ∏ q : {q // q ∈ univ.erase q₀}, ∑ b : Fin 2, C.initState q.val b b := by
        convert (Fintype.prod_sum (fun (q : {q // q ∈ univ.erase q₀}) (b : Fin 2) =>
          C.initState q.val b b)).symm
      rw [hps]
      refine Finset.prod_eq_one fun q _ => ?_
      exact (C.hinit q.val (ne_of_mem_erase q.property)).2
    rw [hprod, mul_one]
  rw [Finset.sum_congr rfl fun a _ => h1 a]

/-- Apply gates `0, 1, ..., m - 1` at time `t` for outcome tuple `y : Fin m → C.Out`. -/
noncomputable def applyGatesPrefix (t : Fin (T + 1)) (hist : List C.Out) :
    (m : ℕ) → m ≤ C.sched.numGates t → (Fin m → C.Out) → (QMat Q →ₗ[ℂ] QMat Q)
  | 0, _, _ => LinearMap.id
  | m + 1, hm, y =>
      (gateMapQ (C.gateSupport t ⟨m, hm⟩)
        (C.gateInst t hist ⟨m, hm⟩ (y (Fin.last m)))).comp
        (applyGatesPrefix t hist m (Nat.le_of_succ_le hm) (Fin.init y))

/-- Full gate layer at time `t` for outcome tuple `y : Fin (numGates t) → Out`. -/
noncomputable def gateLayerMap (t : Fin (T + 1)) (hist : List C.Out)
    (y : Fin (C.sched.numGates t) → C.Out) : QMat Q →ₗ[ℂ] QMat Q :=
  C.applyGatesPrefix t hist (C.sched.numGates t) le_rfl y

/-- Summing a single gate instrument over all outcomes `o : Out` preserves trace. -/
theorem trace_sum_gateInst (t : Fin (T + 1)) (hist : List C.Out)
    (g : Fin (C.sched.numGates t)) (ρ : QMat Q) :
    (∑ o : C.Out, gateMapQ (C.gateSupport t g) (C.gateInst t hist g o) ρ).trace = ρ.trace := by
  let S := C.gateSupport t g
  let idx := Σ o : C.Out, (C.gateInst t hist g o).Index
  have hTP : ∑ p : idx, ((C.gateInst t hist g p.1).op p.2)ᴴ *
      (C.gateInst t hist g p.1).op p.2 = 1 := by
    rw [Fintype.sum_sigma]
    exact C.hgateTP t hist g
  have hLiftTP := sum_liftQ_conjTranspose_mul S
    (fun p : idx => (C.gateInst t hist g p.1).op p.2) hTP
  calc (∑ o : C.Out, gateMapQ S (C.gateInst t hist g o) ρ).trace
      = ∑ o : C.Out, ∑ k : (C.gateInst t hist g o).Index,
          (liftQ S ((C.gateInst t hist g o).op k) * ρ *
            (liftQ S ((C.gateInst t hist g o).op k))ᴴ).trace := by
        rw [trace_sum]
        refine sum_congr rfl fun o _ => ?_
        change (∑ k : (C.gateInst t hist g o).Index,
          liftQ S ((C.gateInst t hist g o).op k) * ρ *
            (liftQ S ((C.gateInst t hist g o).op k))ᴴ).trace = _
        rw [trace_sum]
    _ = ∑ p : idx,
          (((liftQ S ((C.gateInst t hist g p.1).op p.2))ᴴ *
            liftQ S ((C.gateInst t hist g p.1).op p.2)) * ρ).trace := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun o _ => sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ p : idx, (liftQ S ((C.gateInst t hist g p.1).op p.2))ᴴ *
          liftQ S ((C.gateInst t hist g p.1).op p.2)) * ρ).trace := by
        rw [Matrix.sum_mul, trace_sum]
    _ = ρ.trace := by rw [hLiftTP, Matrix.one_mul]

/-- Summing `applyGatesPrefix` over all outcome tuples preserves trace. -/
theorem trace_sum_applyGatesPrefix (t : Fin (T + 1)) (hist : List C.Out) :
    ∀ (m : ℕ) (hm : m ≤ C.sched.numGates t) (ρ : QMat Q),
      (∑ y : Fin m → C.Out, C.applyGatesPrefix t hist m hm y ρ).trace = ρ.trace
  | 0, _, ρ => by simp [applyGatesPrefix]
  | m + 1, hm, ρ => by
      let e : (Fin m → C.Out) × C.Out ≃ (Fin (m + 1) → C.Out) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun y => (Fin.init y, y (Fin.last m))
          left_inv := fun ⟨y', o⟩ => Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
          right_inv := fun y => Fin.snoc_init_self y }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, trace_sum]
      have hinner : ∀ y' : Fin m → C.Out,
          (∑ o : C.Out, C.applyGatesPrefix t hist (m + 1) hm (e (y', o)) ρ).trace =
            (C.applyGatesPrefix t hist m (Nat.le_of_succ_le hm) y' ρ).trace := fun y' => by
        have hstep : ∀ o : C.Out,
            C.applyGatesPrefix t hist (m + 1) hm (e (y', o)) ρ =
              gateMapQ (C.gateSupport t ⟨m, hm⟩) (C.gateInst t hist ⟨m, hm⟩ o)
                (C.applyGatesPrefix t hist m (Nat.le_of_succ_le hm) y' ρ) := fun o => by
          simp [applyGatesPrefix, e, Fin.init_snoc, Fin.snoc_last]
        simp_rw [hstep]
        exact C.trace_sum_gateInst t hist ⟨m, hm⟩ _
      rw [Finset.sum_congr rfl fun y' _ => hinner y']
      rw [← trace_sum]
      exact trace_sum_applyGatesPrefix t hist m (Nat.le_of_succ_le hm) ρ

theorem trace_sum_gateLayerMap (t : Fin (T + 1)) (hist : List C.Out) (ρ : QMat Q) :
    (∑ y : Fin (C.sched.numGates t) → C.Out, C.gateLayerMap t hist y ρ).trace = ρ.trace :=
  C.trace_sum_applyGatesPrefix t hist (C.sched.numGates t) le_rfl ρ

/-- Applying `applyGatesPrefix` preserves `IsSplitPSD A` when `A` is a union of gate supports
(in particular for `A = C.sched.activeSet Φ t` or `A = univ`). -/
theorem isSplitPSD_extR_applyGatesPrefix (t : Fin (T + 1)) (hist : List C.Out)
    {A : Finset Q} (hA : ∀ g : Fin (C.sched.numGates t),
      C.gateSupport t g ⊆ A ∨ Disjoint (C.gateSupport t g) A) :
    ∀ (m : ℕ) (hm : m ≤ C.sched.numGates t) (y : Fin m → C.Out) {ρ : RegMat Q},
      IsSplitPSD A ρ → IsSplitPSD A (extR (C.applyGatesPrefix t hist m hm y) ρ)
  | 0, _, _, ρ, hρ => by
      have hid : extR (LinearMap.id : QMat Q →ₗ[ℂ] QMat Q) ρ = ρ := by
        ext ⟨r, x⟩ ⟨r', x'⟩; rfl
      simpa [applyGatesPrefix, hid] using hρ
  | m + 1, hm, y, ρ, hρ => by
      simp only [applyGatesPrefix, extR_comp]
      exact isSplitPSD_extR_gateMapQ _ (hA ⟨m, hm⟩)
        (isSplitPSD_extR_applyGatesPrefix t hist hA m (Nat.le_of_succ_le hm) (Fin.init y) hρ)

theorem gateSupport_subset_or_disjoint_activeSet (Φ : Finset (Fin T × Q))
    (t : Fin (T + 1)) (g : Fin (C.sched.numGates t)) :
    C.gateSupport t g ⊆ C.sched.activeSet Φ t ∨
      Disjoint (C.gateSupport t g) (C.sched.activeSet Φ t) := by
  by_cases h : C.sched.InCluster Φ ⟨t, g⟩
  · left
    intro q hq
    rw [FixedSchedule.mem_activeSet]
    have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
    rwa [hg]
  · right
    rw [Finset.disjoint_left]
    intro q hq hact
    rw [FixedSchedule.mem_activeSet] at hact
    have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
    exact h (hg ▸ hact)

/-! #### Wire noise layers and coin expansion -/

/-- Full noisy channel on wire `(t, q)`: `a_e M_e + (1 - a_e) E_e`. -/
noncomputable def wireMap (t : Fin T) (q : Q) : QMat Q →ₗ[ℂ] QMat Q :=
  ((C.openProb (t, q) : ℝ) : ℂ) • kraus1MapQ q (C.remNoise t q) +
  ((1 - C.openProb (t, q) : ℝ) : ℂ) • eb1MapQ q (C.ebF t q) (C.ebSigma t q)

/-- Fixed-coin wire channel on wire `(t, q)` given open subset `S ⊆ Q` at step `t`. -/
noncomputable def wireMapGivenS (S : Finset Q) (t : Fin T) (q : Q) : QMat Q →ₗ[ℂ] QMat Q :=
  if q ∈ S then kraus1MapQ q (C.remNoise t q)
  else eb1MapQ q (C.ebF t q) (C.ebSigma t q)

/-- Fixed-coin wire channel on wire `(t, q)` given global open edge set `Φ`. -/
noncomputable def wireMapGiven (Φ : Finset (Fin T × Q)) (t : Fin T) (q : Q) :
    QMat Q →ₗ[ℂ] QMat Q :=
  if (t, q) ∈ Φ then kraus1MapQ q (C.remNoise t q)
  else eb1MapQ q (C.ebF t q) (C.ebSigma t q)

/-- Compose `wireMap t q` over a list `l : List Q` of qubits. -/
noncomputable def applyWireList (t : Fin T) : List Q → (QMat Q →ₗ[ℂ] QMat Q)
  | [] => LinearMap.id
  | q :: qs => (C.wireMap t q).comp (applyWireList t qs)

/-- Compose `wireMapGivenS S t q` over a list `l : List Q` of qubits. -/
noncomputable def applyWireListGivenS (S : Finset Q) (t : Fin T) : List Q → (QMat Q →ₗ[ℂ] QMat Q)
  | [] => LinearMap.id
  | q :: qs => (C.wireMapGivenS S t q).comp (applyWireListGivenS S t qs)

/-- Compose `wireMapGiven Φ t q` over a list `l : List Q` of qubits. -/
noncomputable def applyWireListGiven (Φ : Finset (Fin T × Q)) (t : Fin T) :
    List Q → (QMat Q →ₗ[ℂ] QMat Q)
  | [] => LinearMap.id
  | q :: qs => (C.wireMapGiven Φ t q).comp (applyWireListGiven Φ t qs)

/-- Canonical ordering of all qubits `Q` as a duplicate-free list. -/
noncomputable def allQubits (Q : Type) [Fintype Q] : List Q := (Finset.univ : Finset Q).toList

/-- Full noise layer at time `t : Fin T`. -/
noncomputable def noiseLayer (t : Fin T) : QMat Q →ₗ[ℂ] QMat Q :=
  C.applyWireList t (allQubits Q)

/-- Fixed-coin noise layer at time `t : Fin T` given global open edge set `Φ`. -/
noncomputable def noiseLayerGiven (Φ : Finset (Fin T × Q)) (t : Fin T) : QMat Q →ₗ[ℂ] QMat Q :=
  C.applyWireListGiven Φ t (allQubits Q)

theorem trace_applyWireListGiven (Φ : Finset (Fin T × Q)) (t : Fin T) :
    ∀ (l : List Q) (ρ : QMat Q), (C.applyWireListGiven Φ t l ρ).trace = ρ.trace
  | [], _ => rfl
  | q :: qs, ρ => by
      simp only [applyWireListGiven, LinearMap.comp_apply, wireMapGiven]
      split_ifs
      · rw [trace_kraus1MapQ (C.hremTP t q), trace_applyWireListGiven Φ t qs ρ]
      · rw [trace_eb1MapQ (C.hebF_sum t q) (fun j => (C.hebSigma_state t q j).2),
          trace_applyWireListGiven Φ t qs ρ]

theorem trace_noiseLayerGiven (Φ : Finset (Fin T × Q)) (t : Fin T) (ρ : QMat Q) :
    (C.noiseLayerGiven Φ t ρ).trace = ρ.trace :=
  C.trace_applyWireListGiven Φ t (allQubits Q) ρ

private theorem applyWireListGivenS_congr {S₁ S₂ : Finset Q} (t : Fin T) :
    ∀ (l : List Q), (∀ q ∈ l, q ∈ S₁ ↔ q ∈ S₂) →
      C.applyWireListGivenS S₁ t l = C.applyWireListGivenS S₂ t l
  | [], _ => rfl
  | q :: qs, h => by
      simp only [applyWireListGivenS]
      have hq : C.wireMapGivenS S₁ t q = C.wireMapGivenS S₂ t q := by
        simp [wireMapGivenS, h q List.mem_cons_self]
      rw [hq, applyWireListGivenS_congr t qs (fun x hx => h x (List.mem_cons_of_mem q hx))]

private theorem linComp_sum {α β γ ι : Type*} [AddCommMonoid α] [Module ℂ α]
    [AddCommMonoid β] [Module ℂ β] [AddCommMonoid γ] [Module ℂ γ]
    (s : Finset ι) (f : β →ₗ[ℂ] γ) (g : ι → α →ₗ[ℂ] β) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply, map_sum]

/-- Composition of a finite sum of linear maps distributes on the right. -/
theorem linSum_comp {α β γ ι : Type*} [AddCommMonoid α] [Module ℂ α]
    [AddCommMonoid β] [Module ℂ β] [AddCommMonoid γ] [Module ℂ γ]
    (s : Finset ι) (f : ι → β →ₗ[ℂ] γ) (g : α →ₗ[ℂ] β) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

/-- Expanding `applyWireList t l` over subsets `S ⊆ l.toFinset` produces the Bernoulli weights. -/
theorem applyWireList_eq_sum (t : Fin T) :
    ∀ (l : List Q), l.Nodup →
      C.applyWireList t l =
        ∑ S ∈ l.toFinset.powerset,
          (((∏ q ∈ S, C.openProb (t, q)) *
            ∏ q ∈ l.toFinset \ S, (1 - C.openProb (t, q)) : ℝ) : ℂ) •
          C.applyWireListGivenS S t l
  | [], _ => by simp [applyWireList, applyWireListGivenS]
  | q :: qs, hnd => by
      obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
      have hq_not_fs : q ∉ qs.toFinset := by simpa using hq_not
      rw [applyWireList, applyWireList_eq_sum t qs hnd', wireMap, linComp_sum]
      simp_rw [LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
      rw [Finset.sum_add_distrib]
      -- Split `(insert q qs.toFinset).powerset` by whether `q` belongs to the subset
      have hpow : (q :: qs).toFinset.powerset =
          qs.toFinset.powerset.image (insert q) ∪ qs.toFinset.powerset := by
        rw [List.toFinset_cons, Finset.powerset_insert, union_comm]
      have hdisj : Disjoint (qs.toFinset.powerset.image (insert q)) qs.toFinset.powerset := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        obtain ⟨R, _, rfl⟩ := mem_image.mp h1
        exact hq_not_fs ((mem_powerset.mp h2) (mem_insert_self q R))
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
      · congr 1
        · refine sum_congr rfl fun R hR => ?_
          have hqR : q ∉ R := fun h => hq_not_fs (mem_powerset.mp hR h)
          have hmap : C.applyWireListGivenS (insert q R) t (q :: qs) =
              (kraus1MapQ q (C.remNoise t q)).comp (C.applyWireListGivenS R t qs) := by
            rw [applyWireListGivenS, wireMapGivenS]
            simp only [mem_insert_self, ↓reduceIte]
            congr 1
            exact C.applyWireListGivenS_congr t qs fun x hx => by
              have hxq : x ≠ q := fun h => hq_not (h ▸ hx)
              simp [hxq]
          rw [hmap]
          congr 1
          have hsdiff : (q :: qs).toFinset \ insert q R = qs.toFinset \ R := by
            ext x
            simp only [List.toFinset_cons, mem_sdiff, mem_insert]
            by_cases hxq : x = q <;> simp [hxq, hq_not_fs]
          rw [hsdiff, Finset.prod_insert hqR]
          push_cast; ring
        · refine sum_congr rfl fun R hR => ?_
          have hqR : q ∉ R := fun h => hq_not_fs (mem_powerset.mp hR h)
          have hmap : C.applyWireListGivenS R t (q :: qs) =
              (eb1MapQ q (C.ebF t q) (C.ebSigma t q)).comp (C.applyWireListGivenS R t qs) := by
            rw [applyWireListGivenS, wireMapGivenS]
            simp only [hqR, ↓reduceIte]
          rw [hmap]
          congr 1
          have hsdiff : (q :: qs).toFinset \ R = insert q (qs.toFinset \ R) := by
            ext x
            simp only [List.toFinset_cons, mem_sdiff, mem_insert]
            by_cases hxq : x = q <;> simp [hxq, hqR]
          have hq_not_sd : q ∉ qs.toFinset \ R := fun h => hq_not_fs (mem_sdiff.mp h).1
          rw [hsdiff, Finset.prod_insert hq_not_sd]
          push_cast; ring
      · intro R₁ hR₁ R₂ hR₂ heq
        have hq₁ : q ∉ R₁ := fun h => hq_not_fs (mem_powerset.mp hR₁ h)
        have hq₂ : q ∉ R₂ := fun h => hq_not_fs (mem_powerset.mp hR₂ h)
        have h1 : (insert q R₁).erase q = R₁ := Finset.erase_insert hq₁
        have h2 : (insert q R₂).erase q = R₂ := Finset.erase_insert hq₂
        rw [← h1, ← h2, heq]

/-- Expanding `noiseLayer t` over subsets `S : Finset Q` of open wires at time `t`. -/
theorem noiseLayer_eq_sum (t : Fin T) :
    C.noiseLayer t =
      ∑ S : Finset Q,
        (faultWeight (fun q => C.openProb (t, q)) S : ℂ) •
          C.applyWireListGivenS S t (allQubits Q) := by
  have h := C.applyWireList_eq_sum t (allQubits Q) (Finset.nodup_toList _)
  have hfs : (allQubits Q).toFinset = univ := by simp [allQubits]
  rw [noiseLayer, h, hfs, Finset.powerset_univ]
  rfl

/-- **Bipartite transition across a fixed-coin wire list:** for any `A_t, A_{t+1}` that agree on
all open wires `(t, q) ∈ Φ` (`q ∈ l`), `extR (applyWireListGiven Φ t l)` maps any
`IsSplitPSD (midSet done)` state to a finite sum of `IsSplitPSD (midSet (done ∪ l))` states. -/
theorem extR_applyWireListGiven_isSumSplit (Φ : Finset (Fin T × Q)) (t : Fin T)
    (At At' : Finset Q) (hopen : ∀ q, (t, q) ∈ Φ → (q ∈ At ↔ q ∈ At')) :
    ∀ (l : List Q) (_hnd : l.Nodup) (done : Finset Q) (_hdisj : ∀ q ∈ l, q ∉ done)
      {ρ : RegMat Q}, IsSplitPSD ((At' ∩ done) ∪ (At \ done)) ρ →
      ∃ (β : Type) (_ : Fintype β) (M : β → RegMat Q),
        (∀ b, IsSplitPSD ((At' ∩ (done ∪ l.toFinset)) ∪ (At \ (done ∪ l.toFinset))) (M b)) ∧
        extR (C.applyWireListGiven Φ t l) ρ = ∑ b : β, M b
  | [], _, done, _, ρ, hρ => by
      refine ⟨Unit, inferInstance, fun _ => ρ, fun _ => by simpa using hρ, ?_⟩
      ext ⟨r, x⟩ ⟨r', x'⟩; simp [applyWireListGiven, extR_apply]
  | q :: qs, hnd, done, hdisj, ρ, hρ => by
      obtain ⟨hq_qs, hnd'⟩ := List.nodup_cons.mp hnd
      have hq_done : q ∉ done := hdisj q List.mem_cons_self
      have hdisj' : ∀ x ∈ qs, x ∉ done := fun x hx => hdisj x (List.mem_cons_of_mem q hx)
      obtain ⟨β₁, _, M₁, hM₁, hEq₁⟩ :=
        extR_applyWireListGiven_isSumSplit Φ t At At' hopen qs hnd' done hdisj' hρ
      let done' := done ∪ qs.toFinset
      have hq_done' : q ∉ done' := by
        simp only [done', mem_union, List.mem_toFinset, not_or]
        exact ⟨hq_done, hq_qs⟩
      have hdone_eq : done ∪ (q :: qs).toFinset = insert q done' := by
        ext x; simp [done']
      rw [hdone_eq]
      let Acur := (At' ∩ done') ∪ (At \ done')
      let Anext := (At' ∩ insert q done') ∪ (At \ insert q done')
      have hagree : ∀ i, i ≠ q → (i ∈ Acur ↔ i ∈ Anext) := fun i hi => by
        simp [Acur, Anext, hi]
      rw [applyWireListGiven, extR_comp, hEq₁, map_sum]
      by_cases hqΦ : (t, q) ∈ Φ
      · -- Open wire: `Anext = Acur`, and `kraus1MapQ` preserves `IsSplitPSD Acur`
        have hAeq : Anext = Acur := by
          ext i
          by_cases hi : i = q
          · subst hi
            simp only [Acur, Anext, mem_union, mem_inter, mem_insert_self, and_true, mem_sdiff,
              not_true_eq_false, and_false, or_false, hq_done', not_false_eq_true, false_or]
            exact (hopen i hqΦ).symm
          · exact (hagree i hi).symm
        refine ⟨β₁, inferInstance, fun b => extR (C.wireMapGiven Φ t q) (M₁ b), fun b => ?_, rfl⟩
        change IsSplitPSD Anext (extR (C.wireMapGiven Φ t q) (M₁ b))
        rw [hAeq, wireMapGiven]
        simp only [hqΦ, ↓reduceIte]
        exact isSplitPSD_extR_kraus1MapQ q (C.remNoise t q) (hM₁ b)
      · -- Cut wire: expand `eb1MapQ` over `j : C.EBIdx`, each branch transitions `Acur → Anext`
        refine ⟨β₁ × C.EBIdx, inferInstance,
          fun p => extR (mp1MapQ q (C.ebF t q p.2) (C.ebSigma t q p.2)) (M₁ p.1),
          fun p => isSplitPSD_extR_mp1MapQ hagree (C.hebF_psd t q p.2)
            (C.hebSigma_state t q p.2).1 (hM₁ p.1), ?_⟩
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ => ?_
        rw [wireMapGiven]
        simp only [hqΦ, ↓reduceIte]
        rw [eb1MapQ, extR_sum]

/-- Specialized to `allQubits`: `extR (noiseLayerGiven Φ t)` maps `IsSplitPSD At` to a finite
sum of `IsSplitPSD At'` states whenever `At` and `At'` agree on open wires `(t, q) ∈ Φ`. -/
theorem extR_noiseLayerGiven_isSumSplit (Φ : Finset (Fin T × Q)) (t : Fin T)
    (At At' : Finset Q) (hopen : ∀ q, (t, q) ∈ Φ → (q ∈ At ↔ q ∈ At'))
    {ρ : RegMat Q} (hρ : IsSplitPSD At ρ) :
    ∃ (β : Type) (_ : Fintype β) (M : β → RegMat Q),
      (∀ b, IsSplitPSD At' (M b)) ∧ extR (C.noiseLayerGiven Φ t) ρ = ∑ b : β, M b := by
  have hinit : (At' ∩ ∅) ∪ (At \ ∅) = At := by simp
  have hfin :
      (At' ∩ (∅ ∪ (allQubits Q).toFinset)) ∪ (At \ (∅ ∪ (allQubits Q).toFinset)) = At' := by
    have hu : (allQubits Q).toFinset = univ := by simp [allQubits]
    simp [hu]
  obtain ⟨β, _, M, hM, hEq⟩ :=
    C.extR_applyWireListGiven_isSumSplit Φ t At At' hopen (allQubits Q)
      (Finset.nodup_toList _) ∅ (fun _ _ => notMem_empty _) (hinit.symm ▸ hρ)
  exact ⟨β, inferInstance, M, fun b => hfin ▸ hM b, hEq⟩

/-! #### Full circuit evolution, coin decomposition, and Theorem `thm:coupling` -/

/-- Remaining evolution of the full noisy circuit from step `t` (`t.val + rem = T`) to time `T`,
given prior classical measurement history `hist`. -/
noncomputable def evolveFrom : (rem : ℕ) → (t : Fin (T + 1)) → t.val + rem = T →
    List C.Out → (QMat Q →ₗ[ℂ] M2)
  | 0, t, _, hist =>
      ∑ y : Fin (C.sched.numGates t) → C.Out,
        (C.decoder (hist ++ List.ofFn y)).map.comp (C.gateLayerMap t hist y)
  | rem + 1, t, ht, hist =>
      let t' : Fin T := ⟨t.val, by omega⟩
      ∑ y : Fin (C.sched.numGates t) → C.Out,
        ((evolveFrom rem t'.succ (by simp [t']; omega) (hist ++ List.ofFn y)).comp
          (C.noiseLayer t')).comp (C.gateLayerMap t hist y)

/-- Remaining evolution of the circuit with open wire set fixed to `Φ : Finset (Fin T × Q)`. -/
noncomputable def evolveFromGiven (Φ : Finset (Fin T × Q)) :
    (rem : ℕ) → (t : Fin (T + 1)) → t.val + rem = T → List C.Out → (QMat Q →ₗ[ℂ] M2)
  | 0, t, _, hist =>
      ∑ y : Fin (C.sched.numGates t) → C.Out,
        (C.decoder (hist ++ List.ofFn y)).map.comp (C.gateLayerMap t hist y)
  | rem + 1, t, ht, hist =>
      let t' : Fin T := ⟨t.val, by omega⟩
      ∑ y : Fin (C.sched.numGates t) → C.Out,
        ((evolveFromGiven Φ rem t'.succ (by simp [t']; omega) (hist ++ List.ofFn y)).comp
          (C.noiseLayerGiven Φ t')).comp (C.gateLayerMap t hist y)

/-- The storage channel `Λ_T : M2 →ₗ[ℂ] M2` of the fixed-schedule circuit. -/
noncomputable def storageChannelLin : M2 →ₗ[ℂ] M2 :=
  (C.evolveFrom T 0 (by simp) []).comp C.initEmbed

/-- The storage channel `Λ_T` as a function `M2 → M2`. -/
noncomputable def storageChannel (ρ : M2) : M2 := C.storageChannelLin ρ

/-- The conditional storage channel `Λ_T^Φ : M2 →ₗ[ℂ] M2` for fixed open edges `Φ`. -/
noncomputable def storageChannelGivenLin (Φ : Finset (Fin T × Q)) : M2 →ₗ[ℂ] M2 :=
  (C.evolveFromGiven Φ T 0 (by simp) []).comp C.initEmbed

/-- The conditional storage channel `Λ_T^Φ` as a function `M2 → M2`. -/
noncomputable def storageChannelGiven (Φ : Finset (Fin T × Q)) (ρ : M2) : M2 :=
  C.storageChannelGivenLin Φ ρ

/-- `evolveFromGiven Φ` depends only on edges of `Φ` at times `≥ t`. -/
private theorem evolveFromGiven_congr :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out)
      {Φ₁ Φ₂ : Finset (Fin T × Q)},
      (∀ (s : Fin T) (q : Q), t.val ≤ s.val → ((s, q) ∈ Φ₁ ↔ (s, q) ∈ Φ₂)) →
      C.evolveFromGiven Φ₁ rem t ht hist = C.evolveFromGiven Φ₂ rem t ht hist
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, t, ht, hist, Φ₁, Φ₂, h => by
      simp only [evolveFromGiven]
      refine sum_congr rfl fun y _ => ?_
      have hnl : C.noiseLayerGiven Φ₁ ⟨t.val, by omega⟩ =
          C.noiseLayerGiven Φ₂ ⟨t.val, by omega⟩ := by
        have hlist : ∀ l : List Q,
            C.applyWireListGiven Φ₁ ⟨t.val, by omega⟩ l =
              C.applyWireListGiven Φ₂ ⟨t.val, by omega⟩ l := fun l => by
          induction l with
          | nil => rfl
          | cons q qs ih =>
              simp only [applyWireListGiven, ih]
              congr 1
              simp [wireMapGiven, h ⟨t.val, by omega⟩ q le_rfl]
        exact hlist (allQubits Q)
      rw [hnl, evolveFromGiven_congr rem (Fin.succ ⟨t.val, by omega⟩) (by simp; omega)
        (hist ++ List.ofFn y) (fun s q hs => h s q (by simp at hs; omega))]

/-- Helper: `applyWireListGivenS S t l` equals `applyWireListGiven Φ t l` when `S` is the
time-`t` slice of `Φ`. -/
private theorem applyWireListGivenS_eq_given (Φ : Finset (Fin T × Q)) (t : Fin T) (S : Finset Q)
    (hS : ∀ q, q ∈ S ↔ (t, q) ∈ Φ) :
    ∀ l : List Q, C.applyWireListGivenS S t l = C.applyWireListGiven Φ t l
  | [] => rfl
  | q :: qs => by
      simp only [applyWireListGivenS, applyWireListGiven,
        applyWireListGivenS_eq_given Φ t S hS qs]
      congr 1
      simp [wireMapGivenS, wireMapGiven, hS q]

/-- Embed the single time slice `{t'} × Q` into `{s ≥ t'} × Q`. -/
private def headEmb (Q : Type) {T : ℕ} (t' : Fin T) :
    Q ↪ ({s : Fin T // t'.val ≤ s.val} × Q) where
  toFun q := (⟨t', le_rfl⟩, q)
  inj' _ _ h := (Prod.mk.inj h).2

private theorem headEmb_apply (Q : Type) {T : ℕ} (t' : Fin T) (q : Q) :
    headEmb Q t' q = (⟨t', le_rfl⟩, q) := rfl

/-- Embed `{s ≥ t' + 1} × Q` into `{s ≥ t'} × Q`. -/
private def tailEmb (Q : Type) {T : ℕ} (t' : Fin T) :
    ({s : Fin T // t'.succ.val ≤ s.val} × Q) ↪ ({s : Fin T // t'.val ≤ s.val} × Q) where
  toFun x := (⟨x.1.val, by have := x.1.property; simp at this; omega⟩, x.2)
  inj' a b h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext (Subtype.mk.inj h1)) h2

private theorem tailEmb_apply (Q : Type) {T : ℕ} (t' : Fin T)
    (x : {s : Fin T // t'.succ.val ≤ s.val} × Q) :
    tailEmb Q t' x = (⟨x.1.val, by have := x.1.property; simp at this; omega⟩, x.2) := rfl

/-- Split `{s ≥ t} × Q` into the single time slice `{t} × Q` and `{s ≥ t + 1} × Q`. -/
private def tailSplitEquiv (Q : Type) [Fintype Q] [DecidableEq Q] {T : ℕ} (t' : Fin T) :
    Finset Q × Finset ({s : Fin T // t'.succ.val ≤ s.val} × Q) ≃
      Finset ({s : Fin T // t'.val ≤ s.val} × Q) where
  toFun p := p.1.map (headEmb Q t') ∪ p.2.map (tailEmb Q t')
  invFun Ψ :=
    (univ.filter fun q : Q => headEmb Q t' q ∈ Ψ,
     univ.filter fun x : {s : Fin T // t'.succ.val ≤ s.val} × Q => tailEmb Q t' x ∈ Ψ)
  left_inv := fun ⟨S, Ψ'⟩ => Prod.ext
    (by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, headEmb_apply, tailEmb_apply,
        Prod.mk.injEq, Subtype.mk.injEq]
      constructor
      · rintro (⟨q', hq', _, rfl⟩ | ⟨x, _, hx, _⟩)
        · exact hq'
        · exfalso; have := x.1.property; simp [hx] at this
      · intro hq; exact Or.inl ⟨q, hq, rfl⟩)
    (by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, headEmb_apply, tailEmb_apply,
        Prod.mk.injEq, Subtype.mk.injEq]
      constructor
      · rintro (⟨q', _, hx, _⟩ | ⟨x', hx', h1, h2⟩)
        · exfalso; have := x.1.property; simp [← hx] at this
        · have hxx : x' = x := Prod.ext (Subtype.ext h1) h2
          rwa [← hxx]
      · intro hx; exact Or.inr ⟨x, hx, rfl, rfl⟩)
  right_inv := fun Ψ => by
    ext ⟨⟨s, hs⟩, q⟩
    simp only [mem_union, mem_map, headEmb_apply, tailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro (⟨q', hq', rfl, rfl⟩ | ⟨⟨⟨s', hs'⟩, q'⟩, hx, rfl, rfl⟩)
      · exact (mem_filter.mp hq').2
      · exact (mem_filter.mp hx).2
    · intro hmem
      by_cases hst : s = t'
      · subst hst; exact Or.inl ⟨q, mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl, rfl⟩
      · have hs' : t'.succ.val ≤ s.val := by
          have hne : s.val ≠ t'.val := fun h => hst (Fin.ext h)
          simp; omega
        exact Or.inr ⟨(⟨s, hs'⟩, q), mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl, rfl⟩

/-- `faultWeight` factorizes across `tailSplitEquiv`. -/
private theorem faultWeight_tailSplitEquiv (t' : Fin T) (S : Finset Q)
    (Ψ' : Finset ({s : Fin T // t'.succ.val ≤ s.val} × Q)) :
    faultWeight
      (fun p : {s : Fin T // t'.val ≤ s.val} × Q => C.openProb (p.1.val, p.2))
      (tailSplitEquiv Q t' (S, Ψ')) =
    faultWeight (fun q => C.openProb (t', q)) S *
      faultWeight
        (fun p : {s : Fin T // t'.succ.val ≤ s.val} × Q => C.openProb (p.1.val, p.2)) Ψ' := by
  let A := S.map (headEmb Q t')
  let B := Ψ'.map (tailEmb Q t')
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨⟨s, hs⟩, q⟩ h1 h2
    simp only [A, B, mem_map, headEmb_apply, tailEmb_apply, Prod.mk.injEq,
      Subtype.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1
    obtain ⟨x, _, hx, _⟩ := h2
    have := x.1.property; simp [hx] at this
  have hprod1 :
      ∏ p ∈ tailSplitEquiv Q t' (S, Ψ'), C.openProb (p.1.val, p.2) =
        (∏ q ∈ S, C.openProb (t', q)) * ∏ p ∈ Ψ', C.openProb (p.1.val, p.2) := by
    change ∏ p ∈ A ∪ B, C.openProb (p.1.val, p.2) = _
    rw [Finset.prod_union hdisjAB, Finset.prod_map, Finset.prod_map]
    rfl
  let A' := Sᶜ.map (headEmb Q t')
  let B' := Ψ'ᶜ.map (tailEmb Q t')
  have hdisjA'B' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro ⟨⟨s, hs⟩, q⟩ h1 h2
    simp only [A', B', mem_map, headEmb_apply, tailEmb_apply, Prod.mk.injEq,
      Subtype.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1
    obtain ⟨x, _, hx, _⟩ := h2
    have := x.1.property; simp [hx] at this
  have hcomp : (tailSplitEquiv Q t' (S, Ψ'))ᶜ = A' ∪ B' := by
    ext ⟨⟨s, hs⟩, q⟩
    simp only [mem_compl, tailSplitEquiv, Equiv.coe_fn_mk, mem_union, mem_map,
      headEmb_apply, tailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq, A', B']
    by_cases hst : s = t'
    · subst hst
      constructor
      · intro hnot
        left; refine ⟨q, fun hq => hnot (Or.inl ⟨q, hq, rfl, rfl⟩), rfl, rfl⟩
      · rintro (⟨q', hq', _, rfl⟩ | ⟨x, _, hx, _⟩)
        · rintro (⟨q'', hq'', _, rfl⟩ | ⟨x, _, hx, _⟩)
          · exact hq' hq''
          · have := x.1.property; simp [hx] at this
        · have := x.1.property; simp [hx] at this
    · have hs' : t'.succ.val ≤ s.val := by
        have hne : s.val ≠ t'.val := fun h => hst (Fin.ext h)
        simp; omega
      constructor
      · intro hnot
        right
        refine ⟨(⟨s, hs'⟩, q), fun hx => hnot (Or.inr ⟨(⟨s, hs'⟩, q), hx, rfl, rfl⟩),
          rfl, rfl⟩
      · rintro (⟨q', _, hx, _⟩ | ⟨x', hx', h1, h2⟩)
        · exact absurd hx.symm hst
        · rintro (⟨q'', _, hx, _⟩ | ⟨x'', hx'', h1', h2'⟩)
          · exact absurd hx.symm hst
          · have heq : x' = x'' := Prod.ext (Subtype.ext (h1.trans h1'.symm))
              (h2.trans h2'.symm)
            exact hx' (heq ▸ hx'')
  have hprod2 :
      ∏ p ∈ (tailSplitEquiv Q t' (S, Ψ'))ᶜ, (1 - C.openProb (p.1.val, p.2)) =
        (∏ q ∈ Sᶜ, (1 - C.openProb (t', q))) *
          ∏ p ∈ Ψ'ᶜ, (1 - C.openProb (p.1.val, p.2)) := by
    rw [hcomp, Finset.prod_union hdisjA'B', Finset.prod_map, Finset.prod_map]
    rfl
  simp only [faultWeight]
  rw [hprod1, hprod2]
  ring

/-- Expansion of `evolveFrom` over open edge sets on times `≥ t`. -/
theorem evolveFrom_eq_sum :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out),
      C.evolveFrom rem t ht hist =
        ∑ Ψ : Finset ({s : Fin T // t.val ≤ s.val} × Q),
          (faultWeight (fun p : {s : Fin T // t.val ≤ s.val} × Q =>
            C.openProb (p.1.val, p.2)) Ψ : ℂ) •
            C.evolveFromGiven
              (Ψ.map ⟨fun p => (p.1.val, p.2), fun a b h => by
                rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact Prod.ext (Subtype.ext h1) h2⟩)
              rem t ht hist
  | 0, t, ht, hist => by
      have : IsEmpty ({s : Fin T // t.val ≤ s.val} × Q) :=
        ⟨fun p => by have := p.1.val.isLt; have := p.1.property; omega⟩
      have hc : (∅ : Finset ({s : Fin T // t.val ≤ s.val} × Q))ᶜ = ∅ :=
        Finset.eq_empty_of_isEmpty _
      have huniv :
          (Finset.univ : Finset (Finset ({s : Fin T // t.val ≤ s.val} × Q))) = {∅} :=
        Finset.ext fun Ψ => by
          simp only [mem_univ, mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty Ψ
      have hfw0 : faultWeight (fun p : {s : Fin T // t.val ≤ s.val} × Q =>
          C.openProb (p.1.val, p.2)) ∅ = 1 := by
        simp [faultWeight, hc]
      rw [huniv, Finset.sum_singleton, hfw0, Complex.ofReal_one, one_smul]
      rw [evolveFrom, evolveFromGiven]
  | rem + 1, t, ht, hist => by
      let t' : Fin T := ⟨t.val, by omega⟩
      have htNext : t'.succ.val + rem = T := by simp [t']; omega
      let emb : ({s : Fin T // t.val ≤ s.val} × Q) ↪ (Fin T × Q) :=
        ⟨fun p => (p.1.val, p.2), fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) h2⟩
      let embNext : ({s : Fin T // t'.succ.val ≤ s.val} × Q) ↪ (Fin T × Q) :=
        ⟨fun p => (p.1.val, p.2), fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) h2⟩
      have hemb : ∀ p, emb p = (p.1.val, p.2) := fun _ => rfl
      have hembN : ∀ p, embNext p = (p.1.val, p.2) := fun _ => rfl
      let eSplit : Finset Q × Finset ({s : Fin T // t'.succ.val ≤ s.val} × Q) ≃
          Finset ({s : Fin T // t.val ≤ s.val} × Q) := tailSplitEquiv Q t'
      rw [evolveFrom]
      have hterm : ∀ y : Fin (C.sched.numGates t) → C.Out,
          ((C.evolveFrom rem t'.succ htNext (hist ++ List.ofFn y)).comp (C.noiseLayer t')).comp
            (C.gateLayerMap t hist y) =
          ∑ Ψ : Finset ({s : Fin T // t.val ≤ s.val} × Q),
            (faultWeight (fun p : {s : Fin T // t.val ≤ s.val} × Q =>
              C.openProb (p.1.val, p.2)) Ψ : ℂ) •
              ((C.evolveFromGiven (Ψ.map emb) rem t'.succ htNext (hist ++ List.ofFn y)).comp
                (C.noiseLayerGiven (Ψ.map emb) t')).comp (C.gateLayerMap t hist y) := fun y => by
        rw [evolveFrom_eq_sum rem t'.succ htNext (hist ++ List.ofFn y), C.noiseLayer_eq_sum t',
          linSum_comp, linSum_comp]
        rw [Finset.sum_congr (s₁ := univ) rfl fun Ψ' _ => by
          rw [LinearMap.smul_comp, LinearMap.smul_comp, linComp_sum, linSum_comp, Finset.smul_sum]]
        conv_rhs => rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type, Finset.sum_comm]
        refine sum_congr rfl fun Ψ' _ => sum_congr rfl fun S _ => ?_
        have h1 :
            (faultWeight (fun p : {s : Fin T // t'.succ.val ≤ s.val} × Q =>
              C.openProb (p.1.val, p.2)) Ψ' : ℂ) *
            (faultWeight (fun q => C.openProb (t', q)) S : ℂ) =
            (faultWeight (fun p : {s : Fin T // t.val ≤ s.val} × Q =>
              C.openProb (p.1.val, p.2)) (eSplit (S, Ψ')) : ℂ) := by
          have hfw := C.faultWeight_tailSplitEquiv t' S Ψ'
          change _ = (faultWeight _ (tailSplitEquiv Q t' (S, Ψ')) : ℂ)
          rw [hfw]; push_cast; ring
        have hnl : C.applyWireListGivenS S t' (allQubits Q) =
            C.noiseLayerGiven ((eSplit (S, Ψ')).map emb) t' := by
          refine C.applyWireListGivenS_eq_given _ t' S (fun q => ?_) (allQubits Q)
          simp only [eSplit, tailSplitEquiv, Equiv.coe_fn_mk, mem_map, hemb, mem_union,
            Prod.mk.injEq]
          constructor
          · intro hq
            exact ⟨(⟨t', le_rfl⟩, q), Or.inl ⟨q, hq, rfl⟩, rfl, rfl⟩
          · rintro ⟨⟨⟨s, hs⟩, q'⟩, h1 | h2, hs_eq, rfl⟩
            · simp only [headEmb_apply, Prod.mk.injEq, Subtype.mk.injEq] at h1
              obtain ⟨q'', hq'', _, rfl⟩ := h1; exact hq''
            · simp only [tailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq] at h2
              obtain ⟨x, _, hx, _⟩ := h2
              have hle := x.1.property
              simp only [hx] at hle
              rw [show s = t' from hs_eq] at hle
              simp at hle
        have hev : C.evolveFromGiven (Ψ'.map embNext) rem t'.succ htNext (hist ++ List.ofFn y) =
            C.evolveFromGiven ((eSplit (S, Ψ')).map emb) rem t'.succ htNext
              (hist ++ List.ofFn y) := by
          refine C.evolveFromGiven_congr rem t'.succ htNext (hist ++ List.ofFn y) fun s q hs => ?_
          simp only [eSplit, tailSplitEquiv, Equiv.coe_fn_mk, mem_map, hemb, hembN, mem_union,
            Prod.mk.injEq]
          constructor
          · rintro ⟨x, hx, rfl, rfl⟩
            exact ⟨tailEmb Q t' x, Or.inr ⟨x, hx, rfl⟩, rfl, rfl⟩
          · rintro ⟨⟨⟨s', hs'⟩, q'⟩, h1 | h2, hs_eq, rfl⟩
            · simp only [headEmb_apply, Prod.mk.injEq, Subtype.mk.injEq] at h1
              obtain ⟨_, _, hst', _⟩ := h1
              subst hs_eq; subst hst'; simp at hs
            · simp only [tailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq] at h2
              obtain ⟨x, hx, hxs, rfl⟩ := h2
              exact ⟨x, hx, hxs.trans hs_eq, rfl⟩
        rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, h1, hnl, hev]
      rw [Finset.sum_congr (s₁ := univ) rfl fun y _ => hterm y]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun Ψ _ => ?_
      rw [evolveFromGiven, Finset.smul_sum]

/-- **Coin decomposition of the storage channel:** the physical noisy storage channel `Λ_T` is
the exact Bernoulli average `∑ Φ, faultWeight openProb Φ • Λ_T^Φ` over open wire sets `Φ`. -/
theorem storageChannelLin_eq_sum_faultWeight :
    C.storageChannelLin =
      ∑ Φ : Finset (Fin T × Q),
        (faultWeight C.openProb Φ : ℂ) • C.storageChannelGivenLin Φ := by
  let e0 : ({s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q) ≃ (Fin T × Q) :=
    { toFun := fun p => (p.1.val, p.2)
      invFun := fun p => (⟨p.1, Nat.zero_le _⟩, p.2)
      left_inv := fun ⟨⟨s, _⟩, q⟩ => rfl
      right_inv := fun ⟨s, q⟩ => rfl }
  let eFin : Finset ({s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q) ≃ Finset (Fin T × Q) :=
    { toFun := fun Ψ => Ψ.map e0.toEmbedding
      invFun := fun Φ => Φ.map e0.symm.toEmbedding
      left_inv := fun Ψ => by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          rw [e0.symm_apply_apply] at hy
          exact hy ▸ hz
        · intro hx
          exact ⟨e0 x, ⟨x, hx, rfl⟩, e0.symm_apply_apply x⟩
      right_inv := fun Φ => by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          rw [e0.apply_symm_apply] at hy
          exact hy ▸ hz
        · intro hx
          exact ⟨e0.symm x, ⟨x, hx, rfl⟩, e0.apply_symm_apply x⟩ }
  rw [storageChannelLin, C.evolveFrom_eq_sum T 0 (by simp) [], linSum_comp,
    ← Equiv.sum_comp eFin]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [LinearMap.smul_comp, storageChannelGivenLin]
  congr 1
  have hfw :
      faultWeight (fun p : {s : Fin T // (0 : Fin (T + 1)).val ≤ s.val} × Q =>
        C.openProb (p.1.val, p.2)) Ψ =
      faultWeight C.openProb (eFin Ψ) := by
    simp only [faultWeight, eFin, Equiv.coe_fn_mk, Finset.prod_map]
    congr 1
    have hcomp : (Ψ.map e0.toEmbedding)ᶜ = Ψᶜ.map e0.toEmbedding := by
      ext p
      simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hp
        exact ⟨e0.symm p, fun hmem => hp ⟨e0.symm p, hmem, e0.apply_symm_apply p⟩,
          e0.apply_symm_apply p⟩
      · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        exact hx (e0.injective hyx ▸ hy)
    rw [hcomp, Finset.prod_map]
    rfl
  rw [hfw]

theorem storageChannel_eq_sum_faultWeight (ρ : M2) :
    C.storageChannel ρ =
      ∑ Φ : Finset (Fin T × Q),
        (faultWeight C.openProb Φ : ℂ) • C.storageChannelGiven Φ ρ := by
  have h := LinearMap.congr_fun C.storageChannelLin_eq_sum_faultWeight ρ
  simpa [storageChannel, storageChannelGiven, LinearMap.sum_apply] using h

/-- Trace preservation of `evolveFromGiven Φ`. -/
theorem trace_evolveFromGiven (Φ : Finset (Fin T × Q)) :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out) (ρ : QMat Q),
      (C.evolveFromGiven Φ rem t ht hist ρ).trace = ρ.trace
  | 0, t, _, hist, ρ => by
      simp only [evolveFromGiven, LinearMap.sum_apply, LinearMap.comp_apply, trace_sum]
      have hdec : ∀ y : Fin (C.sched.numGates t) → C.Out,
          ((C.decoder (hist ++ List.ofFn y)).map (C.gateLayerMap t hist y ρ)).trace =
            (C.gateLayerMap t hist y ρ).trace := fun y =>
        KrausFamily.trace_map (C.hdecTP _) _
      rw [Finset.sum_congr (s₁ := univ) rfl fun y _ => hdec y]
      rw [← trace_sum, C.trace_sum_gateLayerMap]
  | rem + 1, t, ht, hist, ρ => by
      simp only [evolveFromGiven, LinearMap.sum_apply, LinearMap.comp_apply, trace_sum]
      let t' : Fin T := ⟨t.val, by omega⟩
      have h1 : ∀ y : Fin (C.sched.numGates t) → C.Out,
          (C.evolveFromGiven Φ rem t'.succ (by simp [t']; omega) (hist ++ List.ofFn y)
            (C.noiseLayerGiven Φ t' (C.gateLayerMap t hist y ρ))).trace =
            (C.gateLayerMap t hist y ρ).trace := fun y => by
        rw [trace_evolveFromGiven Φ rem t'.succ (by simp [t']; omega),
          C.trace_noiseLayerGiven Φ t']
      rw [Finset.sum_congr (s₁ := univ) rfl fun y _ => h1 y]
      rw [← trace_sum, C.trace_sum_gateLayerMap]

/-- Every conditional storage channel `Λ_T^Φ` is trace-preserving. -/
theorem trace_storageChannelGiven (Φ : Finset (Fin T × Q)) (ρ : M2) :
    (C.storageChannelGiven Φ ρ).trace = ρ.trace := by
  simp only [storageChannelGiven, storageChannelGivenLin, LinearMap.comp_apply]
  rw [C.trace_evolveFromGiven, C.trace_initEmbed]

/-- `choiM (L ∘ initEmbed)` equals `extR L (initBell)`. -/
private def initBellMat : RegMat Q :=
  Matrix.of fun p p' : Fin 2 × (Q → Fin 2) =>
    (if p.1 = p.2 C.sched.inputQubit ∧ p'.1 = p'.2 C.sched.inputQubit then (1 : ℂ) else 0) *
      ∏ q ∈ univ.erase C.sched.inputQubit, C.initState q (p.2 q) (p'.2 q)

private theorem choiM_comp_initEmbed (L : QMat Q →ₗ[ℂ] M2) :
    choiM (L.comp C.initEmbed) = extR L C.initBellMat := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [choiM_apply, extR_apply, LinearMap.comp_apply]
  exact congrArg (fun M => L M a b) (by
    ext x y
    simp only [initEmbed, LinearMap.coe_mk, AddHom.coe_mk, initBellMat, Matrix.of_apply,
      Matrix.single])

/-- **Separable Choi decomposition (Theorem `thm:coupling`, core induction):**
if `activeSet Φ (Fin.last T) = ∅`, then for any `ρ` satisfying `IsSplitPSD (activeSet Φ t) ρ`,
`extR (evolveFromGiven Φ rem t ht hist) ρ` is a finite sum of PSD Kronecker products. -/
theorem evolveFromGiven_isSumKronecker (Φ : Finset (Fin T × Q))
    (hlast : C.sched.activeSet Φ (Fin.last T) = ∅) :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out)
      {ρ : RegMat Q}, IsSplitPSD (C.sched.activeSet Φ t) ρ →
      ∃ (β : Type) (_ : Fintype β) (WR Wout : β → M2),
        (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
        extR (C.evolveFromGiven Φ rem t ht hist) ρ = ∑ b : β, WR b ⊗ₖ Wout b
  | 0, t, ht, hist, ρ, hρ => by
      have htLast : t = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      subst htLast
      rw [hlast] at hρ
      rw [evolveFromGiven, extR_sum]
      have hbranch : ∀ y : Fin (C.sched.numGates (Fin.last T)) → C.Out,
          ∃ WR Wout : M2, WR.PosSemidef ∧ Wout.PosSemidef ∧
            extR ((C.decoder (hist ++ List.ofFn y)).map.comp
              (C.gateLayerMap (Fin.last T) hist y)) ρ = WR ⊗ₖ Wout := fun y => by
        rw [extR_comp]
        have hgate : IsSplitPSD ∅ (extR (C.gateLayerMap (Fin.last T) hist y) ρ) :=
          C.isSplitPSD_extR_applyGatesPrefix (Fin.last T) hist
            (fun g => Or.inr (Finset.disjoint_empty_right _))
            (C.sched.numGates (Fin.last T)) le_rfl y hρ
        exact extR_decoder_of_isSplitPSD_empty (C.decoder (hist ++ List.ofFn y)) hgate
      choose WR Wout hWR hWout hEq using hbranch
      exact ⟨Fin (C.sched.numGates (Fin.last T)) → C.Out, inferInstance, WR, Wout, hWR, hWout,
        sum_congr rfl fun y _ => hEq y⟩
  | rem + 1, t, ht, hist, ρ, hρ => by
      let t' : Fin T := ⟨t.val, by omega⟩
      have htCast : t'.castSucc = t := Fin.ext rfl
      rw [evolveFromGiven, extR_sum]
      have hbranch : ∀ y : Fin (C.sched.numGates t) → C.Out,
          ∃ (β : Type) (_ : Fintype β) (WR Wout : β → M2),
            (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
            extR (((C.evolveFromGiven Φ rem t'.succ (by simp [t']; omega)
              (hist ++ List.ofFn y)).comp (C.noiseLayerGiven Φ t')).comp
              (C.gateLayerMap t hist y)) ρ = ∑ b : β, WR b ⊗ₖ Wout b := fun y => by
        rw [extR_comp, extR_comp]
        have hgate : IsSplitPSD (C.sched.activeSet Φ t) (extR (C.gateLayerMap t hist y) ρ) :=
          C.isSplitPSD_extR_applyGatesPrefix t hist
            (C.gateSupport_subset_or_disjoint_activeSet Φ t)
            (C.sched.numGates t) le_rfl y hρ
        obtain ⟨β₁, _, M₁, hM₁, hEq₁⟩ :=
          C.extR_noiseLayerGiven_isSumSplit Φ t' (C.sched.activeSet Φ t)
            (C.sched.activeSet Φ t'.succ)
            (fun q hq => htCast ▸ C.sched.mem_activeSet_iff_of_mem hq) hgate
        rw [hEq₁, map_sum]
        have hsub : ∀ b₁ : β₁,
            ∃ (β₂ : Type) (_ : Fintype β₂) (WR Wout : β₂ → M2),
              (∀ b, (WR b).PosSemidef) ∧ (∀ b, (Wout b).PosSemidef) ∧
              extR (C.evolveFromGiven Φ rem t'.succ (by simp [t']; omega)
                (hist ++ List.ofFn y)) (M₁ b₁) = ∑ b : β₂, WR b ⊗ₖ Wout b := fun b₁ =>
          evolveFromGiven_isSumKronecker Φ hlast rem t'.succ (by simp [t']; omega)
            (hist ++ List.ofFn y) (hM₁ b₁)
        choose β₂ _ WR₂ Wout₂ hWR₂ hWout₂ hEq₂ using hsub
        refine ⟨Σ b₁ : β₁, β₂ b₁, inferInstance,
          fun p => WR₂ p.1 p.2, fun p => Wout₂ p.1 p.2,
          fun p => hWR₂ p.1 p.2, fun p => hWout₂ p.1 p.2, ?_⟩
        rw [Fintype.sum_sigma]
        exact sum_congr rfl fun b₁ _ => hEq₂ b₁
      choose β _ WR Wout hWR hWout hEq using hbranch
      refine ⟨Σ y : Fin (C.sched.numGates t) → C.Out, β y, inferInstance,
        fun p => WR p.1 p.2, fun p => Wout p.1 p.2,
        fun p => hWR p.1 p.2, fun p => hWout p.1 p.2, ?_⟩
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun y _ => hEq y

/-- **Complete positivity of every `evolveFromGiven Φ`:** proved by reusing the `IsSplitPSD`
invariants with `A = univ`. -/
private theorem posSemidef_extR_decoder (D : KrausFamily (Q → Fin 2) (Fin 2))
    {ρ : RegMat Q} (hρ : ρ.PosSemidef) : (extR D.map ρ).PosSemidef := by
  let liftD : D.Index → Matrix (Fin 2 × Fin 2) (Fin 2 × (Q → Fin 2)) ℂ := fun k =>
    Matrix.of fun p q => if p.1 = q.1 then D.op k p.2 q.2 else 0
  have hEq : extR D.map ρ = ∑ k : D.Index, liftD k * ρ * (liftD k)ᴴ := by
    ext ⟨r, a⟩ ⟨r', b⟩
    simp only [extR_apply, KrausFamily.map_apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.conjTranspose_apply, liftD, Matrix.of_apply,
      apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte]
      have h1 : ∀ y : Q → Fin 2,
          ∑ r₀ : Fin 2, ∑ x : Q → Fin 2, (if r = r₀ then D.op k a x * ρ (r₀, x) (r', y) else 0) =
            ∑ x : Q → Fin 2, D.op k a x * ρ (r, x) (r', y) := fun y => by
        rw [Finset.sum_eq_single r]
        · simp
        · intro r₀ _ hr₀; simp [Ne.symm hr₀]
        · intro h; exact (h (mem_univ _)).elim
      refine sum_congr rfl fun y _ => ?_
      rw [h1 y]
    · intro r₀ _ hr₀
      refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hr₀]
    · intro h; exact (h (mem_univ _)).elim
  rw [hEq]
  exact posSemidef_finset_sum fun k _ => hρ.mul_mul_conjTranspose_same (liftD k)

/-- Complete positivity of `extR (evolveFromGiven Φ rem t ht hist)` on `IsSplitPSD univ` states. -/
theorem posSemidef_extR_evolveFromGiven (Φ : Finset (Fin T × Q)) :
    ∀ (rem : ℕ) (t : Fin (T + 1)) (ht : t.val + rem = T) (hist : List C.Out)
      {ρ : RegMat Q}, IsSplitPSD univ ρ →
      (extR (C.evolveFromGiven Φ rem t ht hist) ρ).PosSemidef
  | 0, t, _, hist, ρ, hρ => by
      rw [evolveFromGiven, extR_sum]
      refine posSemidef_finset_sum fun y _ => ?_
      rw [extR_comp]
      have hgate : IsSplitPSD univ (extR (C.gateLayerMap t hist y) ρ) :=
        C.isSplitPSD_extR_applyGatesPrefix t hist (fun g => Or.inl (subset_univ _))
          (C.sched.numGates t) le_rfl y hρ
      exact posSemidef_extR_decoder _ hgate.posSemidef
  | rem + 1, t, ht, hist, ρ, hρ => by
      let t' : Fin T := ⟨t.val, by omega⟩
      rw [evolveFromGiven, extR_sum]
      refine posSemidef_finset_sum fun y _ => ?_
      rw [extR_comp, extR_comp]
      have hgate : IsSplitPSD univ (extR (C.gateLayerMap t hist y) ρ) :=
        C.isSplitPSD_extR_applyGatesPrefix t hist (fun g => Or.inl (subset_univ _))
          (C.sched.numGates t) le_rfl y hρ
      obtain ⟨β, _, M, hM, hEq⟩ :=
        C.extR_noiseLayerGiven_isSumSplit Φ t' univ univ (fun _ _ => Iff.rfl) hgate
      rw [hEq, map_sum]
      exact posSemidef_finset_sum fun b _ =>
        posSemidef_extR_evolveFromGiven Φ rem t'.succ (by simp [t']; omega)
          (hist ++ List.ofFn y) (hM b)

theorem choiM_storageChannelGiven_posSemidef (Φ : Finset (Fin T × Q)) :
    (choiM (C.storageChannelGiven Φ)).PosSemidef := by
  change (choiM (C.storageChannelGivenLin Φ)).PosSemidef
  rw [storageChannelGivenLin, C.choiM_comp_initEmbed]
  exact C.posSemidef_extR_evolveFromGiven Φ T 0 (by simp) []
    (isSplitPSD_initBell (fun q hq => (C.hinit q hq).1) (mem_univ _))

theorem re_entFid_storageChannelGiven_le_one (Φ : Finset (Fin T × Q)) :
    (entFid (C.storageChannelGiven Φ)).re ≤ 1 := by
  have hpt : partialTraceRight (choiM (C.storageChannelGiven Φ)) = 1 :=
    partialTraceRight_choiM (C.trace_storageChannelGiven Φ)
  have htr : (choiM (C.storageChannelGiven Φ)).trace = 2 := by
    calc (choiM (C.storageChannelGiven Φ)).trace
        = (partialTraceRight (choiM (C.storageChannelGiven Φ))).trace := by
          simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, partialTraceRight_apply]
      _ = (1 : M2).trace := by rw [hpt]
      _ = 2 := by simp [Matrix.trace]
  exact re_entFid_le_one_of_choiM (C.choiM_storageChannelGiven_posSemidef Φ) htr

/-- **Theorem `thm:coupling` (part 1):** if the open cluster of the input vertex does not reach
time `T` in the gate graph, then the conditional storage channel `Λ_T^Φ` is measure-and-prepare
(`IsMeasurePrepare`). -/
theorem storageChannelGiven_isMeasurePrepare_of_not_reaches {Φ : Finset (Fin T × Q)}
    (hnot : ¬ C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex (T : ℤ) Φ) :
    IsMeasurePrepare (C.storageChannelGiven Φ) := by
  have hlast := C.sched.activeSet_last_eq_empty_of_not_reaches hnot
  have hinit : IsSplitPSD (C.sched.activeSet Φ 0) C.initBellMat :=
    isSplitPSD_initBell (fun q hq => (C.hinit q hq).1) (C.sched.inputQubit_mem_activeSet_zero Φ)
  obtain ⟨β, _, WR, Wout, hWR, hWout, hEq⟩ :=
    C.evolveFromGiven_isSumKronecker Φ hlast T 0 (by simp) [] hinit
  have hchoi : choiM (C.storageChannelGivenLin Φ) = ∑ b : β, WR b ⊗ₖ Wout b := by
    rw [storageChannelGivenLin, C.choiM_comp_initEmbed, hEq]
  exact isMeasurePrepare_of_choiM_eq_sum_kronecker (C.storageChannelGivenLin Φ)
    (C.trace_storageChannelGiven Φ) WR Wout hWR hWout hchoi

open scoped Classical in
/-- **Theorem `thm:coupling` (part 2 — discharging `hΛ` in `docs/assumptions.md`):**
the unconditional storage channel `Λ_T` of any fixed-schedule circuit with fresh qubits,
mid-circuit measurements, arbitrary feedforward, and wire noise `a_e M_e + (1 - a_e) E_e`
equals `(1 - δ_T) E + δ_T Λ'` where `δ_T` is the percolation probability that the open cluster
of the input reaches time `T`, `E` is measure-and-prepare (`IsMeasurePrepare`), and `Λ'` is a
CPTP channel (with `choiM Λ' ≥ 0`, `partialTraceRight (choiM Λ') = 1`, and `(entFid Λ').re ≤ 1`). -/
theorem storageChannel_coupling :
    let δ := ∑ Φ with C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex (T : ℤ) Φ,
      faultWeight C.openProb Φ
    ∃ (E Λ' : M2 →ₗ[ℂ] M2),
      IsMeasurePrepare E ∧
      (choiM E).PosSemidef ∧ partialTraceRight (choiM E) = 1 ∧
      (choiM Λ').PosSemidef ∧ partialTraceRight (choiM Λ') = 1 ∧
      (entFid Λ').re ≤ 1 ∧
      C.storageChannelLin = ((1 - δ : ℝ) : ℂ) • E + (δ : ℂ) • Λ' := by
  intro δ
  set w := faultWeight C.openProb
  have hw := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  let reach := univ.filter fun Φ : Finset (Fin T × Q) =>
    C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex (T : ℤ) Φ
  let noreach := univ.filter fun Φ : Finset (Fin T × Q) =>
    ¬ C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex (T : ℤ) Φ
  have hδ_eq : δ = ∑ Φ ∈ reach, w Φ := rfl
  have h1sub_eq : 1 - δ = ∑ Φ ∈ noreach, w Φ := by
    have hsplit : ∑ Φ ∈ reach, w Φ + ∑ Φ ∈ noreach, w Φ = ∑ Φ, w Φ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    linarith [hw.sum_eq_one]
  have hδ0 : 0 ≤ δ := sum_nonneg fun Φ _ => hw.nonneg Φ
  have h1sub0 : 0 ≤ 1 - δ := h1sub_eq ▸ sum_nonneg fun Φ _ => hw.nonneg Φ
  -- Linear map for `dephaseAxis 3` (fallback EB channel when `δ = 1`)
  let depZ : M2 →ₗ[ℂ] M2 :=
    { toFun := dephaseAxis 3
      map_add' := fun X Y => by
        simp only [dephaseAxis, Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun c X => by
        simp only [dephaseAxis, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, RingHom.id_apply]
        rw [smul_comm] }
  have hdepZ_eb : IsMeasurePrepare depZ := isMeasurePrepare_dephaseAxis 3 (by decide)
  have hdepZ_tp : ∀ ρ, (depZ ρ).trace = ρ.trace := fun ρ => by
    simp only [depZ, LinearMap.coe_mk, AddHom.coe_mk, dephaseAxis, trace_smul, trace_add,
      Matrix.trace_mul_cycle (pauli 3), pauli_mul_self, Matrix.one_mul, smul_eq_mul]
    ring
  have hdepZ_cp : (choiM depZ).PosSemidef := by
    obtain ⟨κ, _, F, σ, hF, _, hσ, hEq⟩ := hdepZ_eb
    have hch : choiM depZ = ∑ j : κ, (F j)ᵀ ⊗ₖ σ j := by
      ext ⟨i, a⟩ ⟨k, b⟩
      rw [choiM_apply, hEq]
      simp [Matrix.sum_apply, kroneckerMap_apply, trace_mul_single]
    rw [hch]
    exact posSemidef_finset_sum fun j _ => (hF j).transpose.kronecker (hσ j).1
  have hid_tp : ∀ ρ : M2, ((LinearMap.id : M2 →ₗ[ℂ] M2) ρ).trace = ρ.trace := fun _ => rfl
  have hid_cp : (choiM (LinearMap.id : M2 →ₗ[ℂ] M2)).PosSemidef := by
    have hch : choiM (LinearMap.id : M2 →ₗ[ℂ] M2) = Matrix.vecMulVec bellVec (star bellVec) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [choiM_apply, Matrix.single, Matrix.vecMulVec_apply, bellVec]
      split_ifs <;> simp_all
    rw [hch]
    exact Matrix.posSemidef_vecMulVec_self_star bellVec
  let E : M2 →ₗ[ℂ] M2 :=
    if h : 1 - δ = 0 then depZ
    else (((1 - δ)⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ noreach, (w Φ : ℂ) • C.storageChannelGivenLin Φ
  let Λ' : M2 →ₗ[ℂ] M2 :=
    if h : δ = 0 then LinearMap.id
    else ((δ⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ reach, (w Φ : ℂ) • C.storageChannelGivenLin Φ
  have hE_eb : IsMeasurePrepare E := by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_eb
    · simp only [E, h, ↓reduceDIte]
      have hpos : 0 < 1 - δ := lt_of_le_of_ne h1sub0 (Ne.symm h)
      have hfun :
          (⇑((((1 - δ)⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ noreach, (w Φ : ℂ) • C.storageChannelGivenLin Φ)) =
          fun ρ => ∑ Φ ∈ noreach, (((1 - δ)⁻¹ * w Φ : ℝ) : ℂ) • C.storageChannelGiven Φ ρ := by
        funext ρ
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_smul,
          storageChannelGiven]
        refine sum_congr rfl fun Φ _ => by push_cast; rfl
      rw [hfun]
      refine isMeasurePrepare_sum noreach (fun Φ => (1 - δ)⁻¹ * w Φ)
        (fun Φ _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (hw.nonneg Φ)) ?_
        C.storageChannelGiven (fun Φ hΦ =>
          C.storageChannelGiven_isMeasurePrepare_of_not_reaches (mem_filter.mp hΦ).2)
      rw [← Finset.mul_sum, ← h1sub_eq, inv_mul_cancel₀ h]
  have hE_cp : (choiM E).PosSemidef := by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_cp
    · simp only [E, h, ↓reduceDIte]
      have hpos : 0 < 1 - δ := lt_of_le_of_ne h1sub0 (Ne.symm h)
      have hch :
          choiM (⇑((((1 - δ)⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ noreach,
            (w Φ : ℂ) • C.storageChannelGivenLin Φ)) =
          (((1 - δ)⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ noreach, (w Φ : ℂ) • choiM (C.storageChannelGiven Φ) := by
        ext p q
        simp [choiM_apply, storageChannelGiven]
      rw [hch]
      exact (posSemidef_finset_sum fun Φ _ =>
        (C.choiM_storageChannelGiven_posSemidef Φ).smul
          (Complex.zero_le_real.mpr (hw.nonneg Φ))).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos)))
  have hE_tp : ∀ ρ, (E ρ).trace = ρ.trace := fun ρ => by
    by_cases h : 1 - δ = 0
    · simpa [E, h] using hdepZ_tp ρ
    · simp only [E, h, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sum_apply, trace_smul,
        trace_sum, smul_eq_mul]
      have h1 : ∀ Φ ∈ noreach, (C.storageChannelGivenLin Φ ρ).trace = ρ.trace := fun Φ _ =>
        C.trace_storageChannelGiven Φ ρ
      rw [sum_congr rfl fun Φ hΦ => by rw [h1 Φ hΦ], ← Finset.sum_mul, ← Complex.ofReal_sum,
        ← h1sub_eq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one,
        one_mul]
  have hΛ'_cp : (choiM Λ').PosSemidef := by
    by_cases h : δ = 0
    · simpa [Λ', h] using hid_cp
    · simp only [Λ', h, ↓reduceDIte]
      have hpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h)
      have hch :
          choiM (⇑(((δ⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ reach, (w Φ : ℂ) • C.storageChannelGivenLin Φ)) =
          ((δ⁻¹ : ℝ) : ℂ) • ∑ Φ ∈ reach, (w Φ : ℂ) • choiM (C.storageChannelGiven Φ) := by
        ext p q
        simp [choiM_apply, storageChannelGiven]
      rw [hch]
      exact (posSemidef_finset_sum fun Φ _ =>
        (C.choiM_storageChannelGiven_posSemidef Φ).smul
          (Complex.zero_le_real.mpr (hw.nonneg Φ))).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos)))
  have hΛ'_tp : ∀ ρ, (Λ' ρ).trace = ρ.trace := fun ρ => by
    by_cases h : δ = 0
    · simp [Λ', h]
    · simp only [Λ', h, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sum_apply, trace_smul,
        trace_sum, smul_eq_mul]
      have h1 : ∀ Φ ∈ reach, (C.storageChannelGivenLin Φ ρ).trace = ρ.trace := fun Φ _ =>
        C.trace_storageChannelGiven Φ ρ
      rw [sum_congr rfl fun Φ hΦ => by rw [h1 Φ hΦ], ← Finset.sum_mul, ← Complex.ofReal_sum,
        ← hδ_eq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one,
        one_mul]
  have hΛ'_fid : (entFid Λ').re ≤ 1 := by
    have hpt : partialTraceRight (choiM Λ') = 1 := partialTraceRight_choiM hΛ'_tp
    have htr : (choiM Λ').trace = 2 := by
      calc (choiM Λ').trace = (partialTraceRight (choiM Λ')).trace := by
            simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, partialTraceRight_apply]
        _ = (1 : M2).trace := by rw [hpt]
        _ = 2 := by simp [Matrix.trace]
    exact re_entFid_le_one_of_choiM hΛ'_cp htr
  have hmix : C.storageChannelLin = ((1 - δ : ℝ) : ℂ) • E + (δ : ℂ) • Λ' := by
    rw [C.storageChannelLin_eq_sum_faultWeight,
      ← Finset.sum_filter_add_sum_filter_not univ
        (fun Φ : Finset (Fin T × Q) =>
          C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex (T : ℤ) Φ)]
    rw [add_comm]
    congr 1
    · by_cases h : 1 - δ = 0
      · have h0 : ∀ Φ ∈ noreach, w Φ = 0 := fun Φ hΦ =>
          (Finset.sum_eq_zero_iff_of_nonneg fun Ψ _ => hw.nonneg Ψ).mp
            (h1sub_eq.symm.trans h) Φ hΦ
        have hzero : ∑ Φ ∈ noreach, (w Φ : ℂ) • C.storageChannelGivenLin Φ = 0 :=
          Finset.sum_eq_zero fun Φ hΦ => by simp [h0 Φ hΦ]
        simpa [h] using hzero
      · simp only [E, h, ↓reduceDIte, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
    · by_cases h : δ = 0
      · have h0 : ∀ Φ ∈ reach, w Φ = 0 := fun Φ hΦ =>
          (Finset.sum_eq_zero_iff_of_nonneg fun Ψ _ => hw.nonneg Ψ).mp
            (hδ_eq.symm.trans h) Φ hΦ
        have hzero : ∑ Φ ∈ reach, (w Φ : ℂ) • C.storageChannelGivenLin Φ = 0 :=
          Finset.sum_eq_zero fun Φ hΦ => by simp [h0 Φ hΦ]
        simpa [h] using hzero
      · simp only [Λ', h, ↓reduceDIte, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
  exact ⟨E, Λ', hE_eb, hE_cp, partialTraceRight_choiM hE_tp, hΛ'_cp,
    partialTraceRight_choiM hΛ'_tp, hΛ'_fid, hmix⟩

/-! #### Unconditional memory bounds (Corollary `cor:memory`, ZERO coupling hypothesis) -/

/-- **Unconditional entanglement-fidelity bound (Corollary `cor:memory`, `F_e`):**
for any fixed-schedule circuit of `k`-qubit instruments (`k ≥ 1`) over `n + 1` noise steps with
fresh qubits, mid-circuit measurements, arbitrary feedforward, arbitrary decoder, and wire open
probabilities `openProb e ≤ a`, the entanglement fidelity of the storage channel is at most
`1 / 2 + (1 / 2) * (2 k / (2 k - 1)) * ((2 k - 1) * a) ^ (n + 1)`.
Discharges the coupling hypothesis `hΛ` of `MultiGraph.re_entFid_le_of_coupling`. -/
theorem re_entFid_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a) :
    (entFid C.storageChannel).re ≤
      1 / 2 + (1 / 2) *
        ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1)) := by
  classical
  have hw_open := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  have hw : IsLocalStochastic (faultWeight C.openProb) (fun _ => a) :=
    ⟨hw_open.nonneg, hw_open.sum_eq_one, fun S =>
      (hw_open.sum_superset_le S).trans
        (Finset.prod_le_prod₀ (fun e _ => C.hopen0 e) (fun e _ => ha e))⟩
  obtain ⟨E, Λ', hE, _, _, _, _, hΛ'fid, hmix⟩ := C.storageChannel_coupling
  have hcast : C.sched.timeFn C.sched.inputVertex + ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
    simp [FixedSchedule.timeFn, FixedSchedule.inputVertex]
  have hbound := C.sched.gateGraph.re_entFid_le_of_coupling ha0 hw (D := 2 * k) (by omega)
    (C.sched.card_incSet_gateGraph_le hdeg) C.sched.timeLipschitz_gateGraph
    C.sched.inputVertex n rfl hE hΛ'fid (fun ρ => by
      have h := LinearMap.congr_fun hmix ρ
      simpa only [storageChannel, hcast, LinearMap.add_apply, LinearMap.smul_apply] using h)
  push_cast at hbound
  exact hbound

/-- **Unconditional average-fidelity bound (Corollary `cor:memory`, `F_avg`):**
`F_avg(Λ_{n+1}) ≤ 2 / 3 + (1 / 3) * (2 k / (2 k - 1)) * ((2 k - 1) * a) ^ (n + 1)`. -/
theorem avgFid_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a) :
    avgFid C.storageChannel ≤
      2 / 3 + (1 / 3) *
        ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1)) := by
  have h := C.re_entFid_le hk hdeg ha0 ha
  unfold avgFid
  linarith

/-- **Unconditional Pauli-noise memory bound (Corollary `cor:regimes`):**
for Pauli wire noise of total error rate `p ≤ 1 / 2` (open probability `≤ 1 - 2 p`) and
`k`-qubit gates, the storage entanglement fidelity decays exponentially to `1 / 2` whenever
`p > (k - 1) / (2 k - 1)` (in particular `p > 1 / 3` for two-qubit gates, for any Pauli bias
including pure dephasing). -/
theorem pauli_re_entFid_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {p : ℝ} (hp1 : p ≤ 1 / 2) (hopen : ∀ e, C.openProb e ≤ 1 - 2 * p) :
    (entFid C.storageChannel).re ≤
      1 / 2 + (1 / 2) *
        ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1) *
          ((2 * (k : ℝ) - 1) * (1 - 2 * p)) ^ (n + 1)) :=
  C.re_entFid_le hk hdeg (by linarith) hopen

/-- **Unconditional diamond-norm bound (Corollary `cor:memory`, `‖Λ_T - E‖_◇ ≤ 2 δ_T`):**
the storage channel `Λ_{n+1}` lies within diamond distance
`2 * (2 k / (2 k - 1)) * ((2 k - 1) * a) ^ (n + 1)` of an entanglement-breaking
(measure-and-prepare) quantum channel `E`. -/
theorem exists_diamondNorm_sub_eb_le {n k : ℕ} (C : FixedScheduleCircuit Q (n + 1)) (hk : 1 ≤ k)
    (hdeg : ∀ t g, (univ.filter fun q : Q => C.sched.gate t q = g).card ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ e, C.openProb e ≤ a) :
    ∃ (KE : KrausFamily (Fin 2) (Fin 2)),
      KE.IsTP ∧ IsMeasurePrepare KE.map ∧
      IndependentNoise.diamondNorm (C.storageChannelLin - KE.map) ≤
        2 * ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1)) := by
  classical
  have hw_open := isLocalStochastic_faultWeight C.hopen0 C.hopen1
  have hw : IsLocalStochastic (faultWeight C.openProb) (fun _ => a) :=
    ⟨hw_open.nonneg, hw_open.sum_eq_one, fun S =>
      (hw_open.sum_superset_le S).trans
        (Finset.prod_le_prod₀ (fun e _ => C.hopen0 e) (fun e _ => ha e))⟩
  obtain ⟨E, Λ', hE_eb, hE_cp, hE_tp, hΛ'_cp, hΛ'_tp, _, hmix⟩ := C.storageChannel_coupling
  obtain ⟨KE, hKE_tp, hKE_eq⟩ := exists_krausFamily_of_choiM E hE_cp hE_tp
  obtain ⟨KΛ, hKΛ_tp, hKΛ_eq⟩ := exists_krausFamily_of_choiM Λ' hΛ'_cp hΛ'_tp
  set δ := ∑ Φ with C.sched.gateGraph.ReachesTime C.sched.timeFn C.sched.inputVertex
    ((n + 1 : ℕ) : ℤ) Φ, faultWeight C.openProb Φ
  have hδ0 : 0 ≤ δ := sum_nonneg fun Φ _ => hw.nonneg Φ
  have hcast : C.sched.timeFn C.sched.inputVertex + ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
    simp [FixedSchedule.timeFn, FixedSchedule.inputVertex]
  have hδle : δ ≤ (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) * ((2 * (k : ℝ) - 1) * a) ^ (n + 1) := by
    have h := C.sched.gateGraph.prob_reach_le_pow ha0 hw (D := 2 * k) (by omega)
      (C.sched.card_incSet_gateGraph_le hdeg) C.sched.timeLipschitz_gateGraph
      C.sched.inputVertex n
    rw [hcast] at h
    push_cast at h
    exact h
  refine ⟨KE, hKE_tp, hKE_eq.symm ▸ hE_eb, ?_⟩
  have hdn := diamondNorm_mixture_sub_le (Λ := C.storageChannelLin) hKE_tp hKΛ_tp hδ0
    (by rw [hmix, hKE_eq, hKΛ_eq])
  linarith

end FixedScheduleCircuit

end Coupling

end PercolationUpperBound
