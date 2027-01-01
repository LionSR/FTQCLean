/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ForestMoat
import FTQCLean.FT.Counting.Peierls
import FTQCLean.Classical.LDPC.FlipDecoder

/-!
# Growing clusters for a general parity-check matrix

Let `H` be a parity-check matrix over `F₂`, with a row for every check (detector) and a column for
every fault. A cluster decoder starts from the violated checks. Two checks of the current region are
joined if they lie in the support of one fault, and the *clusters* are the connected components. A
cluster `N` is *solvable* (valid) if some faults with all their checks in `N` have the measured
syndrome on `N` (`Solvable`). In one round every cluster that is not solvable absorbs all checks
that share a fault with it (`grow`); the solvable clusters wait. This is the union-find decoder for
LDPC codes of Delfosse–Londe–Beverland, arXiv:2103.08049, with the rule of Delfosse–Nickerson that
only invalid clusters grow. (Algorithm 1 of arXiv:2103.08049, as printed, grows all clusters until
all are valid.)

This file has the deterministic facts about the growth.

## Main results

* `exists_solution_of_closed`: the violated checks whose clusters were once solvable can be solved
  inside the clusters.
* `exists_core`: a cluster that is not solvable contains a violated check whose cluster was never
  solvable.
* `exists_crossing`: an unsolvable cluster is left by a fault of the error, and this fault can be
  found in any family of faults and checks that is closed under the merges of the growth.
-/

open Finset Matrix Peeling UnionFind

namespace ClusterGrowth

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]

/-- Pairs of checks, labelled by a fault. -/
def ends (e : F × C × C) : C × C := e.2

variable (H : Matrix C F F2)

/-- The pairs of checks of one fault inside the region `U`. -/
def pairs (U : Finset C) : Finset (F × C × C) :=
  univ.filter fun e => e.2.1 ∈ FlipDecoder.nbr H e.1 ∧ e.2.2 ∈ FlipDecoder.nbr H e.1 ∧ e.2.1 ∈ U ∧
      e.2.2 ∈ U

/-- The cluster of `c` in the region `U`. -/
noncomputable abbrev cl (U : Finset C) (c : C) : Finset C := cluster ends (pairs H U) c

/-- The syndrome `σ` has a solution inside `N`. -/
def Solvable (σ : C → F2) (N : Finset C) : Prop :=
  ∃ x : F → F2, (∀ f, x f ≠ 0 → FlipDecoder.nbr H f ⊆ N) ∧ ∀ c ∈ N, (H *ᵥ x) c = σ c

open Classical in
/-- One round: the clusters that are not solvable absorb the checks that share a fault with
them. -/
noncomputable def grow (σ : C → F2) (U : Finset C) : Finset C :=
  U ∪ univ.filter fun c => ∃ f, c ∈ FlipDecoder.nbr H f ∧
    ∃ d ∈ FlipDecoder.nbr H f, d ∈ U ∧ ¬ Solvable H σ (cl H U d)

/-- The region after `s` rounds. -/
noncomputable def region (σ : C → F2) (s : ℕ) : Finset C :=
  (grow H σ)^[s] (univ.filter fun c => σ c ≠ 0)

/-- The cluster of `c` after `s` rounds. -/
noncomputable abbrev clAt (σ : C → F2) (s : ℕ) (c : C) : Finset C := cl H (region H σ s) c

variable {H} {σ : C → F2}

omit [DecidableEq C] [Fintype F] in
theorem mem_checks {c : C} {f : F} : c ∈ FlipDecoder.nbr H f ↔ H c f ≠ 0 :=
    by simp [FlipDecoder.nbr]

theorem region_succ (s : ℕ) : region H σ (s + 1) = grow H σ (region H σ s) :=
  Function.iterate_succ_apply' _ _ _

theorem region_mono : Monotone (region H σ) :=
  monotone_nat_of_le_succ fun s => by
    rw [region_succ]; exact subset_union_left

theorem mem_region_of_ne {c : C} (hc : σ c ≠ 0) (s : ℕ) : c ∈ region H σ s :=
  region_mono (Nat.zero_le s) (mem_filter.2 ⟨mem_univ _, hc⟩)

theorem pairs_mono {U U' : Finset C} (h : U ⊆ U') : pairs H U ⊆ pairs H U' :=
  fun e he => by
    simp only [pairs, mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.1, h he.2.2.1, h he.2.2.2⟩

theorem clAt_mono {s s' : ℕ} (h : s ≤ s') (c : C) : clAt H σ s c ⊆ clAt H σ s' c :=
  cluster_mono (pairs_mono (region_mono h)) c

theorem clAt_eq {s : ℕ} {c d : C} (h : d ∈ clAt H σ s c) : clAt H σ s d = clAt H σ s c :=
  cluster_eq_of_mem h

/-- Two checks of a fault in the region lie in one cluster. -/
theorem mem_cl_of_checks {U : Finset C} {f : F} {c d : C} (hc : c ∈ FlipDecoder.nbr H f)
    (hd : d ∈ FlipDecoder.nbr H f) (hcU : c ∈ U) (hdU : d ∈ U) : d ∈ cl H U c :=
  mem_cluster.2 (reachable_ends (ends := ends) (e := (f, c, d))
    (mem_filter.2 ⟨mem_univ _, hc, hd, hcU, hdU⟩))

/-- After the round in which a cluster is not solvable, the faults that meet it lie in its
cluster. -/
theorem checks_subset_of_not_solvable {s : ℕ} {c : C} {f : F} (hc : c ∈ FlipDecoder.nbr H f)
    (hcU : c ∈ region H σ s) (hact : ¬ Solvable H σ (clAt H σ s c)) :
    FlipDecoder.nbr H f ⊆ clAt H σ (s + 1) c := by
  classical
  intro d hd
  refine mem_cl_of_checks hc hd (region_mono (Nat.le_succ s) hcU) ?_
  rw [region_succ]
  exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, f, hd, c, hc, hcU, hact⟩)

/-- A cluster outside the region is a single check. -/
theorem eq_of_mem_cl {U : Finset C} {c d : C} (hc : c ∉ U) (hd : d ∈ cl H U c) : d = c := by
  by_contra hne
  obtain ⟨p⟩ := mem_cluster.1 hd
  cases p with
  | nil => exact hne rfl
  | cons hadj _ =>
    obtain ⟨-, e, he, hfoot⟩ := hadj
    obtain ⟨-, -, h1, h2⟩ := (mem_filter.1 he).2
    rcases Sym2.eq_iff.1 hfoot with ⟨h, -⟩ | ⟨-, h⟩
    · exact hc (h ▸ h1)
    · exact hc (h ▸ h2)

theorem solvable_of_notMem {s : ℕ} {c : C} (hc : c ∉ region H σ s) :
    Solvable H σ (clAt H σ s c) := by
  refine ⟨0, fun f h => absurd rfl h, fun d hd => ?_⟩
  rw [mulVec_zero, Pi.zero_apply, eq_of_mem_cl hc hd]
  by_contra h
  exact hc (mem_region_of_ne (Ne.symm h) s)

/-! ### Cores -/

/-- A violated check whose cluster was not solvable in any round before `n`. -/
def PreCore (H : Matrix C F F2) (σ : C → F2) (n : ℕ) (c : C) : Prop :=
  σ c ≠ 0 ∧ ∀ s < n, ¬ Solvable H σ (clAt H σ s c)

theorem PreCore.mono {n n' : ℕ} {c : C} (h : PreCore H σ n c) (hn : n' ≤ n) : PreCore H σ n' c :=
  ⟨h.1, fun s hs => h.2 s (hs.trans_le hn)⟩

/-- The set `B` contains with a check all checks merged with it while both were cores. -/
def Closed (H : Matrix C F F2) (σ : C → F2) (B : C → Prop) : Prop :=
  ∀ n u v, B u → PreCore H σ n u → PreCore H σ n v → v ∈ clAt H σ n u → B v

/-- A vector restricted to the faults with all checks in `N`. -/
def restrict (H : Matrix C F F2) (N : Finset C) (x : F → F2) (f : F) : F2 :=
  if FlipDecoder.nbr H f ⊆ N then x f else 0

omit [DecidableEq C] in
theorem mulVec_congr {x y : F → F2} {c : C} (h : ∀ f, c ∈ FlipDecoder.nbr H f → x f = y f) :
    (H *ᵥ x) c = (H *ᵥ y) c := by
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : H c f = 0
  · simp [hf]
  · rw [h f (mem_checks.2 hf)]

theorem mulVec_restrict_of_notMem {N : Finset C} {x : F → F2} {c : C} (hc : c ∉ N) :
    (H *ᵥ restrict H N x) c = 0 := by
  rw [mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
  intro f hf
  have : ¬ FlipDecoder.nbr H f ⊆ N := fun h => hc (h hf)
  simp [restrict, this]

theorem mulVec_restrict_of_mem {N : Finset C} {x : F → F2} {c : C}
    (h : ∀ f, x f ≠ 0 → c ∈ FlipDecoder.nbr H f → FlipDecoder.nbr H f ⊆ N) :
    (H *ᵥ restrict H N x) c = (H *ᵥ x) c := by
  refine mulVec_congr fun f hf => ?_
  unfold restrict
  split_ifs with hN
  · rfl
  · by_contra hne
    exact hN (h f (Ne.symm hne) hf)

open Classical in
/-- **The checks that were once in a solvable cluster can be solved.** Let every check of the closed
set `B` be violated and lie in a solvable cluster in some round before `n`. Then the indicator of
`B` is the syndrome of faults each of which lies inside a cluster of a round before `n`. -/
theorem exists_solution_of_closed (n : ℕ) : ∀ B : C → Prop, Closed H σ B →
    (∀ u, B u → σ u ≠ 0 ∧ ¬ PreCore H σ n u) →
    ∃ x : F → F2, (∀ f, x f ≠ 0 → ∀ c ∈ FlipDecoder.nbr H f, ∃ s < n,
        FlipDecoder.nbr H f ⊆ clAt H σ s c) ∧
      ∀ c, (H *ᵥ x) c = if B c then 1 else 0 := by
  induction n with
  | zero =>
    intro B _ hB
    have h0 : ∀ c, ¬ B c := fun c hc => (hB c hc).2 ⟨(hB c hc).1, fun s hs => absurd hs (by omega)⟩
    exact ⟨0, fun f h => absurd rfl h, fun c => by simp [h0 c]⟩
  | succ n ih =>
    intro B hcl hB
    -- a closed set stays closed if the checks that are still cores are removed
    have hclosed : ∀ D : C → Prop, Closed H σ D → Closed H σ fun u => D u ∧ ¬ PreCore H σ n u := by
      rintro D hD m u v ⟨hu, hun⟩ hmu hmv hvu
      refine ⟨hD m u v hu hmu hmv hvu, fun hv => hun ⟨hmu.1, fun s hs => ?_⟩⟩
      by_cases hsm : s < m
      · exact hmu.2 s hsm
      · rw [← clAt_eq (clAt_mono (not_lt.1 hsm) u hvu)]
        exact hv.2 s hs
    obtain ⟨x₁, hx₁, hHx₁⟩ := ih (fun u => B u ∧ ¬ PreCore H σ n u) (hclosed B hcl)
      fun u hu => ⟨(hB u hu.1).1, hu.2⟩
    -- the clusters of round `n` that contain a core of `B`
    let B₂ : C → Prop := fun u => B u ∧ PreCore H σ n u
    let 𝒩 : Finset (Finset C) := (univ.filter B₂).image (clAt H σ n)
    have hN : ∀ N ∈ 𝒩, ∃ y : F → F2, (∀ f, y f ≠ 0 → FlipDecoder.nbr H f ⊆ N) ∧
        ∀ c, (H *ᵥ y) c = if c ∈ N ∧ B₂ c then 1 else 0 := by
      intro N hN
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hN
      obtain ⟨hBu, hcu⟩ := (mem_filter.1 hu).2
      have hsol : Solvable H σ (clAt H σ n u) := by
        by_contra h
        refine (hB u hBu).2 ⟨hcu.1, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
        · exact hcu.2 s h'
        · exact h
      obtain ⟨z, hz, hHz⟩ := hsol
      obtain ⟨y, hy, hHy⟩ := ih (fun v => (v ∈ clAt H σ n u ∧ σ v ≠ 0) ∧ ¬ PreCore H σ n v) (by
        rintro m v v' ⟨⟨hv, hσv⟩, hnv⟩ hmv hmv' hvv'
        have hmn : m ≤ n := by
          by_contra h
          exact hnv (hmv.mono (by omega))
        have hdis := hclosed (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) m v v' ⟨trivial, hnv⟩
          hmv hmv' hvv'
        exact ⟨⟨clAt_eq hv ▸ clAt_mono hmn v hvv', hmv'.1⟩, hdis.2⟩) fun v hv => ⟨hv.1.2, hv.2⟩
      refine ⟨restrict H (clAt H σ n u) (z + y), fun f hf => ?_, fun c => ?_⟩
      · by_contra h
        exact hf (by simp [restrict, h])
      · by_cases hc : c ∈ clAt H σ n u
        · rw [mulVec_restrict_of_mem, mulVec_add, Pi.add_apply, hHz c hc, hHy]
          · have hiff : B₂ c ↔ PreCore H σ n c :=
              ⟨fun h => h.2, fun h => ⟨hcl n u c hBu hcu h hc, h⟩⟩
            simp only [hc, true_and, hiff]
            by_cases hσ : σ c = 0
            · have : ¬ PreCore H σ n c := fun h => h.1 hσ
              simp [hσ, this]
            · rw [F2.eq_one_of_ne_zero hσ]
              by_cases hp : PreCore H σ n c <;> simp [hp, F2.add_self]
          · intro f hf hcf
            by_cases hzf : z f = 0
            · have hyf : y f ≠ 0 := by simpa [hzf] using hf
              obtain ⟨s, hs, hsub⟩ := hy f hyf c hcf
              rw [← clAt_eq hc]
              exact hsub.trans (clAt_mono hs.le c)
            · exact hz f hzf
        · rw [mulVec_restrict_of_notMem hc]
          simp [hc]
    choose! y hy hHy using hN
    refine ⟨x₁ + ∑ N ∈ 𝒩, y N, fun f hf c hc => ?_, fun c => ?_⟩
    · by_cases hx : x₁ f = 0
      · have h1 : ∑ N ∈ 𝒩, y N f ≠ 0 := by simpa [hx, Finset.sum_apply] using hf
        obtain ⟨N, hN, hne⟩ := exists_ne_zero_of_sum_ne_zero h1
        have hsub := hy N hN f hne
        obtain ⟨u, -, rfl⟩ := mem_image.1 hN
        exact ⟨n, Nat.lt_succ_self n, (clAt_eq (hsub hc)).symm ▸ hsub⟩
      · obtain ⟨s, hs, h⟩ := hx₁ f hx c hc
        exact ⟨s, hs.trans (Nat.lt_succ_self n), h⟩
    · rw [mulVec_add, Pi.add_apply, hHx₁, mulVec_sum, Finset.sum_apply,
        sum_congr rfl fun N hN => hHy N hN c]
      by_cases hc : B₂ c
      · have hmem : clAt H σ n c ∈ 𝒩 := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hc⟩)
        rw [sum_eq_single_of_mem _ hmem fun N hN hne => ?_]
        · have h1 : c ∈ clAt H σ n c := self_mem_cluster _ _
          simp [h1, hc, hc.1, hc.2]
        · obtain ⟨u, -, rfl⟩ := mem_image.1 hN
          have h1 : c ∉ clAt H σ n u := fun h => hne (clAt_eq h).symm
          simp [h1]
      · rw [sum_eq_zero fun N _ => by simp [hc], add_zero]
        by_cases hB' : B c
        · have : ¬ PreCore H σ n c := fun h => hc ⟨hB', h⟩
          simp [hB', this]
        · simp [hB']

/-- **A crossing fault.** Let `z` be an error with syndrome `σ`, and `t` a set of checks that is
closed under the merges of cores and contains with one check of a fault of `z` all of them. If all
cores of round `s + 1` in the cluster `N` of round `s` lie in `t`, then a fault of `z` with checks
in `t` meets `N` and is not contained in `N`. -/
theorem exists_crossing {z : F → F2} (hz : H *ᵥ z = σ) {t : C → Prop} (ht : Closed H σ t)
    (htz : ∀ f, z f ≠ 0 → ∀ c ∈ FlipDecoder.nbr H f, ∀ d ∈ FlipDecoder.nbr H f, t c →
        t d) {s : ℕ} {w : C}
    (hw : PreCore H σ (s + 1) w)
    (hmerge : ∀ v, PreCore H σ (s + 1) v → v ∈ clAt H σ s w → t v) :
    ∃ f, z f ≠ 0 ∧ ∃ c ∈ FlipDecoder.nbr H f, t c ∧ c ∈ clAt H σ s w ∧ ¬ FlipDecoder.nbr H f ⊆ clAt
        H σ s w := by
  classical
  by_contra hno
  push Not at hno
  refine hw.2 s (Nat.lt_succ_self s) ?_
  obtain ⟨x, hx, hHx⟩ := exists_solution_of_closed (H := H) (σ := σ) (s + 1)
    (fun u => u ∈ clAt H σ s w ∧ σ u ≠ 0 ∧ ¬ t u) (by
      rintro n u v ⟨huN, hσu, htu⟩ hnu hnv hvu
      have hns : n ≤ s := by
        by_contra h
        exact htu (hmerge u (hnu.mono (by omega)) huN)
      refine ⟨by rw [← clAt_eq huN]; exact clAt_mono hns u hvu, hnv.1, fun htv => htu ?_⟩
      exact ht n v u htv hnv hnu (by
        rw [clAt_eq hvu]; exact self_mem_cluster _ _))
    fun u hu => ⟨hu.2.1, fun h => hu.2.2 (hmerge u h hu.1)⟩
  let z' : F → F2 := fun f => if ∃ c ∈ FlipDecoder.nbr H f, t c then z f else 0
  refine ⟨restrict H (clAt H σ s w) (z' + x), fun f hf => ?_, fun c hc => ?_⟩
  · by_contra h
    exact hf (by simp [restrict, h])
  rw [mulVec_restrict_of_mem, mulVec_add, Pi.add_apply, hHx]
  · by_cases htc : t c
    · have h1 : (H *ᵥ z') c = σ c := by
        rw [← hz]
        refine mulVec_congr fun f hf => ?_
        have : ∃ c ∈ FlipDecoder.nbr H f, t c := ⟨c, hf, htc⟩
        simp only [z', this, ite_true]
      rw [h1]
      simp [htc]
    · have h1 : (H *ᵥ z') c = 0 := by
        rw [mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
        intro f hf
        simp only [z', Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨d, hd, htd⟩
        by_contra hne
        exact htc (htz f hne d hd c hf htd)
      rw [h1, zero_add]
      by_cases hσ : σ c = 0
      · simp [hσ]
      · simp [hc, htc, F2.eq_one_of_ne_zero hσ]
  · intro f hf hcf
    by_cases hz' : z' f = 0
    · have hxf : x f ≠ 0 := by simpa [hz'] using hf
      obtain ⟨r, hr, hsub⟩ := hx f hxf c hcf
      rw [← clAt_eq hc]
      exact hsub.trans (clAt_mono (by omega) c)
    · have hex : ∃ d ∈ FlipDecoder.nbr H f, t d := by
        by_contra h
        exact hz' (by simp only [z', h, ite_false])
      have hzf : z f ≠ 0 := by simpa only [z', hex, ite_true] using hz'
      obtain ⟨d, hd, htd⟩ := hex
      exact hno f hzf c hcf (htz f hzf d hd c hcf htd) hc

/-- A cluster that is not solvable contains a check whose cluster was never solvable. -/
theorem exists_core {s : ℕ} {v : C} (h : ¬ Solvable H σ (clAt H σ s v)) :
    ∃ w ∈ clAt H σ s v, PreCore H σ (s + 1) w := by
  classical
  by_contra hno
  push Not at hno
  refine h ?_
  obtain ⟨x, hx, hHx⟩ := exists_solution_of_closed (H := H) (σ := σ) (s + 1)
    (fun u => u ∈ clAt H σ s v ∧ σ u ≠ 0) (by
      rintro n u w ⟨huN, hσu⟩ hnu hnw hwu
      have hns : n ≤ s := by
        by_contra h
        exact hno u huN (hnu.mono (by omega))
      exact ⟨by rw [← clAt_eq huN]; exact clAt_mono hns u hwu, hnw.1⟩)
    fun u hu => ⟨hu.2, hno u hu.1⟩
  refine ⟨restrict H (clAt H σ s v) x, fun f hf => ?_, fun c hc => ?_⟩
  · by_contra h
    exact hf (by simp [restrict, h])
  · rw [mulVec_restrict_of_mem, hHx]
    · by_cases hσ : σ c = 0
      · simp [hσ]
      · simp [hc, F2.eq_one_of_ne_zero hσ]
    · intro f hf hcf
      obtain ⟨r, hr, hsub⟩ := hx f hf c hcf
      rw [← clAt_eq hc]
      exact hsub.trans (clAt_mono (by omega) c)

end ClusterGrowth
