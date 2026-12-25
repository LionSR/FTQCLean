/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotation

/-!
# Patch rotation for every patch size: the certification machinery

`FT/PatchRotation.lean` certifies the patch rotation of Fig. 17.24 at `L = 3` by kernel
computation on bitmask certificates. This file provides the symbolic machinery that certifies
it for every `L` (the protocol itself is in `FT/PatchRotationAllL.lean`): rounds certified by
spans instead of explicit selectors, vectors of regions of the doubled lattice, and generic
lemmas for each kind of round, reduced to pointwise facts about regions.

## Main results

* `CodeDeformation.SpanStep`, `CodeDeformation.exists_stepOK_of_spanStep`,
  `CodeDeformation.protocolOK_spanProtocol`: a round is certified (`StepOK`, with chosen
  certificates) as soon as every new generator and every change of a logical representative
  lies in the span of the old generators of its type (and of the measured operators, for the
  measured type), and the operators of the other type commute with the measurement.
* `PatchRotation.vec`, `PatchRotation.vec_add`, `PatchRotation.vec_ext`: the indicator vector
  of a region on the register of all qubits of `merged4 L`, for every `L`.
* `PatchRotation.sum_checkSupp`, `PatchRotation.vec_dot_checkSupp`,
  `PatchRotation.checkSupp_dot_checkSupp`: sums of checks are boundaries, the overlap of a
  region with a check, and the commutation of `X` and `Z` checks of a region whose corners are
  closed (`PatchRotation.DiagClosed`).
* `PatchRotation.spanStep_prep`, `PatchRotation.spanStep_merge`,
  `PatchRotation.spanStep_split`, `PatchRotation.spanStep_relabel`: the four kinds of round
  of the rotation (preparing seam qubits, merging by measuring the checks of the merged
  region, splitting by measuring the qubits of a cut, moving logical representatives),
  certified from region facts.
* `PatchRotation.hseg_dot_checkSupp`, `PatchRotation.vseg_dot_checkSupp`: a straight string of
  qubits overlaps a check of the matching type oddly exactly at its two ends.
* `PatchRotation.rectBd_mem_span`: the checks of a rectangle sum to its boundary.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4, Fig. 17.24.
-/

open Matrix CodeDeformation

namespace CodeDeformation

variable {n : ℕ}

/-! ### Certificates from spans -/

/-- Every vector of the span of a list is a selected sum of the list. -/
theorem exists_selVec_of_mem_span {l : List (Fin n → F2)} {v : Fin n → F2}
    (hv : v ∈ Submodule.span F2 {w | w ∈ l}) : ∃ c, selVec l c = v := by
  induction l generalizing v with
  | nil =>
    simp only [List.not_mem_nil, Set.ofPred_false, Submodule.span_empty,
      Submodule.mem_bot] at hv
    exact ⟨0, by simp [selVec, hv]⟩
  | cons u us ih =>
    have hs : {w | w ∈ u :: us} = insert u {w | w ∈ us} := by
      ext w; simp
    rw [hs, Submodule.mem_span_insert] at hv
    obtain ⟨a, z, hz, rfl⟩ := hv
    obtain ⟨c, hc⟩ := ih hz
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · refine ⟨2 * c, ?_⟩
      simp [selVec, hc]
    · refine ⟨2 * c + 1, ?_⟩
      simp [selVec, show (2 * c + 1) / 2 = c by omega, hc]

/-- The span a target of type `τ` may be combined from in the round `r` after the stage `s`:
the old generators of type `τ`, and the measured operators when they have type `τ`. -/
def combSpan (r : Round n) (s : Stage n) (τ : Bool) : Submodule F2 (Fin n → F2) :=
  Submodule.span F2 {w | w ∈ s.gens τ ++ (if τ = r.typ then r.meas else [])}

theorem subset_combSpan_gens {r : Round n} {s : Stage n} {τ : Bool} {w : Fin n → F2}
    (h : w ∈ s.gens τ) : w ∈ combSpan r s τ :=
  Submodule.subset_span (List.mem_append_left _ h)

theorem subset_combSpan_meas {r : Round n} {s : Stage n} {w : Fin n → F2}
    (h : w ∈ r.meas) : w ∈ combSpan r s r.typ :=
  Submodule.subset_span (List.mem_append_right _ (by simpa using h))

/-- A round certified by spans: every new generator, and the change of each logical
representative, lies in the span of the old generators of its type (and of the measured
operators, for the measured type), and every new generator and logical representative of the
other type commutes with the measured operators. -/
def SpanStep (r : Round n) (s s' : Stage n) : Prop :=
  ∀ τ, (∀ g ∈ s'.gens τ, g ∈ combSpan r s τ ∧ (τ ≠ r.typ → ∀ m ∈ r.meas, g ⬝ᵥ m = 0)) ∧
    s.logical τ + s'.logical τ ∈ combSpan r s τ ∧
      (τ ≠ r.typ → ∀ m ∈ r.meas, s'.logical τ ⬝ᵥ m = 0)

theorem exists_expresses {r : Round n} {s : Stage n} {τ : Bool} {x y : Fin n → F2}
    (h : x + y ∈ combSpan r s τ) (hp : τ ≠ r.typ → ∀ m ∈ r.meas, y ⬝ᵥ m = 0) :
    ∃ p : ℕ × ℕ, Expresses r s τ x y p.1 p.2 := by
  obtain ⟨c, hc⟩ := exists_selVec_of_mem_span h
  rw [selVec_append] at hc
  refine ⟨(c, c / 2 ^ (s.gens τ).length), ?_, hp⟩
  have key : y = x + (x + y) := by rw [← add_assoc, F2.vec_add_self, zero_add]
  rw [key, ← hc, add_assoc]
  split_ifs
  · rfl
  · simp [selVec]

theorem exists_stepOK_of_spanStep {r : Round n} {s s' : Stage n} (h : SpanStep r s s') :
    ∃ k, StepOK r s s' k := by
  have hg : ∀ τ i, ∃ p : ℕ × ℕ, ∀ hi : i < (s'.gens τ).length,
      Expresses r s τ 0 (s'.gens τ)[i] p.1 p.2 := by
    intro τ i
    by_cases hi : i < (s'.gens τ).length
    · obtain ⟨p, hp⟩ := exists_expresses (x := 0) (by
        rw [zero_add]; exact ((h τ).1 _ (List.getElem_mem hi)).1)
        ((h τ).1 _ (List.getElem_mem hi)).2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun h' => absurd h' hi⟩
  choose fg hfg using hg
  have hl : ∀ τ, ∃ p : ℕ × ℕ, Expresses r s τ (s.logical τ) (s'.logical τ) p.1 p.2 :=
    fun τ => exists_expresses (h τ).2.1 (h τ).2.2
  choose fl hfl using hl
  exact ⟨⟨fg, fl⟩, fun τ => ⟨fun i hi => hfg τ i hi, hfl τ⟩⟩

/-- The certificate of a span-certified round (chosen). -/
noncomputable def spanStepCert (r : Round n) (s s' : Stage n) : StepCert :=
  open Classical in
  if h : ∃ k, StepOK r s s' k then h.choose else ⟨fun _ _ => (0, 0), fun _ => (0, 0)⟩

theorem stepOK_spanStepCert {r : Round n} {s s' : Stage n} (h : SpanStep r s s') :
    StepOK r s s' (spanStepCert r s s') := by
  unfold spanStepCert
  split
  · rename_i he
    exact he.choose_spec
  · rename_i he
    exact absurd (exists_stepOK_of_spanStep h) he

/-- The protocol of a list of rounds and stages, with the chosen certificates. -/
noncomputable def spanProtocol : Stage n → List (Round n × Stage n) → Protocol n
  | _, [] => []
  | s, (r, s') :: rest => (r, s', spanStepCert r s s') :: spanProtocol s' rest

/-- Every round of a list is span-certified. -/
def SpanOK : Stage n → List (Round n × Stage n) → Prop
  | _, [] => True
  | s, (r, s') :: rest => SpanStep r s s' ∧ SpanOK s' rest

/-- The last stage of a list of rounds and stages. -/
def lastStage : Stage n → List (Round n × Stage n) → Stage n
  | s, [] => s
  | _, (_, s') :: rest => lastStage s' rest

theorem protocolOK_spanProtocol : ∀ (s : Stage n) (P : List (Round n × Stage n)),
    SpanOK s P → ProtocolOK s (spanProtocol s P)
  | _, [], _ => trivial
  | _, (_, s') :: rest, h => ⟨stepOK_spanStepCert h.1, protocolOK_spanProtocol s' rest h.2⟩

theorem finalStage_spanProtocol : ∀ (s : Stage n) (P : List (Round n × Stage n)),
    finalStage s (spanProtocol s P) = lastStage s P
  | _, [] => rfl
  | _, (_, s') :: rest => finalStage_spanProtocol s' rest

end CodeDeformation

namespace PatchRotation

/-! ### A register indexed by the qubit sites of the cross -/

section Register

variable (L : ℕ)

theorem mem_sites {W H : ℕ} {R : Region} {p : Site} :
    p ∈ sites W H R ↔ p.1 < W ∧ p.2 < H ∧ R p.1 p.2 = true := by
  obtain ⟨x, y⟩ := p
  simp only [sites, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx', y', ⟨hy', hR⟩, rfl, rfl⟩
    exact ⟨hx', hy', hR⟩
  · rintro ⟨hx, hy, hR⟩
    exact ⟨x, hx, y, ⟨hy, hR⟩, rfl, rfl⟩

theorem nodup_sites (W H : ℕ) (R : Region) : (sites W H R).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun y y' h => (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun x _ x' _ hxx' => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
    exact hxx' (Prod.mk.inj h).1.symm

theorem mem_gq {p : Site} :
    p ∈ gq L ↔ p.1 < W L ∧ p.2 < H L ∧ merged4 L p.1 p.2 = true ∧ isQ p.1 p.2 = true := by
  rw [gq, qubits, mem_sites]
  simp [everything, Bool.and_eq_true]

theorem nodup_gq : (gq L).Nodup := nodup_sites _ _ _

/-- The site of the `i`-th qubit of the register. -/
def site (i : Fin (N L)) : Site := (gq L)[i.val]'i.isLt

theorem site_mem (i : Fin (N L)) : site L i ∈ gq L := List.getElem_mem _

theorem site_injective : Function.Injective (site L) := by
  intro i j h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_gq L)).1 h)

/-- The vector of a region: the indicator of its sites among the qubits of the register. -/
def vec (P : Region) : Fin (N L) → F2 := fun i => if P (site L i).1 (site L i).2 then 1 else 0

/-- The pointwise exclusive or of two regions. -/
def rxor (P Q : Region) : Region := fun x y => xor (P x y) (Q x y)

/-- The indicator of a Boolean in `F2`. -/
def ind (b : Bool) : F2 := if b then 1 else 0

theorem ind_xor (b c : Bool) : ind (xor b c) = ind b + ind c := by
  cases b <;> cases c <;> decide

theorem vec_apply (P : Region) (i : Fin (N L)) : vec L P i = ind (P (site L i).1 (site L i).2) :=
  rfl

theorem vec_add (P Q : Region) : vec L P + vec L Q = vec L (rxor P Q) := by
  funext i
  simp only [Pi.add_apply, vec_apply, rxor, ind_xor]

theorem vec_ext {P Q : Region}
    (h : ∀ x y, x < W L → y < H L → merged4 L x y = true → isQ x y = true → P x y = Q x y) :
    vec L P = vec L Q := by
  funext i
  obtain ⟨h1, h2, h3, h4⟩ := (mem_gq L).1 (site_mem L i)
  simp only [vec, h _ _ h1 h2 h3 h4]

theorem vec_eq_zero {P : Region}
    (h : ∀ x y, x < W L → y < H L → merged4 L x y = true → isQ x y = true → P x y = false) :
    vec L P = 0 := by
  funext i
  obtain ⟨h1, h2, h3, h4⟩ := (mem_gq L).1 (site_mem L i)
  simp [vec, h _ _ h1 h2 h3 h4]

theorem vec_dot_single (P : Region) (i : Fin (N L)) :
    vec L P ⬝ᵥ Pi.single i 1 = vec L P i := by
  simp

/-- Sums over the register are sums over the qubit sites. -/
theorem sum_register (f : Site → F2) :
    ∑ i : Fin (N L), f (site L i) = ∑ p ∈ (gq L).toFinset, f p := by
  rw [List.sum_toFinset _ (nodup_gq L)]
  exact Fin.sum_univ_fun_getElem (gq L) f

end Register

/-! ### Arithmetic of the doubled lattice -/

theorem a_def (L : ℕ) : a L = 2 * L + 2 := rfl
theorem b_def (L : ℕ) : b L = 2 * L + 2 := rfl
theorem W_def (L : ℕ) : W L = 6 * L + 2 := by simp only [W, a]; ring
theorem H_def (L : ℕ) : H L = 6 * L + 3 := by simp only [H, b]; ring

/-- Unfold region predicates into linear arithmetic, then call `omega`. -/
macro "region_omega" : tactic => `(tactic| (
  simp only [uni, box, patchD, ancT, seamT, ancR, seamR, ancB, seamB, ancL, seamL, start,
    merged1, merged2, merged3, merged4, patchDRot, isQ, isCheck, adj, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', ite_true,
    Bool.false_eq_true, ite_false, decide_eq_false_iff_not, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, ne_eq, W_def, H_def] at * <;>
  simp only [a_def, b_def] at * <;>
  omega))

theorem merged4_bounds {L x y : ℕ} (h : merged4 L x y = true) :
    1 ≤ x ∧ 1 ≤ y ∧ x < W L ∧ y < H L := by
  region_omega

theorem adj_comm (p q : Site) : adj p q = adj q p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  rw [Bool.eq_iff_iff]
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

/-- The first neighbour of type `t` of the qubit site `(x, y)`. -/
def nbA : Bool → ℕ → ℕ → Site
  | true, x, y => if x % 2 = 0 then (x, y - 1) else (x - 1, y)
  | false, x, y => if x % 2 = 0 then (x - 1, y) else (x, y - 1)

/-- The second neighbour of type `t` of the qubit site `(x, y)`. -/
def nbB : Bool → ℕ → ℕ → Site
  | true, x, y => if x % 2 = 0 then (x, y + 1) else (x + 1, y)
  | false, x, y => if x % 2 = 0 then (x + 1, y) else (x, y + 1)

theorem adj_iff_nb {t : Bool} {x y : ℕ} {c : Site} (hq : isQ x y = true) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hc : isCheck t c.1 c.2 = true) :
    adj (x, y) c = true ↔ c = nbA t x y ∨ c = nbB t x y := by
  obtain ⟨u, v⟩ := c
  cases t <;> simp only [isQ, isCheck, beq_iff_eq, Bool.and_eq_true, ↓reduceIte,
    Bool.false_eq_true] at hq hc <;>
    simp only [adj, nbA, nbB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] <;>
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem nbA_ne_nbB (t : Bool) (x y : ℕ) : nbA t x y ≠ nbB t x y := by
  cases t <;> simp only [nbA, nbB] <;> split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem adj_nbA (t : Bool) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    adj (x, y) (nbA t x y) = true := by
  cases t <;> simp only [adj, nbA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] <;>
    split_ifs <;> omega

theorem adj_nbB (t : Bool) (x y : ℕ) : adj (x, y) (nbB t x y) = true := by
  cases t <;> simp only [adj, nbB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] <;>
    split_ifs <;> omega

section Checks

variable (L : ℕ)

/-- The support of the check at `c` in the region `R`: its neighbours in `R`. -/
def checkSupp (R : Region) (c : Site) : Region := fun x y => R x y && isQ x y && adj (x, y) c

/-- The sites of the bounding box. -/
def boxF : Finset Site := Finset.range (W L) ×ˢ Finset.range (H L)

/-- The qubits of `R` with an odd number of neighbours of type `t` in `A`: the support of the
sum of the checks of type `t` at the sites of `A`. -/
def bdry (R : Region) (t : Bool) (A : Region) : Region := fun x y =>
  R x y && isQ x y && xor (A (nbA t x y).1 (nbA t x y).2) (A (nbB t x y).1 (nbB t x y).2)

theorem site_bounds (i : Fin (N L)) :
    1 ≤ (site L i).1 ∧ 1 ≤ (site L i).2 ∧ isQ (site L i).1 (site L i).2 = true := by
  obtain ⟨-, -, h4, hq⟩ := (mem_gq L).1 (site_mem L i)
  exact ⟨(merged4_bounds h4).1, (merged4_bounds h4).2.1, hq⟩

/-- **The sum of a set of checks** of type `t` is the indicator of the qubits with an odd
number of neighbours in the set. -/
theorem sum_checkSupp {R A : Region} {t : Bool}
    (hA : ∀ x y, A x y = true → isCheck t x y = true ∧ x < W L ∧ y < H L) :
    ∑ c ∈ (boxF L).filter (fun c => A c.1 c.2 = true), vec L (checkSupp R c) =
      vec L (bdry R t A) := by
  funext i
  obtain ⟨hx, hy, hq⟩ := site_bounds L i
  rw [Finset.sum_apply, Finset.sum_filter, vec_apply]
  simp only [vec_apply, checkSupp]
  generalize site L i = p at hx hy hq ⊢
  obtain ⟨x, y⟩ := p
  dsimp only at hx hy hq ⊢
  rw [Finset.sum_eq_add (nbA t x y) (nbB t x y) (nbA_ne_nbB t x y)]
  · rw [adj_nbA t hx hy, adj_nbB t x y]
    simp only [bdry, hq, Bool.and_true]
    cases A (nbA t x y).1 (nbA t x y).2 <;> cases A (nbB t x y).1 (nbB t x y).2 <;>
      cases R x y <;> rfl
  · intro c _ hc
    split_ifs with hAc
    · have hcc := (hA _ _ hAc).1
      have : adj (x, y) c = false := by
        rw [← Bool.not_eq_true, adj_iff_nb hq hx hy hcc]
        exact fun h => h.elim hc.1 hc.2
      simp [this, ind]
    · rfl
  · intro hn
    split_ifs with hAc
    · obtain ⟨-, h1, h2⟩ := hA _ _ hAc
      exact absurd (Finset.mem_product.2 ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩) hn
    · rfl
  · intro hn
    split_ifs with hAc
    · obtain ⟨-, h1, h2⟩ := hA _ _ hAc
      exact absurd (Finset.mem_product.2 ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩) hn
    · rfl

theorem adj_xp (x y : ℕ) : adj (x + 1, y) (x, y) = true := by simp [adj]

theorem adj_xm {x : ℕ} (hx : 1 ≤ x) (y : ℕ) : adj (x - 1, y) (x, y) = true := by
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, true_and]; omega

theorem adj_yp (x y : ℕ) : adj (x, y + 1) (x, y) = true := by simp [adj]

theorem adj_ym (x : ℕ) {y : ℕ} (hy : 1 ≤ y) : adj (x, y - 1) (x, y) = true := by
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, true_and]; omega

theorem ind_and (b c : Bool) : ind b * ind c = ind (b && c) := by
  cases b <;> cases c <;> decide

theorem mem_gq_of_merged4 {x y : ℕ} (h4 : merged4 L x y = true) (hq : isQ x y = true) :
    (x, y) ∈ gq L := by
  obtain ⟨-, -, hW, hH⟩ := merged4_bounds h4
  exact (mem_gq L).2 ⟨hW, hH, h4, hq⟩

/-- **Overlap with a check.** The overlap of a region with the check at `(x, y)` in `R` is the
number of the four neighbours of `(x, y)` that are qubits of `R` in the region. -/
theorem vec_dot_checkSupp {P R : Region} {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hR : ∀ u v, R u v = true → isQ u v = true → merged4 L u v = true) :
    vec L P ⬝ᵥ vec L (checkSupp R (x, y)) =
      ind (P (x + 1) y && (R (x + 1) y && isQ (x + 1) y)) +
        ind (P (x - 1) y && (R (x - 1) y && isQ (x - 1) y)) +
        ind (P x (y + 1) && (R x (y + 1) && isQ x (y + 1))) +
        ind (P x (y - 1) && (R x (y - 1) && isQ x (y - 1))) := by
  set g : Site → F2 := fun p => ind (P p.1 p.2 && checkSupp R (x, y) p.1 p.2) with hg
  have hsum : vec L P ⬝ᵥ vec L (checkSupp R (x, y)) = ∑ i : Fin (N L), g (site L i) := by
    simp only [dotProduct, vec_apply, ind_and, hg]
  rw [hsum, sum_register]
  set T : Finset Site := {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} with hT
  have hgT : ∀ p, g p ≠ 0 → p ∈ T := by
    rintro ⟨u, v⟩ hp
    by_contra hpT
    apply hp
    have hadj : adj (u, v) (x, y) = false := by
      rw [← Bool.not_eq_true]
      intro h
      apply hpT
      simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      simp only [hT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    simp [hg, checkSupp, hadj, ind]
  have hgG : ∀ p, g p ≠ 0 → p ∈ (gq L).toFinset := by
    rintro ⟨u, v⟩ hp
    rw [List.mem_toFinset]
    have hRq : R u v = true ∧ isQ u v = true := by
      by_contra hn
      apply hp
      simp only [hg, checkSupp]
      cases hr : R u v <;> cases hq : isQ u v <;> simp_all [ind]
    exact mem_gq_of_merged4 L (hR _ _ hRq.1 hRq.2) hRq.2
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := (gq L).toFinset) (s₂ := T))
      (fun p _ hp => by
        by_contra hne
        exact hp (Finset.mem_inter.2 ⟨by assumption, hgT p hne⟩)),
    Finset.sum_subset (Finset.inter_subset_right (s₁ := (gq L).toFinset) (s₂ := T))
      (fun p hpT hp => by
        by_contra hne
        exact hp (Finset.mem_inter.2 ⟨hgG p hne, hpT⟩))]
  have h1 : (x + 1, y) ∉ ({(x - 1, y), (x, y + 1), (x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x - 1, y) ∉ ({(x, y + 1), (x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h3 : (x, y + 1) ∉ ({(x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hT, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  simp only [hg, checkSupp, adj_xp, adj_xm hx, adj_yp, adj_ym _ hy, Bool.and_true, add_assoc]

/-- Two regions with no site of one adjacent to a site of the other. -/
def Separated (M O : Region) : Prop :=
  ∀ x y u v, M x y = true → O u v = true → adj (x, y) (u, v) = false

/-- The corner condition: a check of type `t` and a diagonal check of the other type in `M`
have both or neither of their two common neighbours in `M`. -/
def CornerSelf (M : Region) (t : Bool) : Prop :=
  ∀ x y u v, M x y = true → M u v = true → isCheck t x y = true → isCheck (!t) u v = true →
    (x = u + 1 ∨ u = x + 1) → (y = v + 1 ∨ v = y + 1) → M u y = M x v

/-- **Checks of the two types commute.** In the union of a region satisfying the corner
condition with a region separated from it, the checks of type `!t` overlap every check of type
`t` of the first region evenly. -/
theorem checkSupp_dot_checkSupp {t : Bool} {M O : Region} {c f : Site}
    (h4 : ∀ x y, uni M O x y = true → merged4 L x y = true) (hsep : Separated M O)
    (hcorner : CornerSelf M t) (hc : M c.1 c.2 = true) (hct : isCheck t c.1 c.2 = true)
    (hf : uni M O f.1 f.2 = true) (hft : isCheck (!t) f.1 f.2 = true) :
    vec L (checkSupp (uni M O) f) ⬝ᵥ vec L (checkSupp M c) = 0 := by
  obtain ⟨x, y⟩ := c
  obtain ⟨u, v⟩ := f
  dsimp only at hc hct hf hft
  have hc4 := h4 x y (by simp [uni, hc])
  obtain ⟨hx, hy, -, -⟩ := merged4_bounds hc4
  rw [vec_dot_checkSupp L hx hy (fun u v h _ => h4 u v (by simp [uni, h]))]
  have hpar : x % 2 ≠ u % 2 ∧ y % 2 ≠ v % 2 := by
    cases t <;> simp only [isCheck, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hct hft <;> omega
  have e1 : adj (x + 1, y) (u, v) = decide (u = x + 1 ∧ (v = y + 1 ∨ y = v + 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have e2 : adj (x - 1, y) (u, v) = decide (x = u + 1 ∧ (v = y + 1 ∨ y = v + 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have e3 : adj (x, y + 1) (u, v) = decide (v = y + 1 ∧ (u = x + 1 ∨ x = u + 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have e4 : adj (x, y - 1) (u, v) = decide (y = v + 1 ∧ (u = x + 1 ∨ x = u + 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have key : ∀ p q, (checkSupp (uni M O) (u, v) p q && (M p q && isQ p q)) =
      (adj (p, q) (u, v) && (M p q && isQ p q)) := by
    intro p q
    simp only [checkSupp, uni]
    cases M p q <;> cases O p q <;> cases isQ p q <;> cases adj (p, q) (u, v) <;> rfl
  simp only [key]
  by_cases hMf : M u v = true
  · have hm : ∀ p q, adj (p, q) (u, v) = true → adj (p, q) (x, y) = true →
        (M p q && isQ p q) = (M u y && isQ u y) := by
      intro p q h1 h2
      simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
      have hd : (p = u ∧ q = y) ∨ (p = x ∧ q = v) := by omega
      have hd1 : x = u + 1 ∨ u = x + 1 := by omega
      have hd2 : y = v + 1 ∨ v = y + 1 := by omega
      rcases hd with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hp, hq]
      · rw [hp, hq, hcorner x y u v hc hMf hct hft hd1 hd2]
        congr 1
        simp only [isQ]
        congr 1
        omega
    have hn : ∀ p q, adj (p, q) (x, y) = true →
        ind (adj (p, q) (u, v) && (M p q && isQ p q)) =
          ind (adj (p, q) (u, v)) * ind (M u y && isQ u y) := by
      intro p q h2
      rw [ind_and]
      cases h1 : adj (p, q) (u, v)
      · rfl
      · rw [hm p q h1 h2]
    rw [hn _ _ (adj_xp x y), hn _ _ (adj_xm hx y), hn _ _ (adj_yp x y), hn _ _ (adj_ym x hy),
      ← add_mul, ← add_mul, ← add_mul, e1, e2, e3, e4]
    have hu : u = x + 1 ∨ x = u + 1 ∨ (u ≠ x + 1 ∧ x ≠ u + 1) := by omega
    have hv : v = y + 1 ∨ y = v + 1 ∨ (v ≠ y + 1 ∧ y ≠ v + 1) := by omega
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
      simp (disch := omega) only [decide_eq_true, decide_eq_false] <;>
      exact mul_eq_zero_of_left (by decide) _
  · have hO : O u v = true := by simpa [uni, hMf] using hf
    have hz : ∀ p q, (adj (p, q) (u, v) && (M p q && isQ p q)) = false := by
      intro p q
      cases hp : M p q
      · simp
      · rw [hsep p q u v hp hO]; rfl
    simp [hz, ind]

theorem ind_add_self (b : Bool) : ind b + ind b = 0 := by
  cases b <;> decide

@[simp] theorem ind_false : ind false = 0 := rfl

@[simp] theorem ind_true : ind true = 1 := rfl

theorem ind_decide (p : Prop) [Decidable p] : ind (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [ind, h]

end Checks

/-! ### Stages and rounds on regions -/

section Stages

variable (L : ℕ)

/-- The generators of type `t` of a region: its checks of type `t` in the bounding box. -/
def gensOf (R : Region) (t : Bool) : List (Fin (N L) → F2) :=
  (sites (W L) (H L) fun x y => R x y && isCheck t x y).map fun c => vec L (checkSupp R c)

/-- Single-qubit operators on the qubits of the register in the region `B`. -/
def singlesOf (B : Region) : List (Fin (N L) → F2) :=
  ((List.finRange (N L)).filter fun i => B (site L i).1 (site L i).2).map fun i => Pi.single i 1

/-- The empty region. -/
def emptyR : Region := fun _ _ => false

/-- The region `B` for the type `t`, empty for the other type. -/
def onType (t : Bool) (B : Region) : Bool → Region := fun τ => if τ = t then B else emptyR

/-- **A stage on regions:** the checks of the region `R`, single-qubit generators of type `τ`
on the qubits of `ex τ` (freshly prepared qubits), and the logical representatives `lg`. -/
def stg (R : Region) (ex : Bool → Region) (lg : Bool → Fin (N L) → F2) : Stage (N L) where
  gens τ := gensOf L R τ ++ singlesOf L (ex τ)
  logical := lg

/-- The round measuring the checks of type `t` of the region `M`. -/
def measChecks (t : Bool) (M : Region) : Round (N L) := ⟨t, gensOf L M t⟩

/-- The round measuring every qubit of the region `B` in the basis of type `t`. -/
def measSingles (t : Bool) (B : Region) : Round (N L) := ⟨t, singlesOf L B⟩

/-- The region of the sites of a list. -/
def listR (Q : List Site) : Region := fun x y => Q.contains (x, y)

variable {L}

theorem mem_gensOf {R : Region} {t : Bool} {g : Fin (N L) → F2} :
    g ∈ gensOf L R t ↔ ∃ c : Site, c.1 < W L ∧ c.2 < H L ∧ R c.1 c.2 = true ∧
      isCheck t c.1 c.2 = true ∧ g = vec L (checkSupp R c) := by
  simp only [gensOf, List.mem_map, mem_sites, Bool.and_eq_true]
  constructor
  · rintro ⟨c, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨c, h1, h2, h3, h4, rfl⟩
  · rintro ⟨c, h1, h2, h3, h4, rfl⟩
    exact ⟨c, ⟨h1, h2, h3, h4⟩, rfl⟩

theorem mem_singlesOf {B : Region} {g : Fin (N L) → F2} :
    g ∈ singlesOf L B ↔ ∃ i, B (site L i).1 (site L i).2 = true ∧ g = Pi.single i 1 := by
  simp only [singlesOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

@[simp] theorem singlesOf_emptyR : singlesOf L emptyR = [] := by
  simp [singlesOf, emptyR]

theorem vec_eq_sum_single (P : Region) :
    vec L P = ∑ i ∈ Finset.univ.filter (fun i => P (site L i).1 (site L i).2 = true),
      Pi.single i 1 := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp [vec_apply, ind]

theorem vec_mem_span_singlesOf {P B : Region}
    (h : ∀ x y, merged4 L x y = true → isQ x y = true → P x y = true → B x y = true) :
    vec L P ∈ Submodule.span F2 {w | w ∈ singlesOf L B} := by
  rw [vec_eq_sum_single]
  refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_
  obtain ⟨-, -, h4, hq⟩ := (mem_gq L).1 (site_mem L i)
  exact mem_singlesOf.2 ⟨i, h _ _ h4 hq (Finset.mem_filter.1 hi).2, rfl⟩

theorem vec_checkSupp_mem_gensOf {R : Region} {t : Bool} {c : Site}
    (hR : R c.1 c.2 = true) (ht : isCheck t c.1 c.2 = true)
    (h4 : merged4 L c.1 c.2 = true) :
    vec L (checkSupp R c) ∈ gensOf L R t := by
  obtain ⟨-, -, hW, hH⟩ := merged4_bounds h4
  exact mem_gensOf.2 ⟨c, hW, hH, hR, ht, rfl⟩

theorem gens_le_combSpan (r : Round (N L)) (R : Region) (ex : Bool → Region)
    (lg : Bool → Fin (N L) → F2) (τ : Bool) :
    Submodule.span F2 {w | w ∈ gensOf L R τ} ≤ combSpan r (stg L R ex lg) τ :=
  Submodule.span_mono fun _ hw => List.mem_append_left _ (List.mem_append_left _ hw)

theorem ex_le_combSpan (r : Round (N L)) (R : Region) (ex : Bool → Region)
    (lg : Bool → Fin (N L) → F2) (τ : Bool) :
    Submodule.span F2 {w | w ∈ singlesOf L (ex τ)} ≤ combSpan r (stg L R ex lg) τ :=
  Submodule.span_mono fun _ hw => List.mem_append_left _ (List.mem_append_right _ hw)

theorem meas_le_combSpan (r : Round (N L)) (s : Stage (N L)) :
    Submodule.span F2 {w | w ∈ r.meas} ≤ combSpan r s r.typ :=
  Submodule.span_mono fun _ hw => List.mem_append_right _ (by simpa using hw)

theorem bool_cases_ne {τ t : Bool} (h : τ ≠ t) : τ = !t := by
  cases τ <;> cases t <;> simp_all

/-- **Preparing qubits.** Measuring the qubits of `B` (outside the region) in the basis of type
`t` adds them as single-qubit generators; nothing else changes. -/
theorem spanStep_prep {t : Bool} {R B : Region} {lg : Bool → Fin (N L) → F2}
    (hB : ∀ x y, merged4 L x y = true → isQ x y = true → B x y = true → R x y = false)
    (hl : ∀ i, B (site L i).1 (site L i).2 = true → lg (!t) i = 0) :
    SpanStep (measSingles L t B) (stg L R (fun _ => emptyR) lg) (stg L R (onType t B) lg) := by
  intro τ
  refine ⟨fun g hg => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · refine ⟨gens_le_combSpan _ _ _ _ _ (Submodule.subset_span hg), fun hτ m hm => ?_⟩
      obtain ⟨c, -, -, -, -, rfl⟩ := mem_gensOf.1 hg
      obtain ⟨i, hi, rfl⟩ := mem_singlesOf.1 hm
      obtain ⟨-, -, h4, hq⟩ := (mem_gq L).1 (site_mem L i)
      rw [vec_dot_single, vec_apply, checkSupp, hB _ _ h4 hq hi]
      rfl
    · by_cases hτ : τ = t
      · subst hτ
        simp only [onType, ite_true] at hg
        exact ⟨meas_le_combSpan (measSingles L τ B) _ (Submodule.subset_span hg),
          fun h => absurd rfl h⟩
      · simp [onType, hτ] at hg
  · rw [show (stg L R (fun _ => emptyR) lg).logical τ + (stg L R (onType t B) lg).logical τ = 0
      from F2.vec_add_self _]
    exact Submodule.zero_mem _
  · intro hτ m hm
    obtain ⟨i, hi, rfl⟩ := mem_singlesOf.1 hm
    change lg τ ⬝ᵥ Pi.single i 1 = 0
    rw [bool_cases_ne hτ]
    simpa [measSingles] using hl i hi

theorem checkSupp_uni_of_left {M O : Region} {c : Site} (hsep : Separated M O)
    (hc : M c.1 c.2 = true) (x y : ℕ) : checkSupp (uni M O) c x y = checkSupp M c x y := by
  simp only [checkSupp, uni]
  cases hO : O x y
  · simp
  · have h := hsep c.1 c.2 x y hc hO
    rw [adj_comm] at h
    simp [h]

/-- **Merging.** After the qubits of `B` were prepared in the basis of type `!t`, measuring the
checks of type `t` of the merged patch `M` gives the checks of `M` and of the untouched part
`O`. -/
theorem spanStep_merge {t : Bool} {R B M O : Region} {lg lg' : Bool → Fin (N L) → F2}
    (h4 : ∀ x y, uni M O x y = true → merged4 L x y = true)
    (hsep : Separated M O) (hcorner : CornerSelf M t)
    (hOR : ∀ x y, O x y = true → R x y = true) (hOB : Separated O B)
    (hqub : ∀ x y, merged4 L x y = true → isQ x y = true → uni M O x y = (R x y || B x y))
    (hdisj : ∀ x y, merged4 L x y = true → isQ x y = true → R x y = true → B x y = false)
    (hchk : ∀ x y, uni M O x y = true → isCheck (!t) x y = true → R x y = true)
    (hlt : lg t + lg' t ∈ combSpan (measChecks L t M) (stg L R (onType (!t) B) lg) t)
    (hlo : lg (!t) + lg' (!t) ∈ combSpan (measChecks L t M) (stg L R (onType (!t) B) lg) (!t))
    (hlc : ∀ c : Site, M c.1 c.2 = true → isCheck t c.1 c.2 = true →
      lg' (!t) ⬝ᵥ vec L (checkSupp M c) = 0) :
    SpanStep (measChecks L t M) (stg L R (onType (!t) B) lg)
      (stg L (uni M O) (fun _ => emptyR) lg') := by
  intro τ
  by_cases hτ : τ = t
  · obtain rfl := hτ
    refine ⟨fun g hg => ?_, hlt, fun h => absurd rfl h⟩
    have hg' : g ∈ gensOf L (uni M O) τ := by simpa [stg] using hg
    obtain ⟨c, hW, hH, hc, hct, rfl⟩ := mem_gensOf.1 hg'
    refine ⟨?_, fun h => absurd rfl h⟩
    by_cases hMc : M c.1 c.2 = true
    · rw [vec_ext L fun x y _ _ _ _ => checkSupp_uni_of_left hsep hMc x y]
      exact meas_le_combSpan (measChecks L τ M) _
        (Submodule.subset_span (mem_gensOf.2 ⟨c, hW, hH, hMc, hct, rfl⟩))
    · have hOc : O c.1 c.2 = true := by simpa [uni, hMc] using hc
      have he : vec L (checkSupp (uni M O) c) = vec L (checkSupp R c) := by
        refine vec_ext L fun x y _ _ hx4 hq => ?_
        simp only [checkSupp]
        rw [hqub x y hx4 hq]
        cases hB : B x y
        · simp
        · have h := hOB c.1 c.2 x y hOc hB
          rw [adj_comm] at h
          simp [h]
      rw [he]
      exact gens_le_combSpan _ _ _ _ _
        (Submodule.subset_span (mem_gensOf.2 ⟨c, hW, hH, hOR _ _ hOc, hct, rfl⟩))
  · obtain rfl := bool_cases_ne hτ
    refine ⟨fun g hg => ?_, hlo, fun _ m hm => ?_⟩
    · have hg' : g ∈ gensOf L (uni M O) (!t) := by simpa [stg] using hg
      obtain ⟨f, hW, hH, hf, hft, rfl⟩ := mem_gensOf.1 hg'
      refine ⟨?_, fun _ m hm => ?_⟩
      · have he : vec L (checkSupp (uni M O) f) =
            vec L (checkSupp R f) + vec L (checkSupp B f) := by
          rw [vec_add]
          refine vec_ext L fun x y _ _ hx4 hq => ?_
          simp only [checkSupp, rxor]
          rw [hqub x y hx4 hq]
          cases hR : R x y
          · simp
          · simp [hdisj x y hx4 hq hR]
        rw [he]
        refine add_mem (gens_le_combSpan _ _ _ _ _ (Submodule.subset_span
          (mem_gensOf.2 ⟨f, hW, hH, hchk _ _ hf hft, hft, rfl⟩))) ?_
        refine ex_le_combSpan _ _ _ _ _ ?_
        simp only [onType, ite_true]
        exact vec_mem_span_singlesOf fun x y _ _ h => by
          simp only [checkSupp, Bool.and_eq_true] at h
          exact h.1.1
      · obtain ⟨c, -, -, hc, hct, rfl⟩ := mem_gensOf.1 hm
        exact checkSupp_dot_checkSupp L h4 hsep hcorner hc hct hf hft
    · obtain ⟨c, -, -, hc, hct, rfl⟩ := mem_gensOf.1 hm
      exact hlc c hc hct

theorem isCheck_of_isQ {x y : ℕ} (hq : isQ x y = true) (s : Bool) : isCheck s x y = false := by
  simp only [isQ, beq_iff_eq] at hq
  cases s <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] <;> omega

theorem cut_qubit {R : Region} {Q : List Site} {t : Bool} {x y : ℕ} (hq : isQ x y = true) :
    cut R Q t x y = (R x y && !Q.contains (x, y)) := by
  simp [cut, isCheck_of_isQ hq]

theorem cut_le {R : Region} {Q : List Site} {t : Bool} {x y : ℕ} (h : cut R Q t x y = true) :
    R x y = true := by
  simp only [cut, Bool.and_eq_true] at h
  exact h.1.1

theorem cut_check {R : Region} {Q : List Site} {t : Bool} {x y : ℕ} (h : cut R Q t x y = true)
    (ht : isCheck (!t) x y = true) : ∀ q ∈ Q, adj (x, y) q = false := by
  intro q hq
  simp only [cut, Bool.and_eq_true, ht, Bool.true_and, Bool.not_eq_true',
    List.any_eq_false] at h
  simpa using h.2 q hq

/-- **Splitting.** Measuring the qubits of the cut `Q` in the basis of type `t` removes them,
together with the checks of the other type next to them. -/
theorem spanStep_split {t : Bool} {R : Region} {Q : List Site} {lg lg' : Bool → Fin (N L) → F2}
    (hlt : lg t + lg' t ∈
      combSpan (measSingles L t (listR Q)) (stg L R (fun _ => emptyR) lg) t)
    (hlo : lg (!t) + lg' (!t) ∈
      combSpan (measSingles L t (listR Q)) (stg L R (fun _ => emptyR) lg) (!t))
    (hlc : ∀ i, listR Q (site L i).1 (site L i).2 = true → lg' (!t) i = 0) :
    SpanStep (measSingles L t (listR Q)) (stg L R (fun _ => emptyR) lg)
      (stg L (cut R Q t) (fun _ => emptyR) lg') := by
  intro τ
  by_cases hτ : τ = t
  · obtain rfl := hτ
    refine ⟨fun g hg => ?_, hlt, fun h => absurd rfl h⟩
    have hg' : g ∈ gensOf L (cut R Q τ) τ := by simpa [stg] using hg
    obtain ⟨c, hW, hH, hc, hct, rfl⟩ := mem_gensOf.1 hg'
    refine ⟨?_, fun h => absurd rfl h⟩
    have he : vec L (checkSupp (cut R Q τ) c) =
        vec L (checkSupp R c) + vec L (fun x y => checkSupp R c x y && listR Q x y) := by
      rw [vec_add]
      refine vec_ext L fun x y _ _ _ hq => ?_
      simp only [checkSupp, rxor, listR, cut_qubit hq]
      cases R x y <;> cases isQ x y <;> cases adj (x, y) c <;> cases Q.contains (x, y) <;> rfl
    rw [he]
    refine add_mem (gens_le_combSpan _ _ _ _ _ (Submodule.subset_span
      (mem_gensOf.2 ⟨c, hW, hH, cut_le hc, hct, rfl⟩))) ?_
    refine meas_le_combSpan (measSingles L τ (listR Q)) _ ?_
    exact vec_mem_span_singlesOf fun x y _ _ h => by
      simp only [Bool.and_eq_true] at h
      exact h.2
  · obtain rfl := bool_cases_ne hτ
    refine ⟨fun g hg => ?_, hlo, fun _ m hm => ?_⟩
    · have hg' : g ∈ gensOf L (cut R Q t) (!t) := by simpa [stg] using hg
      obtain ⟨f, hW, hH, hf, hft, rfl⟩ := mem_gensOf.1 hg'
      have hadj := cut_check hf hft
      have hQ : ∀ x y, adj (x, y) f = true → Q.contains (x, y) = false := by
        intro x y ha
        by_contra hc
        rw [Bool.not_eq_false, List.contains_iff_mem] at hc
        have := hadj _ hc
        rw [adj_comm] at this
        exact absurd ha (by simp [this])
      refine ⟨?_, fun _ m hm => ?_⟩
      · have he : vec L (checkSupp (cut R Q t) f) = vec L (checkSupp R f) := by
          refine vec_ext L fun x y _ _ _ hq => ?_
          simp only [checkSupp, cut_qubit hq]
          cases ha : adj (x, y) f
          · simp
          · rw [hQ x y ha]
            simp
        rw [he]
        exact gens_le_combSpan _ _ _ _ _ (Submodule.subset_span
          (mem_gensOf.2 ⟨f, hW, hH, cut_le hf, hft, rfl⟩))
      · obtain ⟨i, hi, rfl⟩ := mem_singlesOf.1 hm
        obtain ⟨-, -, -, hq⟩ := (mem_gq L).1 (site_mem L i)
        rw [vec_dot_single, vec_apply]
        simp only [listR] at hi
        have hi' : site L i ∈ Q := by simpa using hi
        simp [checkSupp, cut_qubit hq, hi', ind]
    · obtain ⟨i, hi, rfl⟩ := mem_singlesOf.1 hm
      change lg' (!t) ⬝ᵥ Pi.single i 1 = 0
      simpa using hlc i hi

/-- **Relabelling.** A round measuring nothing, which only replaces the logical
representatives by equivalent ones. -/
theorem spanStep_relabel {R : Region} {lg lg' : Bool → Fin (N L) → F2}
    (h : ∀ τ, lg τ + lg' τ ∈ Submodule.span F2 {w | w ∈ gensOf L R τ}) :
    SpanStep (⟨true, []⟩ : Round (N L)) (stg L R (fun _ => emptyR) lg)
      (stg L R (fun _ => emptyR) lg') := by
  intro τ
  refine ⟨fun g hg => ⟨Submodule.subset_span (List.mem_append_left _ hg), fun _ m hm => ?_⟩,
    gens_le_combSpan _ _ _ _ _ (h τ), fun _ m hm => ?_⟩
  · simp at hm
  · simp at hm

end Stages

/-! ### Diagonal closedness and segments -/

theorem or_of_not_left {A B : Prop} (_ : ¬A) (hb : B) : A ∨ B := Or.inr hb

theorem or_of_not_imp {A B : Prop} (hb : ¬A → B) : A ∨ B :=
  (Classical.em A).elim Or.inl fun h => Or.inr (hb h)

/-- Prove a disjunction of linear conditions by `omega`, one disjunct at a time: a disjunct
that holds closes the goal, a disjunct that `omega` refutes is dropped, and any other one is
kept as a negated hypothesis. A single `omega` call on the whole disjunction splits the negation
of every disjunct at once, which is exponential in their number. -/
syntax "pick_disj" : tactic
macro_rules
  | `(tactic| pick_disj) => `(tactic| first
    | (left; omega)
    | (refine or_of_not_left (fun hA => by omega) ?_; pick_disj)
    | (refine or_of_not_imp fun hA => ?_; pick_disj)
    | omega)

/-- A region is diagonally closed when two diagonal check sites in it always have both of
their common neighbours in it. -/
def DiagClosed (M : Region) : Prop :=
  ∀ x y u v, M x y = true → M u v = true → isQ x y = false →
    (x = u + 1 ∨ u = x + 1) → (y = v + 1 ∨ v = y + 1) → M u y = true ∧ M x v = true

theorem DiagClosed.cornerSelf {M : Region} (h : DiagClosed M) (t : Bool) : CornerSelf M t := by
  intro x y u v hc hf hct _ hd1 hd2
  have hq : isQ x y = false := by
    simp only [isQ, beq_eq_false_iff_ne]
    cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hct <;> omega
  obtain ⟨h1, h2⟩ := h x y u v hc hf hq hd1 hd2
  rw [h1, h2]

/-- The horizontal segment of sites `(x₀ + 2i, y₀)`, `i < k`. -/
def hseg (x0 y0 k : ℕ) : Region := fun x y =>
  decide (y = y0 ∧ x0 ≤ x ∧ x < x0 + 2 * k ∧ x % 2 = x0 % 2)

/-- The vertical segment of sites `(x₀, y₀ + 2i)`, `i < k`. -/
def vseg (x0 y0 k : ℕ) : Region := fun x y =>
  decide (x = x0 ∧ y0 ≤ y ∧ y < y0 + 2 * k ∧ y % 2 = y0 % 2)

/-- Close a goal `Σ ind (decide pᵢ) = Σ ind (decide qⱼ)` in `F2` by cases and `omega`. -/
macro "ind_omega" : tactic => `(tactic| (
  simp only [ind_decide] <;> split_ifs <;> (try simp only [a_def, b_def] at *) <;>
    first | decide | (exfalso; omega)))

section SegmentParity

variable (L : ℕ)

/-- **A horizontal segment against a check of its row type**: the overlap is odd exactly at
the two checks just beyond its ends. -/
theorem hseg_dot_checkSupp {M : Region} {x0 y0 k x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hM4 : ∀ u v, M u v = true → isQ u v = true → merged4 L u v = true)
    (hsub : ∀ u v, hseg x0 y0 k u v = true → M u v = true)
    (hq0 : (x0 + y0) % 2 = 1) (hpy : y % 2 = y0 % 2) :
    vec L (hseg x0 y0 k) ⬝ᵥ vec L (checkSupp M (x, y)) =
      ind (decide (y = y0 ∧ x + 1 = x0 ∧ 1 ≤ k)) +
        ind (decide (y = y0 ∧ x + 1 = x0 + 2 * k ∧ 1 ≤ k)) := by
  rw [vec_dot_checkSupp L hx hy hM4]
  have key : ∀ u v, (hseg x0 y0 k u v && (M u v && isQ u v)) = hseg x0 y0 k u v := by
    intro u v
    cases h : hseg x0 y0 k u v
    · rfl
    · have hQ : isQ u v = true := by
        simp only [hseg, decide_eq_true_eq] at h
        simp only [isQ, beq_iff_eq]; omega
      simp [hsub u v h, hQ]
  simp only [key]
  simp only [hseg]
  ind_omega

/-- **A vertical segment against a check of its column type.** -/
theorem vseg_dot_checkSupp {M : Region} {x0 y0 k x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hM4 : ∀ u v, M u v = true → isQ u v = true → merged4 L u v = true)
    (hsub : ∀ u v, vseg x0 y0 k u v = true → M u v = true)
    (hq0 : (x0 + y0) % 2 = 1) (hpx : x % 2 = x0 % 2) :
    vec L (vseg x0 y0 k) ⬝ᵥ vec L (checkSupp M (x, y)) =
      ind (decide (x = x0 ∧ y + 1 = y0 ∧ 1 ≤ k)) +
        ind (decide (x = x0 ∧ y + 1 = y0 + 2 * k ∧ 1 ≤ k)) := by
  rw [vec_dot_checkSupp L hx hy hM4]
  have key : ∀ u v, (vseg x0 y0 k u v && (M u v && isQ u v)) = vseg x0 y0 k u v := by
    intro u v
    cases h : vseg x0 y0 k u v
    · rfl
    · have hQ : isQ u v = true := by
        simp only [vseg, decide_eq_true_eq] at h
        simp only [isQ, beq_iff_eq]; omega
      simp [hsub u v h, hQ]
  simp only [key]
  simp only [vseg]
  ind_omega

end SegmentParity

/-! ### Rectangles of checks -/

theorem xor_eq_true_iff' (p q : Bool) : (xor p q = true) ↔ ¬(p = true ↔ q = true) := by
  cases p <;> cases q <;> simp

/-- The sites `z₀ + 2i`, `i < k`, of a line. -/
abbrev ivl (z0 k z : ℕ) : Prop := z0 ≤ z ∧ z < z0 + 2 * k ∧ z % 2 = z0 % 2

/-- The rectangle of sites `(x₀ + 2i, y₀ + 2j)`, `i < kx`, `j < ky`. -/
def rect (x0 y0 kx ky : ℕ) : Region := fun x y => decide (ivl x0 kx x) && decide (ivl y0 ky y)

/-- The boundary of the rectangle `rect x₀ y₀ kx ky` of checks: two columns and two rows. -/
def rectBd (x0 y0 kx ky : ℕ) : Region := fun x y =>
  vseg (x0 - 1) y0 ky x y || vseg (x0 + 2 * kx - 1) y0 ky x y || hseg x0 (y0 - 1) kx x y ||
    hseg x0 (y0 + 2 * ky - 1) kx x y

theorem nb_vert {t : Bool} {x0 y0 x y : ℕ} (h0 : isCheck t x0 y0 = true)
    (hx : x % 2 = x0 % 2) : nbA t x y = (x, y - 1) ∧ nbB t x y = (x, y + 1) := by
  cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h0 <;> simp only [nbA, nbB] <;> split_ifs <;> simp <;> omega

theorem nb_horiz {t : Bool} {x0 y0 x y : ℕ} (h0 : isCheck t x0 y0 = true)
    (hx : x % 2 ≠ x0 % 2) : nbA t x y = (x - 1, y) ∧ nbB t x y = (x + 1, y) := by
  cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h0 <;> simp only [nbA, nbB] <;> split_ifs <;> simp <;> omega

theorem xor_rect {t : Bool} {x0 y0 kx ky x y : ℕ} (hq : isQ x y = true) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h0 : isCheck t x0 y0 = true) (hx0 : 1 ≤ x0) (hy0 : 1 ≤ y0) (hkx : 1 ≤ kx) (hky : 1 ≤ ky) :
    xor (rect x0 y0 kx ky (nbA t x y).1 (nbA t x y).2)
      (rect x0 y0 kx ky (nbB t x y).1 (nbB t x y).2) = rectBd x0 y0 kx ky x y := by
  have hp0 : (x0 + y0) % 2 = 0 := by
    cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h0 <;> omega
  simp only [isQ, beq_iff_eq] at hq
  by_cases hxp : x % 2 = x0 % 2
  · obtain ⟨h1, h2⟩ := nb_vert (y := y) h0 hxp
    rw [h1, h2]
    simp only [rect, rectBd]
    by_cases hI : ivl x0 kx x
    · have hv1 : vseg (x0 - 1) y0 ky x y = false := by
        simp only [vseg, decide_eq_false_iff_not]; omega
      have hv2 : vseg (x0 + 2 * kx - 1) y0 ky x y = false := by
        simp only [vseg, decide_eq_false_iff_not]; omega
      rw [hv1, hv2, Bool.eq_iff_iff, xor_eq_true_iff']
      simp only [ivl] at hI
      simp only [ivl, hseg, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hr : rectBd x0 y0 kx ky x y = false := by
        simp only [ivl] at hI
        simp only [rectBd, vseg, hseg, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [rectBd] at hr
      rw [hr, decide_eq_false hI]
      rfl
  · obtain ⟨h1, h2⟩ := nb_horiz (y := y) h0 hxp
    rw [h1, h2]
    simp only [rect, rectBd]
    by_cases hJ : ivl y0 ky y
    · have hh1 : hseg x0 (y0 - 1) kx x y = false := by
        simp only [hseg, decide_eq_false_iff_not]; omega
      have hh2 : hseg x0 (y0 + 2 * ky - 1) kx x y = false := by
        simp only [hseg, decide_eq_false_iff_not]; omega
      rw [hh1, hh2, Bool.eq_iff_iff, xor_eq_true_iff']
      simp only [ivl] at hJ
      simp only [ivl, vseg, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hr : rectBd x0 y0 kx ky x y = false := by
        simp only [ivl] at hJ
        simp only [rectBd, vseg, hseg, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [rectBd] at hr
      rw [hr, decide_eq_false hJ]
      simp

theorem isCheck_of_rect {t : Bool} {x0 y0 kx ky x y : ℕ} (h0 : isCheck t x0 y0 = true)
    (h : rect x0 y0 kx ky x y = true) : isCheck t x y = true := by
  simp only [rect, ivl, Bool.and_eq_true, decide_eq_true_eq] at h
  cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h0 ⊢ <;> omega

/-- **The sum of a rectangle of checks** of type `t` in `R` is supported on the part in `R` of
the boundary of the rectangle. -/
theorem rectBd_mem_span (L : ℕ) {R : Region} {t : Bool} {x0 y0 kx ky : ℕ}
    (h0 : isCheck t x0 y0 = true) (hx0 : 1 ≤ x0) (hy0 : 1 ≤ y0) (hkx : 1 ≤ kx) (hky : 1 ≤ ky)
    (hR : ∀ x y, rect x0 y0 kx ky x y = true → R x y = true ∧ merged4 L x y = true) :
    vec L (fun x y => R x y && rectBd x0 y0 kx ky x y) ∈
      Submodule.span F2 {w | w ∈ gensOf L R t} := by
  have he : vec L (bdry R t (rect x0 y0 kx ky)) =
      vec L (fun x y => R x y && rectBd x0 y0 kx ky x y) := by
    refine vec_ext L fun x y _ _ h4 hq => ?_
    obtain ⟨hx, hy, -, -⟩ := merged4_bounds h4
    simp only [bdry, hq, Bool.and_true, xor_rect hq hx hy h0 hx0 hy0 hkx hky]
  rw [← he, ← sum_checkSupp L (fun x y h => ⟨isCheck_of_rect h0 h,
    (merged4_bounds (hR x y h).2).2.2.1, (merged4_bounds (hR x y h).2).2.2.2⟩)]
  refine Submodule.sum_mem _ fun c hc => Submodule.subset_span ?_
  have hc' := (Finset.mem_filter.1 hc).2
  exact vec_checkSupp_mem_gensOf (hR _ _ hc').1 (isCheck_of_rect h0 hc') (hR _ _ hc').2

end PatchRotation
