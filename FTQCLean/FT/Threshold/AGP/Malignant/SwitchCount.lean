/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockRestCert

/-!
# Malignant pairs of the switch exRec

In the simulation of Aliferis, Gottesman and Preskill (AGP, arXiv:quant-ph/0504218, §§7–8) an
ancilla is verified and kept only if it passes; the choice of the accepted attempt is noiseless
classical routing, and the next location on the chosen block is a rest, its **switch** (in an EC
gadget, the rests of the verified ancillas while their verifiers are measured, `AGP.ec`). One
level down, the exRec of a switch consists of the leading EC gadgets of the `N` links of the
attempts (`142` locations each, those of the attempt `j` from `142 j` on), the seven switch
locations and the trailing EC gadget (`149` locations from `142 N` on), `142 N + 149` locations in
all.

With the selection `σ`, the frame circuit of the path of `σ` — its leading EC gadget, the switch
locations and the trailing EC gadget — is the rest exRec (`AGP.OneBlock.restSpec`). The leading
EC gadgets of the other attempts act on blocks that the switch discards. The selection is a
decoded record, an input of the exRec. So a set of locations is **malignant**
(`AGP.Switch.IsMalignant`, Definition 14.7) when, for some selection, its locations on the path of
that selection form a malignant set of the rest exRec.

## Main statements

* `AGP.OneBlock.Spec.sum_deg_eq_headCount`: the number of malignant pairs whose first location is
  below `m`, from the certificate and the head count `MaskCount.headCount` of the masks.
* `AGP.Switch.isMalignant_pair_iff`: a pair is malignant exactly when both locations lie on one
  path and form a malignant pair there; two locations in the leading EC gadgets of two attempts
  never do, since no single location is malignant.
* `AGP.Switch.card_malignantPairs`: **the switch exRec with `N` attempts has `7 950 N + 3 269`
  malignant pairs**. Each attempt contributes the `7 950` pairs of the rest exRec with their first
  location in the leading EC, and the `3 269` pairs after it are shared by all attempts.

The exRec of a switch is analysed in the Pauli-frame model with the selection as a decoded input.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 14.7, §14.7.4.
-/

namespace AGP

namespace OneBlock

open Finset MaskCount

namespace Spec

variable {D : Spec} {KX KZ : List ℕ} {K : ℕ}

open scoped Classical in
/-- The **upper degree** of the location `a`: the number of later locations `b` with which it
forms a malignant pair. -/
noncomputable def deg (D : Spec) (a : ℕ) : ℕ :=
  ((range D.n).filter fun b => a < b ∧ D.IsMalignant {a, b}).card

open scoped Classical in
/-- The number of malignant pairs whose first location is below `m` is the sum of the upper
degrees below `m`. -/
theorem sum_deg_eq_card (D : Spec) {m : ℕ} (hm : m ≤ D.n) :
    ∑ a ∈ range m, D.deg a = ((range D.n ×ˢ range D.n).filter
      fun q => q.1 < m ∧ q.1 < q.2 ∧ D.IsMalignant {q.1, q.2}).card := by
  rw [Finset.card_filter, Finset.sum_product]
  have hsplit : range D.n = range m ∪ (range D.n \ range m) := by
    rw [Finset.union_sdiff_of_subset (Finset.range_subset_range.mpr hm)]
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, ← hsplit]
  have h0 : ∑ a ∈ range D.n \ range m, ∑ b ∈ range D.n,
      (if a < m ∧ a < b ∧ D.IsMalignant {a, b} then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at ha
    rw [ite_eq_right_iff]
    exact fun h => absurd h.1 ha.2
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [deg, Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mem_range] at ha
  simp only [ha, true_and]

open scoped Classical in
/-- **The number of malignant pairs with their first location below `m`** is the head count of the
mask list. -/
theorem sum_deg_eq_headCount (hs : D.Struct) (hc : D.check KX KZ K = true) {m : ℕ}
    (hm : m ≤ D.n) :
    ∑ a ∈ range m, D.deg a = headCount maskTest m (D.maskList KX KZ) := by
  rw [sum_deg_eq_card D hm, headCount_eq_card maskTest (0, 0), length_maskList hs]
  refine card_filter_range_product_congr fun a b ha hb => and_congr_right fun _ =>
    and_congr_right fun hlt => ?_
  rw [isMalignant_pair_iff hs (inputs_of_check hc) (Nat.ne_of_lt hlt), maskTest_iff hs hc ha hb]

open scoped Classical in
/-- The sum of all upper degrees is the number of malignant pairs. -/
theorem sum_deg_eq_K (hs : D.Struct) (hc : D.check KX KZ K = true) :
    ∑ a ∈ range D.n, D.deg a = K := by
  rw [sum_deg_eq_card D le_rfl, ← card_malignantPairs hs hc]
  refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
  rw [Finset.mem_product, Finset.mem_range] at hq
  simp only [hq.1, true_and]

end Spec

open scoped Classical in
/-- **The upper degrees of the rest exRec** sum to `7 950` over the leading EC and to `11 219` over
all locations. -/
theorem sum_deg_rest : ∑ a ∈ range 142, restSpec.deg a = 7950 ∧
    ∑ a ∈ range 291, restSpec.deg a = 11219 := by
  refine ⟨?_, ?_⟩
  · rw [Spec.sum_deg_eq_headCount struct_rest check_rest (by rw [n_restSpec]; omega),
      headCount_rest]
  · have h := Spec.sum_deg_eq_K struct_rest check_rest
    rwa [n_restSpec] at h

end OneBlock

namespace Switch

open Finset OneBlock

/-! ### Paths -/

/-- **The location on the path of the attempt `σ`** that is the location `x` of the rest exRec:
the location `x` of the leading EC gadget of `σ` for `x < 142`, the location `x - 142` after the
leading EC gadgets otherwise. -/
def path (N σ x : ℕ) : ℕ :=
  if x < 142 then 142 * σ + x else 142 * N + (x - 142)

/-- The coordinate of a location on a path through it. -/
def coord (N l : ℕ) : ℕ :=
  if l < 142 * N then l % 142 else 142 + (l - 142 * N)

/-- The location `l` lies on the path of the attempt `σ`: in its leading EC gadget, or after the
leading EC gadgets. -/
def OnPath (N σ l : ℕ) : Prop :=
  (l < 142 * N ∧ l / 142 = σ) ∨ 142 * N ≤ l

variable {N σ : ℕ}

/-- The locations of a path are locations of the exRec. -/
theorem path_lt (hσ : σ < N) {x : ℕ} (hx : x < 291) : path N σ x < 142 * N + 149 := by
  unfold path
  split_ifs <;> omega

/-- The location `x` of a path lies on it. -/
theorem onPath_path {x : ℕ} (hx : x < 291) : OnPath N σ (path N σ x) := by
  unfold OnPath path
  split_ifs <;> omega

/-- The coordinate of the location `x` of a path is `x`. -/
theorem coord_path (hσ : σ < N) {x : ℕ} (hx : x < 291) : coord N (path N σ x) = x := by
  unfold coord path
  split_ifs <;> omega

/-- A location on a path is the location of its coordinate. -/
theorem path_coord {l : ℕ} (hl : l < 142 * N + 149) (h : OnPath N σ l) :
    path N σ (coord N l) = l := by
  unfold OnPath at h
  unfold coord path
  split_ifs <;> omega

/-- The coordinate of a location is a location of the rest exRec. -/
theorem coord_lt {l : ℕ} (hl : l < 142 * N + 149) : coord N l < 291 := by
  unfold coord
  split_ifs <;> omega

/-- A path keeps the order of the locations. -/
theorem path_lt_path_iff (hσ : σ < N) {x y : ℕ} (hx : x < 291) (hy : y < 291) :
    path N σ x < path N σ y ↔ x < y := by
  unfold path
  split_ifs <;> omega

/-! ### Malignant sets -/

/-- **A malignant set of locations of the switch exRec** with `N` attempts (Definition 14.7): for
some selection `σ`, its locations on the path of `σ` form a malignant set of the rest exRec, the
frame circuit of that path. -/
def IsMalignant (N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ σ < N, restSpec.IsMalignant ((range 291).filter fun x => path N σ x ∈ S)

/-- A set of locations containing a malignant set is malignant. -/
theorem IsMalignant.mono {S T : Finset ℕ} (h : IsMalignant N S) (hST : S ⊆ T) :
    IsMalignant N T := by
  obtain ⟨σ, hσ, h⟩ := h
  exact ⟨σ, hσ, Spec.IsMalignant.mono _ h fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hST hx.2⟩⟩

/-- No single location of the rest exRec is malignant. -/
theorem not_isMalignant_rest_singleton {x : ℕ} (hx : x < 291) :
    ¬ restSpec.IsMalignant {x} :=
  Spec.not_isMalignant_singleton struct_rest check_rest (by rw [n_restSpec]; exact hx)

/-- A malignant set of the rest exRec within a singleton is impossible. -/
theorem not_isMalignant_rest_of_subset {T : Finset ℕ} {x : ℕ} (hx : x < 291) (hT : T ⊆ {x}) :
    ¬ restSpec.IsMalignant T :=
  fun h => not_isMalignant_rest_singleton hx (Spec.IsMalignant.mono _ h hT)

/-- **A malignant pair of the switch exRec** lies on one path and forms a malignant pair of the
rest exRec there. -/
theorem isMalignant_pair_iff {a b : ℕ} (ha : a < 142 * N + 149) (hb : b < 142 * N + 149) :
    IsMalignant N {a, b} ↔
      ∃ σ < N, OnPath N σ a ∧ OnPath N σ b ∧ restSpec.IsMalignant {coord N a, coord N b} := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hsub : ∀ x ∈ (range 291).filter fun x => path N σ x ∈ ({a, b} : Finset ℕ),
        (OnPath N σ a ∧ x = coord N a) ∨ (OnPath N σ b ∧ x = coord N b) := by
      intro x hx
      rw [mem_filter, mem_range, mem_insert, mem_singleton] at hx
      rcases hx.2 with h' | h'
      · exact Or.inl ⟨h' ▸ onPath_path hx.1, by rw [← h', coord_path hσ hx.1]⟩
      · exact Or.inr ⟨h' ▸ onPath_path hx.1, by rw [← h', coord_path hσ hx.1]⟩
    by_cases hpa : OnPath N σ a
    · by_cases hpb : OnPath N σ b
      · refine ⟨σ, hσ, hpa, hpb, Spec.IsMalignant.mono _ h fun x hx => ?_⟩
        rcases hsub x hx with h' | h' <;> simp [h'.2]
      · refine absurd h (not_isMalignant_rest_of_subset (coord_lt ha) fun x hx => ?_)
        rcases hsub x hx with h' | h'
        · simp [h'.2]
        · exact absurd h'.1 hpb
    · by_cases hpb : OnPath N σ b
      · refine absurd h (not_isMalignant_rest_of_subset (coord_lt hb) fun x hx => ?_)
        rcases hsub x hx with h' | h'
        · exact absurd h'.1 hpa
        · simp [h'.2]
      · refine absurd h (not_isMalignant_rest_of_subset (coord_lt ha) fun x hx => ?_)
        rcases hsub x hx with h' | h'
        · exact absurd h'.1 hpa
        · exact absurd h'.1 hpb
  · rintro ⟨σ, hσ, hpa, hpb, h⟩
    refine ⟨σ, hσ, Spec.IsMalignant.mono _ h fun x hx => ?_⟩
    rw [mem_insert, mem_singleton] at hx
    rw [mem_filter, mem_range, mem_insert, mem_singleton]
    rcases hx with rfl | rfl
    · exact ⟨coord_lt ha, Or.inl (path_coord ha hpa)⟩
    · exact ⟨coord_lt hb, Or.inr (path_coord hb hpb)⟩

/-! ### The count -/

/-- The attempt through whose path the location `a` is counted. -/
def sel (N a : ℕ) : ℕ :=
  if a < 142 * N then a / 142 else 0

/-- The attempt through whose path a location is counted is an attempt. -/
theorem sel_lt (hN : 0 < N) (a : ℕ) : sel N a < N := by
  unfold sel
  split_ifs <;> omega

/-- A location lies on the path through which it is counted. -/
theorem onPath_sel {a : ℕ} : OnPath N (sel N a) a := by
  unfold OnPath sel
  split_ifs <;> omega

open scoped Classical in
/-- **The later partners of a location** of the switch exRec correspond, along the path through
it, to the later partners of its coordinate in the rest exRec. -/
theorem card_partners (hN : 0 < N) {a : ℕ} (ha : a < 142 * N + 149) :
    ((range (142 * N + 149)).filter fun b => a < b ∧ IsMalignant N {a, b}).card =
      restSpec.deg (coord N a) := by
  have hσ := sel_lt hN a
  have hca := coord_lt ha
  have hpa : path N (sel N a) (coord N a) = a := path_coord ha onPath_sel
  rw [Spec.deg, n_restSpec]
  have heq : (range (142 * N + 149)).filter (fun b => a < b ∧ IsMalignant N {a, b}) =
      ((range 291).filter fun b => coord N a < b ∧ restSpec.IsMalignant {coord N a, b}).image
        (path N (sel N a)) := by
    ext b
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hb, hab, h⟩
      obtain ⟨σ, hσ', hpa', hpb, h⟩ := (isMalignant_pair_iff ha hb).mp h
      have hpb' : OnPath N (sel N a) b := by
        unfold OnPath sel at *
        split_ifs <;> omega
      have hpbb : path N (sel N a) (coord N b) = b := path_coord hb hpb'
      refine ⟨coord N b, ⟨coord_lt hb, ?_, h⟩, hpbb⟩
      rw [← path_lt_path_iff hσ hca (coord_lt hb), hpa, hpbb]
      exact hab
    · rintro ⟨b', ⟨hb', hab, h⟩, rfl⟩
      refine ⟨path_lt hσ hb', ?_, ?_⟩
      · have h' := (path_lt_path_iff hσ hca hb').mpr hab
        rwa [hpa] at h'
      · refine (isMalignant_pair_iff ha (path_lt hσ hb')).mpr
          ⟨sel N a, hσ, onPath_sel, onPath_path hb', ?_⟩
        rwa [coord_path hσ hb']
  rw [heq, card_image_of_injOn]
  intro x hx y hy hxy
  rw [coe_filter] at hx hy
  have hx' := hx.1
  have hy' := hy.1
  rw [mem_range] at hx' hy'
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (ne_of_lt ((path_lt_path_iff hσ hx' hy').mpr h))
  · exact h
  · exact absurd hxy (ne_of_gt ((path_lt_path_iff hσ hy' hx').mpr h))

/-- A sum over `N` copies of the leading EC gadgets is `N` times the sum over one. -/
theorem sum_range_mul_mod (f : ℕ → ℕ) (N : ℕ) :
    ∑ a ∈ range (142 * N), f (a % 142) = N * ∑ i ∈ range 142, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 142 * (N + 1) = 142 * N + 142 by omega, sum_range_add, ih, add_mul, one_mul]
    refine congrArg (N * ∑ i ∈ range 142, f i + ·) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    rw [show (142 * N + i) % 142 = i by omega]

open scoped Classical in
/-- **The switch exRec with `N` attempts has `7 950 N + 3 269` malignant pairs** of locations
among its `142 N + 149`. -/
theorem card_malignantPairs (hN : 0 < N) :
    ((range (142 * N + 149) ×ˢ range (142 * N + 149)).filter fun q =>
      q.1 < q.2 ∧ IsMalignant N {q.1, q.2}).card = 7950 * N + 3269 := by
  rw [card_filter, sum_product]
  have hfib : ∀ a ∈ range (142 * N + 149), (∑ b ∈ range (142 * N + 149),
      if a < b ∧ IsMalignant N {a, b} then 1 else 0) = restSpec.deg (coord N a) := by
    intro a ha
    rw [← card_partners hN (mem_range.mp ha), card_filter]
  rw [sum_congr rfl hfib, sum_range_add]
  have h1 : ∑ a ∈ range (142 * N), restSpec.deg (coord N a) =
      N * ∑ i ∈ range 142, restSpec.deg i := by
    rw [← sum_range_mul_mod]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    simp only [coord, ha, ↓reduceIte]
  have h2 : ∑ i ∈ range 149, restSpec.deg (coord N (142 * N + i)) =
      ∑ i ∈ range 149, restSpec.deg (142 + i) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [coord, show ¬ 142 * N + i < 142 * N by omega, ↓reduceIte]
    rw [show 142 + (142 * N + i - 142 * N) = 142 + i by omega]
  have h3 := sum_deg_rest.2
  rw [show 291 = 142 + 149 from rfl, sum_range_add, sum_deg_rest.1] at h3
  rw [h1, h2, sum_deg_rest.1]
  omega

end Switch

end AGP
