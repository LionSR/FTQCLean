/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchRestCert

/-!
# Malignant pairs of the switch exRec

A switch location (`AGP.switchOp`) reads the `N` links of the attempts of a verified ancilla and
their decoded records, and puts the link of the selected attempt `σ` on its output. Its exRec
(Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218, §5, for this added location) consists
of the leading EC gadgets of the `N` links (`156` locations each, those of the attempt `j` from
`156 j` on), the seven switch locations and the trailing EC gadget (`163` locations from `156 N`
on), `156 N + 163` locations in all.

With the selection `σ`, the frame circuit of the path of `σ` — its leading EC gadget, the switch
locations and the trailing EC gadget — is the rest exRec with switch locations
(`AGP.OneBlock.restSSpec`), since a switch location has the steps of a rest. The leading EC
gadgets of the other attempts act on blocks that the switch discards. The selection is a decoded
record, an input of the exRec. So a set of locations is **malignant** (`AGP.Switch.IsMalignant`,
Definition 14.7) when, for some selection, its locations on the path of that selection form a
malignant set of the rest exRec.

## Main statements

* `AGP.Switch.isMalignant_pair_iff`: a pair is malignant exactly when both locations lie on one
  path and form a malignant pair there; two locations in the leading EC gadgets of two attempts
  never do, since no single location is malignant.
* `AGP.Switch.card_malignantPairs`: **the switch exRec with `N` attempts has `10 236 N + 4 381`
  malignant pairs**. Each attempt contributes the `10 236` pairs of the rest exRec with their
  first location in the leading EC, and the `4 381` pairs after it are shared by all attempts.

**Scope restriction (switch location):** the switch is a location added to AGP's gadgets, not
part of AGP's circuit, and its exRec is analysed in the Pauli-frame model with the selection as a
decoded input.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 14.7, §14.7.4.
-/

namespace AGP

namespace Switch

open Finset OneBlock

/-! ### Paths -/

/-- **The location on the path of the attempt `σ`** that is the location `x` of the rest exRec with
switch locations: the location `x` of the leading EC gadget of `σ` for `x < 156`, the location
`x - 156` after the leading EC gadgets otherwise. -/
def path (N σ x : ℕ) : ℕ :=
  if x < 156 then 156 * σ + x else 156 * N + (x - 156)

/-- The coordinate of a location on a path through it. -/
def coord (N l : ℕ) : ℕ :=
  if l < 156 * N then l % 156 else 156 + (l - 156 * N)

/-- The location `l` lies on the path of the attempt `σ`: in its leading EC gadget, or after the
leading EC gadgets. -/
def OnPath (N σ l : ℕ) : Prop :=
  (l < 156 * N ∧ l / 156 = σ) ∨ 156 * N ≤ l

variable {N σ : ℕ}

/-- The locations of a path are locations of the exRec. -/
theorem path_lt (hσ : σ < N) {x : ℕ} (hx : x < 319) : path N σ x < 156 * N + 163 := by
  unfold path
  split_ifs <;> omega

/-- The location `x` of a path lies on it. -/
theorem onPath_path {x : ℕ} (hx : x < 319) : OnPath N σ (path N σ x) := by
  unfold OnPath path
  split_ifs <;> omega

/-- The coordinate of the location `x` of a path is `x`. -/
theorem coord_path (hσ : σ < N) {x : ℕ} (hx : x < 319) : coord N (path N σ x) = x := by
  unfold coord path
  split_ifs <;> omega

/-- A location on a path is the location of its coordinate. -/
theorem path_coord {l : ℕ} (hl : l < 156 * N + 163) (h : OnPath N σ l) :
    path N σ (coord N l) = l := by
  unfold OnPath at h
  unfold coord path
  split_ifs <;> omega

/-- The coordinate of a location is a location of the rest exRec. -/
theorem coord_lt {l : ℕ} (hl : l < 156 * N + 163) : coord N l < 319 := by
  unfold coord
  split_ifs <;> omega

/-- A path keeps the order of the locations. -/
theorem path_lt_path_iff (hσ : σ < N) {x y : ℕ} (hx : x < 319) (hy : y < 319) :
    path N σ x < path N σ y ↔ x < y := by
  unfold path
  split_ifs <;> omega

/-! ### Malignant sets -/

/-- **A malignant set of locations of the switch exRec** with `N` attempts (Definition 14.7): for
some selection `σ`, its locations on the path of `σ` form a malignant set of the rest exRec with
switch locations, the frame circuit of that path. -/
def IsMalignant (N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ σ < N, restSSpec.IsMalignant ((range 319).filter fun x => path N σ x ∈ S)

/-- A set of locations containing a malignant set is malignant. -/
theorem IsMalignant.mono {S T : Finset ℕ} (h : IsMalignant N S) (hST : S ⊆ T) :
    IsMalignant N T := by
  obtain ⟨σ, hσ, h⟩ := h
  exact ⟨σ, hσ, Spec.IsMalignant.mono _ h fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hST hx.2⟩⟩

/-- No single location of the rest exRec with switch locations is malignant. -/
theorem not_isMalignant_restS_singleton {x : ℕ} (hx : x < 319) :
    ¬ restSSpec.IsMalignant {x} :=
  Spec.not_isMalignant_singleton struct_restS check_restS (by rw [n_restSSpec.1]; exact hx)

/-- A malignant set of the rest exRec with switch locations within a singleton is impossible. -/
theorem not_isMalignant_restS_of_subset {T : Finset ℕ} {x : ℕ} (hx : x < 319) (hT : T ⊆ {x}) :
    ¬ restSSpec.IsMalignant T :=
  fun h => not_isMalignant_restS_singleton hx (Spec.IsMalignant.mono _ h hT)

/-- **A malignant pair of the switch exRec** lies on one path and forms a malignant pair of the
rest exRec there. -/
theorem isMalignant_pair_iff {a b : ℕ} (ha : a < 156 * N + 163) (hb : b < 156 * N + 163) :
    IsMalignant N {a, b} ↔
      ∃ σ < N, OnPath N σ a ∧ OnPath N σ b ∧ restSSpec.IsMalignant {coord N a, coord N b} := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hsub : ∀ x ∈ (range 319).filter fun x => path N σ x ∈ ({a, b} : Finset ℕ),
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
      · refine absurd h (not_isMalignant_restS_of_subset (coord_lt ha) fun x hx => ?_)
        rcases hsub x hx with h' | h'
        · simp [h'.2]
        · exact absurd h'.1 hpb
    · by_cases hpb : OnPath N σ b
      · refine absurd h (not_isMalignant_restS_of_subset (coord_lt hb) fun x hx => ?_)
        rcases hsub x hx with h' | h'
        · exact absurd h'.1 hpa
        · simp [h'.2]
      · refine absurd h (not_isMalignant_restS_of_subset (coord_lt ha) fun x hx => ?_)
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
  if a < 156 * N then a / 156 else 0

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
theorem card_partners (hN : 0 < N) {a : ℕ} (ha : a < 156 * N + 163) :
    ((range (156 * N + 163)).filter fun b => a < b ∧ IsMalignant N {a, b}).card =
      restSSpec.deg (coord N a) := by
  have hσ := sel_lt hN a
  have hca := coord_lt ha
  have hpa : path N (sel N a) (coord N a) = a := path_coord ha onPath_sel
  rw [Spec.deg, n_restSSpec.1]
  have heq : (range (156 * N + 163)).filter (fun b => a < b ∧ IsMalignant N {a, b}) =
      ((range 319).filter fun b => coord N a < b ∧ restSSpec.IsMalignant {coord N a, b}).image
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
    ∑ a ∈ range (156 * N), f (a % 156) = N * ∑ i ∈ range 156, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 156 * (N + 1) = 156 * N + 156 by omega, sum_range_add, ih, add_mul, one_mul]
    refine congrArg (N * ∑ i ∈ range 156, f i + ·) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    rw [show (156 * N + i) % 156 = i by omega]

open scoped Classical in
/-- **The switch exRec with `N` attempts has `10 236 N + 4 381` malignant pairs** of locations
among its `156 N + 163`. -/
theorem card_malignantPairs (hN : 0 < N) :
    ((range (156 * N + 163) ×ˢ range (156 * N + 163)).filter fun q =>
      q.1 < q.2 ∧ IsMalignant N {q.1, q.2}).card = 10236 * N + 4381 := by
  rw [card_filter, sum_product]
  have hfib : ∀ a ∈ range (156 * N + 163), (∑ b ∈ range (156 * N + 163),
      if a < b ∧ IsMalignant N {a, b} then 1 else 0) = restSSpec.deg (coord N a) := by
    intro a ha
    rw [← card_partners hN (mem_range.mp ha), card_filter]
  rw [sum_congr rfl hfib, sum_range_add]
  have h1 : ∑ a ∈ range (156 * N), restSSpec.deg (coord N a) =
      N * ∑ i ∈ range 156, restSSpec.deg i := by
    rw [← sum_range_mul_mod]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    simp only [coord, ha, ↓reduceIte]
  have h2 : ∑ i ∈ range 163, restSSpec.deg (coord N (156 * N + i)) =
      ∑ i ∈ range 163, restSSpec.deg (156 + i) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [coord, show ¬ 156 * N + i < 156 * N by omega, ↓reduceIte]
    rw [show 156 + (156 * N + i - 156 * N) = 156 + i by omega]
  have h3 := sum_deg_restS.2
  rw [show 319 = 156 + 163 from rfl, sum_range_add, sum_deg_restS.1] at h3
  rw [h1, h2, sum_deg_restS.1]
  omega

end Switch

end AGP
