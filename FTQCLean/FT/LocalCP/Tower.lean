/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Walk
import FTQCLean.FT.RoutedCP.Placed

/-!
# The tower on two lines

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): with qubits on two lines and gates between nearest neighbours only,
concatenated protocols still work, the blocks of a level sitting side by side and the transversal
gates done by moving qubits next to each other.

This is the tower of `FTQCLean.FT.RoutedCP.Tower` for the layout `laneLayout`: the block of a qubit
occupies `49` columns of the bottom line (`ncol`), the paths are lanes of `147` ancillas on the top
line, and a step of the level below becomes three phases of `459` steps, a segment running in the
phase of its smallest site modulo `3` (`lphase`). The qubits of a segment occupy a window of `147`
columns, and the segments of one phase have disjoint windows.

A scheduled circuit with sites is **placed on two lines** (`LSpec.Placed`) when every `CNOT` acts on
neighbours of two lines (`LadderAdj`), and two distinct qubits are never at the same site while both
are in use (`QSpec.Live`): after the last location of a qubit, or before a preparation that resets
it, the site may be used by another qubit.

**Scope restriction (class of noise):** block-local CP faults seeing the selected gate, every
qubit with its own environment, the lanes of a data qubit its own (see
`FTQCLean.FT.RoutedCP.Realize`).

## Main definitions

* `LSpec`, `LSpec.Placed`: scheduled circuits on two lines, and placed ones.
* `laneLayout`, `LSpec.next`, `ltower`: the layout of a level, one level, the tower.
* `lbase`: the level `0`, a circuit converted to two lines, one location at a time.
* `lD`, `lF`, `lC`, `lInj`: waits, size factor, constant of the level reduction, factor of the rate
  of an injection.

## Main statements

* `placed_lbase`, `LSpec.placed_next`: the level `0` is placed on two lines, and one level keeps a
  circuit placed.
* `LSpec.profileReduces_next`: the level reduction of one level.
* `exists_advNoise_ltower`: noise of rate `p` on the level `l` is noise on the level `0` with
  the rate `(lC p) ^ (2 ^ l) / lC` at the ordinary locations and `lInj p` at the injections.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-! ### The layout -/

/-- **A scheduled circuit on two lines**: a scheduled circuit with a column and a line (`true` the
top line) for every qubit. -/
abbrev LSpec (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) : Type _ :=
  SiteSpec (ℕ × Bool) Q Out

/-- **The columns of the compiled qubits**: the block of a qubit at the site `s` occupies the
columns `49 sIdx s, …, 49 sIdx s + 48` of the bottom line. -/
def ncol {Q : Type} (site : Q → ℕ × Bool) (x : Q × MQ) : ℕ :=
  49 * sIdx (site x.1) + mqIdx x.2

/-- **The phase of a location**: its smallest site in the numbering `sIdx`, modulo `3`. -/
def lphase {Q : Type} (site : Q → ℕ × Bool) (a : QK Q) : Fin 3 :=
  ⟨((a.qs.map fun q => sIdx (site q)).min?.getD 0) % 3, Nat.mod_lt _ (by norm_num)⟩

section Window

variable {Q : Type} {s : Q → ℕ × Bool}

/-- **The qubits of a `CNOT` between blocks of equal or neighbouring sites** are less than `147`
columns apart. -/
theorem walkDist_ncol_lt {a b : Q × MQ} (h : s a.1 = s b.1 ∨ LadderAdj (s a.1) (s b.1)) :
    walkDist (ncol s) a b + 1 ≤ 147 := by
  have ha := mqIdx_lt a.2
  have hb := mqIdx_lt b.2
  have : sIdx (s a.1) ≤ sIdx (s b.1) + 2 ∧ sIdx (s b.1) ≤ sIdx (s a.1) + 2 := by
    rcases h with h | h
    · rw [h]
      omega
    · exact h.sIdx_le
  unfold walkDist ncol
  omega

/-- **The sites of a location span at most three numbers**: if its qubits are at equal or
neighbouring sites, their numbers `sIdx` lie between their smallest value `m`, whose residue modulo
`3` is the phase of the location, and `m + 2`. -/
theorem exists_sIdx_range [DecidableEq Q] {k : QK Q}
    (hk : ∀ q ∈ k.supp, ∀ q' ∈ k.supp, s q = s q' ∨ LadderAdj (s q) (s q')) :
    ∃ m, (lphase s k).val = m % 3 ∧ (∃ q ∈ k.supp, sIdx (s q) = m) ∧
      ∀ q ∈ k.supp, m ≤ sIdx (s q) ∧ sIdx (s q) ≤ m + 2 := by
  have hne : k.qs.map (fun q => sIdx (s q)) ≠ [] := by cases k <;> simp [QK.qs]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_ne_nil hne)
  obtain ⟨hm1, hm2⟩ := List.min?_eq_some_iff.1 hm
  obtain ⟨r, hr, hrm⟩ := List.mem_map.1 hm1
  refine ⟨m, by simp [lphase, hm], ⟨r, QK.mem_qs.1 hr, hrm⟩, fun q hq =>
    ⟨hm2 _ (List.mem_map.2 ⟨q, QK.mem_qs.2 hq, rfl⟩), ?_⟩⟩
  rcases hk q hq r (QK.mem_qs.1 hr) with h | h
  · rw [h]
    omega
  · have := h.sIdx_le
    omega

end Window

/-- **The layout of a level on two lines**: the blocks side by side on the bottom line, lanes of
`147` ancillas, three phases of `459` steps. -/
def laneLayout : LevelLayout (ℕ × Bool) 147 147 2754 where
  window := 1377
  start s a := 459 * (lphase s a).val
  routes s := Routes.lane _ (ncol s) 147
  site s := lsite (ncol s)
  start_add_le s a := by have := (lphase s a).isLt; omega
  window_le := by norm_num
  lanes_le := by norm_num

/-- **The layout on two lines fits**: the qubits of a segment are in the blocks of neighbouring
sites, so that lanes of `147` ancillas suffice, and segments of one phase on disjoint sites have
sites three apart, so that their columns do not meet. -/
theorem fits_laneLayout : laneLayout.Fits LadderAdj where
  symm _ _ := LadderAdj.symm
  onSites _ := onSites_lane _
  isWalk _ _ _ h := isWalk_lane _ (walkDist_ncol_lt h)
  data := by
    intro Q s a b h
    have h : ncol s a = ncol s b := congrArg Prod.fst h
    have h1 := mqIdx_lt a.2
    have h2 := mqIdx_lt b.2
    unfold ncol at h
    exact ⟨sIdx_injective (by omega), mqIdx_injective (by omega)⟩
  separated := by
    intro Q _ s k k' hk hk' hne u u' hu hu' he a a' x x' ha hx ha' hx' hm hm' _ _ hs
    obtain ⟨m, hm₃, ⟨r, hr, hrm⟩, hw⟩ := exists_sIdx_range hk
    obtain ⟨m', hm₃', ⟨r', hr', hrm'⟩, hw'⟩ := exists_sIdx_range hk'
    have hmm : m ≠ m' := fun h => hne r hr r' hr' (sIdx_injective (by omega))
    have hc := lsite_mem_routePath_le (ncol s) hm
    have hc' := lsite_mem_routePath_le (ncol s) hm'
    have he : 459 * (lphase s k).val + u = 459 * (lphase s k').val + u' := he
    have hs : lsite (ncol s) x = lsite (ncol s) x' := hs
    rw [hs] at hc
    have h1 := hw _ ha
    have h2 := hw _ hx
    have h3 := hw' _ ha'
    have h4 := hw' _ hx'
    have := mqIdx_lt a.2
    have := mqIdx_lt x.1.2
    have := mqIdx_lt a'.2
    have := mqIdx_lt x'.1.2
    unfold ncol at hc hc'
    omega

/-! ### The levels -/

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **One level of the tower on two lines**: the Steane compilation in phased windows, converted
to two lines with lanes of `147` ancillas, filled with wait locations. -/
noncomputable abbrev LSpec.next (T : LSpec Q Out) : LSpec (LQ (Q × MQ) 147) Out :=
  laneLayout.next T

/-- **The level `0`**: the conversion of `A`, its qubits at the columns `col`, with lanes of `R`
ancillas, one location at a time, filled with wait locations. -/
noncomputable abbrev lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    LSpec (LQ Q R) Out :=
  A.routed (Routes.lane Q col R) (fun j => j.val) (lsite col)

/-- The qubits of the level `k` of the tower on two lines. -/
abbrev ltowerQ (Q : Type) : ℕ → Type := rtowerQ 147 Q

/-- **The tower on two lines**: the scheduled circuit on two lines after `k` levels. -/
noncomputable abbrev ltower (T : LSpec Q Out) (k : ℕ) : LSpec (ltowerQ Q k) Out :=
  laneLayout.tower T k

/-- **A scheduled circuit placed on two lines** (Section 15.2.2): every `CNOT` acts on
neighbours, and two distinct qubits in use at the same step are at distinct sites. -/
def LSpec.Placed (T : LSpec Q Out) : Prop :=
  SiteSpec.Placed T LadderAdj

/-- **The level `0` is placed on two lines**: the qubits of `A` at distinct columns, lanes long
enough for its `CNOT`s, one location of `A` at a time. -/
theorem placed_lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (hcol : Function.Injective col)
    (R : ℕ) (hR : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ R) :
    (lbase A col R).Placed :=
  QSpec.placed_routed (fun _ _ => LadderAdj.symm) (onSites_lane col)
    (fun j a b h => isWalk_lane col (hR j a b h))
    (fun _ _ _ hne _ _ h => hne (hcol (congrArg Prod.fst h)))
    fun _ _ _ _ _ _ hne h => absurd (Fin.ext h) hne

/-- **Columns of the qubits `Q`**: an enumeration of them. -/
noncomputable def colQ (Q : Type) [Fintype Q] (q : Q) : ℕ :=
  (Fintype.equivFin Q q).val

omit [DecidableEq Q] in
/-- Distinct qubits are at distinct columns. -/
theorem colQ_injective : Function.Injective (colQ Q) :=
  fun _ _ h => (Fintype.equivFin Q).injective (Fin.ext h)

omit [DecidableEq Q] in
/-- Lanes as long as the register are long enough for every `CNOT`. -/
theorem walkDist_colQ_lt (a b : Q) : walkDist (colQ Q) a b + 1 ≤ Fintype.card Q := by
  have := (Fintype.equivFin Q a).isLt
  have := (Fintype.equivFin Q b).isLt
  unfold walkDist colQ
  omega

/-- **One level keeps the circuit placed on two lines.** -/
theorem LSpec.placed_next {T : LSpec Q Out} (hS : T.spec.IsSched T.time) (hP : T.Placed) :
    T.next.Placed :=
  LevelLayout.placed_next fits_laneLayout hS hP

/-! ### The level reduction -/

/-- **The number of locations a location of the converted circuit stands for**, its waits and
itself: `2 · 1030 · 2756 + 1`. -/
def lD : ℕ := rD 147 2754

/-- **The factor of the size per level**: `472770 lD + 14455`. -/
def lF : ℕ := rF 147 147 2754

/-- **The constant of the level reduction on two lines**: the number of pairs of locations of the
largest extended rectangle, times the square of the largest number of locations (waits, walk and
itself) a location stands for, `(1363).choose 2 * (1030 * lD) ^ 2`. -/
def lC : ℕ := rC 147 2754

/-- **The factor of the rate of an injection on two lines**: `2 (20 · 1030 · lD + 1) + 1`. -/
def lInj : ℕ := rInj 147 2754

variable [Fintype Out] [DecidableEq Out]

/-- **One level on two lines maps the two rates by `fragStep`** (Theorem 14.6 on two lines):
noise with the rates `r` on the next level is noise on the level with the rate
`lC (r false) ^ 2` at the ordinary locations and
`r true + 20 · 1030 · lD r false + lC (r false) ^ 2` at the injections. -/
theorem LSpec.profileReduces_next [Nonempty Q] (T : LSpec Q Out)
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (T.next.spec.circuit.noisyViewAny T.next.spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) T.next.spec.injKind T.spec.injKind r
      (fragStep (lC : ℝ) (20 * (1030 * lD)) 1 r) := by
  have h := laneLayout.profileReduces_next hS hF I hr
  rwa [show (20 * ((7 * 147 + 1) * rD 147 2754 : ℕ) : ℝ) = 20 * (1030 * lD) by
    unfold lD; push_cast; ring] at h

/-- **Theorem 10.4 on two lines, level reduction.** If the level `0` is a valid schedule
without idle steps and `lC p ≤ 1 / 2`, noise of rate `p` on the level `l`, wait locations and
walks included, is noise on the level `0` with the rate `(lC p) ^ (2 ^ l) / lC` at the ordinary
locations and `lInj p` at the injections. -/
theorem exists_advNoise_ltower [Nonempty Q] (T : LSpec Q Out) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (lC : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((ltower T l).spec.circuit.noisyViewAny (ltower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then (lInj : ℝ) * p
        else 1 / (lC : ℝ) * ((lC : ℝ) * p) ^ 2 ^ l :=
  laneLayout.exists_advNoise_tower hS hF hp0 hp l ν hν

end MemTower

end HilbertMB
