/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointNoise
import FTQCLean.FT.AharonovBenOr.Foundation.SignedExpansion

/-!
# Signed expansion of local noise

Inclusive expansion on the occupied locations, variation of the measured output, and the threshold
for local general noise with Claim 9.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Physical execution with arbitrary linear replacements

A replacement need not preserve positivity or mass. Evaluation is
linear at each location which occurs once. This lets one keep
differences as maps rather than decompose them into channels.
-/

theorem forward_product (L : Device Q A B) (R : Device Q C D) :
    pullPair L.map R.map = (tensorDevice L R).map := by
  apply pull_ext
  intro M N
  rw [pullPair_apply]
  suffices h : ∀ (U : Act Q (side A C) (side A C)),
      (tensorDevice L R).map U =
        (((L.prod R).map (U.submatrix (split A C Q).symm (split A C Q).symm))).submatrix
          (split B D Q) (split B D Q) by
    have he : (beside M N).submatrix (split A C Q).symm (split A C Q).symm = M ⊗ₖ N := by
      ext x y
      simp only [beside, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [h, he, KrausFamily.map_prod]
    rfl
  intro U
  let i := (split A C Q).symm
  let V := U.submatrix i i
  have he : V.submatrix (split A C Q) (split A C Q) = U := by
    ext x y
    simp only [V, i, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change _ = ((L.prod R).map V).submatrix _ _
  conv_lhs => rw [← he]
  ext x y
  simp only [tensorDevice, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

theorem forward_route (L : Device Q A B) (i : C ≃ A) (o : D ≃ B) :
    realign o i L.map = (L.reindex (move Q i) (move Q o)).map := by
  apply LinearMap.ext
  intro M
  rw [← move_back i M, realign_eq]
  ext x y
  simp only [rename, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

abbrev Patch (G : Alphabet Q) (J : Type) :=
  J → ∀ g, Pull Q (G.output g) (G.input g)

namespace Net

def evaluate (d : Patch G J) : {A B : Ports} → Net G J A B → Pull Q B A
  | _, _, .gate j g => d j g
  | _, _, .thenDo u v => (v.evaluate d).comp (u.evaluate d)
  | _, _, .both u v => pullPair (u.evaluate d) (v.evaluate d)
  | _, _, .wires u i o => realign o i (u.evaluate d)

def switches (a : J → Bool) (d : Hardware G J) : Patch G J :=
  fun j g => (if a j then d.replace j g else G.gate g).map

theorem evaluate_run (u : Net G J A B) (a : J → Bool) (d : Hardware G J) :
    u.evaluate (switches a d) = (u.run a d).map := by
  induction u with
  | gate => rfl
  | thenDo u v ih jh =>
    rw [evaluate, run, ih, jh]
    exact LinearMap.ext fun _ => (KrausFamily.map_comp _ _ _).symm
  | both u v ih jh => rw [evaluate, run, ih, jh, forward_product]
  | wires u i o ih => rw [evaluate, run, ih, forward_route]

theorem evaluate_eq {u : Net G J A B} {d e : Patch G J}
    (h : ∀ j ∈ u.events, d j = e j) : u.evaluate d = u.evaluate e := by
  induction u with
  | gate j g => exact congrFun (h j (by simp [events])) g
  | thenDo u v ih jh | both u v ih jh =>
    rw [evaluate, evaluate, ih (fun j hj => h j (by simp [events, hj])),
      jh (fun j hj => h j (by simp [events, hj]))]
  | wires u i o ih => rw [evaluate, evaluate, ih h]

end Net

/-!
## One event, one linear factor

Differences can be pushed to the selected gate even when all the other
replacements are linear combinations. Distinct occurrence names are
essential to the step for a parallel or a sequential composition.
-/

namespace Net

theorem evaluate_sub {u : Net G J A B} {d e f : Patch G J} {i : J}
    (hu : u.events.Nodup) (hi : i ∈ u.events) (hf : f i = d i - e i)
    (he : ∀ j, j ≠ i → e j = d j) (hd : ∀ j, j ≠ i → f j = d j) :
    u.evaluate f = u.evaluate d - u.evaluate e := by
  have st {X Y : Ports} (v : Net G J X Y) (hv : i ∉ v.events) :
      v.evaluate f = v.evaluate d ∧ v.evaluate e = v.evaluate d :=
    ⟨evaluate_eq fun j hj => hd j (fun h => hv (h ▸ hj)),
      evaluate_eq fun j hj => he j (fun h => hv (h ▸ hj))⟩
  induction u with
  | gate j g =>
    have hj : i = j := by simpa [events] using hi
    subst j
    exact congrFun hf g
  | thenDo u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    simp only [events, List.mem_append] at hi
    simp only [evaluate]
    rcases hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := st v (fun h => sep _ hi _ h rfl)
      rw [ih au hi, h₁, h₂, LinearMap.comp_sub]
    · obtain ⟨h₁, h₂⟩ := st u (fun h => sep _ h _ hi rfl)
      rw [jh av hi, h₁, h₂, LinearMap.sub_comp]
  | both u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    simp only [events, List.mem_append] at hi
    simp only [evaluate]
    rcases hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := st v (fun h => sep _ hi _ h rfl)
      rw [ih au hi, h₁, h₂]
      exact LinearMap.congr_fun (map_sub weaving _ _) _
    · obtain ⟨h₁, h₂⟩ := st u (fun h => sep _ h _ hi rfl)
      rw [jh av hi, h₁, h₂]
      exact map_sub (weaving _) _ _
  | wires u a b ih =>
    simp only [evaluate]
    rw [ih hu hi, map_sub]

end Net

/-!
## Only the occupied locations enter the inclusive expansion

Fix an actual and an ideal hardware assignment. The sum over all
paths containing a set of sites evaluates exactly to the circuit
with a difference at these sites and the other assignments unchanged.
If a site was never occupied its inclusive contribution vanishes.
-/

section

open SignedClock SupportedChannel Function

variable [DecidableEq J] [DecidableEq O]

def enabled (x : J → Mode) (j : J) : Bool :=
  decide (x j ≠ Mode.ideal)

def changes (d : Hardware G J) (x : J → Mode) (F : Finset J) : Patch G J :=
  fun j g => if j ∈ F then (d.replace j g).map - (G.gate g).map
    else Net.switches (enabled x) d j g

namespace Net

variable (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (f : Wire B Q → O)

def reports (x : J → Mode) : O → ℝ := born f ((u.run (enabled x) d).map M)

theorem changes_insert (hu : u.events.Nodup)
    (x : J → Mode) (i : J) (F : Finset J) (hi : i ∈ u.events) (hf : i ∉ F)
    (hx : x i = .actual) :
    u.evaluate (changes d x (insert i F)) =
      u.evaluate (changes d x F) - u.evaluate (changes d (update x i .ideal) F) := by
  refine evaluate_sub hu hi ?_ ?_ ?_
  · funext g
    simp [changes, switches, enabled, hx, hf]
  · intro j hj
    funext g
    simp [changes, switches, enabled, hj]
  · intro j hj
    funext g
    simp [changes, hj]

variable [Fintype J]

omit [DecidableEq O] in
/-- An inclusive sum over paths that must use `i` is a difference of two without that condition. -/
theorem inclusive_insert {N : Type} [AddCommGroup N] (T : (J → Mode) → N) (i : J) (x : J → Mode)
    (F : Finset J) :
    inclusive (paths T x) (insert i F) =
      inclusive (paths T x) F - inclusive (paths T (update x i .ideal)) F := by
  unfold inclusive
  rw [← sum_sub_distrib, sum_filter, sum_filter]
  exact sum_congr rfl fun _ _ => path_insert _ _ _ _ _

/-- A quantity `φ` read from the network has no path through an occurrence absent from the
network. -/
theorem read_vacant {N : Type} [AddCommGroup N] (φ : Pull Q B A → N) (x : J → Mode)
    (F : Finset J) {i : J} (hi : i ∈ F) (hv : i ∉ u.events) :
    inclusive (paths (fun y => φ (u.run (enabled y) d).map) x) F = 0 := by
  set R := fun y => φ (u.run (enabled y) d).map with hR
  have he : paths R (update x i .ideal) = paths R x := by
    funext S
    refine coefficients_congr fun T _ => ?_
    simp only [hR, ← evaluate_run]
    have hh : u.evaluate (switches (enabled (mask (update x i .ideal) T)) d) =
        u.evaluate (switches (enabled (mask x T)) d) := by
      apply evaluate_eq
      intro j hj
      have hji : j ≠ i := fun h => hv (h ▸ hj)
      funext g
      simp [switches, enabled, mask, hji]
    rw [hh]
  rw [← insert_eq_of_mem hi, inclusive_insert, he, sub_self]

/-- **Inclusive sums recombine the other gates**: for an additive quantity `φ` of the network, the
sum of all paths through `F` is `φ` of the network with the noise differences at `F` and the noisy
gates elsewhere. -/
theorem read_inclusive {N : Type} [AddCommGroup N] (φ : Pull Q B A → N)
    (hφ : ∀ S T, φ (S - T) = φ S - φ T) (hu : u.events.Nodup) (x : J → Mode) (F : Finset J)
    (ho : ∀ i ∈ F, i ∈ u.events) (hx : ∀ i ∈ F, x i = .actual) :
    inclusive (paths (fun y => φ (u.run (enabled y) d).map) x) F =
      φ (u.evaluate (changes d x F)) := by
  induction F using Finset.induction_on generalizing x with
  | empty =>
    have he : changes d x ∅ = switches (enabled x) d := by
      funext j g
      simp [changes]
    rw [total, he, evaluate_run]
  | @insert i F hi ih =>
    have hv := ho i (mem_insert_self _ _)
    have hf : ∀ j ∈ F, j ∈ u.events := fun j hj => ho j (mem_insert_of_mem hj)
    have he : ∀ j ∈ F, x j = .actual := fun j hj => hx j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ F, update x i .ideal j = .actual := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), he j hj]
    rw [inclusive_insert, ih x hf he, ih _ hf ht,
      changes_insert u d hu _ _ _ hv hi (hx i (mem_insert_self _ _)), hφ]

theorem reports_vacant (x : J → Mode) (F : Finset J) {i : J} (hi : i ∈ F)
    (hv : i ∉ u.events) : inclusive (paths (u.reports d M f) x) F = 0 :=
  u.read_vacant d (fun S => born f (S M)) x F hi hv

end Net

end

/-!
## Sparse masks for ordinary local post-gate channels

Turn on the physical noise at an arbitrary subset of gates. The
output action is in the joint response space for exactly those
marks. The other gates can include non-isometric components.
-/

section

open SignedClock

def Hardware.via {I : Type} (d : Hardware G I) (e : J → I) : Hardware G J where
  replace j := d.replace (e j)
  complete j := d.complete (e j)

namespace Net

theorem run_index {X : Type} (u : Net G J A B) (e : J → X) (a : X → Bool) (b : J → Bool)
    (d : Hardware G X) (he : ∀ j ∈ u.events, a (e j) = b j) :
    (u.index e).run a d = u.run b (d.via e) := by
  induction u with
  | gate j g => rw [index, run, run, he j (by simp [events])]; rfl
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, run, run, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, run, run, ih he]

theorem after_response (u : Net G J A B) (a : J → Bool) (d : PostGate G J) :
    (u.run a d.after).adjoint.map ∈ u.response a := by
  induction u with
  | gate j g =>
    rw [run]
    split
    · rename_i hj
      have he : (d.after.replace j g).adjoint.map =
          (G.gate g).adjoint.map.comp (d.noise j g).adjoint.map :=
        LinearMap.ext (pull_comp _ _)
      rw [he]
      change cascade (G.gate g).adjoint.map (d.noise j g).adjoint.map ∈ _
      rw [pull_sum (d.noise j g), map_sum]
      exact Submodule.sum_mem _ fun _ _ => response_hit hj g _ _
    exact response_ideal a (.gate j g)
  | thenDo u v hu hv =>
    rw [run]
    have he : ((v.run a d.after).comp (u.run a d.after)).adjoint.map =
        (u.run a d.after).adjoint.map.comp (v.run a d.after).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    rw [he]
    exact response_seq hu hv
  | both u v hu hv =>
    rw [run, ← pullPair_pull]
    exact response_both hu hv
  | wires u i o hu =>
    rw [run, ← realign_pull]
    exact response_wires i o hu

theorem response_index {X : Type} (u : Net G J A B) (e : J → X) (a : X → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (e j) = b j) : (u.index e).response a = u.response b := by
  induction u with
  | gate j g => rw [index, response, response, he j (by simp [events])]
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, response, response, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, response, response, ih he]

theorem has_event (u : Net G J A B) : ∃ j, j ∈ u.events := by
  induction u with
  | gate j g => exact ⟨j, by simp [events]⟩
  | thenDo u v ih _ | both u v ih _ =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, by simp [events, hj]⟩
  | wires _ _ _ ih => exact ih

end Net

end

/-!
## Prune unused labels before the signed expansion

The assigned indices are precisely the occupied locations.
Renaming changes neither the physical circuit nor its time or space.
The mask commutes with the original padded fault tree on every
gate that actually occurs.
-/

section

open PhysicalClock SignedClock

namespace Book

variable [DecidableEq J] (P : Book G S m)

theorem occupied {u : Net G J A B} {i : sites m r J} (hi : i ∈ (P.compile r u).events) :
    address m r J i ∈ P.locations r u :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)

def number (r : ℕ) (u : Net G J A B) (i : sites m r J) : P.Occurrence r u :=
  if h : address m r J i ∈ P.locations r u then ⟨address m r J i, h⟩
  else ⟨address m r J (P.compile r u).has_event.choose,
    P.occupied (P.compile r u).has_event.choose_spec⟩

theorem number_val {u : Net G J A B} {i : sites m r J} (hi : i ∈ (P.compile r u).events) :
    (P.number r u i).val = address m r J i := by
  simp only [number, P.occupied hi, ↓reduceDIte]

def physical (r : ℕ) (u : Net G J A B) :
    Net G (P.Occurrence r u) (region S r A) (region S r B) :=
  (P.compile r u).index (P.number r u)

theorem physical_numbered {u : Net G J A B} (hn : (P.compile r u).events.Nodup) :
    (P.physical r u).Numbered := by
  constructor
  · rw [physical, Net.events_index]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) hn
    apply (address m r J).injective
    rw [← P.number_val hi, ← P.number_val hj, h]
  · intro j
    obtain ⟨i, hi, he⟩ := List.mem_map.mp (List.mem_toFinset.mp j.property)
    rw [physical, Net.events_index]
    exact List.mem_map.mpr ⟨i, hi, Subtype.ext ((P.number_val hi).trans he)⟩

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (P.physical r u).ticks = (P.compile r u).ticks ∧
      (P.physical r u).space = (P.compile r u).space ∧
      (P.physical r u).events.length = (P.compile r u).events.length := by
  simp [physical, Net.events_index, Net.ticks_index, Net.space_index]

theorem physical_mask (u : Net G J A B) (F : Finset (P.Occurrence r u))
    (i : sites m r J) (hi : i ∈ (P.compile r u).events) :
    enabled (mask (fun _ => .actual) F) (P.number r u i) = P.flag u F i := by
  rw [Bool.eq_iff_iff, P.flagged, ← P.number_val hi]
  simp [enabled, mask]

theorem physical_response (u : Net G J A B) (F : Finset (P.Occurrence r u)) :
    (P.physical r u).response (enabled (mask (fun _ => .actual) F)) =
      (P.compile r u).response (P.flag u F) := by
  exact Net.response_index _ _ _ _ (P.physical_mask u F)

end Book

end

/-!
## A product bound for the mixed circuit

Select physical gates to replace by differences. Every other
location is an ideal or an actual trace-preserving channel.
-/

section

open SignedClock

variable [DecidableEq J] {q : ℝ}

/-- General local noise in (2.3)--(2.4), measured after each gate. -/
def PostGate.Within (d : PostGate G J) (q : ℝ) : Prop :=
  ∀ i g, IndependentNoise.diamondNorm ((d.noise i g).map - LinearMap.id) ≤ q

omit [DecidableEq J] in
theorem PostGate.Within.change {d : PostGate G J} (h : d.Within q) (hq : 0 ≤ q)
    (j : J) (g : G.Symbol) :
    Diamond ((d.after.replace j g).map - (G.gate g).map) q := by
  have he : (d.after.replace j g).map - (G.gate g).map =
      ((d.noise j g).map - LinearMap.id).comp (G.gate g).map := by
    apply LinearMap.ext
    intro M
    simp only [after, LinearMap.sub_apply, KrausFamily.map_comp, LinearMap.comp_apply,
      LinearMap.id_apply]
  rw [he]
  simpa only [mul_one] using
    Diamond.comp (h j g) (Diamond.tp (G.complete g)) hq

/-- Independent noise on the wires: after every gate, the channel `K j g b` acts on its output
wire `b`. -/
def PostGate.onWires (K : J → ∀ g : G.Symbol, G.output g → KrausFamily Q Q)
    (hK : ∀ j g b, (K j g b).IsTP) : PostGate G J where
  noise j g := KrausFamily.pi (K j g)
  complete j g := KrausFamily.isTP_pi (hK j g)

omit [DecidableEq J] in
/-- Wires with noise at distance at most `q` from the identity give gates with noise at distance
at most `n * q`, if the gates have at most `n` output wires. -/
theorem PostGate.onWires_within {K : J → ∀ g : G.Symbol, G.output g → KrausFamily Q Q}
    (hK : ∀ j g b, (K j g b).IsTP) (hq : 0 ≤ q)
    (h : ∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ q) {n : ℕ}
    (hn : ∀ g, Fintype.card (G.output g) ≤ n) : (PostGate.onWires K hK).Within (n * q) := by
  intro j g
  refine (IndependentNoise.diamondNorm_pi_sub_id_le (hK j g)).trans
    ((sum_le_card_nsmul _ _ q fun b _ => h j g b).trans ?_)
  rw [nsmul_eq_mul, card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn g)) hq

/-- Effective noise of a compiled location, also for non-square gates. -/
def Hardware.Close (d : Hardware G J) (q : ℝ) : Prop :=
  ∀ i g, Diamond ((d.replace i g).map - (G.gate g).map) q

omit [DecidableEq J] in
theorem PostGate.Within.close {d : PostGate G J} (h : d.Within q) (hq : 0 ≤ q) :
    d.after.Close q := h.change hq

theorem Net.local_bound {d : Hardware G J} (h : d.Close q) (hq : 0 ≤ q) (x : J → Mode)
    (F : Finset J) (u : Net G J A B) :
    Diamond (u.evaluate (changes d x F)) (q ^ (u.events.filter (· ∈ F)).length) := by
  induction u with
  | gate j g =>
    by_cases hj : j ∈ F
    · simpa [evaluate, events, changes, hj] using h j g
    · by_cases ha : enabled x j = true
      · simpa [evaluate, events, changes, hj, switches, ha] using Diamond.tp (d.complete j g)
      simpa [evaluate, events, changes, hj, switches, ha] using Diamond.tp (G.complete g)
  | thenDo u v ih jh =>
    rw [events, List.filter_append, List.length_append, pow_add, mul_comm, evaluate]
    exact jh.comp ih (pow_nonneg hq _)
  | both u v ih jh =>
    rw [events, List.filter_append, List.length_append, pow_add, evaluate]
    exact ih.both jh (pow_nonneg hq _) (pow_nonneg hq _)
  | wires u i o ih =>
    exact ih.realign_wires o i (pow_nonneg hq _)

theorem Net.paid_bound {d : Hardware G J} (h : d.Close q) (hq : 0 ≤ q) (x : J → Mode)
    (F : Finset J) (u : Net G J A B) (hu : u.events.Nodup) (ho : ∀ i ∈ F, i ∈ u.events) :
    Diamond (u.evaluate (changes d x F)) (q ^ F.card) := by
  have he : (u.events.filter (· ∈ F)).toFinset = F := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp (ho i)
  have hh := local_bound h hq x F u
  rwa [← List.toFinset_card_of_nodup (hu.filter _), he] at hh

end

/-!
## Lipschitz bounds for actual circuit operations

The second input of each estimate may be a different rectangular
channel. Only trace preservation of the endpoints is needed.
-/

section

variable {a b : ℝ}

theorem Diamond.serial {L L' : Device Q A B} {R R' : Device Q B C}
    (hl : L'.IsTP) (hr : R.IsTP)
    (h : Diamond (L.map - L'.map) a) (g : Diamond (R.map - R'.map) b)
    (hb : 0 ≤ b) :
    Diamond ((R.comp L).map - (R'.comp L').map) (a + b) := by
  have hlm : (R.comp L).map = R.map.comp L.map :=
    LinearMap.ext (KrausFamily.map_comp _ _)
  have hrm : (R'.comp L').map = R'.map.comp L'.map :=
    LinearMap.ext (KrausFamily.map_comp _ _)
  rw [hlm, hrm]
  apply Diamond.triangle (H := R.map.comp L'.map)
  · rw [← LinearMap.comp_sub]
    simpa only [one_mul] using (Diamond.tp hr).comp h zero_le_one
  · rw [← LinearMap.sub_comp]
    simpa only [mul_one] using g.comp (Diamond.tp hl) hb

theorem Diamond.parallel {L L' : Device Q A B} {R R' : Device Q C D}
    (hl : L'.IsTP) (hr : R.IsTP)
    (h : Diamond (L.map - L'.map) a) (g : Diamond (R.map - R'.map) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Diamond ((tensorDevice L R).map - (tensorDevice L' R').map) (a + b) := by
  rw [← forward_product, ← forward_product]
  apply Diamond.triangle (H := pullPair L'.map R.map)
  · have he : pullPair (L.map - L'.map) R.map = pullPair L.map R.map - pullPair L'.map R.map :=
      LinearMap.congr_fun (map_sub weaving _ _) _
    rw [← he]
    simpa only [mul_one] using h.both (Diamond.tp hr) ha zero_le_one
  · have he : pullPair L'.map (R.map - R'.map) =
        pullPair L'.map R.map - pullPair L'.map R'.map := map_sub (weaving _) _ _
    rw [← he]
    simpa only [one_mul] using (Diamond.tp hl).both g zero_le_one hb

theorem Diamond.ports {L H : Device Q A B} (i : C ≃ A) (o : D ≃ B)
    (h : Diamond (L.map - H.map) a) (ha : 0 ≤ a) :
    Diamond ((L.reindex (move Q i) (move Q o)).map -
      (H.reindex (move Q i) (move Q o)).map) a := by
  rw [← forward_route, ← forward_route, ← map_sub]
  exact h.realign_wires o i ha

end

/-!
## Counting the remaining signed response

Möbius inversion on the actual occurrence set cancels every nonempty
sparse coefficient of an exact sparse readout. The recursive norm
estimate is on the inclusive sums before that cancellation.
-/

section

open SignedClock PhysicalClock

variable [Fintype J] [DecidableEq J] {I : Type} [Fintype I] [DecidableEq I]

theorem empty_marks (m r k : ℕ) :
    classify k (∅ : Finset (J × Address m r)) = ∅ := by
  apply (classified _).mpr
  intro j
  have hh (n : ℕ) : Address.label (fun _ : Address m n => false) =
      Labels.constant false n := by
    induction n with
    | zero => rfl
    | succ n ih => exact funext fun _ => ih
  have he : marks (∅ : Finset (J × Address m r)) j = Labels.constant false r := by
    simp [marks, Address.faultLabels, hh]
  rw [he]
  exact Labels.sparse_empty

omit [Fintype I] in
theorem coarse_mono (wire : J × Address m r → Option I) {L H : Finset I} (h : L ⊆ H) :
    coarse wire k L ⊆ coarse wire k H := by
  apply classify_mono
  intro j hj
  obtain ⟨i, hi, he⟩ := (mem_pull _ _ _).mp hj
  exact (mem_pull _ _ _).mpr ⟨i, h hi, he⟩

theorem signed_error [Fintype O] (wire : J × Address m r → Option I)
    {μ : ℕ} (hm : ReuseLE wire μ) (hk : 0 < k)
    (T : (I → Mode) → O → ℝ) (u : O → ℝ)
    (ht : Bounded (variation O) (paths T (fun _ => .actual)) 1 (limit m ^ μ))
    (hg : ∀ F, coarse wire k F = ∅ → T (mask (fun _ => .actual) F) = u) :
    statDist (T (fun _ => .actual)) u ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card J - 1) := by
  have h₀ : coarse wire k ∅ = ∅ := by
    have he : pull wire ∅ = ∅ := by ext; simp [mem_pull]
    rw [coarse, he, empty_marks]
  have he := error_expansion T (fun _ => .actual) (fun F => (coarse wire k F).Nonempty)
    (fun _ _ hFG hF => hF.mono (coarse_mono wire hFG)) (by simp [h₀]) u
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  change (1 / 2 : ℝ) * (variation O).size (T (fun _ => .actual) - u) ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_one] using bad_le wire hm ht zero_le_one (limit_pos m).le
    (limit_le m) ((limit_gain m hk).trans (by norm_num))

end

end

/-!
## Variation of a signed classical observation

For an arbitrary complex matrix the real measurement vector has
one-norm bounded by the trace norm. Taking diagonal signs avoids
a positivity assumption on any intermediate matrix.
-/

section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {q a b : ℝ}

open scoped Matrix.Norms.L2Operator
open SupportedChannel SignedClock

variable [Fintype X] [DecidableEq X]

theorem real_diagonal_bound (M : Matrix X X ℂ) :
    ∑ i, |(M i i).re| ≤ rectangularTraceNorm M := by
  let d : X → ℂ := fun i => if 0 ≤ (M i i).re then 1 else -1
  have hd : ‖diagonal d‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    dsimp only [d]
    split <;> simp
  have ht : (Mᴴ * diagonal d).trace.re = ∑ i, |(M i i).re| := by
    rw [Matrix.trace, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    dsimp only [d]
    split
    · rename_i hi
      rw [abs_of_nonneg hi]
      simp
    · rename_i hi
      rw [abs_of_neg (lt_of_not_ge hi)]
      simp
  rw [← ht]
  exact (Complex.re_le_norm _).trans
    (norm_trace_conjTranspose_mul_le_rectangularTraceNorm M _ hd)

variable {O : Type} [Fintype O] [DecidableEq O]

theorem read_variation (f : X → O) (M : Matrix X X ℂ) :
    (variation O).size (born f M) ≤ rectangularTraceNorm M := by
  refine le_trans ?_ (real_diagonal_bound M)
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro i _
  rw [born, mass, Complex.re_sum]
  exact Finset.abs_sum_le_sum_abs _ _

omit [DecidableEq X] [Fintype O] in
theorem read_sub (f : X → O) (M N : Matrix X X ℂ) :
    born f (M - N) = born f M - born f N := by
  ext i
  simp only [born, mass, Matrix.sub_apply, sum_sub_distrib, Complex.sub_re, Pi.sub_apply]

end

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Local implementation error and Claim 9

Telescoping charges each gate exactly once. The bound applies to
rectangular channels, including fresh ancillas and gates with no
outputs, and does not assume an inverse.
-/

section

open SupportedChannel SignedClock
open scoped ComplexOrder

variable {q μ : ℝ} {d : Hardware G J}

theorem Net.full_error (u : Net G J A B) (hd : d.Close q) (hq : 0 ≤ q) :
    Diamond ((u.run (fun _ => true) d).map - u.ideal.map) (u.events.length * q) := by
  induction u with
  | gate j g =>
    rw [events, List.length_singleton, Nat.cast_one, one_mul]
    exact hd j g
  | thenDo u v h g =>
    rw [events, List.length_append, Nat.cast_add, add_mul]
    exact h.serial u.ideal_tp (v.run_tp _ _) g (by positivity)
  | both u v h g =>
    rw [events, List.length_append, Nat.cast_add, add_mul]
    exact h.parallel u.ideal_tp (v.run_tp _ _) g (by positivity) (by positivity)
  | wires u i o h => exact h.ports i o (by positivity)

theorem Net.claim_nine (u : Net G J A B) (L : Device Q A B)
    (hd : d.Close q) (hq : 0 ≤ q) (h : Diamond (u.ideal.map - L.map) μ) :
    Diamond ((u.run (fun _ => true) d).map - L.map) (u.events.length * q + μ) :=
  (u.full_error hd hq).triangle h

theorem measured_error [Fintype O] [DecidableEq O] {L R : Device Q start B}
    (h : Diamond (L.map - R.map) q) (f : Wire B Q → O) :
    statDist (born f (L.map 1)) (born f (R.map 1)) ≤ (1 / 2) * q := by
  change (1 / 2 : ℝ) * (variation O).size (born f (L.map 1) - born f (R.map 1)) ≤ _
  rw [← read_sub]
  have he := h.plain 1
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    closed_identity, Complex.one_re, mul_one, LinearMap.sub_apply] at he
  exact mul_le_mul_of_nonneg_left ((read_variation _ _).trans he) (by norm_num)

end

/-!
## Inclusive sum equals the mixed linear execution
-/

section

open SignedClock SupportedChannel Function

namespace Net

variable [Fintype J] [DecidableEq J] [DecidableEq O]

theorem reports_inclusive (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (M : Act Q A A) (f : Wire B Q → O)
    (x : J → Mode) (F : Finset J) (ho : ∀ i ∈ F, i ∈ u.events) (hx : ∀ i ∈ F, x i = .actual) :
    inclusive (paths (u.reports d M f) x) F = born f (u.evaluate (changes d x F) M) :=
  u.read_inclusive d (fun S => born f (S M))
    (fun S T => by rw [LinearMap.sub_apply, read_sub]) hu x F ho hx

end Net

end

/-!
## Diamond noise implies the signed inclusive bound

The variation of the sum of all paths containing a prescribed set is
bounded after the other gates have been recombined. No factor growing
with the total volume is charged outside the prescribed set.
-/

section

open SignedClock

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] {q : ℝ}

theorem Net.inclusive_bound (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close q) (hq : 0 ≤ q) (M : Act Q A A) (f : Wire B Q → O) :
    Bounded (variation O) (paths (u.reports d M f) (fun _ => .actual))
      (rectangularTraceNorm M) q := by
  intro F
  change (variation O).size
    (inclusive (paths (u.reports d M f) (fun _ => .actual)) F) ≤ _
  by_cases ho : ∀ j ∈ F, j ∈ u.events
  · rw [u.reports_inclusive hu _ _ _ _ F ho (fun _ _ => rfl)]
    exact (read_variation _ _).trans ((paid_bound h hq _ F u hu ho).plain M)
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [reports_vacant u _ _ _ _ _ hi hv, (variation O).zero]
  exact mul_nonneg (pow_nonneg hq _) (rectangularTraceNorm_nonneg _)

end

section

open SignedClock PhysicalClock SupportedChannel
open scoped ComplexOrder

/-!
## From a diamond bound at each vertex to a measured finite-depth bound

The executed channel always uses the actual local operations. Masking
the channels only defines the auxiliary finite differences.
-/

theorem Hardware.Close.mono {d : Hardware G J} {a b : ℝ} (h : d.Close a) (h₀ : a ≤ b) :
    d.Close b := fun i g => (h i g).mono h₀

namespace Net

variable [DecidableEq J] [Fintype O] [DecidableEq O]

def noisy (u : Net G J A B) (d : Hardware G J) (M : Act Q A A) (f : Wire B Q → O) :
    O → ℝ :=
  born f ((u.run (fun _ => true) d).map M)

omit [DecidableEq J] in
theorem noisy_dist (u : Net G J A B) (d : Hardware G J)
    {M : Act Q A A} (hm : M.PosSemidef) (ht : M.trace.re = 1) (f : Wire B Q → O) :
    IsProbDist (u.noisy d M f) :=
  born_dist _ ((u.run _ d).map_posSemidef hm)
    (by rw [KrausFamily.trace_map (u.run_tp _ d), ht])

set_option maxHeartbeats 500000 in
-- Normalizing the finite sums on two label types exceeds the default budget.
theorem noisy_error [Finite J] {I : Type} [Fintype I] [DecidableEq I]
    (wire : I × Address m r → Option J)
    (hw : ReuseLE wire 1) (hk : 0 < k) (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close (limit m))
    (M : Act Q A A) (ht : rectangularTraceNorm M = 1) (f : Wire B Q → O) (v : O → ℝ)
    (hg : ∀ F, coarse wire k F = ∅ → u.reports d M f (mask (fun _ => .actual) F) = v) :
    statDist (u.noisy d M f) v ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card I - 1) := by
  let := Fintype.ofFinite J
  have he : enabled (fun _ : J => .actual) = (fun _ => true) := by
    ext j
    simp [enabled]
  have hh : u.noisy d M f = u.reports d M f (fun _ => .actual) := by
    rw [noisy, reports, he]
  rw [hh]
  have hb := u.inclusive_bound hu d h (limit_pos _).le M f
  rw [ht] at hb
  refine signed_error wire hw hk (u.reports d M f) v ?_ hg
  rwa [pow_one]

end Net

/-!
## Recursive noisy accuracy on exactly the occupied physical sites

The rate and simulation depth are independent of the error channels.
The source may contain unobserved auxiliary outputs and discards.
-/

namespace Book

variable [DecidableEq J] [DecidableEq O]

def executed (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (d : Hardware G (P.Occurrence r u)) : O → ℝ :=
  (P.physical r u).noisy d 1 (f ∘ c.outcome r B)

def CoherentAccuracy [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (P.Occurrence r u), d.Close η →
    IsProbDist (P.executed c r u f d) ∧ statDist (P.executed c r u f d) (u.expected f) ≤ ε

variable [Fintype J] [Fintype O] {R : Companion G}

omit [Fintype O] in
theorem LocalRule.masked (h : P.LocalRule c.cut k)
    (u : Net G J start B) (hu : Completed R u) (f : Wire B Q → O)
    (d : Hardware G (P.Occurrence r u)) (F : Finset (P.Occurrence r u))
    (hg : coarse (P.locate r u) k F = ∅) :
    (P.physical r u).reports d 1 (f ∘ c.outcome r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  obtain ⟨D, o, v, hv, hs⟩ := hu
  rw [Net.reports, physical,
    Net.run_index _ _ _ _ d (P.physical_mask u F), P.flag_eq]
  exact h.output_of_extension hs.extension hv f _ _ ((classified _).mp hg)

theorem LocalRule.coherent_error (h : P.LocalRule c.cut k) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed R u) (hn : (P.compile r u).events.Nodup)
    (f : Wire B Q → O) (d : Hardware G (P.Occurrence r u)) (hd : d.Close (limit m)) :
    statDist (P.executed c r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card J - 1) := by
  refine Net.noisy_error (P.locate r u) (P.locate_once _ _) hk (P.physical r u)
    (P.physical_numbered hn).once d hd 1 ?_ _ (u.expected f) (h.masked u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

end Book

end

/-!
## The general local-noise simulation bound

The signed expansion uses the identity plus the channel difference.
The bound takes the stabilized trace norm as input and gives total
variation for the actual measured distribution.
-/

section

open SignedClock SupportedChannel
open scoped ComplexOrder

namespace Book

variable {w p : ℕ} [DecidableEq J] [DecidableEq O] [Fintype O]

theorem CoherentAccuracy.post {u : Net G J start B} {f : Wire B Q → O} {q ε : ℝ}
    (h : P.CoherentAccuracy c r u f q ε) {η : ℝ} (hη : 0 ≤ η) (hr : η < q)
    (d : PostGate G (P.Occurrence r u)) (hd : d.Within η) :
    IsProbDist (P.executed c r u f d.after) ∧
      statDist (P.executed c r u f d.after) (u.expected f) ≤ ε :=
  h η hη hr d.after (hd.close hη)

theorem LocalRule.coherent_threshold [Fintype J] {R : Companion G}
    (h : P.LocalRule c.cut k) (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hk : 0 < k) (u : Net G J start B) (hu : Completed R u)
    (hn : u.Numbered) (ht : u.Timed) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k (min (ε / 2) (1 / 2)) r u ∧
      (P.physical r u).Numbered ∧ (P.physical r u).Timed ∧
      P.CoherentAccuracy c r u f (limit m) ε := by
  intro r
  have ho := hs.overhead hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, P.physical_numbered ho.once, (Net.timed_index _ _).mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (h.coherent_error hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← hn.count]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end Book

end

end

end

end FTQCLean.AharonovBenOr.Network
