/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Threshold
import FTQCLean.FT.AharonovBenOr.Printer.File.Recursion

/-!
# Comparison and readout of the digit experiment

Restriction of the measured digit circuit to one occupied input, with separate projections for the
comparison at the input and for the decoder at the output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {u : Net G J A B} {e : A ↪ J} {t : Chain m w r (gates e)}
    {F : Finset (J × Address m r)}

/-!
## A projection for a map normalized at the given input only
-/

section

local instance emptyAtPoint : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem Loaded.normalized {u' : Companion G} {o : B → C} {p : J → Bool} {y : Net G J A C}
    (h : Loaded c v P L y e p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow u' id o u y) (hF : t.project F = ∅) (x : Wire A Q)
    {K : Pull Q (region S r A) (region S r B)} {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ LevelReduction.cross ((Entrance.compile P L r e y).path
      (retain (scope m r p) (flatten m r (marks F)))))
    (he : ∀ X, N (expose (regionMap S r o) X) = K X)
    (ht : K 1 (repetition S r x) (repetition S r x) = 1) (M : Act Q B B) :
    K ((repeatedRead c v r B).adjoint.map M) (repetition S r x) (repetition S r x) =
      u.ideal.adjoint.map M x x := by
  obtain ⟨z, hz⟩ := h.thin hy hF hn x
  have h1 := he 1
  rw [expose_one] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (y.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, ht] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv
  have hx := congrArg (fun T : Act Q start start => T default default) hv
  simpa only [Point.prepared] using hx

end

/-!
## The comparison observable on a retained digit experiment
-/

omit [Nonempty Q] [Nonempty S] [Nonempty A] [DecidableEq J] [Fintype J] in
theorem full_restrict (b : Net G J A B) {p : J → Bool}
    (hp : ∀ i ∈ b.events, p i) (f : J → Bool) :
    b.full (G.intact _) (retain p f) = b.full (G.intact _) f := by
  have h := b.full_index id (retain p f) f
    (fun j hj => by simp [retain, hp j hj])
  have hi : b.index id = b := by
    clear h hp
    induction b <;> simp_all only [Net.index, id_eq]
  rwa [hi] at h

theorem Retains.point (h : Retains c v P L u e t) (hr : RecoveryRange c v)
    (a : Adapter Q T) (hF : t.project F = ∅) (x : Wire A Q)
    {K : Pull T (region S r A) (region S r B)}
    (hk : K ∈ ((Entrance.compile P L r e u).guard a).full ((G.guard a).intact _)
      (flatten m r (marks F)))
    (h1 : K 1 (a.input (repetition S r x)) (a.input (repetition S r x)) = 1) (M : Act Q B B) :
    K ((a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map M))
      (a.input (repetition S r x)) (a.input (repetition S r x)) = u.ideal.adjoint.map M x x := by
  obtain ⟨_, _, j, _, p, ha, hw, he, hu, hi, h⟩ := h
  have hpaid : ∀ i ∈ ((Entrance.compile P L r e u).guard a).events, scope m r p i := by
    rw [Net.guard_events]
    exact paid_scope P L hu hi r
  rw [← full_restrict _ hpaid] at hk
  obtain ⟨N, hn, hx⟩ :=
    ((compile_shadow he ha e L r).guard a).full (a.embed a.fallback) _ hk
  have hc' (Y : Act Q (region S r B) (region S r B)) :
      a.lowerPull N (expose (regionMap S r j) Y) = a.lowerPull K Y := by
    rw [a.lowerPull_apply, a.lowerPull_apply, a.unpack_expose, hx, expose_id]
  have hK : a.lowerPull K 1 (repetition S r x) (repetition S r x) = 1 := by
    have hu : (a.unpack (region S r B)).adjoint.map 1 = 1 := by
      simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
        Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
        KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp (region S r B))
    rw [a.lowerPull_apply, hu, a.pack_pull]
    exact h1
  have ht := h.normalized hr hw he hF x
    (a.lowerPull_path _ _ (Net.full_le _ _ hn)) hc' hK M
  rwa [a.lowerPull_apply, a.pack_pull] at ht

/-!
## Test a guarded decoder at a single occupied input
-/

section

variable [Nonempty B] [Finite O] [DecidableEq O] {o : B ↪ J} {s : Chain m w r (gates o)}

theorem guarded_result (h : Retains c v P L u e t)
    (g : Observed c v P R u (Terminal.root G o) s) (hr : RecoveryRange c v)
    (a : Adapter Q T) (ht : t.project F = ∅) (hs : s.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O) {M : Pull T (region S r A) (region S r B)} :
    let z := flatten m r (marks F)
    let W := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    ((W.finish b).guard a).AtInput z (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro z W b hm
  have hd := g.report hs f
  have hb := guard_prefix (P := P) (L := L) a r e u z
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := (hd.guard a).point hb hm
  rw [expected, Point.observed]
  funext i
  have hi := h.point hr a ht x hk h1 (test f i)
  rw [← eq i] at hi
  exact congrArg Complex.re hi

end

end

/-!
## A joint physical record with two passing projections
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}
    {E : Ports}

theorem selected_joint [Nonempty Q] (a : Adapter Q (words E T)) (hr : RecoveryRange c v)
    (h : Retains c v P L (front u) (initial J A B) t)
    (g : Observed c v P R (front u) (Terminal.root G (final J A B)) s)
    (x : Wire A Q) (f : Wire B Q → O) (F : Finset (Occurrence P L R r u))
    (ht : t.coarse (locate P L R r u) F = ∅) (hs : s.coarse (locate P L R r u) F = ∅)
    {N : Device T (grid (region S r A) E) (grid (region S r B) E)}
    (p : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value p y = a.load (repetition S r x))
    (hn : ((a.expand (physical P L R r u)).primeInputs p).Accounts
      ((InputMap.alphabet (a.gates G)).intact _) (fun j => decide (j ∈ F)) N) :
    born (f ∘ R.ballot r B ∘ a.read) (N.map (density y)) = expected u x f := by
  obtain ⟨M, hm, he⟩ := Net.at_input _ p y hn
  rw [hy] at hm he
  rw [Point.observed, ← expected_front u]
  refine Eq.trans (b := Point.outcome (a.load (repetition S r x))
    (f ∘ R.ballot r B ∘ a.read) M) ?_ ?_
  · funext z
    exact congrArg Complex.re (he _)
  change Point.outcome ((collect (region S r A) E T).symm (a.input (repetition S r x)))
    ((f ∘ R.ballot r B ∘ a.output) ∘ collect (region S r B) E T) M = _
  rw [Point.grouped]
  exact guarded_result (F := pull (locate P L R r u) F) h g hr a ht hs x f
    (guard_point P L R a u F
      (Net.unroll_point (L := G.guard a) (u := (physical P L R r u).guard a) hm))

end

section

variable {E : Ports}

/-!
## Comparison after the physical digit circuit
-/

section

theorem mixed_adjoint {U V X : Type} [Fintype V] [Fintype X]
    (L : KrausFamily U V) (R : KrausFamily V X) (M : Matrix X X ℂ) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def extract (a : Adapter Q (words E T)) (D : Device Q B C) :
    KrausFamily (Wire (grid B E) T) (Wire C Q) :=
  (D.comp (a.unpack B)).reindex (collect B E T) (Equiv.refl _)

theorem extract_tp (a : Adapter Q (words E T)) {D : Device Q B C} (h : D.IsTP) :
    (extract a D).IsTP :=
  (h.comp (a.unpack_tp _)).reindex _ _

theorem extract_pull (a : Adapter Q (words E T)) (D : Device Q B C) (X : Act Q C C) :
    (extract a D).adjoint.map X =
      ((a.unpack _).adjoint.map (D.adjoint.map X)).submatrix (collect B E T) (collect B E T) := by
  have hh := pull_reindex (D.comp (a.unpack B)) (collect B E T) (Equiv.refl _) X
  rw [mixed_adjoint] at hh
  exact hh

local instance emptyExtraction : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem extract_at [DecidableEq O] (a : Adapter Q (words E T)) (D : Device Q B C)
    (x : Wire A Q) (f : Wire C Q → O) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M) (z : O) :
    born f ((extract a D).map (N.map (density y))) z =
      ((gather M) ((a.unpack _).adjoint.map (D.adjoint.map (test f z)))
        (a.input x) (a.input x)).re := by
  rw [born, ← trace_test, Matrix.trace_mul_comm, (extract a D).trace_map_mul,
    N.trace_map_mul, density, (prepare y).trace_map_mul, Matrix.one_mul,
    Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Point.prepared, he, extract_pull]
  rfl

end

/-!
## Factor the actual noisy digit measurement into prefix and terminal pulls
-/

theorem matched_outcome [DecidableEq O] (a : Adapter Q (words E T))
    (x : Wire A Q) (g : Wire B Q → O) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M) :
    born (g ∘ a.read) (N.map (density y)) =
      Point.outcome (a.input x) (g ∘ a.output) (gather M) := by
  rw [Point.observed, ← Point.grouped]
  funext z
  exact congrArg Complex.re (he _)

theorem measured_tail (a : Adapter Q (words E T)) (z : J → Bool)
    (d : Hardware (InputMap.alphabet (a.gates G)) J) (t : Net G J B B) :
    let N := ((a.expand t).primeInputs none).run z d
    gather N.adjoint.map ∈ LevelReduction.cross ((t.guard a).path z) ∧
      gather N.adjoint.map 1 = 1 := by
  intro N
  constructor
  · have hn := (Net.run_accounts ((a.expand t).primeInputs none) z d).mem
    rw [Net.prime_none] at hn
    exact Net.full_le _ _ (Net.unroll_full z (t.guard a) hn)
  rw [gather_one, pull_one _ (Net.run_tp _ _ _), blocks, Matrix.submatrix_one_equiv]

theorem matched_extend (a : Adapter Q (words E T))
    (x : Wire A Q) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M)
    (K : Device T (grid B E) (grid B E)) :
    Point.Matches y (a.load x) (K.comp N).adjoint.map (M.comp K.adjoint.map) := by
  intro Z
  rw [pull_comp]
  exact he _

theorem gather_chain (M : Pull T (grid A E) (grid B E))
    (K : Pull T (grid B E) (grid C E)) :
    gather (M.comp K) = (gather M).comp (gather K) := by
  rfl

/-!
## The readout identity uses only the decoder projection
-/

section

variable [Finite O] [DecidableEq O]

theorem digit_read (a : Adapter Q (words E T)) {z : J → Bool}
    {u : Net G J A B} {w : Terminal G J B} {b : Net G J A B}
    (D : Device Q B C) (x : Wire A Q) (f : Wire C Q → O) (g : Wire B Q → O)
    (hd : Observes w u z (fun i => D.adjoint.map (test f i)) g)
    (hb : (b.guard a).path z ≤ serial ((u.guard a).path z) ⊤)
    (j : InputMap.Plan T (grid A E)) (y : Wire (grid A E) T)
    (hy : InputMap.value j y = a.load x)
    (d : Hardware (InputMap.alphabet (a.gates G)) J) :
    born (g ∘ a.read) ((((a.expand (w.finish b)).primeInputs j).run z d).map (density y)) =
      born f ((extract a D).map ((((a.expand b).primeInputs j).run z d).map (density y))) := by
  let N := ((a.expand b).primeInputs j).run z d
  obtain ⟨M, hm, he⟩ := Net.at_input (a.expand b) j y (Net.run_accounts _ z d)
  rw [hy] at hm he
  have hh := Net.unroll_point (L := G.guard a) (u := b.guard a) hm
  have hk := (b.guard a).full_le _ hh.mem
  rcases w with ⟨_ | t, e⟩
  · change born (g ∘ a.read) (N.map (density y)) = _
    rw [matched_outcome a x g y he]
    funext i
    have hi := (hd.guard a).before_loader (L := .id) (by
      rw [← sandwich_one]
      have h₀ : (1 : Act (words E T) B B) ∈ Submodule.span ℂ {(1 : Act (words E T) B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem h₀ h₀) rfl hb hk i
    rw [Point.outcome, extract_at a D x f y he i]
    exact congrArg (fun Z : Act (words E T) A A => (Z (a.input x) (a.input x)).re) hi
  let K := ((a.expand t).primeInputs none).run z d
  change born (g ∘ a.read) ((K.comp N).map (density y)) = _
  rw [matched_outcome a x g y (matched_extend a x y he K), gather_chain]
  funext i
  obtain ⟨hK, h1⟩ := measured_tail a z d t
  have hi := (hd.guard a).before_loader hK h1 hb hk i
  rw [Point.outcome, LinearMap.comp_apply, extract_at a D x f y he i]
  exact congrArg (fun Z : Act (words E T) A A => (Z (a.input x) (a.input x)).re) hi

end

end

/-!
## The comparison identity uses only the input projection
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {u : Net G J A B} {e : A ↪ J} {t : Chain m w r (gates e)}
    {F : Finset (J × Address m r)}

variable {E : Ports} [DecidableEq O]

theorem digit_compare (h : Retains c v P L u e t) (hr : RecoveryRange c v)
    (a : Adapter Q (words E T)) (hF : t.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (d : Hardware (InputMap.alphabet (a.gates G)) (sites m r J)) :
    let z := flatten m r (marks F)
    let b := Entrance.compile P L r e u
    born f ((extract a (repeatedRead c v r B)).map
      ((((a.expand b).primeInputs j).run z d).map (density y))) = expected u x f := by
  intro z b
  obtain ⟨M, hm, he⟩ := Net.at_input (a.expand b) j y (Net.run_accounts _ z d)
  rw [hy] at hm he
  have hh := Net.unroll_point (L := G.guard a) (u := b.guard a) hm
  rw [expected, Point.observed]
  funext i
  rw [extract_at a _ _ _ _ he, Point.outcome]
  exact congrArg Complex.re (h.point hr a hF x hh.mem hh.norm (test f i))

end

/-!
## Use the original digit numbering even in a shorter comparison run
-/

section

variable {E : Ports}

theorem primed_names (u : Net G J A B) (i : J → I) (j : InputMap.Plan Q A) :
    (u.index i).primeInputs j = (u.primeInputs j).index i := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu, hv]
  | wires _ _ _ hu =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu]

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    {u : Net G J A B} {U F : Finset (Occurrence P L R r u)}

omit [Fintype J] in
theorem physical_names (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :
    physical P L R r u = (executed P L R r u).index (numbering P L R r u) := by
  exact Net.index_twice (executed P L R r u) (address m r ((J ⊕ A) ⊕ B))
    (addressed P L R r u).enumerate

theorem digit_run (a : Adapter Q (words E T)) (hU : U ⊆ F)
    (b : Net G (sites m r ((J ⊕ A) ⊕ B)) X Y) (hb : b.events ⊆ (executed P L R r u).events)
    (j : InputMap.Plan T (grid X E))
    (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u)) :
    let i := numbering P L R r u
    ((a.expand (b.index i)).primeInputs j).run (enabled (mask (active _) U)) d =
      ((a.expand b).primeInputs j).run (Entrance.flags P L R u F)
        (selective (d.via i) (Entrance.flags P L R u U)) := by
  intro i
  have hi : a.expand (b.index i) = (a.expand b).index i := by
    rw [Adapter.expand, Net.guard_index, CircuitCode.index_unroll]
    rfl
  rw [hi, primed_names, ← enlarge (inside hU)]
  refine Net.run_index _ _ _ _ _ ?_
  intro k hk
  rw [Net.prime_events, a.events] at hk
  have he : (i k).val = address m r ((J ⊕ A) ⊕ B) k := by
    apply Net.enumerate_val
    rw [addressed, Net.events_index]
    exact List.mem_map.mpr ⟨k, hb hk, rfl⟩
  rw [Bool.eq_iff_iff, struck, ← he]
  simp [enabled, mask, active]

end

/-!
## The same digit experiment on a subset of a passing draw
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}
    {E : Ports}

variable {U F : Finset (Occurrence P L R r u)} {a : Adapter Q (words E T)}
    {d' : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u)}

def digitMiddle (c : Code Q S) (v : Script H S S) (a : Adapter Q (words E T))
    (u : Net G J A B) (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u))
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (f : Wire B Q → O) :=
  measuredAfter ((a.expand (holding P L R r u)).primeInputs j)
    d (density y) (extract a (repeatedRead c v r B)) f

theorem read_digits (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hF : s.coarse (locate P L R r u) F = ∅) (hU : U ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) (j : InputMap.Plan T (grid (region S r A) E))
    (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) :
    ((a.expand (physical P L R r u)).primeInputs j).reports d' (density y)
      (f ∘ R.ballot r B ∘ a.read) (mask (active _) U) =
      digitMiddle c v a u d' j y f (mask (active _) U) := by
  rw [Net.reports, digitMiddle, measuredAfter, physical_names, holding,
    digit_run a hU _ (fun _ h => h),
    digit_run a hU (working P L r u) (part (tail P R r u) _).subset]
  exact digit_read a (repeatedRead c v r B) (repetition S r x) f (f ∘ R.ballot r B)
    (hs.report (F := pull (locate P L R r u) F) hF f)
    (guard_prefix (P := P) (L := L) a r (initial J A B) (front u) _) j y hy _

omit [Finite O] in
theorem compare_digits [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Retains c v P L (front u) (initial J A B) t)
    (hF : t.coarse (locate P L R r u) F = ∅) (hU : U ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) (j : InputMap.Plan T (grid (region S r A) E))
    (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) :
    digitMiddle c v a u d' j y f (mask (active _) U) = expected u x f := by
  rw [digitMiddle, measuredAfter, holding,
    digit_run a hU (working P L r u) (part (tail P R r u) _).subset,
    ← expected_front u]
  exact digit_compare ht hr a (F := pull (locate P L R r u) F) hF x f j y hy _

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
