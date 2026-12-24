/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction

/-!
# Physically separate polynomial-code report decoders

A report decoder uses one resident raw block and writes its own
correction and rejection dits. These are the actual control sites of
the terminal coordinate circuit. The finite table is compiled into
shifts, SUMs, and multiplication-adds with private clean workspace.

The compiler realizes the minimum-distance reporting rule in published
§§4.10–4.11. Its truth-table synthesis does not require an efficient
reversible nearest-codeword algorithm.
-/

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr

variable {p : ℕ} [Fact p.Prime]

namespace FeedbackGate

variable {S T : Type} [DecidableEq S] [DecidableEq T]

/-- Move the ports of a primitive gate to physical addresses. -/
def embed (e : S ↪ T) : FeedbackGate S p → FeedbackGate T p
  | .shift t a => .shift (e t) a
  | .sum c t h => .sum (e c) (e t) (fun he => h (e.injective he))
  | .multiplyAdd l r t hlr hlt hrt => .multiplyAdd (e l) (e r) (e t)
      (fun h => hlr (e.injective h)) (fun h => hlt (e.injective h)) (fun h => hrt (e.injective h))

omit [Fact p.Prime] [DecidableEq S] [DecidableEq T] in
@[simp] theorem embed_target (e : S ↪ T) (g : FeedbackGate S p) :
    (g.embed e).target = e g.target := by
  cases g <;> rfl

omit [DecidableEq S] [DecidableEq T] in
@[simp] theorem embed_offset (e : S ↪ T) (g : FeedbackGate S p) (x : T → ZMod p) :
    (g.embed e).offset x = g.offset (x ∘ e) := by
  cases g <;> rfl

omit [Fact p.Prime] in
theorem embed_ports (e : S ↪ T) (g : FeedbackGate S p) :
    (g.embed e).ports = g.ports.map e := by
  cases g <;> simp [embed, ports]

/-- Restricting an addressed gate to its embedded register gives the
original primitive gate. -/
theorem embed_apply (e : S ↪ T) (g : FeedbackGate S p) (x : T → ZMod p) :
    ((g.embed e).perm x) ∘ e = g.perm (x ∘ e) := by
  funext s
  by_cases h : s = g.target
  · subst s
    simp [perm_apply, Function.comp_def]
  · have he : e s ≠ e g.target := fun he => h (e.injective he)
    simp [perm_apply, Function.comp_def, he, h]

theorem schedule_embed_apply (e : S ↪ T) (gs : List (FeedbackGate S p)) (x : T → ZMod p) :
    (schedulePerm (gs.map (fun g => g.embed e)) x) ∘ e = schedulePerm gs (x ∘ e) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons, schedulePerm_cons, schedulePerm_cons, ih, embed_apply]

/-- A schedule never changes a site omitted from every physical port
list. This statement does not require a fault-free input basis word. -/
theorem schedule_preserves_site (gs : List (FeedbackGate T p))
    (x : T → ZMod p) (s : T) (h : ∀ g ∈ gs, s ∉ g.ports) :
    schedulePerm gs x s = x s := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [schedulePerm_cons, ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact g.perm_apply_of_notMem_ports x s (h g List.mem_cons_self)

end FeedbackGate

namespace PrivateReports

open FeedbackGate
open AddressedFaultSupport

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Raw (I : Type) (p : ℕ) := I → Word I p

/-- The compiler's added index is a padded raw wire and, on the output
side, a separate rejection dit. -/
abbrev CompilerSite (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  FeedbackCircuit.Site (Option I) (FeedbackCircuit.factorCount (Option I) p)

/-- The three extra physical sites are incoming data, the resident
replacement site, and terminal scratch. Correction and rejection
ports are already sites of the private compiler. -/
abbrev Port (I : Type) (p : ℕ) [Fintype I] [NeZero p] := CompilerSite I p ⊕ Fin 3
abbrev Site (I : Type) (p : ℕ) [Fintype I] [NeZero p] := I × Port I p
abbrev Basis (I : Type) (p : ℕ) [Fintype I] [NeZero p] := Site I p → ZMod p

def compilerSites (i : I) : CompilerSite I p ↪ Site I p :=
  ⟨fun s => (i, .inl s), fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)⟩

private def recoveryPort (i : I) : CoordinateRecovery.Port → Port I p
  | .data => .inr 0
  | .replacement => .inr 1
  | .work => .inr 2
  | .correction => .inl (.data (some i))
  | .reject => .inl (.data none)

/-- Wire the classical outputs into the already allocated terminal
control sites. No copy of an indication dit is inserted here. -/
def recoverySites : CoordinateRecovery.Site I ↪ Site I p where
  toFun s := (s.1, recoveryPort s.1 s.2)
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    have hh : recoveryPort i a = recoveryPort i b := congrArg Prod.snd h
    cases a <;> cases b <;> simp_all [recoveryPort]

/-- The actual raw entry of a report block. The padded raw wire is
never used as an input to the decoder's mathematical rule. -/
def rawSite (j i : I) : Site I p := (j, .inl (.raw (some i)))

/-- Reversible truth table for one published report. Both outputs have
their own target qudits. The unused targets have offset zero. -/
noncomputable def reportOffset (C : LinearCode (ZMod p) I) (q : ℕ)
    (i : I) (raw : Option I → ZMod p) : Option I → ZMod p :=
  let e := correctionLeader C (raw ∘ some)
  fun
  | none => if q < hammingNorm e then 1 else 0
  | some j => if j = i then -e i else 0

/-- Compile that table on the private sites of this report block. -/
noncomputable def reportLane (C : LinearCode (ZMod p) I) (q : ℕ) (i : I) :
    List (FeedbackGate (Site I p) p) :=
  (FeedbackCircuit.tableSchedule (reportOffset C q i)).map (fun g => g.embed (compilerSites i))

noncomputable def reportSchedule (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) :
    List (FeedbackGate (Site I p) p) :=
  order.flatMap (reportLane C q)

noncomputable def reportAndUse (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) :
    List (FeedbackGate (Site I p) p) :=
  reportSchedule C q order ++
    (CoordinateRecovery.recoverySchedule order).map (fun g => g.embed recoverySites)


/-- The physical ports of a report gate are in the image of its own
compiler embedding. -/
theorem reportLane_ports (C : LinearCode (ZMod p) I) (q : ℕ) (i : I)
    {g : FeedbackGate (Site I p) p} (hg : g ∈ reportLane C q i)
    {s : Site I p} (hs : s ∈ g.ports) : ∃ t, compilerSites i t = s := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
  rw [embed_ports] at hs
  obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hs
  exact ⟨t, ht⟩

private theorem reportLane_off (C : LinearCode (ZMod p) I) (q : ℕ) (i : I)
    (x : Basis I p) (s : Site I p) (hs : s.1 ≠ i) :
    schedulePerm (reportLane C q i) x s = x s := by
  apply schedule_preserves_site
  intro g hg hmem
  obtain ⟨t, rfl⟩ := reportLane_ports C q i hg hmem
  exact hs rfl

private theorem reportSchedule_absent (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (i : I) (hi : i ∉ order) (x : Basis I p) (s : Site I p) (hs : s.1 = i) :
    schedulePerm (reportSchedule C q order) x s = x s := by
  induction order generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [reportSchedule, List.flatMap_cons, schedulePerm_append]
    change schedulePerm (reportSchedule C q js) (schedulePerm (reportLane C q j) x) s = _
    rw [ih (fun hj => hi (List.mem_cons_of_mem _ hj))]
    exact reportLane_off C q j x s (fun he => hi (List.mem_cons.mpr (Or.inl (hs.symm.trans he))))

/-- On any input, the physical compiler sites of one lane see exactly
the isolated table circuit. Other lanes have disjoint addresses. -/
theorem reportSchedule_compiler (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (i : I) (hi : i ∈ order) (x : Basis I p) :
    (schedulePerm (reportSchedule C q order) x) ∘ compilerSites i =
      schedulePerm (FeedbackCircuit.tableSchedule (reportOffset C q i)) (x ∘ compilerSites i) :=
  by
    induction order generalizing x with
    | nil => simp at hi
    | cons j js ih =>
      rw [reportSchedule, List.flatMap_cons, schedulePerm_append]
      change (schedulePerm (reportSchedule C q js) (schedulePerm (reportLane C q j) x)) ∘
        compilerSites i = _
      rcases List.mem_cons.mp hi with rfl | hij
      · have habs := (List.nodup_cons.mp hn).1
        rw [← schedule_embed_apply (compilerSites i)]
        funext t
        exact reportSchedule_absent C q js i habs _ (compilerSites i t) rfl
      · rw [ih (List.nodup_cons.mp hn).2 hij]
        congr 1
        funext t
        exact reportLane_off C q j x (compilerSites i t)
          (fun he => (List.nodup_cons.mp hn).1 (he ▸ hij))

private theorem reportSchedule_extra (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (x : Basis I p) (i : I) (k : Fin 3) :
    schedulePerm (reportSchedule C q order) x (i, .inr k) = x (i, .inr k) := by
  apply schedule_preserves_site
  intro g hg hs
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hg
  obtain ⟨t, ht⟩ := reportLane_ports C q j hj hs
  have ht' := congrArg Prod.snd ht
  cases ht'

/-- The live input is data, the resident replacement block, and a
raw word in each private report block. -/
abbrev Payload (I : Type) (p : ℕ) := (Word I p × Word I p) × Raw I p

private def pad (raw : Word I p) : Option I → ZMod p
  | none => 0
  | some j => raw j

private def extra (x : Payload I p) (i : I) (k : Fin 3) : ZMod p :=
  if k = 0 then x.1.1 i else if k = 1 then x.1.2 i else 0

/-- Allocate zero targets and workspace, leaving all live words in
their physical registers. -/
def prepared (x : Payload I p) : Basis I p
  | (i, .inl t) => FeedbackCircuit.clean 0 (pad (x.2 i)) t
  | (i, .inr k) => extra x i k

/-- The ideal intact report configuration. Both outputs occupy their
terminal ports, and the compiler scratch is again clean. -/
noncomputable def reported (C : LinearCode (ZMod p) I) (q : ℕ) (x : Payload I p) : Basis I p
  | (i, .inl t) =>
    FeedbackCircuit.clean (reportOffset C q i (pad (x.2 i))) (pad (x.2 i)) t
  | (i, .inr k) => extra x i k

/-- Exact ideal action of the complete addressed report computation. -/
theorem reportSchedule_prepared (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x : Payload I p) :
    schedulePerm (reportSchedule C q order) (prepared x) = reported C q x := by
  funext ⟨i, port⟩
  cases port with
  | inl t =>
    have h := congrFun (reportSchedule_compiler C q order hn i (hall i) (prepared x)) t
    change _ = _
    rw [show prepared x ∘ compilerSites i = FeedbackCircuit.clean 0 (pad (x.2 i)) from rfl,
      FeedbackCircuit.tableSchedule_apply, zero_add] at h
    exact h
  | inr k => exact reportSchedule_extra C q order (prepared x) i k

/-- The report controls on the physical terminal ports are exactly the
ones specified by repeated extraction. -/
theorem reported_terminal (C : LinearCode (ZMod p) I) (q : ℕ)
    (extracted : RepeatedExtraction.Basis I I p) (replacement : Word I p) :
    reported C q ((fun i => extracted (none, i), replacement),
      fun j i => extracted (some j, i)) ∘ recoverySites =
      RepeatedExtraction.coordinateInputs C q extracted replacement := by
  funext ⟨i, s⟩
  cases s <;>
    first
    | rfl
    | simp [reported, recoverySites, recoveryPort, reportOffset,
        RepeatedExtraction.coordinateInputs, Function.comp_def, FeedbackCircuit.clean, pad]

/-- The addressed compiled reports feed the already verified terminal
circuit on their resident control wires. -/
theorem reportAndUse_terminal (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (extracted : RepeatedExtraction.Basis I I p) (replacement : Word I p) :
    (schedulePerm (reportAndUse C q order)
      (prepared ((fun i => extracted (none, i), replacement),
        fun j i => extracted (some j, i)))) ∘ recoverySites =
      schedulePerm (CoordinateRecovery.recoverySchedule order)
        (RepeatedExtraction.coordinateInputs C q extracted replacement) := by
  rw [reportAndUse, schedulePerm_append, schedule_embed_apply,
    reportSchedule_prepared C q order hn hall, reported_terminal]


/-- Read the retained raw register by actual physical addresses. -/
def readRaw (x : Basis I p) : Raw I p := fun j i => x (rawSite j i)

private def readPayload (x : Basis I p) : Payload I p :=
  ((fun i => x (i, .inr 0), fun i => x (i, .inr 1)), readRaw x)

private theorem readPayload_reported (C : LinearCode (ZMod p) I) (q : ℕ) (x : Payload I p) :
    readPayload (reported C q x) = x := rfl

/-- Allocate the clean physical workspace in the computational basis
while keeping arbitrary joint reference amplitudes. -/
noncomputable def preparedKet {R : Type} (ψ : R × Payload I p → ℂ) :
    R × Basis I p → ℂ :=
  fun z => ∑ x : Payload I p, if z.2 = prepared x then ψ (z.1, x) else 0

/-- Exact operator of a primitive list, extended by a spectator
reference. -/
def withReference (R : Type) [DecidableEq R] (gs : List (FeedbackGate (Site I p) p)) :
    Matrix (R × Basis I p) (R × Basis I p) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ eval (gs.map addressed)

private theorem addressed_prepared_branch {R : Type} [Fintype R] [DecidableEq R]
    (gs : List (FeedbackGate (Site I p) p)) (ψ : R × Payload I p → ℂ)
    (r : R) (y : Basis I p) :
    (withReference R gs).mulVec (preparedKet ψ) (r, y) =
      ∑ x : Payload I p, if y = schedulePerm gs (prepared x) then ψ (r, x) else 0 := by
  classical
  simp only [withReference, eval_addressed, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Qudit.permMatrix_apply, ← (schedulePerm gs).symm_apply_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, preparedKet]
  simp only [(schedulePerm gs).symm_apply_eq, Fintype.sum_prod_type]

/-- Every fixed report branch of the physical compiler, with arbitrary
joint raw, data, reserve and reference amplitudes. In particular a
basis output with no matching report receives amplitude zero. -/
theorem report_branch {R : Type} [Fintype R] [DecidableEq R] (C : LinearCode (ZMod p) I)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × Payload I p → ℂ) (r : R) (y : Basis I p) :
    (withReference R (reportSchedule C q order)).mulVec (preparedKet ψ) (r, y) =
      ∑ x : Payload I p, if y = reported C q x then ψ (r, x) else 0 := by
  rw [addressed_prepared_branch]
  simp_rw [reportSchedule_prepared C q order hn hall]

/-- A matching report retains exactly the input's complex amplitude. -/
theorem report_branch_match {R : Type} [Fintype R] [DecidableEq R] (C : LinearCode (ZMod p) I)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × Payload I p → ℂ) (r : R) (x : Payload I p) :
    (withReference R (reportSchedule C q order)).mulVec (preparedKet ψ) (r, reported C q x) =
      ψ (r, x) := by
  have h : Function.Injective (reported C q) :=
    Function.LeftInverse.injective (readPayload_reported C q)
  rw [report_branch C q order hn hall]
  simp only [h.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- All physical sites of one output lane, including its entire
private report register and workspace. -/
def laneSites (i : I) : Finset (Site I p) :=
  Finset.univ.filter (fun s => s.1 = i)

@[simp] theorem mem_laneSites (i : I) (s : Site I p) : s ∈ laneSites i ↔ s.1 = i := by
  simp [laneSites]

/-- A lane meets the kept physical bank at a single data site. -/
theorem lane_kept (i : I) :
    (laneSites (p := p) i).filter (fun s => s.2 = .inr 0) = {(i, .inr 0)} := by
  ext ⟨j, t⟩
  simp

private theorem disjoint_laneSites {i j : I} (h : i ≠ j) :
    Disjoint (laneSites (p := p) i) (laneSites j) := by
  apply Finset.disjoint_left.mpr
  intro s hi hj
  exact h (((mem_laneSites i s).mp hi).symm.trans ((mem_laneSites j s).mp hj))

private theorem computation_lane (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    {g : FeedbackGate (Site I p) p} (hg : g ∈ reportSchedule C q order) :
    ∃ i ∈ order, g.ports ⊆ laneSites i := by
  obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
  refine ⟨i, hi, fun s hs => ?_⟩
  obtain ⟨_, rfl⟩ := reportLane_ports C q i hg' hs
  exact (mem_laneSites i _).mpr rfl

/-- Each real private report or terminal gate has all its ports in one lane. -/
theorem reportAndUse_lane (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    {g : FeedbackGate (Site I p) p} (hg : g ∈ reportAndUse C q order) :
    ∃ i ∈ order, g.ports ⊆ laneSites i := by
  rcases List.mem_append.mp hg with hg | hg
  · exact computation_lane C q order hg
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, hu'⟩ := List.mem_flatMap.mp hu
    refine ⟨i, hi, fun s hs => ?_⟩
    rw [embed_ports] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    exact (mem_laneSites i _).mpr ((CoordinateRecovery.mem_laneSites i t).mp
      (CoordinateRecovery.laneSchedule_ports i u hu' ht))

private theorem reportAndUse_closed (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (i : I) (gs : List (Gate (fun _ : Site I p => ZMod p)))
    (hs : ∀ g ∈ gs, g ∈ (reportAndUse C q order).map addressed) :
    ∀ g ∈ gs, Disjoint (laneSites i) g.ports ∨ g.ports ⊆ laneSites i := by
  intro g hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hs g hg)
  obtain ⟨j, _, hport⟩ := reportAndUse_lane C q order hu
  by_cases h : i = j
  · subst j
    exact Or.inr hport
  · exact Or.inl (Finset.disjoint_of_subset_right hport (disjoint_laneSites h))

/-- An arbitrary replacement operator inside the private computation
or its terminal use has an output factor in just its original lane.
This includes phase or mixed local faults without a selected Pauli
basis, on unnormalized joint branches. -/
theorem reportAndUse_one_fault (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (before after : List (Gate (fun _ : Site I p => ZMod p)))
    (g : Gate (fun _ : Site I p => ZMod p))
    (hsplit : (reportAndUse C q order).map addressed = before ++ g :: after)
    (F : Matrix (Basis I p) (Basis I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I p => ZMod p) g.ports) :
    ∃ i ∈ order, ∃ E ∈ ManyBody.supportedOperators (fun _ : Site I p => ZMod p) (laneSites i),
      eval after * F * eval before = E * eval ((reportAndUse C q order).map addressed) := by
  have hg := hsplit ▸ List.mem_append_right before (List.mem_cons_self (a := g) (l := after))
  obtain ⟨u, hu, heu⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, hports⟩ := reportAndUse_lane C q order hu
  have hlocal : g.ports ⊆ laneSites i := heu ▸ hports
  have hclosed := reportAndUse_closed C q order i after (fun v hv =>
    hsplit ▸ List.mem_append_right before (List.mem_cons_of_mem g hv))
  obtain ⟨E, hE, he⟩ := replace_one before after g F hF
  refine ⟨i, hi, E, ManyBody.supportedOperators_mono
    (forward_subset_of_closed after hlocal hclosed) hE, ?_⟩
  rw [hsplit]
  exact he

/-- A pre-existing error contained in one report lane stays in that
lane. In particular this can be used for a single erroneous raw copy.
The hypothesis is on the *joint* support of the input operator. -/
theorem reportAndUse_input_support (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (i : I) (E : Matrix (Basis I p) (Basis I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : Site I p => ZMod p) (laneSites i)) :
    let U := eval ((reportAndUse C q order).map addressed)
    U * E * Uᴴ ∈ ManyBody.supportedOperators (fun _ : Site I p => ZMod p) (laneSites i) :=
  ManyBody.supportedOperators_mono
    (forward_subset_of_closed _ (Finset.Subset.refl _)
      (reportAndUse_closed C q order i _ fun _ h => h))
    (eval_conj_mem_forward _ hE)


private theorem terminal_preserves_raw (order : List I) (x : Basis I p) (j i : I) :
    schedulePerm ((CoordinateRecovery.recoverySchedule order).map
      (fun g => g.embed recoverySites)) x (rawSite j i) = x (rawSite j i) := by
  apply schedule_preserves_site
  intro g hg hs
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
  rw [embed_ports] at hs
  obtain ⟨⟨k, t⟩, _, h⟩ := Finset.mem_map.mp hs
  cases t <;> simp [recoverySites, recoveryPort, rawSite] at h

theorem reportAndUse_raw (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x : Payload I p) :
    readRaw (schedulePerm (reportAndUse C q order) (prepared x)) = x.2 := by
  funext j i
  simp only [readRaw, reportAndUse, schedulePerm_append,
    reportSchedule_prepared C q order hn hall, terminal_preserves_raw]
  rfl

/-- A phase diagonal on the raw reports is carried to the same physical
raw record through perfect report computation and its terminal use.
The scalar can depend jointly on all reports, and the input can be
entangled with an arbitrary reference. -/
theorem reportAndUse_raw_phase {R : Type} [Fintype R] [DecidableEq R]
    (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (phase : Raw I p → ℂ) (ψ : R × Payload I p → ℂ)
    (r : R) (y : Basis I p) :
    (withReference R (reportAndUse C q order)).mulVec
      (preparedKet (fun z => phase z.2.2 * ψ z)) (r, y) =
      phase (readRaw y) *
        (withReference R (reportAndUse C q order)).mulVec (preparedKet ψ) (r, y) := by
  rw [addressed_prepared_branch, addressed_prepared_branch, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · rw [h, reportAndUse_raw C q order hn hall]
  · exact (mul_zero _).symm

/-- A unit-modulus phase on a discarded raw factor leaves the reduced
joint state unchanged. This remains valid for entangled retained
registers and unnormalized branches. -/
theorem raw_phase_partialTrace {K A : Type} [Fintype A] (phase : A → ℂ)
    (hphase : ∀ a, phase a * star (phase a) = 1) (ψ : K × A → ℂ) :
    (Matrix.vecMulVec (fun z => phase z.2 * ψ z)
      (star (fun z => phase z.2 * ψ z))).partialTraceRight =
      (Matrix.vecMulVec ψ (star ψ)).partialTraceRight := by
  ext x y
  simp only [Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (phase a * star (phase a)) * (ψ (x, a) * star (ψ (y, a))) := by ring
    _ = _ := by rw [hphase, one_mul]

private def rawAddress : I × I ↪ Site I p :=
  ⟨fun ji => rawSite ji.1 ji.2, by
    rintro ⟨j, i⟩ ⟨k, t⟩ h
    simpa [rawSite] using h⟩

/-- Only the real raw report wires are discarded by this cut. The
padded wire, both outputs and the work banks are in the complement. -/
def rawRegion : Finset (Site I p) := Finset.univ.map rawAddress

omit [DecidableEq I] in
private theorem rawSite_mem (j i : I) : rawSite (p := p) j i ∈ rawRegion :=
  Finset.mem_map.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩

abbrev Kept (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] :=
  ManyBody.ComplConfig (fun _ : Site I p => ZMod p) rawRegion
abbrev RawConfig (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] :=
  ManyBody.RegionConfig (fun _ : Site I p => ZMod p) rawRegion

/-- Regroup the joint basis to trace just the physical raw report
register, with the reference still on the retained side. -/
def rawSplit (R : Type) : R × Basis I p ≃ (R × Kept I p) × RawConfig I p :=
  ((Equiv.refl R).prodCongr
    ((ManyBody.cutEquiv (fun _ : Site I p => ZMod p) rawRegion).trans
      (Equiv.prodComm (RawConfig I p) (Kept I p)))).trans
    (Equiv.prodAssoc R (Kept I p) (RawConfig I p)).symm

private theorem readRaw_rawSplit_symm {R : Type} (z : (R × Kept I p) × RawConfig I p) :
    readRaw ((rawSplit R).symm z).2 = fun j i => z.2 ⟨rawSite j i, rawSite_mem j i⟩ := by
  funext j i
  exact ManyBody.cutEquiv_symm_apply_mem z.2 z.1.2 (rawSite_mem j i)

/-- Retain the unconditional joint state after discarding the physical
raw reports from a ket. -/
noncomputable def discardRawKet {R : Type} (ψ : R × Basis I p → ℂ) :
    Matrix (R × Kept I p) (R × Kept I p) ℂ :=
  (Matrix.vecMulVec (ψ ∘ (rawSplit R).symm) (star (ψ ∘ (rawSplit R).symm))).partialTraceRight

/-- A raw-only unit-modulus phase before the ideal report and use stage
does not alter the joint state retained by the actual physical trace. -/
theorem reportAndUse_raw_phase_discard {R : Type} [Fintype R] [DecidableEq R]
    (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (phase : Raw I p → ℂ)
    (hphase : ∀ a, phase a * star (phase a) = 1) (ψ : R × Payload I p → ℂ) :
    discardRawKet ((withReference R (reportAndUse C q order)).mulVec
      (preparedKet (fun z => phase z.2.2 * ψ z))) =
      discardRawKet ((withReference R (reportAndUse C q order)).mulVec (preparedKet ψ)) := by
  let U := withReference R (reportAndUse C q order)
  let κ := (U.mulVec (preparedKet ψ)) ∘ (rawSplit R).symm
  let φ : RawConfig I p → ℂ := fun a => phase (fun j i => a ⟨rawSite j i, rawSite_mem j i⟩)
  have hket : (U.mulVec (preparedKet (fun z => phase z.2.2 * ψ z))) ∘ (rawSplit R).symm =
      fun z => φ z.2 * κ z := by
    funext z
    exact (reportAndUse_raw_phase C q order hn hall phase ψ
      ((rawSplit R).symm z).1 ((rawSplit R).symm z).2).trans (by
        rw [readRaw_rawSplit_symm z]
        rfl)
  unfold discardRawKet
  rw [hket]
  exact raw_phase_partialTrace φ (fun a => hphase _) κ

/-- The dit-shift recovery guarantee from repeated extraction now
uses the actual bounded-arity private report and terminal circuits.
Each target word is still a supplied codeword. -/
theorem compiled_shiftAtCut_recovery (before after : List (I × I)) (j₀ i₀ : I)
    (a b : ZMod p) (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c e replacement : Word I p) (targets : Raw I p)
    (hc : c ∈ reedSolomon α k) (ht : ∀ j, targets j ∈ reedSolomon α k)
    (he : hammingNorm e + 1 ≤ q) (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order) :
    let extracted := schedulePerm (RepeatedExtraction.shiftAtCut before after j₀ i₀ a b)
      (RepeatedExtraction.wordBasis.symm (c + e, targets))
    let x := ((fun i => extracted (none, i), replacement), fun j i => extracted (some j, i))
    ∀ j ≠ i₀, schedulePerm (reportAndUse (reedSolomon α k) q order) (prepared x)
      (recoverySites (j, .data)) = c j := by
  dsimp only
  intro j hj
  have heval := congrFun (reportAndUse_terminal (reedSolomon α k) q order ho hoa
    (schedulePerm (RepeatedExtraction.shiftAtCut before after j₀ i₀ a b)
      (RepeatedExtraction.wordBasis.symm (c + e, targets))) replacement) (j, .data)
  rw [show schedulePerm (reportAndUse (reedSolomon α k) q order) _
    (recoverySites (j, .data)) = _ from heval]
  exact (RepeatedExtraction.shiftAtCut_coordinateRecovery before after j₀ i₀ a b hn hall α hα
    hk hkm hq c e replacement targets hc ht he order ho hoa).2 j hj

/-- The two live word ports. Every other port is report or scratch. -/
def wordPort (s : Site I p) : Prop :=
  s.2 = Sum.inr 0 ∨ s.2 = Sum.inr 1

instance (s : Site I p) : Decidable (wordPort s) := by
  unfold wordPort
  infer_instance

/-- Two received words can vary without changing any report, compiler
ancilla, or terminal scratch wire. -/
theorem reported_off_words (C : LinearCode (ZMod p) I) (q : ℕ)
    (raw : Raw I p) (a b : Word I p × Word I p) (s : Site I p)
    (hs : ¬ wordPort s) :
    reported C q (a, raw) s = reported C q (b, raw) s := by
  rcases s with ⟨i, t⟩
  cases t with
  | inl t => rfl
  | inr k =>
    have h : ¬ (k = 0 ∨ k = 1) := by
      simpa [wordPort] using hs
    simp [reported, extra, (not_or.mp h).1, (not_or.mp h).2]

/-- At every other physical address the terminal gates restore the report
configuration exactly. This includes all compiler ancillas and work dits. -/
theorem reportAndUse_off_words (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (a : Word I p × Word I p) (raw : Raw I p) (s : Site I p)
    (hs : ¬ wordPort s) :
    schedulePerm (reportAndUse C q order) (prepared (a, raw)) s =
      reported C q (a, raw) s := by
  classical
  by_cases hrange : s ∈ Set.range (recoverySites (I := I) (p := p))
  · obtain ⟨⟨j, t⟩, rfl⟩ := hrange
    let extracted := RepeatedExtraction.wordBasis.symm (a.1, raw)
    let coord := RepeatedExtraction.coordinateInputs C q extracted a.2
    have h := congrFun (reportAndUse_terminal C q order hn hall extracted a.2) (j, t)
    have hrep := congrFun (reported_terminal C q extracted a.2) (j, t)
    change schedulePerm (reportAndUse C q order) (prepared (a, raw))
        (recoverySites (j, t)) = schedulePerm (CoordinateRecovery.recoverySchedule order) coord
          (j, t) at h
    change reported C q (a, raw) (recoverySites (j, t)) = coord (j, t) at hrep
    rw [h, hrep, CoordinateRecovery.recoverySchedule_apply order hn j (hall j)]
    have hdata : (j, t) ≠ ((j, .data) : CoordinateRecovery.Site I) := by
      intro he
      apply hs
      rw [he]
      exact Or.inl rfl
    have hres : (j, t) ≠ ((j, .replacement) : CoordinateRecovery.Site I) := by
      intro he
      apply hs
      rw [he]
      exact Or.inr rfl
    have hw : coord (j, .work) = 0 := rfl
    by_cases hreject : q < hammingNorm (correctionLeader C (raw j))
    · have hbit : coord (j, .reject) = 1 := ite_eq_left hreject
      rw [CoordinateRecovery.laneSchedule_reject j coord hbit hw,
        Function.update_of_ne hres, Function.update_of_ne hdata]
    · have hbit : coord (j, .reject) = 0 := ite_eq_right hreject
      rw [CoordinateRecovery.laneSchedule_accept j coord hbit hw, Function.update_of_ne hdata]
  · rw [reportAndUse, schedulePerm_append, reportSchedule_prepared C q order hn hall]
    apply schedule_preserves_site
    intro g hg hmem
    obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
    rw [FeedbackGate.embed_ports] at hmem
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hmem
    exact hrange ⟨t, ht⟩

/-- Reading both terminal words suffices to reconstruct every physical
output address at fixed raw data. -/
theorem reportAndUse_reported (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (a : Word I p × Word I p) (raw : Raw I p) :
    let y := schedulePerm (reportAndUse C q order) (prepared (a, raw))
    y = reported C q ((fun j => y (j, .inr 0), fun j => y (j, .inr 1)), raw) := by
  dsimp only
  funext s
  by_cases hs : wordPort s
  · rcases s with ⟨j, t⟩
    change t = Sum.inr 0 ∨ t = Sum.inr 1 at hs
    rcases hs with rfl | rfl <;> simp [reported, extra]
  · rw [reportAndUse_off_words C q order hn hall a raw s hs]
    exact reported_off_words C q raw _ _ s hs

/-- The complete addressed report and terminal schedule on an allocated
input, before tracing any physical register. -/
theorem reportAndUse_amplitude {R : Type} [Fintype R] [DecidableEq R]
    (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (ψ : R × Payload I p → ℂ) (r : R) (y : Basis I p) :
    (withReference R (reportAndUse C q order)).mulVec (preparedKet ψ) (r, y) =
      ∑ x : Payload I p,
        if y = schedulePerm (reportAndUse C q order) (prepared x) then ψ (r, x) else 0 :=
  addressed_prepared_branch _ _ _ _

end PrivateReports
end FTQCLean.AharonovBenOr
