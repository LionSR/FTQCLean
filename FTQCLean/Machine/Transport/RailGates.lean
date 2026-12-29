/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailPhases
import FTQCLean.Machine.Transport.RailDetector

/-!
# Physical gates with dual-rail protection on the long trips

The pairing CNOTs are three distinct pulses. The validity of the
fault regions is proved at each pulse on the entire register.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Contacts (Closed closed_rydberg closed_hadamards numMeas_rydberg)
open Cat.Amplitude (gram_zeroOp)

variable {A B : Type}

/-- The remote pulse addresses primaries only. -/
def edges (B : Type) (ps : List (A × A)) : List ((A ⊕ B) × (A ⊕ B)) :=
  ps.map fun e => (.inl e.1, .inl e.2)

theorem disjoint_edges {ps : List (A × A)} (h : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    ((edges B ps).flatMap fun e => [e.1, e.2]).Nodup := by
  have he : (edges B ps).flatMap (fun e => [e.1, e.2]) =
      (ps.flatMap fun e => [e.1, e.2]).map Sum.inl := by
    simp [edges, List.flatMap_map, List.map_flatMap]
  rw [he]
  exact h.map Sum.inl_injective

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {ps : List (A × A)} {qs : List A}
  {S : Finset A} {Z : Finset B}

theorem closed_edges (h : Closed S (emitRydberg ps)) :
    Closed (S.disjSum Z) (emitRydberg (edges B ps)) := by
  apply closed_rydberg
  intro p hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
  simp only [inl_mem_disjSum]
  by_cases he : a = b
  · rw [he]
  obtain ⟨g,hg,hg'⟩ := h (.gate (.CZ a b he)) (List.mem_filterMap.mpr
    ⟨(a,b),hab,by simp [he]⟩)
  cases hg
  simp [CliffordGate.support, insert_subset_iff, disjoint_insert_left] at hg'
  tauto

theorem hadamards_lift (h : qs.Nodup) :
    zeroOp (hadamards (qs.map (Sum.inl : A → A ⊕ B))) = lift B (zeroOp (hadamards qs)) := by
  ext x y
  change _ = zeroOp (hadamards qs) (x ∘ Sum.inl) (y ∘ Sum.inl) *
    (1 : Matrix (B → F2) (B → F2) ℂ) (x ∘ Sum.inr) (y ∘ Sum.inr)
  rw [zeroOp_hadamards (h.map Sum.inl_injective), zeroOp_hadamards h, piKron_apply,
    piKron_apply, Fintype.prod_sum_type]
  have he : (∏ i, (1 : Matrix F2 F2 ℂ) (x (.inr i)) (y (.inr i))) =
      (1 : Matrix (B → F2) (B → F2) ℂ) (x ∘ Sum.inr) (y ∘ Sum.inr) := by
    change (piKron (fun _ : B => (1 : Matrix F2 F2 ℂ))) (x ∘ Sum.inr) (y ∘ Sum.inr) = _
    rw [piKron_one]
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false, ↓reduceIte, Sum.inl.injEq,
    exists_eq_right, Function.comp_apply]
  rw [he]

def sign (ps : List (A × A)) (x : A → F2) : ℂ :=
  (-1 : ℂ) ^ (ps.map fun e => x e.1 * x e.2).sum.val

theorem diagonal_eq (h : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    zeroOp (emitRydberg ps) = diagonal (sign ps) := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext x
  rw [Cat.Contacts.rydberg_apply ps (flatMap_pairs_nodup_props h).1, mulVec_diagonal]
  rfl

theorem matching_lift (h : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    zeroOp (emitRydberg (edges B ps)) = lift B (diagonal (sign ps)) := by
  rw [diagonal_eq (disjoint_edges h), lift_diagonal]
  simp [sign, edges, Function.comp_def]

/-- Schedule slots before inserting the unknown phase histories.
A pulse slot can include any bounded local work. An ordinary wait
has no ideal rotation. A protected wait carries a collective field. -/
inductive Cycle (A B : Type) where
  | pulse (m : FlatCircuit (A ⊕ B))
  | wait
  | flight

abbrev Code (A B : Type) := List (Cycle A B)

namespace Cycle

def op (e : A ↪ B) (f : Field A B) : Cycle A B → Quantum.Op (A ⊕ B)
  | pulse m => zeroOp m
  | wait => 1
  | flight => f.apply e

def pulseCost : Cycle A B → ℕ
  | pulse _ => 1
  | _ => 0

end Cycle

namespace Code

variable (e : A ↪ B) (f : ℕ → Field A B)

def run (L : Code A B) := L.mapIdx fun i a => a.op e (f i)

theorem run_length (L : Code A B) : (run e f L).length = L.length :=
  List.length_mapIdx

def pulses (L : Code A B) := (L.map Cycle.pulseCost).sum

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pulses_append (L M : Code A B) :
    pulses (L ++ M) = pulses L + pulses M := by simp [pulses]

theorem run_append (L M : Code A B) :
    run e f (L ++ M) = run e f L ++ run e (fun i => f (i + L.length)) M :=
  List.mapIdx_append

def wait (n : ℕ) : Code A B := List.replicate n .wait

def travel (n : ℕ) : Code A B := List.replicate n .flight

def pulse (m : FlatCircuit (A ⊕ B)) : Code A B := [.pulse m]

theorem run_travel (n : ℕ) :
    run e f (travel n) = journey e ((List.range n).map f) := by
  rw [travel, run, List.mapIdx_replicate, journey, List.map_map]
  rfl

theorem run_wait (n : ℕ) :
    run e f (wait n) = List.replicate n 1 := by
  rw [wait, run, List.mapIdx_replicate]
  simp [Cycle.op]

theorem run_pulse (m : FlatCircuit (A ⊕ B)) :
    run e f (pulse m) = [zeroOp m] := rfl

def Valid (L : Code A B) := ∀ m, Cycle.pulse m ∈ L → m.numMeas = 0

def Stable (T : Finset (A ⊕ B)) (L : Code A B) := ∀ m, Cycle.pulse m ∈ L → Closed T m

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem Valid.append {L M : Code A B} (h : Valid L) (g : Valid M) : Valid (L ++ M) :=
  fun m hm => (List.mem_append.mp hm).elim (h m) (g m)

theorem Stable.append {L M : Code A B} {T : Finset (A ⊕ B)} (h : Stable T L) (g : Stable T M) :
    Stable T (L ++ M) := fun m hm => (List.mem_append.mp hm).elim (h m) (g m)

theorem clean {L : Code A B} (h : Valid L) : Clean (run e f L) := by
  intro G hg
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
  have ha : L[i] ∈ L := List.getElem_mem hi
  generalize L[i] = a at ha ⊢
  cases a with
  | wait => simp [Cycle.op]
  | flight => exact Field.gram _ _
  | pulse m => exact gram_zeroOp _ (h m ha)

theorem preserves {L : Code A B} {T : Finset (A ⊕ B)} (h : Stable T L) :
    Preserves T (run e f L) := by
  intro G hg
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
  have ha : L[i] ∈ L := List.getElem_mem hi
  generalize L[i] = a at ha ⊢
  cases a with
  | wait => exact Keeps.one _
  | flight => exact Field.preserves _ _ _
  | pulse m => exact Keeps.gates (h m ha)

theorem total_wait (n : ℕ) : total (run e f (wait n)) = 1 := by
  simp [total, run_wait]

theorem total_pulse (m : FlatCircuit (A ⊕ B)) :
    total (run e f (pulse m)) = zeroOp m := by simp [total, run_pulse]

/-- Two short local movesets sandwich the CZ pulse. -/
def link (n : ℕ) : Code A B :=
  pulse (hadamards ((links e).map Prod.snd)) ++ wait n ++ pulse (emitRydberg (links e)) ++
    wait n ++ pulse (hadamards ((links e).map Prod.snd))

omit [Fintype B] in
theorem valid_link (n : ℕ) : Valid (link e n) := by
  intro m hm
  simp only [link, pulse, wait, List.mem_append, List.mem_singleton, List.mem_replicate,
    Cycle.pulse.injEq, reduceCtorEq, and_false, or_false] at hm
  rcases hm with (rfl | rfl) | rfl <;> first | exact numMeas_hadamards _ | exact numMeas_rydberg _

theorem stable_link (n : ℕ) (he : ∀ i, e i ∈ Z ↔ i ∈ S) : Stable (S.disjSum Z) (link e n) := by
  intro m hm
  simp only [link, pulse, wait, List.mem_append, List.mem_singleton, List.mem_replicate,
    Cycle.pulse.injEq, reduceCtorEq, and_false, or_false] at hm
  rcases hm with (rfl | rfl) | rfl
  · exact closed_hadamards _ _
  · apply closed_rydberg
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    simp [he]
  · exact closed_hadamards _ _

theorem total_link (n : ℕ) : total (run e f (link e n)) = encode e := by
  simp only [link, run_append, total_append, total_wait, total_pulse, Matrix.one_mul,
    encode, controlled, zeroOp_append]

def outbound (n u v : ℕ) : Code A B := link e n ++ travel u ++ wait v

def inbound (n u v : ℕ) : Code A B := wait v ++ travel u ++ link e n

omit [Fintype B] in
theorem valid_outbound (n u v : ℕ) : Valid (outbound e n u v) := by
  intro m hm
  apply valid_link e n m
  simpa [outbound, wait, travel, List.mem_replicate] using hm

omit [Fintype B] in
theorem valid_inbound (n u v : ℕ) : Valid (inbound e n u v) := by
  intro m hm
  apply valid_link e n m
  simpa [inbound, wait, travel, List.mem_replicate] using hm

theorem stable_outbound (n u v : ℕ) (he : ∀ i, e i ∈ Z ↔ i ∈ S) :
    Stable (S.disjSum Z) (outbound e n u v) := by
  intro m hm
  apply stable_link e n he m
  simpa [outbound, wait, travel, List.mem_replicate] using hm

theorem stable_inbound (n u v : ℕ) (he : ∀ i, e i ∈ Z ↔ i ∈ S) :
    Stable (S.disjSum Z) (inbound e n u v) := by
  intro m hm
  apply stable_link e n he m
  simpa [inbound, wait, travel, List.mem_replicate] using hm

theorem total_outbound (n u v : ℕ) :
    ∃ l, total (run e f (outbound e n u v)) = total (journey e l) * encode e := by
  simp only [outbound, run_append, total_append, total_wait, run_travel, total_link,
    Matrix.one_mul]
  exact ⟨_, rfl⟩

theorem total_inbound (n u v : ℕ) :
    ∃ r, total (run e f (inbound e n u v)) = encode e * total (journey e r) := by
  simp only [inbound, run_append, total_append, total_wait, run_travel, total_link,
    Matrix.mul_one]
  exact ⟨_, rfl⟩

def h (B : Type) (qs : List A) : Code A B := pulse (hadamards (qs.map Sum.inl))

def cz (n u v : ℕ) (ps : List (A × A)) : Code A B :=
  outbound e n u v ++ pulse (emitRydberg (edges B ps)) ++ inbound e n u v

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem valid_h : Valid (h B qs) := by
  intro m hm
  simp only [h, pulse, List.mem_singleton, Cycle.pulse.injEq] at hm
  subst m
  exact numMeas_hadamards _

theorem stable_h : Stable (S.disjSum Z) (h B qs) := by
  intro m hm
  simp only [h, pulse, List.mem_singleton, Cycle.pulse.injEq] at hm
  subst m
  exact closed_hadamards _ _

theorem carries_h (hd : qs.Nodup) : Carries (zeroOp (hadamards qs)) (run e f (h B qs)) := by
  rw [Carries, h, total_pulse, hadamards_lift hd, select_lift]

omit [Fintype B] in
theorem valid_cz (n u v : ℕ) : Valid (cz e n u v ps) := by
  refine ((valid_outbound e n u v).append ?_).append (valid_inbound e n u v)
  intro m hm
  simp only [pulse, List.mem_singleton, Cycle.pulse.injEq] at hm
  subst m
  exact numMeas_rydberg _

theorem stable_cz (n u v : ℕ) (he : ∀ i, e i ∈ Z ↔ i ∈ S)
    (hc : Closed S (emitRydberg ps)) : Stable (S.disjSum Z) (cz e n u v ps) := by
  refine ((stable_outbound e n u v he).append ?_).append (stable_inbound e n u v he)
  intro m hm
  simp only [pulse, List.mem_singleton, Cycle.pulse.injEq] at hm
  subst m
  exact closed_edges hc

theorem carries_cz (n u v : ℕ) (hd : (ps.flatMap fun p => [p.1, p.2]).Nodup) :
    Carries (zeroOp (emitRydberg ps)) (run e f (cz e n u v ps)) := by
  obtain ⟨l,hl⟩ := total_outbound e f n u v
  obtain ⟨r,hr⟩ := total_inbound e (fun i => f (i + (outbound e n u v ++
    pulse (emitRydberg (edges B ps))).length)) n u v
  rw [Carries, cz, run_append, run_append, total_append, total_append, total_pulse, hl, hr,
    matching_lift hd, diagonal_eq hd]
  simpa only [Matrix.mul_assoc] using carries_visit e l r (sign ps)

theorem carries_detector (g : ℕ → Field A B) (n u v : ℕ) :
    Carries 1 (run e f (outbound e n u v) ++ run e g (inbound e n u v)) := by
  obtain ⟨l,hl⟩ := total_outbound e f n u v
  obtain ⟨r,hr⟩ := total_inbound e g n u v
  rw [Carries, total_append, hl, hr, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    fixed_journey, fixed_journey, ← Matrix.mul_assoc, twice, Matrix.one_mul, Matrix.mul_one]

theorem commutes_detector {Q U : Type} [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U]
    (e : Q ⊕ U ↪ B) (f : ℕ → Field (Q ⊕ U) B) (n u v : ℕ) (y : U → F2) :
    Commute (total (run e f (inbound e n u v))) (detector Q B y) := by
  obtain ⟨r,hr⟩ := total_inbound e f n u v
  rw [hr, detector, read_diagonal]
  exact (commute_encode _ _).symm.mul_left (commute_journey _ _ _)

end Code

end

end AtomArray.Transport.Rail
