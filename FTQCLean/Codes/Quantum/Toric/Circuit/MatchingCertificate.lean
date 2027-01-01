/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Certificate
import FTQCLean.Codes.Quantum.Toric.Circuit.PlaquetteMatching

/-!
# Solver certificates for the four-layer toric circuit

A solver supplies routes in the labelled star graph, together with rational
potentials and odd-cut dual prices. Two bits per charged slot suffice to
enumerate all sector columns, including two-output CNOT faults. For the
plaquette sector, use dual coordinates and pull the physical costs back.

Pass the measured defect set and the solver’s `Input` to `checkStar` or
`checkFace`. Every step contains an `EdgeKey` and its arrival detector.
For a solver that also returns occupied slots and their two-bit labels,
`checkOutput` checks that particular assignment at the certified optimum.
`star_output` and `face_output` relate it to the original fault experiment.
The two sectors have independent objectives.
-/

namespace Toric.Extraction.SolverCertificate

open DetectorCover DetectorGraph MatchingCertificate

variable {L T : ℕ}

/-- The second bit selects the data output of a CNOT. Other slots need only
the first bit. Distinct hardware locations retain distinct labels. -/
abbrev EdgeKey (L T : ℕ) := ChargedLocation L T × (F2 × F2)

private def pulse (s : Slot L) (b : F2 × F2) : Fault L :=
  match s with
  | .prep w => .prep w (GenPauli.ofZ fun _ => b.1)
  | .cnot d a => .cnot d a (GenPauli.ofZ fun j => if j then b.2 else b.1)
  | .read a => .read a b.1
  | .readIdle e => .readIdle e (GenPauli.ofZ fun _ => b.1)
  | .finalIdle e => .finalIdle e (GenPauli.ofZ fun _ => b.1)

private def bits : Fault L → F2 × F2
  | .prep _ Q | .readIdle _ Q | .finalIdle _ Q => (Q.z (),0)
  | .cnot _ _ Q => (Q.z false,Q.z true)
  | .read _ b => (b,0)

private theorem slot_pulse (s : Slot L) (b : F2 × F2) : (pulse s b).slot = s := by cases s <;> rfl

private theorem pulse_form (f : Fault L) : form (pulse f.slot (bits f)) = form f := by
  cases f with
  | cnot d a Q | read a Q => cases a <;> rfl
  | readIdle e Q | finalIdle e Q => cases e <;> rfl
  | prep w Q => rfl

def graph (w : ChargedLocation L T → ℚ) : Graph (Detector L T) (EdgeKey L T) where
  ends e := faultEndpoints e.1.val.1 (pulse e.1.val.2 e.2)
  weight e := w e.1

private theorem incidence_unique {u v a b : Detector L T} (uv : u ≠ v) (ab : a ≠ b)
    (eq : incidence u v = incidence a b) : (u,v) = (a,b) ∨ (u,v) = (b,a) := by
  have mem (x : Detector L T) (hx : x = u ∨ x = v) : x = a ∨ x = b := by
    by_contra! h
    rcases hx with rfl | rfl <;>
      simpa [incidence, Pi.single_apply, uv, Ne.symm, h.1, h.2] using congrFun eq x
  rcases mem u (.inl rfl) with rfl | rfl <;> rcases mem v (.inr rfl) with rfl | rfl <;>
    simp_all

/-- The enumerated edge choices are exactly the physical one-sector columns. -/
theorem atEdge_iff (hL : 2 ≤ L) (w : ChargedLocation L T → ℚ)
    (i : ChargedLocation L T) (u v : Detector L T) :
    AtEdge hL i u v ↔ ∃ b, (graph w).Step (i,b) u v := by
  constructor
  · rintro ⟨ne,f,eq⟩
    refine ⟨bits f.val,?_⟩
    let g := pulse i.val.2 (bits f.val)
    have rep : form g = form f.val := by
      simpa only [g, f.property] using pulse_form f.val
    have hc : zSignature hL i.val.1 g = incidence u v := by
      rw [signature_eq_stencil,rep,← signature_eq_stencil hL,eq]
    have spec := DetectorCover.faultEndpoints_spec hL i.val.1 g
    change faultEndpoints i.val.1 g = some (u,v) ∨ faultEndpoints i.val.1 g = some (v,u)
    cases he : faultEndpoints i.val.1 g with
    | none =>
      rw [he] at spec
      have h := congrFun (hc.symm.trans spec) u
      simp [incidence,ne] at h
    | some p =>
      rcases p with ⟨a,b⟩
      rw [he] at spec
      rcases incidence_unique spec.1 ne (spec.2.symm.trans hc) with eq | eq <;> simp [eq]
  · rintro ⟨b,step⟩
    let f : LocationLabel i := ⟨pulse i.val.2 b,slot_pulse ..⟩
    have spec := DetectorCover.faultEndpoints_spec hL i.val.1 f.val
    change faultEndpoints i.val.1 f.val = _ ∨ faultEndpoints i.val.1 f.val = _ at step
    rcases step with he | he <;> rw [he] at spec
    · exact ⟨spec.1,f,spec.2⟩
    · exact AtEdge.symm ⟨spec.1,f,spec.2⟩

abbrev Input (L T : ℕ) := Certificate (Detector L T) (EdgeKey L T)

/-- Encoded input with a perfect terminal record, including its final detector time. -/
def word (D : Finset (Detector L T)) : Word L T := fun v => if v ∈ D then 1 else 0

private theorem perfect_iff {hL : 2 ≤ L} {w : ChargedLocation L T → ℝ}
    (ps : List (RoutedPair hL w)) (D : Finset (Detector L T)) :
    Perfect ps (word D) ↔ Covers D RoutedPair.ends ps := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    ext v
    simp [h.mem_iff,word]
  · rintro ⟨nd,eq⟩
    refine ⟨nd,?_⟩
    funext v
    rw [EndpointPairing.syndrome_count,nd.count]
    have h : v ∈ EndpointPairing.points RoutedPair.ends ps ↔ v ∈ D := by
      rw [← eq,List.mem_toFinset]
    by_cases hv : v ∈ D <;> simp [word,h,hv]

variable {hL : 2 ≤ L} {w : ChargedLocation L T → ℚ} {D : Finset (Detector L T)} {c : Input L T}

private theorem route_walk {v u : Detector L T} {xs : List (EdgeKey L T × Detector L T)}
    (fit : (graph w).follows v u xs = true) :
    Walk hL (fun i => (w i : ℝ)) u v ((graph w).cost xs : ℚ) := by
  induction xs generalizing u with
  | nil =>
    have eq : u = v := of_decide_eq_true fit
    simpa [eq,Graph.cost] using Walk.stay (hL := hL) (w := fun i => (w i : ℝ)) v
  | cons hop xs ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp fit
    have edge := (atEdge_iff hL w hop.1.1 u hop.2).mpr ⟨hop.1.2,of_decide_eq_true step⟩
    simpa [Graph.cost,graph] using (Walk.edge (w := fun i => (w i : ℝ)) _ edge).append (ih tail)

private theorem walk_bound (ok : check (graph w) D c = true) {r u v b} (hr : r ∈ D)
    (walk : Walk hL (fun i => (w i : ℝ)) u v b) :
    c.component u = c.component v ∧
      (c.potential r v : ℝ) ≤ (c.potential r u : ℝ) + b := by
  induction walk with
  | stay => simp
  | @edge u v i e =>
    obtain ⟨bits,hs⟩ := (atEdge_iff hL w i u v).mp e
    obtain ⟨col,le⟩ := edge_bound ok hr hs
    exact ⟨col,by exact_mod_cast le⟩
  | append _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1,by linarith [ih₁.2,ih₂.2]⟩

/-- Physical routed pairing represented by the checked data, with exactly the
same rational cost. No reachability or feasibility premise is needed. -/
theorem to_pairing (hL : 2 ≤ L) (ok : check (graph w) D c = true) :
    ∃ ps : List (RoutedPair hL (fun i => (w i : ℝ))), Perfect ps (word D) ∧
      EndpointPairing.cost RoutedPair.charge ps = (c.primal (graph w) : ℝ) := by
  have lift (rs : List (Route (Detector L T) (EdgeKey L T))) (sub : rs ⊆ c.routes) :
      ∃ ps : List (RoutedPair hL (fun i => (w i : ℝ))),
        EndpointPairing.points RoutedPair.ends ps = EndpointPairing.points Route.ends rs ∧
        EndpointPairing.cost RoutedPair.charge ps = ((rs.map fun p => (graph w).cost p.steps).sum
          : ℚ) := by
    induction rs with
    | nil => exact ⟨[],rfl,by simp [EndpointPairing.cost]⟩
    | cons r rs ih =>
      obtain ⟨ps,ep,cost⟩ := ih (List.Subset.trans (List.subset_cons_self ..) sub)
      have walk := route_walk (hL := hL) (routes_fit ok (sub (by simp : r ∈ r :: rs))).1
      let p : RoutedPair hL (fun i => (w i : ℝ)) := ⟨r.ends,_,walk⟩
      refine ⟨p :: ps,?_,?_⟩
      · change r.ends.1 :: r.ends.2 :: _ = r.ends.1 :: r.ends.2 :: _
        exact congrArg (fun ys => r.ends.1 :: r.ends.2 :: ys) ep
      · change ((graph w).cost r.steps : ℝ) + EndpointPairing.cost RoutedPair.charge ps = _
        simp [cost]
  obtain ⟨ps,ep,cost⟩ := lift c.routes (fun _ h => h)
  refine ⟨ps,(perfect_iff ps D).mpr ?_,cost⟩
  simpa only [Covers,ep] using cover ok

private theorem pairing_lower (ok : check (graph w) D c = true)
    (ps : List (RoutedPair hL (fun i => (w i : ℝ)))) (fit : Perfect ps (word D)) :
    (c.primal (graph w) : ℝ) ≤ EndpointPairing.cost RoutedPair.charge ps := by
  let δ (p : RoutedPair hL (fun i => (w i : ℝ))) :=
    c.potential p.ends.1 p.ends.2 - c.potential p.ends.1 p.ends.1
  have cv := (perfect_iff ps D).mp fit
  have dist (p) (hp : p ∈ ps) := walk_bound ok (cv.pair hp).1 p.path
  have low := lower_bound ok ps RoutedPair.ends δ cv
    (fun p hp => ⟨(dist p hp).1,le_rfl⟩)
  calc
    (c.primal (graph w) : ℝ) ≤ (((ps.map δ).sum : ℚ) : ℝ) := by exact_mod_cast low
    _ = (ps.map fun p => (δ p : ℝ)).sum := by simp [Function.comp_def]
    _ ≤ EndpointPairing.cost RoutedPair.charge ps := by
      apply List.sum_le_sum
      intro p hp
      have h := (dist p hp).2
      simp only [δ,Rat.cast_sub]
      linarith

private theorem physical_lower (hw : ∀ i, 0 ≤ (w i : ℝ)) (ok : check (graph w) D c = true)
    (A : FaultAssignment L T) (fit : historyWord hL A = word D) :
    (c.primal (graph w) : ℝ) ≤ historyCost (fun i => (w i : ℝ)) A := by
  obtain ⟨J,hj,cj⟩ := history_to_join hL _ hw A
  obtain ⟨ps,hp,cp⟩ := pairing_of_join hw J
  rw [hj,fit] at hp
  exact (pairing_lower ok ps hp).trans (cp.trans cj)

/-- Verify a star-sector solver result, including positive per-location costs. -/
def checkStar (w : ChargedLocation L T → ℚ) (D : Finset (Detector L T)) (c : Input L T) : Bool :=
  decide (∀ i, 0 < w i) && check (graph w) D c

theorem star_optimum (hL : 2 ≤ L) (ok : checkStar w D c = true) :
    ∃ A : FaultAssignment L T, (∀ i, projectLabel (A i) = A i) ∧ historyWord hL A = word D ∧
      historyCost (fun i => (w i : ℝ)) A = (c.primal (graph w) : ℝ) ∧
      ∀ B, historyWord hL B = word D →
        historyCost (fun i => (w i : ℝ)) A ≤ historyCost (fun i => (w i : ℝ)) B := by
  obtain ⟨pos,fit⟩ := Bool.and_eq_true_iff.mp ok
  have hw (i) : 0 ≤ (w i : ℝ) := by exact_mod_cast ((of_decide_eq_true pos) i).le
  obtain ⟨ps,hp,cp⟩ := to_pairing hL fit
  obtain ⟨A,hz,ha,ca⟩ := realize_pairing hw hp
  have eq := le_antisymm (ca.trans_eq cp) (physical_lower hw fit A ha)
  exact ⟨A,hz,ha,eq,fun B hb => eq.trans_le (physical_lower hw fit B hb)⟩

/-- The solver's plaquette routes use dual coordinates. Each edge is priced
at its corresponding original hardware location. -/
def faceWeights (w : ChargedLocation L T → ℚ) : ChargedLocation L T → ℚ :=
  w ∘ (CircuitDual.location (CircuitDual.physical L)).symm

def checkFace (w : ChargedLocation L T → ℚ) (D : Finset (Detector L T)) (c : Input L T) : Bool :=
  checkStar (faceWeights w) D c

theorem face_optimum (hL : 2 ≤ L) (ok : checkFace w D c = true) :
    ∃ A : FaultAssignment L T, CircuitDual.PureX A ∧ CircuitDual.faceWord hL A = word D ∧
      historyCost (fun i => (w i : ℝ)) A = (c.primal (graph (faceWeights w)) : ℝ) ∧
      ∀ B, CircuitDual.faceWord hL B = word D →
        historyCost (fun i => (w i : ℝ)) A ≤ historyCost (fun i => (w i : ℝ)) B := by
  obtain ⟨pos,fit⟩ := Bool.and_eq_true_iff.mp ok
  have hd (j) : 0 ≤ (faceWeights w j : ℝ) := by exact_mod_cast ((of_decide_eq_true pos) j).le
  have hw (i) : 0 ≤ (w i : ℝ) := by
    simpa [faceWeights] using hd (CircuitDual.location (CircuitDual.physical L) i)
  obtain ⟨ps,hp,cp⟩ := to_pairing hL fit
  obtain ⟨A,hx,ha,ca⟩ := CircuitDual.realize_face_pairing hL _ hw hp
  have low (B) (hb : CircuitDual.faceWord hL B = word D) := physical_lower hd fit
    (CircuitDual.history (CircuitDual.physical L) B) ((CircuitDual.historyWord_dual hL B).trans hb)
  have physical (B) (hb : CircuitDual.faceWord hL B = word D) :
      (c.primal (graph (faceWeights w)) : ℝ) ≤ historyCost (fun i => (w i : ℝ)) B := by
    rw [← CircuitDual.historyCost_dual]
    exact low B hb
  have eq := le_antisymm (ca.trans_eq cp) (physical A ha)
  exact ⟨A,hx,ha,eq,fun B hb => eq.trans_le (physical B hb)⟩

/-- Optional solver output, expressed in the routing coordinates of its sector.
`none` denotes an uncharged location; `some` selects the hardware label. -/
abbrev Labels (L T : ℕ) := ChargedLocation L T → Option (F2 × F2)

def assignment (labels : Labels L T) : FaultAssignment L T := fun i =>
  projectLabel ((labels i).map fun b => ⟨pulse i.val.2 b,slot_pulse ..⟩)

def faceAssignment (labels : Labels L T) : FaultAssignment L T :=
  (CircuitDual.history (CircuitDual.physical L)).symm (assignment labels)

private def endpointWord : Option (Detector L T × Detector L T) → Word L T
  | none => 0
  | some (u,v) => incidence u v

def outputWord (labels : Labels L T) : Word L T := ∑ i : ChargedLocation L T,
  ((labels i).map (fun b => endpointWord (faultEndpoints i.val.1 (pulse i.val.2 b)))).getD 0

def outputCost (w : ChargedLocation L T → ℚ) (labels : Labels L T) : ℚ :=
  ∑ i, if (labels i).isSome then w i else 0

/-- Check the particular assignment returned by a solver against the certified
cost and all detector bits. For a face solve, pass `faceWeights w`. -/
def checkOutput (w : ChargedLocation L T → ℚ) (D : Finset (Detector L T))
    (c : Input L T) (labels : Labels L T) : Bool :=
  decide (outputCost w labels = c.primal (graph w) ∧ ∀ v, outputWord labels v = word D v)

private theorem output_word (hL : 2 ≤ L) (labels : Labels L T) :
    historyWord hL (assignment labels) = outputWord labels := by
  apply Finset.sum_congr rfl
  intro i _
  cases hi : labels i with
  | none => simp [assignment,hi,projectLabel,localWord,fromLabel]
  | some b =>
    let f := pulse i.val.2 b
    change localWord hL (assignment labels i) = _
    simp only [assignment,hi,projectLabel,localWord,fromLabel,Option.map_some,Option.getD_some,
      signature_project]
    have h := DetectorCover.faultEndpoints_spec hL i.val.1 f
    cases he : faultEndpoints i.val.1 f with
    | none => rw [he] at h; exact h
    | some p =>
      rcases p with ⟨u,v⟩
      rw [he] at h
      exact h.2

private theorem output_cost (w : ChargedLocation L T → ℚ) (labels : Labels L T) :
    historyCost (fun i => (w i : ℝ)) (assignment labels) = (outputCost w labels : ℝ) := by
  simp [historyCost,outputCost,assignment,projectLabel,apply_ite]

/-- Acceptance certifies the actual returned Z assignment, including optimality
against every mixed history consistent with the star record. -/
theorem star_output (hL : 2 ≤ L) (ok : checkStar w D c = true) {labels : Labels L T}
    (out : checkOutput w D c labels = true) :
    (∀ i, projectLabel (assignment labels i) = assignment labels i) ∧
    historyWord hL (assignment labels) = word D ∧
    historyCost (fun i => (w i : ℝ)) (assignment labels) = (c.primal (graph w) : ℝ) ∧
    ∀ B, historyWord hL B = word D →
      historyCost (fun i => (w i : ℝ)) (assignment labels) ≤
        historyCost (fun i => (w i : ℝ)) B := by
  obtain ⟨_,_,_,optimal,minimum⟩ := star_optimum hL ok
  obtain ⟨charge,rec⟩ := of_decide_eq_true out
  have eq := (output_cost w labels).trans (congrArg ((↑) : ℚ → ℝ) charge)
  exact ⟨fun _ => projectLabel_idem _,(output_word hL labels).trans (funext rec),eq,
    fun B hb => eq.trans_le (optimal ▸ minimum B hb)⟩

/-- Acceptance certifies the returned X assignment at the original hardware
locations, priced before dual relabelling. -/
theorem face_output (hL : 2 ≤ L) (ok : checkFace w D c = true) {labels : Labels L T}
    (out : checkOutput (faceWeights w) D c labels = true) :
    CircuitDual.PureX (faceAssignment labels) ∧
    CircuitDual.faceWord hL (faceAssignment labels) = word D ∧
    historyCost (fun i => (w i : ℝ)) (faceAssignment labels) =
      (c.primal (graph (faceWeights w)) : ℝ) ∧
    ∀ B, CircuitDual.faceWord hL B = word D →
      historyCost (fun i => (w i : ℝ)) (faceAssignment labels) ≤
        historyCost (fun i => (w i : ℝ)) B := by
  have dual : CircuitDual.history (CircuitDual.physical L) (faceAssignment labels) =
      assignment labels := Equiv.apply_symm_apply ..
  obtain ⟨pure,rec,cost,_⟩ := star_output hL ok out
  obtain ⟨_,_,_,optimal,minimum⟩ := face_optimum hL ok
  have eq := (CircuitDual.historyCost_dual (fun i => (w i : ℝ)) (faceAssignment labels)).symm
  rw [dual] at eq
  refine ⟨CircuitDual.pure_of_dual _ (dual ▸ pure),?_,eq.trans cost,?_⟩
  · rwa [← CircuitDual.historyWord_dual,dual]
  · intro B hb
    exact (eq.trans cost).trans_le (optimal ▸ minimum B hb)

end Toric.Extraction.SolverCertificate
