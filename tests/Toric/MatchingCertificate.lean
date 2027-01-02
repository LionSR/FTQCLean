import FTQCLean.Codes.Quantum.Toric.Circuit.MatchingCertificate
/-! # Executable solver certificate regressions -/

open MatchingCertificate

namespace OddCutExample

private abbrev V := Fin 6
private abbrev E := V × V
private def side : Finset V := {0,1,2}
private def distance (u v : V) : ℚ :=
  if u = v then 0 else if (u ∈ side ↔ v ∈ side) then 1 else 3

private def network : MatchingCertificate.Graph V E where
  ends e := if e.1 = e.2 then none else some e
  weight e := distance e.1 e.2

private def direct (u v : V) : Route V E := ⟨(u,v), [((u,v),v)]⟩

/- Two cheap triangles joined by cost-three edges. An odd triangle must
export one endpoint, certifying total cost five with cut price two. -/
private def solution : Certificate V E where
  routes := [direct 0 1,direct 2 3,direct 4 5]
  dual := ⟨fun _ => 1/2,[⟨side,2⟩]⟩
  component := fun _ => 0
  potential := distance

#guard check network .univ solution && decide (solution.primal network = 5)
#guard !check network .univ {solution with dual := ⟨fun _ => 1/2,[]⟩}
#guard !check network .univ {solution with dual := ⟨fun _ => 1/2,[⟨{0,1},2⟩]⟩}
#guard !check network .univ {solution with dual := ⟨fun _ => 1/2,[⟨side,3⟩,⟨side,-1⟩]⟩}
#guard !check network .univ {solution with routes := [direct 0 1,direct 2 3,direct 4 0]}
#guard !check network .univ {solution with
  routes := [direct 0 1,⟨(2,3),[((4,3),3)]⟩,direct 4 5]}
/- Three cross edges are each shortest and have total cost nine. The
vertex-only objective also equals nine, but cheap within-triangle pairs
violate its dual edge inequalities. -/
private def suboptimal : Certificate V E :=
  {solution with routes := [direct 0 3,direct 1 4,direct 2 5], dual := ⟨fun _ => 3/2,[]⟩}
#guard !check network .univ suboptimal

private def broken (u v : V) : ℚ := if u = 0 ∧ v = 5 then 100 else distance u v
#guard !check network .univ {solution with potential := broken}

end OddCutExample

namespace PathExample

private def net : MatchingCertificate.Graph (Fin 3) Bool where
  ends e := if e then some (1,2) else some (1,0)
  weight e := if e then 3/2 else 1/2

private def coord : Fin 3 → ℚ := ![0,1/2,2]
private def sol : Certificate (Fin 3) Bool where
  routes := [⟨(0,2),[(false,1),(true,2)]⟩]
  dual := ⟨fun _ => 1,[]⟩
  component := fun _ => 0
  potential u v := |coord v - coord u|

/- A reversed first edge, an intermediate non-defect and unequal rational
costs. The cheaper forged second edge invalidates the original potential. -/
#guard check net {0,2} sol && decide (sol.primal net = 2)
#guard !check {net with weight := fun _ => 1/2} {0,2} sol
#guard !check net {0,2} {sol with routes := [⟨(0,2),[(false,1)]⟩]}

end PathExample

namespace DisconnectedExample

private def net : MatchingCertificate.Graph (Bool × Bool) Bool where
  ends e := some ((e,false),(e,true))
  weight _ := 1

private def route (e : Bool) : Route (Bool × Bool) Bool :=
  ⟨((e,false),(e,true)),[(e,(e,true))]⟩

/- Independent components. Negative vertex prices are legal. No valid path
leaves its own component, so cross-component pairs need no price bound. -/
private def sol : Certificate (Bool × Bool) Bool where
  routes := [route true,route false]
  dual := ⟨fun v => if v.2 then -1 else 2,[]⟩
  component v := v.1.toNat
  potential u v := if u.1 = v.1 ∧ u.2 ≠ v.2 then 1 else 0

#guard check net .univ sol
#guard !check net .univ {sol with component := fun _ => 0}
#guard !check net .univ {sol with component := fun v => v.2.toNat}

end DisconnectedExample

namespace ToricCertificateExample

open Toric Toric.Extraction DetectorCover SolverCertificate

private def u : Detector 2 1 := (1,1,0)
private def v : Detector 2 1 := (1,0,0)
private def idle (x : Fin 2) : ChargedLocation 2 1 := ⟨(0,.finalIdle (.inl (x,0))),rfl⟩
private def price (i : ChargedLocation 2 1) : ℚ := if i = idle 0 then 1/2 else 2
private def solution (i : ChargedLocation 2 1) : Input 2 1 where
  routes := [⟨(u,v),[((i,1,0),v)]⟩]
  dual := ⟨fun x => if x = u then 1/2 else 0,[]⟩
  component := fun _ => 0
  potential a b := if a = b then 0 else 1/2

private def labels (i : ChargedLocation 2 1) : Labels 2 1 :=
  fun j => if j = i then some (1,0) else none

/- Same terminal detector pair, different labelled hardware and charges. -/
#guard checkStar price {u,v} (solution (idle 0))
#guard !checkStar price {u,v} (solution (idle 1))
#guard !checkStar (L := 2) (T := 1) (fun _ => 0) ∅ ⟨[],⟨fun _ => 0,[]⟩,fun _ => 0,fun _ _ => 0⟩
#guard checkOutput price {u,v} (solution (idle 0)) (labels (idle 0))
#guard !checkOutput price {u,v} (solution (idle 0)) (labels (idle 1))
#guard !checkOutput price {u,v} (solution (idle 0))
  (fun j => if j = idle 0 then some (0,0) else none)

/- Original plaquette-sector wiring is vertical. Run the same certificate
with prices given in the original coordinates, retaining its real hardware cost. -/
private def facePrice (i : ChargedLocation 2 1) : ℚ :=
  price (CircuitDual.location (CircuitDual.physical 2) i)

#guard checkFace facePrice {u,v} (solution (idle 0))
#guard checkOutput (faceWeights facePrice) {u,v} (solution (idle 0)) (labels (idle 0))
#guard !checkFace price {u,v} (solution (idle 0))

/- No physical locations at zero rounds. An empty record accepts and an
isolated nonempty record cannot be paired. -/
private def empty : Input 2 0 := ⟨[],⟨fun _ => 0,[]⟩,fun _ => 0,fun _ _ => 0⟩
#guard checkStar (fun _ => 1) ∅ empty && checkFace (fun _ => 1) ∅ empty
#guard !checkStar (fun _ => 1) {(0,0,0)} empty

end ToricCertificateExample
