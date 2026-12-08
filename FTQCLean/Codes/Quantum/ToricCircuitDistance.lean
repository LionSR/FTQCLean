/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricFaultHistory

/-!
# Circuit location distance of periodic toric memory

A reduced Pauli hook can cross at most one of the parallel cuts in each spatial
direction in each sector. A closed logical residual crosses all `L` cuts of at
least one such family. The closing syndrome is perfect.
-/

open Matrix Finset

namespace Toric.Extraction

variable {L : ℕ}

private def primal (s : Sector) (e : Edge L → F2) : Edge L → F2 :=
  match s with | .z => e | .x => dualChain e

/-- Word of intersection parities at all parallel cuts of a chosen orientation. -/
def cutWord (s : Sector) (horiz : Bool) (e : Edge L → F2) (i : Fin L) : F2 :=
  let w := winding (i,i) (primal s e)
  if horiz then w.1 else w.2

private theorem cut_add (s : Sector) (o : Bool) (u v : Edge L → F2) :
    cutWord s o (u + v) = cutWord s o u + cutWord s o v := by
  have hl : primal s (u+v) = primal s u + primal s v := by cases s <;> rfl
  funext i
  cases o <;> simp [cutWord, hl]

private theorem cut_zero (s : Sector) (o : Bool) : cutWord s o (0 : Edge L → F2) = 0 := by
  have h := cut_add s o (0 : Edge L → F2) 0
  simpa using h

private theorem cut_of_stabilizer (s : Sector) (hL : 2 ≤ L) (o : Bool)
    {k : Edge L → F2} (hk : k ∈ s.stabilizers hL) : cutWord s o k = 0 := by
  have hp : primal s k ∈ (toricCode L hL).C_Z := by
    cases s with
    | z => exact hk
    | x => exact (mem_xStabilizers_iff_dual hL k).mp hk
  obtain ⟨a, ha⟩ := (mem_zStabilizers_iff hL _).mp hp
  funext i
  simp [cutWord, ← ha, winding_faceBoundary]

private theorem support_cut (s : Sector) (o : Bool) {e : Edge L → F2} (he : OneEach e) :
    hammingNorm (cutWord s o e) ≤ 1 := by
  obtain ⟨⟨i,j⟩, ⟨u,v⟩, b, c, rfl⟩ := he
  apply hammingNorm_le_iff_exists_finset.mpr
  cases s <;> cases o
  · refine ⟨{u}, by simp, fun t ht => ?_⟩
    simp_all [cutWord, primal, dualChain, winding, hgpSwapEquiv, Pi.single_apply, Prod.mk.injEq]
  · refine ⟨{j}, by simp, fun t ht => ?_⟩
    simp_all [cutWord, primal, dualChain, winding, hgpSwapEquiv, Pi.single_apply, Prod.mk.injEq]
  · refine ⟨{v}, by simp, fun t ht => ?_⟩
    simp_all [cutWord, primal, winding, Pi.single_apply, Prod.mk.injEq]
  · refine ⟨{i}, by simp, fun t ht => ?_⟩
    simp_all [cutWord, primal, winding, Pi.single_apply, Prod.mk.injEq]

theorem Fault.cutWeight (F : Fault L) (hL : 2 ≤ L) (s : Sector) (o : Bool) :
    hammingNorm (cutWord s o (s.component F.insert.output)) ≤ 1 := by
  obtain ⟨k,hk,hr⟩ := F.reduced hL s
  simpa only [cut_add, cut_of_stabilizer s hL o hk, add_zero] using support_cut s o hr

private theorem install_bound (fs : List (Fault L)) (hL : 2 ≤ L) (s : Sector) (o : Bool) :
    hammingNorm (cutWord s o (s.component (install fs).output)) ≤ fs.length := by
  induction fs with
  | nil =>
    rw [install_output]
    simp [cut_zero]
  | cons f fs ih =>
    change hammingNorm (cutWord s o (s.component (f.insert.combine (install fs)).output)) ≤ _
    rw [output_combine, cut_add]
    exact (hammingNorm_add_le _ _).trans (by have h := f.cutWeight hL s o; simp; omega)

private theorem evolved_bound (hs : List (List (Fault L))) (hL : 2 ≤ L) (s : Sector) (o : Bool)
    (E : Pauli (Edge L)) : hammingNorm (cutWord s o (s.component (evolved hs E))) ≤
      cost hs + hammingNorm (cutWord s o (s.component E)) := by
  induction hs generalizing E with
  | nil => simp [evolved, cost]
  | cons fs hs ih =>
    apply (ih ((install fs).output * E)).trans
    rw [component_mul, cut_add]
    have h := hammingNorm_add_le (cutWord s o (s.component (install fs).output))
      (cutWord s o (s.component E))
    have hw := install_bound fs hL s o
    simp only [cost, List.flatten_cons, List.length_append]
    omega

private theorem last_record (hs : List (List (Fault L))) (hL : 2 ≤ L) (E : Pauli (Edge L)) :
    (records hL hs E).getLast? = some (Pauli.syndrome (checks hL) (evolved hs E)) := by
  induction hs generalizing E with
  | nil => rfl
  | cons fs hs ih =>
    have h := ih ((install fs).output * E)
    cases he : records hL hs ((install fs).output * E) with
    | nil => simp [he] at h
    | cons r rs => simpa [records, evolved, he] using h

private theorem short_closed (hL : 2 ≤ L) (s : Sector) (e : Edge L → F2)
    (hc : boundary (primal s e) = 0) (hw : ∀ o, hammingNorm (cutWord s o e) < L) :
    winding (⟨0, by omega⟩, ⟨0, by omega⟩) (primal s e) = 0 := by
  let origin : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let w := winding origin (primal s e)
  have hconst (o : Bool) : cutWord s o e = fun _ => if o then w.1 else w.2 := by
    funext i
    simp only [cutWord, winding_eq_of_closed hL (i,i) origin hc, w]
  have hbit (o : Bool) : (if o then w.1 else w.2) = 0 := by
    by_contra h
    have hn := hw o
    rw [hconst] at hn
    simp [hammingNorm, h] at hn
  exact Prod.ext (hbit true) (hbit false)

/-- Two histories with identical records, including the perfect terminal syndrome,
need at least `L` faulty locations between them to differ by a logical Pauli. The
comparison uses the actual stabilizer group up to a global phase. -/
theorem distance_lower (hL : 2 ≤ L) (A B : List (List (Fault L)))
    (hr : records hL A 1 = records hL B 1)
    (logical : ¬ ∃ k : ZMod 4, GenPauli.scalar k * (evolved A 1 * evolved B 1) ∈
      (toricCode L hL).toStabCode) : L ≤ cost A + cost B := by
  by_contra! short
  apply logical
  let u : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  apply (pauliCorrection_iff hL u u _ _).mpr
  have hrec := congrArg List.getLast? hr
  rw [last_record, last_record, Option.some.injEq] at hrec
  have hw (s : Sector) (o : Bool) :
      hammingNorm (cutWord s o (s.component (evolved A 1) + s.component (evolved B 1))) < L := by
    have hz : s.component (1 : Pauli (Edge L)) = 0 := by cases s <;> rfl
    have ha := evolved_bound A hL s o 1
    have hb := evolved_bound B hL s o 1
    simp only [hz, cut_zero, hammingNorm_zero, add_zero] at ha hb
    rw [cut_add]
    exact lt_of_le_of_lt ((hammingNorm_add_le _ _).trans (Nat.add_le_add ha hb)) short
  refine ⟨hrec, ?_, ?_⟩
  · have hb := congrArg (· ∘ Sum.inl) hrec
    rw [syndrome_checks, syndrome_checks] at hb
    change boundary (evolved A 1).z = boundary (evolved B 1).z at hb
    have hclosed : boundary ((evolved A 1).z + (evolved B 1).z) = 0 := by
      rw [map_add, hb, F2.vec_add_self]
    have h := short_closed hL .z _ hclosed (hw .z)
    change winding u ((evolved A 1).z + (evolved B 1).z) = 0 at h
    rwa [map_add, CharTwo.add_eq_zero] at h
  · have hb := congrArg (· ∘ Sum.inr) hrec
    rw [syndrome_checks, syndrome_checks] at hb
    have he : boundary (dualChain (evolved A 1).x) = boundary (dualChain (evolved B 1).x) :=
      congrArg (· ∘ Prod.swap) hb
    let e := (evolved A 1).x + (evolved B 1).x
    have hclosed : boundary (primal .x e) = 0 := by
      change boundary (dualChain (evolved A 1).x + dualChain (evolved B 1).x) = _
      rw [map_add, he, F2.vec_add_self]
    have h := short_closed hL .x e hclosed (hw .x)
    change winding u.swap (dualChain (evolved A 1).x + dualChain (evolved B 1).x) = 0 at h
    rwa [map_add, CharTwo.add_eq_zero] at h

/-- Any same-record reference history costing at most the actual history recovers its
logical class strictly inside half the circuit distance. -/
theorem strict_radius (hL : 2 ≤ L) (A R : List (List (Fault L)))
    (hr : records hL A 1 = records hL R 1) (hle : cost R ≤ cost A) (hw : 2 * cost A < L) :
    ∃ k : ZMod 4, GenPauli.scalar k * (evolved A 1 * evolved R 1) ∈
      (toricCode L hL).toStabCode := by
  by_contra h
  have := distance_lower hL A R hr h
  omega

/-- One Z fault at each distinct final data idle along the shortest horizontal loop. -/
def finalLoop (j : Fin L) : List (Fault L) :=
  List.ofFn fun i : Fin L => Fault.finalIdle (.inl (i,j)) (Pauli.Z ())

theorem finalLoop_slots (j : Fin L) : ((finalLoop j).map Fault.slot).Nodup := by
  rw [finalLoop, List.map_ofFn, List.nodup_ofFn]
  intro i k h
  exact congrArg Prod.fst (Sum.inl.inj (Slot.finalIdle.inj h))

private theorem idle_only (es : List (Edge L)) :
    ∃ P : Pauli (Edge L), install (es.map (fun e => Fault.finalIdle e (Pauli.Z ()))) =
      { quiet L with outputIdle := P } := by
  induction es with
  | nil => exact ⟨1, rfl⟩
  | cons e es ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨(Fault.finalIdle e (Pauli.Z ())).insert.outputIdle * P, ?_⟩
    change (Fault.finalIdle e (Pauli.Z ())).insert.combine (install _) = _
    rw [hP]
    simp [Insertions.combine, Fault.insert, quiet]

private theorem loop_flip (j : Fin L) : (install (finalLoop j)).flip = 0 := by
  have he : finalLoop j = (List.ofFn (fun i : Fin L => (Sum.inl (i,j) : Edge L))).map
      (fun e => Fault.finalIdle e (Pauli.Z ())) := by rw [List.map_ofFn]; rfl
  rw [he]
  obtain ⟨P,hP⟩ := idle_only (List.ofFn fun i : Fin L => (Sum.inl (i,j) : Edge L))
  rw [hP]
  change (quiet L).flip = 0
  exact quiet_flip

private theorem loop_components (j : Fin L) :
    (install (finalLoop j)).output.x = 0 ∧
    (install (finalLoop j)).output.z = loops (j,j) (1,0) := by
  constructor
  · change Sector.x.component _ = _
    rw [install_output]
    simp only [finalLoop, List.map_ofFn, Function.comp_apply, Fin.sum_ofFn, finalIdle_component]
    simp [Sector.component]
  · change Sector.z.component _ = _
    rw [install_output]
    simp only [finalLoop, List.map_ofFn, Function.comp_apply, Fin.sum_ofFn, finalIdle_component]
    funext e
    rcases e with ⟨i,k⟩ | ⟨i,k⟩
    · by_cases hk : k = j <;> simp [Sector.component, Finset.sum_apply, Pi.single_apply, loops, hk]
    · simp [Sector.component, Finset.sum_apply, loops]

/-- At every positive memory duration a charged history of exactly `L` distinct final
idle faults has the same full record as the clean memory and a logical output. -/
theorem distance_attained (hL : 2 ≤ L) (t : ℕ) :
    ∃ A B : List (List (Fault L)), A.length = t+1 ∧ B.length = t+1 ∧
      Admissible A ∧ Admissible B ∧ cost A = L ∧ cost B = 0 ∧
      records hL A 1 = records hL B 1 ∧
      ¬ ∃ k : ZMod 4, GenPauli.scalar k * (evolved A 1 * evolved B 1) ∈
        (toricCode L hL).toStabCode := by
  induction t with
  | zero =>
    let j : Fin L := ⟨0, by omega⟩
    let fs := finalLoop j
    let P := (install fs).output
    obtain ⟨hx,hz⟩ := loop_components j
    have hsyn : Pauli.syndrome (checks hL) P = 0 := by
      rw [syndrome_checks]
      funext a
      rcases a with v | u
      · change boundary (install (finalLoop j)).output.z v = 0
        rw [hz, boundary_loops]; rfl
      · change plaquetteBoundary (install (finalLoop j)).output.x u = 0
        rw [hx]; rfl
    refine ⟨[fs], [[]], rfl, rfl, ⟨finalLoop_slots _, by simp, trivial⟩, by simp [Admissible],
      by simp [cost, fs, finalLoop], rfl, ?_, ?_⟩
    · change (_ + (install fs).flip) :: [Pauli.syndrome (checks hL) (P * 1)] = _
      rw [show (install fs).flip = 0 from loop_flip j]
      simp [records, install, quiet_flip, quiet_output, hsyn]
    · intro h
      change ∃ k : ZMod 4, GenPauli.scalar k * (P * 1 * ((quiet L).output * 1)) ∈ _ at h
      rw [quiet_output, mul_one, mul_one] at h
      have hw := ((pauliCorrection_iff hL (j,j) (j,j) P 1).mp (by simpa using h)).2.1
      change winding (j,j) (install (finalLoop j)).output.z = winding (j,j) 0 at hw
      rw [hz, winding_loops, map_zero] at hw
      exact one_ne_zero (congrArg Prod.fst hw)
  | succ t ih =>
    obtain ⟨A,B,la,lb,va,vb,ca,cb,rec,log⟩ := ih
    refine ⟨[] :: A, [] :: B, by simp [la], by simp [lb], ⟨by simp, by simp, va⟩,
      ⟨by simp, by simp, vb⟩, ca, cb, ?_, ?_⟩
    · simpa [records, install, quiet_output] using rec
    · simpa [evolved, install, quiet_output] using log

end Toric.Extraction
