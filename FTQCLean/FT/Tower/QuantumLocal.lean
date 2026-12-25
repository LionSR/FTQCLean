/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseThreshold
import FTQCLean.FT.Tower.LocalBitTower

/-!
# Local quantum circuits: SWAP walks on reused sites for Clifford circuits

Gottesman, Sections 15.2.1–15.2.2: a circuit is made local by moving qubits with SWAP gates
before each two-qubit gate and back after it. This file proves, for the Clifford circuits of
`STower` (preparations in the `Z`/`X` basis, `CNOT`s, `H`, `S`, `S†`, waits, measurements) in
the Born-rule semantics, that this conversion is a `LocationRefinement`: a Pauli fault anywhere in
the block replacing a location acts as a Pauli fault of that location. No hypothesis on the
faults.

## The conversion (`conv`)

The qubits of `D` are put on sites `P` by `σ : D.Q → P`, which need not be injective: a site is
reused by qubits whose lives do not overlap (this is what keeps the walks of `FT(C)`, whose
gadgets use fresh ancillas, of bounded length). A location other than a `CNOT` acts on the site of
its qubit. A `CNOT` from `a` to `b` becomes the block `blockOps`: the sites of the walk
`path a b` are prepared in `|0⟩`, the content of the site of `b` is moved along the walk by SWAP
gates (three `CNOT`s each, `swapOps`), the `CNOT` from the site of `a` to the end of the walk is
applied, and the SWAP gates are undone. The flagged location of each block carries the label, the
basis, the gate flags and the record of the original location (`mainLab`).

## Results

* `refinement`: `conv D σ path` refines `D` (`LocationRefinement (snoisy (conv D σ path))
  (snoisy D)`), the parent of a location being the location whose block it belongs to, if the
  walks are safe (`SafeWalks`: distinct sites, none holding a qubit) and every location of `D`
  acts on the occupants of its sites (`OccOK`, along the occupancy changed by preparations).
* `bornLaw_conv`: the Born rule of the converted circuit with any Pauli faults is that of `D`
  with faults confined to the locations whose blocks are faulty.
* `snoisy_conv_ideal`, `card_fiber_refinement_le` (blocks of at most `7 m + 1` locations for walks
  of length `m`, `length_blockOps_le`), `prepFirstH_conv` (the converted circuit acts on prepared
  sites).
* `occOK_none`: a criterion for `OccOK` from owners of the shared sites (`SlotOK`) and runs of
  owned qubits (`OwnOK`, `ownOK_flatMap`); `map_supp_fixP`: preparing the idle qubits keeps it.

## Proof

The ideal part: the Heisenberg evolution of the converted program is that of `D` read on the
sites (`sback_progOf`; a SWAP block acts by a permutation of the sites, `hF_cnotBlock`), so the
Fourier transform of the marginal of the records at the flagged locations is that of `D`
(`fhat_recDist_conv`). The faults: by the frame lemma (`Circuit.recDist_shift`) a Pauli fault
shifts the records by those of its Pauli frame, and the frame of the converted circuit read on the
sites is that of `D` with faults `G` (`frame_progOfC`): the Pauli frame is additive in its
faults and its initial frame (`frun_add`), so the frame of a `CNOT` block with faults `F'` is the
fault-free frame of the block (the `CNOT` on the sites, `fFl_cnotBlock`) plus the frame of the
faults alone, run from the zero frame (`bfr`), and this is a Pauli fault on the two qubits of its
location (`blkG`, `frame_blockC`). The resulting faults are `G = convG F'`; the fault of a location
reads only the faults of its block (`convG_congr`).
-/

open Finset STower CSSTower HTower

namespace QLocal

/-! ### Relabelled locations and occupancy -/

section Push

variable {Q P : Type}

/-- **A location moved to the sites `P`** by the map `σ` (a `CNOT` whose two qubits land on the
same site, which the occupancy condition excludes, becomes a wait). -/
def mapOp [DecidableEq P] (σ : Q → P) : Op Q → Op P
  | .prep q => .prep (σ q)
  | .cnot a b _ => if h : σ a = σ b then .wait (σ a) else .cnot (σ a) (σ b) h
  | .meas q => .meas (σ q)
  | .wait q => .wait (σ q)

/-- A bit vector of the qubits read on the sites: a site carries the bit of its occupant. -/
def pushV (o : P → Option Q) (u : Q → Bool) (p : P) : Bool :=
  (o p).elim false u

/-- An operator on the qubits read on the sites. -/
def pushW (o : P → Option Q) (w : PV Q) : PV P :=
  (w.1, pushV o w.2.1, pushV o w.2.2)

/-- A signed operator on the qubits read on the sites. -/
def pushH (o : P → Option Q) (w : HV Q) : HV P :=
  (w.1, pushV o w.2.1, pushV o w.2.2)

/-- **A well-formed occupancy**: the occupant of a site is a qubit placed on it. -/
def WF (σ : Q → P) (o : P → Option Q) : Prop :=
  ∀ p q, o p = some q → σ q = p

/-- An operator (its `X` bits `u` and `Z` bits `v`) acts only on the occupants of their sites. -/
def Supp (σ : Q → P) (o : P → Option Q) (u v : Q → Bool) : Prop :=
  ∀ q, o (σ q) ≠ some q → u q = false ∧ v q = false

/-- **The occupancy after a location**: a preparation of `q` makes `q` the occupant of its
site. -/
def nextOcc [DecidableEq P] (σ : Q → P) (o : P → Option Q) : Op Q → P → Option Q
  | .prep q => Function.update o (σ q) (some q)
  | _ => o

/-- **A location acts on occupants**: the qubits of a location other than a preparation occupy
their sites. -/
def OpOK (σ : Q → P) (o : P → Option Q) : Op Q → Prop
  | .prep _ => True
  | .cnot a b _ => o (σ a) = some a ∧ o (σ b) = some b
  | .meas q => o (σ q) = some q
  | .wait q => o (σ q) = some q

theorem pushV_of {o : P → Option Q} {p : P} {q : Q} (h : o p = some q) (u : Q → Bool) :
    pushV o u p = u q := by
  simp [pushV, h]

theorem pushV_of_none {o : P → Option Q} {p : P} (h : o p = none) (u : Q → Bool) :
    pushV o u p = false := by
  simp [pushV, h]

theorem pushV_zero (o : P → Option Q) : pushV o (0 : Q → Bool) = 0 := by
  funext p
  rcases h : o p with _ | q
  · exact pushV_of_none h _
  · exact pushV_of h _

theorem pushV_update [DecidableEq Q] [DecidableEq P] {σ : Q → P} {o : P → Option Q}
    (hWF : WF σ o) {q : Q} (hq : o (σ q) = some q) (u : Q → Bool) (c : Bool) :
    pushV o (Function.update u q c) = Function.update (pushV o u) (σ q) c := by
  funext p
  by_cases hp : p = σ q
  · subst hp
    rw [pushV_of hq, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hp]
    rcases ho : o p with _ | q'
    · rw [pushV_of_none ho, pushV_of_none ho]
    · rw [pushV_of ho, pushV_of ho, Function.update_of_ne]
      rintro rfl
      exact hp (hWF p q' ho).symm

theorem WF.nextOcc [DecidableEq P] {σ : Q → P} {o : P → Option Q} (hWF : WF σ o) (op : Op Q) :
    WF σ (nextOcc σ o op) := by
  cases op with
  | prep q =>
    intro p q' h
    simp only [QLocal.nextOcc, Function.update_apply] at h
    split_ifs at h with hp
    · cases h; exact hp.symm
    · exact hWF p q' h
  | _ => exact hWF

/-- The qubits of a location occupy their sites after it. -/
theorem nextOcc_supp [DecidableEq P] {σ : Q → P} {o : P → Option Q} {op : Op Q}
    (hok : OpOK σ o op) :
    ∀ q ∈ op.supp, nextOcc σ o op (σ q) = some q := by
  cases op with
  | prep q => simp [Op.supp, QLocal.nextOcc]
  | cnot a b h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · exact hok.1
    · exact hok.2
  | meas q => simp only [Op.supp, List.mem_singleton]; rintro _ rfl; exact hok
  | wait q => simp only [Op.supp, List.mem_singleton]; rintro _ rfl; exact hok

theorem mapOp_cnot [DecidableEq P] {σ : Q → P} {a b : Q} (hab : a ≠ b) {o : P → Option Q}
    (ha : o (σ a) = some a) (hb : o (σ b) = some b) :
    ∃ h, mapOp σ (.cnot a b hab) = .cnot (σ a) (σ b) h := by
  have h : σ a ≠ σ b := fun he => hab (Option.some_injective _ (ha.symm.trans (he ▸ hb)))
  exact ⟨h, by simp [mapOp, h]⟩

/-- Clearing a qubit that becomes the occupant of its site. -/
theorem pushV_update_false [DecidableEq Q] [DecidableEq P] {σ : Q → P} {o : P → Option Q}
    (hWF : WF σ o) {q : Q} {u : Q → Bool}
    (hs : ∀ q₂, Function.update o (σ q) (some q) (σ q₂) ≠ some q₂ → u q₂ = false) :
    pushV o (Function.update u q false) =
      Function.update (pushV (Function.update o (σ q) (some q)) u) (σ q) false := by
  funext p
  by_cases hp : p = σ q
  · subst hp
    rw [Function.update_self]
    rcases ho : o (σ q) with _ | q₂
    · exact pushV_of_none ho _
    · rw [pushV_of ho, Function.update_apply]
      split_ifs with h
      · rfl
      · refine hs q₂ ?_
        rw [hWF _ _ ho, Function.update_self]
        exact fun he => h (Option.some_injective _ he).symm
  · rw [Function.update_of_ne hp]
    have e : Function.update o (σ q) (some q) p = o p := Function.update_of_ne hp _ _
    rcases ho : o p with _ | q₂
    · rw [pushV_of_none ho, pushV_of_none (e.trans ho)]
    · rw [pushV_of ho, pushV_of (e.trans ho), Function.update_of_ne]
      rintro rfl
      exact hp (hWF p _ ho).symm

theorem pushV_prep_eq [DecidableEq P] {σ : Q → P} {o : P → Option Q}
    (hWF : WF σ o) {q : Q} {u : Q → Bool}
    (hs : ∀ q₂, Function.update o (σ q) (some q) (σ q₂) ≠ some q₂ → u q₂ = false)
    (hq : u q = false) : pushV (Function.update o (σ q) (some q)) u = pushV o u := by
  classical
  have h1 := pushV_update_false hWF hs
  rw [Function.update_eq_self_iff.mpr hq.symm] at h1
  rw [h1]
  refine (Function.update_eq_self_iff.mpr ?_).symm
  rw [pushV_of (Function.update_self _ _ _)]
  exact hq.symm

theorem liftW_map_pushH (o : P → Option Q) (k : ZMod 4) (W : HW Q) :
    liftW k (W.map (pushH o)) = (liftW k W).map (pushW o) := by
  rcases W with _ | ⟨s, u, v⟩ <;> rfl

/-- **One location in the Heisenberg picture, moved to the sites** (without the sign of the fault
and the phase). -/
theorem hbase_mapOp [DecidableEq Q] [DecidableEq P] {σ : Q → P} {o : P → Option Q}
    (hWF : WF σ o) {op : Op Q} (hok : OpOK σ o op) (β h c s : Bool) {u v : Q → Bool}
    (hw : Supp σ (nextOcc σ o op) u v) :
    hbase β h c (mapOp σ op) (s, pushV (nextOcc σ o op) u, pushV (nextOcc σ o op) v) =
      (hbase β h c op (s, u, v)).map (pushH o) := by
  cases op with
  | prep q =>
    have hq : Function.update o (σ q) (some q) (σ q) = some q := Function.update_self _ _ _
    simp only [nextOcc, mapOp, hbase, pushV_of hq]
    cases β
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hu
      · rfl
      · simp only [Option.map_some, pushH, Option.some.injEq, Prod.mk.injEq, true_and]
        exact ⟨pushV_prep_eq hWF (fun q₂ h => (hw q₂ h).1) (by simpa using hu),
          (pushV_update_false hWF fun q₂ h => (hw q₂ h).2).symm⟩
    · simp only [↓reduceIte]
      split_ifs with hv
      · rfl
      · simp only [Option.map_some, pushH, Option.some.injEq, Prod.mk.injEq, true_and]
        exact ⟨(pushV_update_false hWF fun q₂ h => (hw q₂ h).1).symm,
          pushV_prep_eq hWF (fun q₂ h => (hw q₂ h).2) (by simpa using hv)⟩
  | cnot a b hab =>
    obtain ⟨ha, hb⟩ := hok
    obtain ⟨h', e⟩ := mapOp_cnot hab ha hb
    simp only [nextOcc, e, hbase, pushV_of ha, pushV_of hb]
    cases β <;>
      simp [pushH, pushV_update hWF ha, pushV_update hWF hb]
  | meas q =>
    have hq : o (σ q) = some q := hok
    simp only [nextOcc, mapOp, hbase, pushV_of hq]
    cases β
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · simp [pushH, pushV_update hWF hq]
    · simp only [↓reduceIte]
      split_ifs
      · rfl
      · simp [pushH, pushV_update hWF hq]
  | wait q =>
    have hq : o (σ q) = some q := hok
    simp only [nextOcc, mapOp, hbase, pushV_of hq]
    cases h
    · rfl
    · simp [pushH, pushV_update hWF hq]

theorem sact_pushW [DecidableEq Q] [DecidableEq P] {o : P → Option Q} {σ : Q → P}
    (hWF : WF σ o) {q : Q} (hq : o (σ q) = some q) (d : Bool) (k : ZMod 4) (u v : Q → Bool) :
    sact d (σ q) (k, pushV o u, pushV o v) = pushW o (sact d q (k, u, v)) := by
  simp only [sact, pushW, pushV_of hq, pushV_update hWF hq]

section Fin

variable [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]

theorem single_dot_pushV {o : P → Option Q} {q : Q} {p : P} (h : o p = some q) (b : Bool)
    (u : Q → Bool) : Pi.single p b ⬝ᵥ pushV o u = Pi.single q b ⬝ᵥ u := by
  rw [single_dotProduct, single_dotProduct, pushV_of h]

theorem pushV_dot_single {o : P → Option Q} {q : Q} {p : P} (h : o p = some q) (b : Bool)
    (u : Q → Bool) : pushV o u ⬝ᵥ Pi.single p b = u ⬝ᵥ Pi.single q b := by
  rw [dotProduct_single, dotProduct_single, pushV_of h]

/-- The sign of a fault is read on the occupants. -/
theorem fsgn_mapOp {σ : Q → P} {o : P → Option Q} {op : Op Q}
    (hs : ∀ q ∈ op.supp, o (σ q) = some q) (β c : Bool) (f : Fault) (s : Bool)
    (u v : Q → Bool) :
    fsgn β c (mapOp σ op) f (s, pushV o u, pushV o v) = fsgn β c op f (s, u, v) := by
  cases op with
  | prep q =>
    have h := hs q (by simp [Op.supp])
    simp only [fsgn, mapOp, faultX, faultZ, measFlip, single_dot_pushV h, pushV_dot_single h]
  | cnot a b hab =>
    have ha := hs a (by simp [Op.supp])
    have hb := hs b (by simp [Op.supp])
    obtain ⟨h, e⟩ := mapOp_cnot hab ha hb
    simp only [fsgn, e, faultX, faultZ, measFlip, add_dotProduct, dotProduct_add,
      single_dot_pushV ha, single_dot_pushV hb, pushV_dot_single ha, pushV_dot_single hb]
  | meas q =>
    have h := hs q (by simp [Op.supp])
    simp only [fsgn, mapOp, faultX, faultZ, measFlip, single_dot_pushV h, pushV_dot_single h]
  | wait q =>
    have h := hs q (by simp [Op.supp])
    simp only [fsgn, mapOp, faultX, faultZ, measFlip, single_dot_pushV h, pushV_dot_single h]

theorem hstep_mapOp {σ : Q → P} {o : P → Option Q} (hWF : WF σ o) {op : Op Q}
    (hok : OpOK σ o op) (β h c : Bool) (f : Fault) (s : Bool) {u v : Q → Bool}
    (hw : Supp σ (nextOcc σ o op) u v) :
    hstep β h c (mapOp σ op) f (s, pushV (nextOcc σ o op) u, pushV (nextOcc σ o op) v) =
      (hstep β h c op f (s, u, v)).map (pushH o) := by
  simp only [hstep]
  rw [fsgn_mapOp (nextOcc_supp hok)]
  exact hbase_mapOp hWF hok β h c _ hw

/-- **One location in the Heisenberg picture, moved to the sites**: the operator read on the
sites after the location is mapped to the operator read on the sites before it, and the latter
acts only on occupants. -/
theorem sstep_mapOp {σ : Q → P} {o : P → Option Q} (hWF : WF σ o) {op : Op Q}
    (hok : OpOK σ o op) (β h p d c : Bool) (f : Fault) {w : PV Q}
    (hw : Supp σ (nextOcc σ o op) w.2.1 w.2.2) :
    sstep β h p d c (mapOp σ op) f (pushW (nextOcc σ o op) w) =
        (sstep β h p d c op f w).map (pushW o) ∧
      ∀ w', sstep β h p d c op f w = some w' → Supp σ o w'.2.1 w'.2.2 := by
  obtain ⟨k, u, v⟩ := w
  refine ⟨?_, ?_⟩
  · have hns : ∀ op' : Op Q, OpOK σ o op' → Supp σ (nextOcc σ o op') u v →
        liftW k (hstep β h c (mapOp σ op') f
          (false, pushV (nextOcc σ o op') u, pushV (nextOcc σ o op') v)) =
        (liftW k (hstep β h c op' f (false, u, v))).map (pushW o) := fun op' h1 h2 => by
      rw [hstep_mapOp hWF h1 β h c f false h2, liftW_map_pushH]
    cases op with
    | prep q => exact hns _ hok hw
    | cnot a b hab =>
      obtain ⟨h', e⟩ := mapOp_cnot hab hok.1 hok.2
      have := hns _ hok hw
      simp only [e] at this ⊢
      exact this
    | meas q => exact hns _ hok hw
    | wait q =>
      cases p
      · exact hns _ hok hw
      · have hq : o (σ q) = some q := hok
        have hf : fsgn β c (.wait (σ q)) f (false, pushV o u, pushV o v) =
            fsgn β c (.wait q) f (false, u, v) :=
          fsgn_mapOp (op := .wait q) (fun q' hq' => by
            simp only [Op.supp, List.mem_singleton] at hq'
            rw [hq']
            exact hq) β c f false u v
        simp only [sstep, mapOp, nextOcc, ↓reduceIte, Option.map_some, pushW]
        rw [hf]
        exact congrArg some (sact_pushW hWF hq d _ u v)
  · intro w' hw' q₀ hq₀
    by_cases hm : q₀ ∈ op.supp
    · cases op with
      | prep q =>
        simp only [Op.supp, List.mem_singleton] at hm
        subst hm
        exact sstep_prep_clear hw'
      | cnot a b hab =>
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact absurd hok.1 hq₀
        · exact absurd hok.2 hq₀
      | meas q =>
        simp only [Op.supp, List.mem_singleton] at hm
        exact absurd (hm ▸ hok) hq₀
      | wait q =>
        simp only [Op.supp, List.mem_singleton] at hm
        exact absurd (hm ▸ hok) hq₀
    · obtain ⟨h1, h2⟩ := sstep_local hw' hm
      rw [h1, h2]
      refine hw q₀ ?_
      cases op with
      | prep q =>
        simp only [nextOcc, Function.update_apply]
        split_ifs with he
        · intro h
          exact hm (by simp [Op.supp, (Option.some_injective _ h).symm])
        · exact hq₀
      | _ => exact hq₀

end Fin

end Push

/-! ### SWAP gates from three `CNOT`s -/

section Swaps

variable {P : Type} [DecidableEq P]

/-- The bit of `x` added to the bit of `y`: a `CNOT` on one picture. -/
def addTo (x y : P) (v : P → Bool) : P → Bool :=
  Function.update v y (v y + v x)

theorem addTo_comp (x y : P) (v : P → Bool) (τ : Equiv.Perm P) :
    addTo x y (v ∘ τ) = addTo (τ x) (τ y) v ∘ τ := by
  funext p
  simp only [addTo, Function.comp_apply, Function.update_apply, τ.injective.eq_iff]

/-- **Three `CNOT`s make a SWAP** on the bits of one picture. -/
theorem addTo_swap {x y : P} (h : x ≠ y) (v : P → Bool) :
    addTo x y (addTo y x (addTo x y v)) = v ∘ Equiv.swap x y := by
  funext p
  simp only [addTo, Function.update_apply, Function.comp_apply, Equiv.swap_apply_def]
  by_cases hy : p = y
  · subst hy; simp [Ne.symm h]; grind
  · by_cases hx : p = x
    · subst hx; simp [h]; cases v p <;> cases v y <;> rfl
    · simp [hx, hy]

/-- **A SWAP gate**: three `CNOT`s (nothing if the two sites agree). -/
def swapOps (x y : P) : List (Op P) :=
  if h : x = y then [] else [.cnot x y h, .cnot y x (Ne.symm h), .cnot x y h]

theorem length_swapOps_le (x y : P) : (swapOps x y).length ≤ 3 := by
  unfold swapOps; split_ifs <;> simp

/-- The permutation of the sites by the SWAP gates of a list of pairs, the first pair first. -/
def permOf (S : List (P × P)) : Equiv.Perm P :=
  S.foldr (fun e τ => Equiv.swap e.1 e.2 * τ) 1

theorem permOf_cons (e : P × P) (S : List (P × P)) :
    permOf (e :: S) = Equiv.swap e.1 e.2 * permOf S := rfl

theorem permOf_append (S T : List (P × P)) : permOf (S ++ T) = permOf S * permOf T := by
  induction S with
  | nil => simp [permOf]
  | cons e S ih => rw [List.cons_append, permOf_cons, permOf_cons, ih, mul_assoc]

theorem permOf_mul_reverse (S : List (P × P)) : permOf S * permOf S.reverse = 1 := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have h1 : permOf [e] = Equiv.swap e.1 e.2 := by simp [permOf]
    rw [List.reverse_cons, permOf_append, permOf_cons, h1, mul_assoc, ← mul_assoc (permOf S), ih,
      one_mul, Equiv.swap_mul_self]

/-- The SWAP gates of a walk bring the end of the walk back to its start. -/
theorem permOf_walkEnd (p : P) (qs : List P) :
    permOf (LocalFrame.walkSwaps p qs) (LocalFrame.walkEnd p qs) = p := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [LocalFrame.walkSwaps, LocalFrame.walkEnd, permOf_cons, Equiv.Perm.mul_apply, ih]
    exact Equiv.swap_apply_right p q

theorem permOf_apply_of_notMem {S : List (P × P)} {z : P} (h : ∀ e ∈ S, z ≠ e.1 ∧ z ≠ e.2) :
    permOf S z = z := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [permOf_cons, Equiv.Perm.mul_apply, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    exact Equiv.swap_apply_of_ne_of_ne (h e List.mem_cons_self).1 (h e List.mem_cons_self).2

end Swaps

/-! ### Locations without flags, faults and characters -/

section Aux

variable {P : Type} [Fintype P] [DecidableEq P]

/-- A location without flags, fault and character, in the Heisenberg picture. -/
def hOps (ops : List (Op P)) (W : PW P) : PW P :=
  ops.foldr (fun op W => W.bind (sstep false false false false false op 0)) W

theorem hOps_append (A B : List (Op P)) (W : PW P) :
    hOps (A ++ B) W = hOps A (hOps B W) := by
  simp [hOps, List.foldr_append]

theorem sstep_dg (op : Op P) (d : Bool) (w : PV P) :
    sstep false false false d false op 0 w = sstep false false false false false op 0 w := by
  cases op <;> rfl

/-- **A program of locations without flags, faults and characters** acts in the Heisenberg
picture by `hOps`. -/
theorem sback_aux {Λ : Type} (β had ph dg a : Λ → Bool) (F : Λ → Fault) (B : List (Λ × Op P))
    (hB : ∀ y ∈ B, β y.1 = false ∧ had y.1 = false ∧ ph y.1 = false ∧ a y.1 = false ∧
      F y.1 = 0) (W : PW P) : sback β had ph dg a F B W = hOps (B.map Prod.snd) W := by
  induction B with
  | nil => rfl
  | cons y B ih =>
    rw [sback_cons, ih fun z hz => hB z (List.mem_cons_of_mem _ hz), List.map_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB y List.mem_cons_self
    simp only [hOps, List.foldr_cons]
    rw [h1, h2, h3, h4, h5]
    congr 1

/-- The ideal `CNOT` in the Heisenberg picture (`β`: the direction). -/
theorem sstep_cnot0 (β h p d c : Bool) {x y : P} (hxy : x ≠ y) (k : ZMod 4) (u v : P → Bool) :
    sstep β h p d c (.cnot x y hxy) 0 (k, u, v) =
      some (k, if β then addTo y x u else addTo x y u, if β then addTo x y v else addTo y x v) := by
  simp only [sstep, hstep_zero]
  cases β <;> simp [hbase, liftW, addTo, sgn4]

theorem hOps_swapOps (x y : P) (k : ZMod 4) (u v : P → Bool) :
    hOps (swapOps x y) (some (k, u, v)) =
      some (k, u ∘ Equiv.swap x y, v ∘ Equiv.swap x y) := by
  unfold swapOps
  split_ifs with h
  · subst h; simp [hOps]
  · simp only [hOps, List.foldr_cons, List.foldr_nil, Option.bind_some, sstep_cnot0,
      Bool.false_eq_true, ↓reduceIte]
    rw [addTo_swap h, Equiv.swap_comm, addTo_swap (Ne.symm h), Equiv.swap_comm]

/-- **The SWAP gates of a list of pairs in the Heisenberg picture**: the bits are permuted by the
SWAP gates, the last pair first. -/
theorem hOps_flatMap_swapOps (S : List (P × P)) (k : ZMod 4) (u v : P → Bool) :
    hOps (S.flatMap fun e => swapOps e.1 e.2) (some (k, u, v)) =
      some (k, u ∘ permOf S.reverse, v ∘ permOf S.reverse) := by
  induction S with
  | nil => simp [hOps, permOf]
  | cons e S ih =>
    rw [List.flatMap_cons, hOps_append, ih, hOps_swapOps, List.reverse_cons, permOf_append]
    have h1 : permOf [e] = Equiv.swap e.1 e.2 := by simp [permOf]
    rw [h1, Equiv.Perm.coe_mul]
    rfl

/-- Preparations of sites without bits act as the identity in the Heisenberg picture. -/
theorem hOps_preps (ws : List P) (k : ZMod 4) (u v : P → Bool)
    (h : ∀ p ∈ ws, u p = false ∧ v p = false) :
    hOps (ws.map Op.prep) (some (k, u, v)) = some (k, u, v) := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨hu, hv⟩ := h p List.mem_cons_self
    have e := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, show Op.prep p :: ws.map Op.prep = [Op.prep p] ++ ws.map Op.prep from rfl,
      hOps_append, e]
    simp [hOps, sstep, hstep_zero, hbase, hu, hv, liftW, sgn4]

end Aux

section AuxF

variable {P : Type} [DecidableEq P]

/-- The ideal location without flags on one picture of the Pauli frame (`b`: the basis of the
picture). -/
def fv (b : Bool) : Op P → (P → Bool) → P → Bool
  | .prep q, v => Function.update v q false
  | .cnot x y _, v => if b then addTo y x v else addTo x y v
  | .meas _, v => v
  | .wait _, v => v

/-- The ideal locations without flags on one picture of the Pauli frame, in order. -/
def fOps (b : Bool) (ops : List (Op P)) (v : P → Bool) : P → Bool :=
  ops.foldl (fun v op => fv b op v) v

theorem fOps_append (b : Bool) (A B : List (Op P)) (v : P → Bool) :
    fOps b (A ++ B) v = fOps b B (fOps b A v) := by
  simp [fOps, List.foldl_append]

/-- A location that is not a measurement. -/
def NoMeas : Op P → Prop
  | .meas _ => False
  | _ => True

theorem step_noMeas {L : Type} [DecidableEq L] (b : Bool) (l : L) {op : Op P} (h : NoMeas op)
    (s : PSt P L) : step b l op 0 false s = ⟨fv b op s.v, s.r⟩ := by
  cases op with
  | prep q =>
    cases b <;> simp [step, fv]
    rfl
  | cnot x y hxy =>
    cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte, fv, addTo] <;> congr 1 <;>
      funext p <;> simp only [Function.update_apply, Prod.fst_zero, Prod.snd_zero] <;>
      split_ifs <;> simp_all
  | meas q => exact absurd h id
  | wait q => cases b <;> simp [step, fv]

end AuxF

section AuxFrame

variable {P : Type} [Fintype P] [DecidableEq P]

omit [Fintype P] in
/-- **A program of locations without flags, faults and measurements** acts on the Pauli frame by
`fOps` in each picture and writes no record. -/
theorem frun_aux {Λ : Type} [DecidableEq Λ] (β had ph : Λ → Bool) (F : Λ → Fault)
    (B : List (Λ × Op P))
    (hB : ∀ y ∈ B, β y.1 = false ∧ had y.1 = false ∧ ph y.1 = false ∧ F y.1 = 0 ∧ NoMeas y.2)
    (s : PSt P Λ × PSt P Λ) :
    STower.frun β had ph F B s = (⟨fOps false (B.map Prod.snd) s.1.v, s.1.r⟩,
      ⟨fOps true (B.map Prod.snd) s.2.v, s.2.r⟩) := by
  induction B generalizing s with
  | nil => rfl
  | cons y B ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB y List.mem_cons_self
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    rw [ih fun z hz => hB z (List.mem_cons_of_mem _ hz)]
    simp only [h1, h2, h3, h4, fstepS_of_not false false false y.1 y.2 0 s (Or.inl rfl)]
    have e : fstep false false y.1 y.2 0 s = pstep false y.1 y.2 0 false s := by
      obtain ⟨l, op⟩ := y
      cases op <;> rfl
    rw [e, pstep]
    simp only [Bool.not_false, Prod.fst_zero, Prod.snd_zero, step_noMeas _ _ h5, List.map_cons,
      fOps, List.foldl_cons]

end AuxFrame

section AuxF2

variable {P : Type} [DecidableEq P]

theorem fOps_swapOps (b : Bool) (x y : P) (v : P → Bool) :
    fOps b (swapOps x y) v = v ∘ Equiv.swap x y := by
  unfold swapOps
  split_ifs with h
  · subst h; simp [fOps]
  · cases b
    · simp only [fOps, List.foldl_cons, List.foldl_nil, fv, Bool.false_eq_true, ↓reduceIte]
      exact addTo_swap h v
    · simp only [fOps, List.foldl_cons, List.foldl_nil, fv, ↓reduceIte]
      rw [addTo_swap (Ne.symm h), Equiv.swap_comm]

/-- **The SWAP gates of a list of pairs on the Pauli frame**: the bits are permuted, the first
pair first. -/
theorem fOps_flatMap_swapOps (b : Bool) (S : List (P × P)) (v : P → Bool) :
    fOps b (S.flatMap fun e => swapOps e.1 e.2) v = v ∘ permOf S := by
  induction S generalizing v with
  | nil => simp [fOps, permOf]
  | cons e S ih =>
    rw [List.flatMap_cons, fOps_append, fOps_swapOps, ih, permOf_cons, Equiv.Perm.coe_mul]
    rfl

theorem fOps_preps (b : Bool) (ws : List P) (v : P → Bool) {p : P} (hp : p ∉ ws) :
    fOps b (ws.map Op.prep) v p = v p := by
  induction ws generalizing v with
  | nil => rfl
  | cons q ws ih =>
    simp only [List.mem_cons, not_or] at hp
    simp only [List.map_cons, fOps, List.foldl_cons] at ih ⊢
    rw [ih _ hp.2, fv, Function.update_of_ne hp.1]

end AuxF2

/-! ### The Pauli frame on the sites -/

section FrameSites

variable {Q P : Type} [DecidableEq Q] [DecidableEq P]

/-- **A picture of the Pauli frame read on the sites**: the bit of a site is the bit of its
occupant. -/
def RelV (σ : Q → P) (o : P → Option Q) (v' : P → Bool) (v : Q → Bool) : Prop :=
  ∀ q, o (σ q) = some q → v' (σ q) = v q

omit [DecidableEq Q] [DecidableEq P] in
theorem occ_eq_iff {σ : Q → P} {o : P → Option Q} {q x : Q} (hq : o (σ q) = some q)
    (hx : o (σ x) = some x) : σ q = σ x ↔ q = x :=
  ⟨fun h => Option.some_injective _ (hq.symm.trans (h ▸ hx)), fun h => h ▸ rfl⟩

theorem RelV.update {σ : Q → P} {o : P → Option Q} {v' : P → Bool} {v : Q → Bool}
    (h : RelV σ o v' v) {x : Q} (hx : o (σ x) = some x) (c : Bool) :
    RelV σ o (Function.update v' (σ x) c) (Function.update v x c) := by
  intro q hq
  by_cases e : q = x
  · subst e; simp
  · rw [Function.update_of_ne (fun h' => e ((occ_eq_iff hq hx).mp h')),
      Function.update_of_ne e]
    exact h q hq

theorem RelV.prep {σ : Q → P} {o : P → Option Q} {v' : P → Bool} {v : Q → Bool}
    (h : RelV σ o v' v) (x : Q) (c : Bool) :
    RelV σ (Function.update o (σ x) (some x)) (Function.update v' (σ x) c)
      (Function.update v x c) := by
  intro q hq
  by_cases e : q = x
  · subst e; simp
  · have hne : σ q ≠ σ x := fun h' => by
      rw [h', Function.update_self] at hq
      exact e (Option.some_injective _ hq).symm
    rw [Function.update_of_ne hne, Function.update_of_ne e]
    rw [Function.update_of_ne hne] at hq
    exact h q hq

variable {L L' : Type} [DecidableEq L] [DecidableEq L']

/-- **One location on one picture of the Pauli frame, moved to the sites.** -/
theorem step_mapOp {σ : Q → P} {o : P → Option Q} {op : Op Q} (hok : OpOK σ o op) (b : Bool)
    (l : L) (l' : L') (f : PF) {s : PSt Q L} {s' : PSt P L'} (hv : RelV σ o s'.v s.v)
    (hr : s'.r l' = s.r l) :
    RelV σ (nextOcc σ o op) (step b l' (mapOp σ op) f false s').v (step b l op f false s).v ∧
      (step b l' (mapOp σ op) f false s').r l' = (step b l op f false s).r l := by
  cases op with
  | prep q => exact ⟨hv.prep q _, hr⟩
  | cnot a c hac =>
    obtain ⟨ha, hc⟩ := hok
    obtain ⟨h', e⟩ := mapOp_cnot hac ha hc
    rw [e]
    have hv' : s'.v (σ a) = s.v a := hv a ha
    have hc' : s'.v (σ c) = s.v c := hv c hc
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, nextOcc]
      refine ⟨?_, hr⟩
      rw [hv', hc']
      exact (hv.update ha _).update hc _
    · simp only [step, ↓reduceIte, nextOcc]
      refine ⟨?_, hr⟩
      rw [hv', hc']
      exact (hv.update ha _).update hc _
  | meas q =>
    have hq : o (σ q) = some q := hok
    have hq' : s'.v (σ q) = s.v q := hv q hq
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, nextOcc, mapOp, Function.update_self]
      exact ⟨hq' ▸ hv.update hq _, by rw [hq']⟩
    · simp only [step, ↓reduceIte, nextOcc, mapOp]
      exact ⟨hq' ▸ hv.update hq _, hr⟩
  | wait q =>
    have hq : o (σ q) = some q := hok
    have hq' : s'.v (σ q) = s.v q := hv q hq
    simp only [step, nextOcc, mapOp]
    exact ⟨hq' ▸ hv.update hq _, hr⟩

/-- **One location on the Pauli frame, moved to the sites**: the two pictures read on the sites,
and the record of the location. -/
theorem fstepS_mapOp {σ : Q → P} {o : P → Option Q} {op : Op Q} (hok : OpOK σ o op)
    (β h p : Bool) (l : L) (l' : L') (f : Fault) {s : PSt Q L × PSt Q L}
    {s' : PSt P L' × PSt P L'} (h1 : RelV σ o s'.1.v s.1.v) (h2 : RelV σ o s'.2.v s.2.v)
    (hr1 : s'.1.r l' = s.1.r l) (hr2 : s'.2.r l' = s.2.r l) :
    RelV σ (nextOcc σ o op) (fstepS β h p l' (mapOp σ op) f s').1.v
        (fstepS β h p l op f s).1.v ∧
      RelV σ (nextOcc σ o op) (fstepS β h p l' (mapOp σ op) f s').2.v
        (fstepS β h p l op f s).2.v ∧
      (fstepS β h p l' (mapOp σ op) f s').1.r l' = (fstepS β h p l op f s).1.r l ∧
      (fstepS β h p l' (mapOp σ op) f s').2.r l' = (fstepS β h p l op f s).2.r l := by
  have gen : ∀ op' : Op Q, OpOK σ o op' →
      (fstepS β h p l' (mapOp σ op') f s' = pstep β l' (mapOp σ op') f false s') →
      (fstepS β h p l op' f s = pstep β l op' f false s) →
      RelV σ (nextOcc σ o op') (fstepS β h p l' (mapOp σ op') f s').1.v
          (fstepS β h p l op' f s).1.v ∧
        RelV σ (nextOcc σ o op') (fstepS β h p l' (mapOp σ op') f s').2.v
          (fstepS β h p l op' f s).2.v ∧
        (fstepS β h p l' (mapOp σ op') f s').1.r l' = (fstepS β h p l op' f s).1.r l ∧
        (fstepS β h p l' (mapOp σ op') f s').2.r l' = (fstepS β h p l op' f s).2.r l := by
    intro op' hok' e1 e2
    rw [e1, e2]
    obtain ⟨a1, b1⟩ := step_mapOp hok' β l l' f.1 h1 hr1
    obtain ⟨a2, b2⟩ := step_mapOp hok' (!β) l l' f.2 h2 hr2
    exact ⟨a1, a2, b1, b2⟩
  cases op with
  | prep q => exact gen _ hok rfl rfl
  | cnot a c hac =>
    obtain ⟨h', e⟩ := mapOp_cnot hac hok.1 hok.2
    have := gen _ hok (by rw [e]; rfl) rfl
    exact this
  | meas q => exact gen _ hok rfl rfl
  | wait q =>
    have hq : o (σ q) = some q := hok
    have e1 : s'.1.v (σ q) = s.1.v q := h1 q hq
    have e2 : s'.2.v (σ q) = s.2.v q := h2 q hq
    cases p
    · cases h
      · exact gen _ hok rfl rfl
      · simp only [fstepS, mapOp, Bool.false_eq_true, ↓reduceIte, fstep, nextOcc, e1, e2]
        exact ⟨h1.update hq _, h2.update hq _, hr1, hr2⟩
    · simp only [fstepS, mapOp, ↓reduceIte, nextOcc, e1, e2]
      exact ⟨h1.update hq _, h2.update hq _, hr1, hr2⟩

end FrameSites

/-! ### The conversion -/

section Blocks

variable {P : Type}

/-- A `CNOT` from `x` to `y` (a wait if they agree). -/
def cnotTo [DecidableEq P] (x y : P) : Op P :=
  if h : x = y then .wait x else .cnot x y h

theorem noMeas_cnotTo [DecidableEq P] (x y : P) : NoMeas (cnotTo x y) := by
  unfold cnotTo; split_ifs <;> trivial

theorem noMeas_of_mem_swapOps [DecidableEq P] {x y : P} {op : Op P} (h : op ∈ swapOps x y) :
    NoMeas op := by
  unfold swapOps at h
  split_ifs at h
  · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial

variable {Q : Type}

/-- The SWAP gates of the walk of `p` along `ws`. -/
def walkOps [DecidableEq P] (p : P) (ws : List P) : List (Op P) :=
  (LocalFrame.walkSwaps p ws).flatMap fun e => swapOps e.1 e.2

/-- The SWAP gates of the walk of `p` along `ws`, undone. -/
def unwalkOps [DecidableEq P] (p : P) (ws : List P) : List (Op P) :=
  (LocalFrame.walkSwaps p ws).reverse.flatMap fun e => swapOps e.1 e.2

/-- **The block replacing a location** (Gottesman, Section 15.2.1), each location with a flag
marking the one that carries the label, the flags and the record of the original location. A
`CNOT` from `a` to `b` becomes: the preparation of the sites of the walk `path a b` (reserved for
SWAP gates), the SWAP gates moving the content of the site of `b` along the walk, the `CNOT` from
the site of `a` to the end of the walk, and the SWAP gates undone. Every other location acts on
the site of its qubit. -/
def blockOps [DecidableEq P] (σ : Q → P) (path : Q → Q → List P) : Op Q → List (Bool × Op P)
  | .cnot a b _ =>
    ((path a b).map fun p => (false, Op.prep p)) ++
      ((walkOps (σ b) (path a b)).map fun op => (false, op)) ++
      [(true, cnotTo (σ a) (LocalFrame.walkEnd (σ b) (path a b)))] ++
      ((unwalkOps (σ b) (path a b)).map fun op => (false, op))
  | .prep q => [(true, .prep (σ q))]
  | .meas q => [(true, .meas (σ q))]
  | .wait q => [(true, .wait (σ q))]

theorem blockOps_of_not_cnot [DecidableEq P] (σ : Q → P) (path : Q → Q → List P) {op : Op Q}
    (h : ∀ a b hab, op ≠ .cnot a b hab) : blockOps σ path op = [(true, mapOp σ op)] := by
  cases op with
  | cnot a b hab => exact absurd rfl (h a b hab)
  | _ => rfl

/-- The number of locations of a block. -/
theorem length_blockOps_le [DecidableEq P] (σ : Q → P) (path : Q → Q → List P) (op : Op Q) {m : ℕ}
    (hm : ∀ a b hab, op = .cnot a b hab → (path a b).length ≤ m) :
    (blockOps σ path op).length ≤ 7 * m + 1 := by
  cases op with
  | cnot a b hab =>
    have h1 := hm a b hab rfl
    have hw : ∀ (p : P) (ws : List P) (S : List (P × P)), S = LocalFrame.walkSwaps p ws →
        (S.flatMap fun e => swapOps e.1 e.2).length ≤ 3 * ws.length := by
      intro p ws S hS
      rw [List.length_flatMap, ← LocalFrame.length_walkSwaps p ws, ← hS]
      clear hS
      induction S with
      | nil => simp
      | cons e S ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := length_swapOps_le e.1 e.2
        omega
    have h2 := hw (σ b) (path a b) _ rfl
    have h3 : ((LocalFrame.walkSwaps (σ b) (path a b)).reverse.flatMap
        fun e => swapOps e.1 e.2).length ≤ 3 * (path a b).length := by
      rw [List.length_flatMap, List.map_reverse, List.sum_reverse, ← List.length_flatMap]
      exact h2
    simp only [blockOps, walkOps, unwalkOps, List.length_append, List.length_map,
      List.length_singleton]
    omega
  | _ => simp [blockOps]

/-- The labels of a block: a flagged location gets the index `0`, the others their position. -/
def labB : List (Bool × Op P) → ℕ → List ((Bool × ℕ) × Op P)
  | [], _ => []
  | y :: B, n => ((y.1, if y.1 then 0 else n), y.2) :: labB B (n + 1)

theorem map_snd_labB (B : List (Bool × Op P)) (n : ℕ) :
    (labB B n).map Prod.snd = B.map Prod.snd := by
  induction B generalizing n with
  | nil => rfl
  | cons y B ih => simp [labB, ih]

theorem mem_labB {B : List (Bool × Op P)} {n : ℕ} {z : (Bool × ℕ) × Op P} (h : z ∈ labB B n) :
    (z.1.1, z.2) ∈ B ∧ (z.1.1 = false → n ≤ z.1.2) ∧ (z.1.1 = true → z.1.2 = 0) := by
  induction B generalizing n with
  | nil => simp [labB] at h
  | cons y B ih =>
    simp only [labB, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨by simp, fun h => ?_, fun h => ?_⟩
      · simp only at h; simp [h]
      · simp only at h; simp [h]
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, fun h => by have := h2 h; omega, h3⟩

theorem nodup_labB (B : List (Bool × Op P)) (n : ℕ) (hB : (B.map Prod.fst).count true ≤ 1) :
    ((labB B n).map Prod.fst).Nodup := by
  induction B generalizing n with
  | nil => simp [labB]
  | cons y B ih =>
    simp only [labB, List.map_cons, List.nodup_cons]
    have hB' : (B.map Prod.fst).count true ≤ 1 := by
      simp only [List.map_cons, List.count_cons] at hB
      omega
    refine ⟨fun hmem => ?_, ih (n + 1) hB'⟩
    obtain ⟨z, hz, hze⟩ := List.mem_map.mp hmem
    obtain ⟨h1, h2, -⟩ := mem_labB hz
    have e1 : z.1.1 = y.1 := by rw [hze]
    have e2 : z.1.2 = if y.1 then 0 else n := by rw [hze]
    cases hy : y.1
    · rw [hy] at e1 e2
      simp only [Bool.false_eq_true, ↓reduceIte] at e2
      have := h2 e1
      omega
    · rw [hy] at e1
      rw [e1] at h1
      have : (B.map Prod.fst).count true ≥ 1 :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      simp only [List.map_cons, List.count_cons, hy] at hB
      simp at hB
      omega

theorem count_blockOps [DecidableEq P] (σ : Q → P) (path : Q → Q → List P) (op : Op Q) :
    ((blockOps σ path op).map Prod.fst).count true = 1 := by
  cases op <;> simp [blockOps, List.count_append, Function.comp_def, List.count_replicate]

theorem exists_main_labB (B : List (Bool × Op P)) (n : ℕ) {op : Op P} (h : (true, op) ∈ B) :
    ((true, 0), op) ∈ labB B n := by
  induction B generalizing n with
  | nil => simp at h
  | cons y B ih =>
    simp only [List.mem_cons] at h
    simp only [labB, List.mem_cons]
    rcases h with rfl | h
    · left; rfl
    · right; exact ih (n + 1) h

theorem main_mem_blockOps [DecidableEq P] (σ : Q → P) (path : Q → Q → List P) (op : Op Q) :
    ∃ op', (true, op') ∈ blockOps σ path op := by
  cases op <;> simp [blockOps]

end Blocks

section Conv

variable {P : Type} [DecidableEq P] {Q L : Type}

/-- The block of a location with the labels `(l, flag, index)`. -/
def rawBlock (σ : Q → P) (path : Q → Q → List P) (x : L × Op Q) :
    List ((L × Bool × ℕ) × Op P) :=
  (labB (blockOps σ path x.2) 0).map fun y => ((x.1, y.1), y.2)

theorem nodup_flatMap_rawBlock (σ : Q → P) (path : Q → Q → List P) {R : List (L × Op Q)}
    (hR : (R.map Prod.fst).Nodup) : ((R.flatMap (rawBlock σ path)).map Prod.fst).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [rawBlock, List.map_map]
    have h := nodup_labB (blockOps σ path x.2) 0 (by rw [count_blockOps])
    have e : (labB (blockOps σ path x.2) 0).map (Prod.fst ∘ fun y => ((x.1, y.1), y.2)) =
        ((labB (blockOps σ path x.2) 0).map Prod.fst).map (Prod.mk x.1) := by
      rw [List.map_map]; rfl
    rw [e]
    exact h.map (Prod.mk_right_injective x.1)
  · have hpw : R.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hR
    refine hpw.imp fun {x y} hne z hz hz' => hne ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨w', hw', he⟩ := List.mem_map.mp hz'
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw
    obtain ⟨u', -, rfl⟩ := List.mem_map.mp hw'
    exact (congrArg Prod.fst he).symm

variable {Out : Type} (D : STower.Circuit Out) (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- The labels of the converted circuit. -/
abbrev Lab : Finset (D.L × Bool × ℕ) :=
  ((D.prog.flatMap (rawBlock σ path)).map Prod.fst).toFinset

theorem mem_lab {x : D.L × Op D.Q} (hx : x ∈ D.prog) {y : (D.L × Bool × ℕ) × Op P}
    (hy : y ∈ rawBlock σ path x) : y.1 ∈ Lab D σ path :=
  List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨x, hx, hy⟩))

/-- The block of a location of `D`, labelled in the converted circuit. -/
def blockD (x : D.L × Op D.Q) (hx : x ∈ D.prog) : List (Lab D σ path × Op P) :=
  (rawBlock σ path x).pmap (fun y hy => ((⟨y.1, mem_lab D σ path hx hy⟩ : Lab D σ path), y.2))
    fun _ hy => hy

/-- The converted program of a part `R` of the program of `D`. -/
def progOf : (R : List (D.L × Op D.Q)) → (∀ x ∈ R, x ∈ D.prog) → List (Lab D σ path × Op P)
  | [], _ => []
  | x :: R, h => blockD D σ path x (h x List.mem_cons_self) ++
      progOf R fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem map_blockD (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    (blockD D σ path x hx).map (fun y => (y.1.val, y.2)) = rawBlock σ path x := by
  rw [blockD, List.map_pmap]
  exact List.pmap_eq_self.mpr fun _ _ => rfl

theorem map_progOf (R : List (D.L × Op D.Q)) (h : ∀ x ∈ R, x ∈ D.prog) :
    (progOf D σ path R h).map (fun y => (y.1.val, y.2)) = R.flatMap (rawBlock σ path) := by
  induction R with
  | nil => rfl
  | cons x R ih => rw [progOf, List.map_append, ih, map_blockD, List.flatMap_cons]

theorem main_mem (l : D.L) : (l, true, 0) ∈ Lab D σ path := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨op', h⟩ := main_mem_blockOps σ path x.2
  exact mem_lab D σ path hx (y := ((x.1, true, 0), op'))
    (List.mem_map.mpr ⟨((true, 0), op'), exists_main_labB _ 0 h, rfl⟩)

/-- The label of the converted circuit carrying the location `l` of `D`. -/
def mainLab (l : D.L) : Lab D σ path :=
  ⟨(l, true, 0), main_mem D σ path l⟩

theorem mainLab_injective : Function.Injective (mainLab D σ path) := fun l l' h => by
  have := congrArg (fun y : Lab D σ path => y.val.1) h
  exact this

/-- **The circuit `D` converted to the sites `P`** (Gottesman, Section 15.2.1): every location of
`D` is replaced by its block (`blockOps`); the flagged location of the block of `l` has the
label `(l, true, 0)` (`mainLab`) and the basis, Hadamard, phase and dagger flags of `l`, the
other locations have no flags; the readout reads the records of the flagged locations. -/
abbrev conv [Fintype P] : STower.Circuit Out where
  Q := P
  L := Lab D σ path
  prog := progOf D σ path D.prog fun _ h => h
  nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    have e : (progOf D σ path D.prog fun _ h => h).map (Subtype.val ∘ Prod.fst) =
        ((progOf D σ path D.prog fun _ h => h).map (fun y => (y.1.val, y.2))).map Prod.fst := by
      rw [List.map_map]; rfl
    rw [e, map_progOf]
    exact nodup_flatMap_rawBlock σ path D.nodup
  complete l := by
    have h1 : l.val ∈ ((progOf D σ path D.prog fun _ h => h).map
        (fun y => (y.1.val, y.2))).map Prod.fst := by
      rw [map_progOf]; exact List.mem_toFinset.mp l.property
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp h1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨z, hz, Subtype.ext hyl⟩
  basis y := if y.val.2.1 then D.basis y.val.1 else false
  readout r := D.readout fun l => r (mainLab D σ path l)
  had y := if y.val.2.1 then D.had y.val.1 else false
  ph y := if y.val.2.1 then D.ph y.val.1 else false
  dg y := if y.val.2.1 then D.dg y.val.1 else false

end Conv

/-! ### Occupancy along a program, and safe walks -/

section Occ

variable {Q P L : Type} [DecidableEq P]

/-- **Every location acts on occupants** along the program, from the occupancy `o`. -/
def OccOK (σ : Q → P) : (P → Option Q) → List (L × Op Q) → Prop
  | _, [] => True
  | o, x :: R => OpOK σ o x.2 ∧ OccOK σ (nextOcc σ o x.2) R

/-- The occupancy after a program. -/
def finalOcc (σ : Q → P) (o : P → Option Q) (R : List (L × Op Q)) : P → Option Q :=
  R.foldl (fun o x => nextOcc σ o x.2) o

/-- **Safe walks** (Gottesman, Section 15.2.1): for two qubits on distinct sites, the walk of the
second toward the first visits distinct sites, none of which is the site of a qubit. -/
def SafeWalks (σ : Q → P) (path : Q → Q → List P) : Prop :=
  ∀ a b, σ a ≠ σ b → (σ a :: σ b :: path a b).Nodup ∧ ∀ d, σ d ∉ path a b

theorem walkEnd_mem {α : Type} (p : α) (qs : List α) : LocalFrame.walkEnd p qs ∈ p :: qs := by
  induction qs generalizing p with
  | nil => exact List.mem_cons_self
  | cons q qs ih => exact List.mem_cons_of_mem _ (ih q)

omit [DecidableEq P] in
/-- The site of the first qubit of a `CNOT` is neither on the walk nor at its end. -/
theorem safe_facts {σ : Q → P} {path : Q → Q → List P} (hs : SafeWalks σ path) {a b : Q}
    (hab : σ a ≠ σ b) :
    σ a ∉ σ b :: path a b ∧ σ b ∉ path a b ∧ σ a ≠ LocalFrame.walkEnd (σ b) (path a b) ∧
      (∀ d, σ d ∉ path a b) ∧ (path a b).Nodup := by
  obtain ⟨hnd, hav⟩ := hs a b hab
  rw [List.nodup_cons, List.nodup_cons] at hnd
  exact ⟨hnd.1, hnd.2.1, fun h => hnd.1 (h ▸ walkEnd_mem _ _), hav, hnd.2.2⟩

end Occ

/-! ### Blocks with one flagged location -/

section FlagSem

variable {P : Type} [Fintype P] [DecidableEq P]

/-- **A block in the Heisenberg picture**: its flagged location with the flags `β h p d` and the
character `c`, the other locations without flags; no faults. -/
def hF (β h p d c : Bool) (B : List (Bool × Op P)) (W : PW P) : PW P :=
  B.foldr (fun y W => W.bind
    (if y.1 then sstep β h p d c y.2 0 else sstep false false false false false y.2 0)) W

theorem hF_append (β h p d c : Bool) (A B : List (Bool × Op P)) (W : PW P) :
    hF β h p d c (A ++ B) W = hF β h p d c A (hF β h p d c B W) := by
  simp [hF, List.foldr_append]

theorem hF_false (β h p d c : Bool) (ops : List (Op P)) (W : PW P) :
    hF β h p d c (ops.map fun op => (false, op)) W = hOps ops W := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, hF, hOps, List.foldr_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]

/-- A labelled block in the Heisenberg picture is its flag-level semantics `hF`. -/
theorem sback_flags {Λ : Type} (βf hf pf df af : Λ → Bool) (flag : Λ → Bool)
    (β h p d c : Bool) (Z : List (Λ × Op P))
    (hZ : ∀ z ∈ Z, (flag z.1 = true → βf z.1 = β ∧ hf z.1 = h ∧ pf z.1 = p ∧ df z.1 = d ∧
      af z.1 = c) ∧ (flag z.1 = false → βf z.1 = false ∧ hf z.1 = false ∧ pf z.1 = false ∧
      af z.1 = false)) (W : PW P) :
    sback βf hf pf df af 0 Z W = hF β h p d c (Z.map fun z => (flag z.1, z.2)) W := by
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    rw [sback_cons, ih fun z' hz' => hZ z' (List.mem_cons_of_mem _ hz')]
    simp only [List.map_cons, hF, List.foldr_cons, Pi.zero_apply]
    obtain ⟨h1, h2⟩ := hZ z List.mem_cons_self
    cases hfl : flag z.1
    · obtain ⟨e1, e2, e3, e4⟩ := h2 hfl
      simp only [Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4]
      congr 1
    · obtain ⟨e1, e2, e3, e4, e5⟩ := h1 hfl
      simp only [↓reduceIte, e1, e2, e3, e4, e5]

omit [Fintype P] in
theorem pushV_addTo {Q : Type} [DecidableEq Q] {σ : Q → P} {o : P → Option Q} (hWF : WF σ o)
    {a b : Q} (ha : o (σ a) = some a) (hb : o (σ b) = some b) (u : Q → Bool) :
    pushV o (addTo a b u) = addTo (σ a) (σ b) (pushV o u) := by
  rw [addTo, pushV_update hWF hb, addTo, pushV_of ha, pushV_of hb]

/-- **The block of a `CNOT` in the Heisenberg picture** (no faults): it acts as the `CNOT` on the
sites of its qubits, if the walk has no bits. -/
theorem hF_cnotBlock {Q : Type} {σ : Q → P} {path : Q → Q → List P} (hs : SafeWalks σ path)
    {a b : Q} (hab : a ≠ b) (hσ : σ a ≠ σ b) (β h p d c : Bool) (k : ZMod 4) (u v : P → Bool)
    (hw : ∀ z ∈ path a b, u z = false ∧ v z = false) :
    hF β h p d c (blockOps σ path (.cnot a b hab)) (some (k, u, v)) =
      some (k, if β then addTo (σ b) (σ a) u else addTo (σ a) (σ b) u,
        if β then addTo (σ a) (σ b) v else addTo (σ b) (σ a) v) := by
  obtain ⟨ha1, hb1, hae, -, -⟩ := safe_facts hs hσ
  have hc : cnotTo (σ a) (LocalFrame.walkEnd (σ b) (path a b)) = .cnot (σ a) _ hae := by
    simp [cnotTo, hae]
  have hpre : (path a b).map (fun p => (false, Op.prep p)) =
      ((path a b).map Op.prep).map (fun op => (false, op)) := by simp
  simp only [blockOps, hc, hpre, hF_append, hF_false]
  rw [unwalkOps, hOps_flatMap_swapOps, List.reverse_reverse]
  simp only [hF, List.foldr_cons, List.foldr_nil, Option.bind_some, ↓reduceIte, sstep_cnot0]
  rw [walkOps, hOps_flatMap_swapOps]
  set ws := path a b
  set S := LocalFrame.walkSwaps (σ b) ws
  set e := LocalFrame.walkEnd (σ b) ws
  have hT : permOf S e = σ b := permOf_walkEnd _ _
  have hTa : permOf S (σ a) = σ a := permOf_apply_of_notMem fun x hx => by
    obtain ⟨h1, h2⟩ := LocalFrame.mem_walkSwaps hx
    refine ⟨fun h' => ?_, fun h' => ha1 (List.mem_cons_of_mem _ (h' ▸ h2))⟩
    rcases h1 with h1 | h1
    · exact hσ (h'.trans h1)
    · exact ha1 (List.mem_cons_of_mem _ (h' ▸ h1))
  have key : ∀ x : P → Bool, ∀ (y z : P),
      addTo y z (x ∘ permOf S) = addTo (permOf S y) (permOf S z) x ∘ permOf S :=
    fun x y z => addTo_comp y z x (permOf S)
  simp only [apply_ite (fun x : P → Bool => x ∘ permOf S.reverse), key, hT, hTa]
  have hid : ∀ x : P → Bool, x ∘ permOf S ∘ permOf S.reverse = x := fun x => by
    rw [← Equiv.Perm.coe_mul, permOf_mul_reverse]; rfl
  simp only [Function.comp_assoc, hid]
  refine hOps_preps ws k _ _ fun z hz => ?_
  have hza : z ≠ σ a := fun h' => ha1 (List.mem_cons_of_mem _ (h' ▸ hz))
  have hzb : z ≠ σ b := fun h' => hb1 (h' ▸ hz)
  obtain ⟨hu, hv⟩ := hw z hz
  cases β <;> simp [addTo, Function.update_of_ne hza, Function.update_of_ne hzb, hu, hv]

end FlagSem

/-! ### Blocks on the Pauli frame -/

section FrameBlocks

variable {P : Type} [DecidableEq P]

/-- **A block on one picture of the Pauli frame** (no faults): the flagged location with the basis
`bm`, the others with the basis `ba`. -/
def fFl (bm ba : Bool) (B : List (Bool × Op P)) (v : P → Bool) : P → Bool :=
  B.foldl (fun v y => fv (if y.1 then bm else ba) y.2 v) v

theorem fFl_append (bm ba : Bool) (A B : List (Bool × Op P)) (v : P → Bool) :
    fFl bm ba (A ++ B) v = fFl bm ba B (fFl bm ba A v) := by
  simp [fFl, List.foldl_append]

theorem fFl_false (bm ba : Bool) (ops : List (Op P)) (v : P → Bool) :
    fFl bm ba (ops.map fun op => (false, op)) v = fOps ba ops v := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, fFl, fOps, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]

theorem step_cnot_fault {L : Type} [DecidableEq L] (b : Bool) (l : L) {x y : P} (hxy : x ≠ y)
    (f : PF) (s : PSt P L) :
    step b l (.cnot x y hxy) f false s = ⟨fun z => fv b (.cnot x y hxy) s.v z +
      (if z = x then f.1.1 else false) + (if z = y then f.1.2 else false), s.r⟩ := by
  cases b <;> simp only [step, fv, addTo, Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;>
    funext z <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all

/-- **The labelled block on the Pauli frame** without faults is its flag-level semantics
`fFl`, if its flagged locations are `CNOT`s and it has no measurement. -/
theorem frun_flags {Λ : Type} [DecidableEq Λ] (βf hf pf flag : Λ → Bool) (β₀ : Bool)
    (F : Λ → Fault) (Z : List (Λ × Op P))
    (hZ : ∀ z ∈ Z, F z.1 = 0 ∧ NoMeas z.2 ∧
      (flag z.1 = true → βf z.1 = β₀ ∧ ∃ x y h, z.2 = .cnot x y h) ∧
      (flag z.1 = false → βf z.1 = false ∧ hf z.1 = false ∧ pf z.1 = false))
    (s : PSt P Λ × PSt P Λ) :
    STower.frun βf hf pf F Z s =
      (⟨fFl β₀ false (Z.map fun z => (flag z.1, z.2)) s.1.v, s.1.r⟩,
        ⟨fFl (!β₀) true (Z.map fun z => (flag z.1, z.2)) s.2.v, s.2.r⟩) := by
  induction Z generalizing s with
  | nil => rfl
  | cons z Z ih =>
    obtain ⟨h0, hm, h1, h2⟩ := hZ z List.mem_cons_self
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    rw [ih fun z' hz' => hZ z' (List.mem_cons_of_mem _ hz')]
    simp only [List.map_cons, fFl, List.foldl_cons]
    rw [h0]
    cases hfl : flag z.1
    · obtain ⟨e1, e2, e3⟩ := h2 hfl
      rw [e1, e2, e3, fstepS_of_not false false false z.1 z.2 0 s (Or.inl rfl)]
      have e : fstep false false z.1 z.2 0 s = pstep false z.1 z.2 0 false s := by
        obtain ⟨l, op⟩ := z
        cases op <;> rfl
      rw [e, pstep]
      simp [step_noMeas _ _ hm]
    · obtain ⟨e1, x, y, hxy, hz⟩ := h1 hfl
      rw [e1]
      obtain ⟨l, op⟩ := z
      simp only at hz
      subst hz
      simp only [fstepS, fstep, pstep, Prod.fst_zero, Prod.snd_zero, ↓reduceIte]
      simp [step_noMeas _ _ hm]

/-- **The block of a `CNOT` on one picture of the Pauli frame** (no faults): off the walk, it acts
as the `CNOT` on the sites of its qubits. -/
theorem fFl_cnotBlock {Q : Type} {σ : Q → P} {path : Q → Q → List P} (hs : SafeWalks σ path)
    {a b : Q} (hab : a ≠ b) (hσ : σ a ≠ σ b) (bm ba : Bool) (v : P → Bool) {z : P}
    (hz : z ∉ path a b) :
    fFl bm ba (blockOps σ path (.cnot a b hab)) v z = fv bm (.cnot (σ a) (σ b) hσ) v z := by
  obtain ⟨ha1, hb1, hae, -, -⟩ := safe_facts hs hσ
  have hc : cnotTo (σ a) (LocalFrame.walkEnd (σ b) (path a b)) = .cnot (σ a) _ hae := by
    simp [cnotTo, hae]
  have hpre : (path a b).map (fun p => (false, Op.prep p)) =
      ((path a b).map Op.prep).map (fun op => (false, op)) := by simp
  simp only [blockOps, hc, hpre, fFl_append, fFl_false]
  rw [walkOps, fOps_flatMap_swapOps, unwalkOps, fOps_flatMap_swapOps]
  simp only [fFl, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  set ws := path a b
  set S := LocalFrame.walkSwaps (σ b) ws
  have hT : permOf S (LocalFrame.walkEnd (σ b) ws) = σ b := permOf_walkEnd _ _
  have hTa : permOf S (σ a) = σ a := permOf_apply_of_notMem fun x hx => by
    obtain ⟨h1, h2⟩ := LocalFrame.mem_walkSwaps hx
    refine ⟨fun h' => ?_, fun h' => ha1 (List.mem_cons_of_mem _ (h' ▸ h2))⟩
    rcases h1 with h1 | h1
    · exact hσ (h'.trans h1)
    · exact ha1 (List.mem_cons_of_mem _ (h' ▸ h1))
  have hid : ∀ x : P → Bool, x ∘ permOf S ∘ permOf S.reverse = x := fun x => by
    rw [← Equiv.Perm.coe_mul, permOf_mul_reverse]; rfl
  set v₁ := fOps ba (ws.map Op.prep) v
  have h1 : ∀ w, w ∉ ws → v₁ w = v w := fun w hw => fOps_preps ba ws v hw
  have hfv : ∀ (c : Bool) (y₁ y₂ : P) (h : y₁ ≠ y₂) (x : P → Bool),
      fv c (.cnot y₁ y₂ h) x = if c then addTo y₂ y₁ x else addTo y₁ y₂ x := fun _ _ _ _ _ => rfl
  rw [hfv, hfv, apply_ite (fun x : P → Bool => x ∘ permOf S.reverse), addTo_comp, addTo_comp,
    hT, hTa, Function.comp_assoc, Function.comp_assoc, hid, hid]
  have hb' : σ b ∉ ws := hb1
  have ha' : σ a ∉ ws := fun h => ha1 (List.mem_cons_of_mem _ h)
  cases bm <;> simp [addTo, Function.update_apply, h1 _ hz, h1 _ ha', h1 _ hb']

variable [Fintype P]

omit [Fintype P] in
theorem fstepS_v_notMem {L : Type} [DecidableEq L] (β h p : Bool) (l : L) (op : Op P)
    (f : Fault) (s : PSt P L × PSt P L) {z : P} (hz : z ∉ op.supp) :
    (fstepS β h p l op f s).1.v z = s.1.v z ∧ (fstepS β h p l op f s).2.v z = s.2.v z := by
  cases op with
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hz
    cases p
    · cases h
      · cases β <;> simp [fstepS, fstep, pstep, step, Function.update_of_ne hz]
      · simp [fstepS, fstep, Function.update_of_ne hz]
    · simp [fstepS, Function.update_of_ne hz]
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hz
    cases β <;> simp [fstepS, fstep, pstep, step, Function.update_of_ne hz]
  | meas q =>
    simp only [Op.supp, List.mem_singleton] at hz
    cases β <;> simp [fstepS, fstep, pstep, step, Function.update_of_ne hz]
  | cnot x y hxy =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    cases β <;> simp [fstepS, fstep, pstep, step, Function.update_of_ne hz.1,
      Function.update_of_ne hz.2]

omit [Fintype P] in
theorem fstepS_r_noMeas {L : Type} [DecidableEq L] (β h p : Bool) (l : L) {op : Op P}
    (hop : NoMeas op) (f : Fault) (s : PSt P L × PSt P L) :
    (fstepS β h p l op f s).1.r = s.1.r ∧ (fstepS β h p l op f s).2.r = s.2.r := by
  cases op with
  | wait q =>
    cases p
    · cases h
      · cases β <;> simp [fstepS, fstep, pstep, step]
      · simp [fstepS, fstep]
    · simp [fstepS]
  | prep q => cases β <;> simp [fstepS, fstep, pstep, step]
  | meas q => exact absurd hop id
  | cnot x y hxy => cases β <;> simp [fstepS, fstep, pstep, step]

omit [Fintype P] in
/-- A program leaves the sites it does not touch, and, without measurements, the records. -/
theorem frun_v_notMem {L : Type} [DecidableEq L] (β had ph : L → Bool) (F : L → Fault)
    (Z : List (L × Op P)) (s : PSt P L × PSt P L) {z : P} (hz : ∀ y ∈ Z, z ∉ y.2.supp) :
    (STower.frun β had ph F Z s).1.v z = s.1.v z ∧
      (STower.frun β had ph F Z s).2.v z = s.2.v z := by
  induction Z generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons y Z ih =>
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    obtain ⟨h1, h2⟩ := ih (fstepS (β y.1) (had y.1) (ph y.1) y.1 y.2 (F y.1) s)
      (fun y' hy' => hz y' (List.mem_cons_of_mem _ hy'))
    obtain ⟨h3, h4⟩ := fstepS_v_notMem (β y.1) (had y.1) (ph y.1) y.1 y.2 (F y.1) s
      (hz y List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

omit [Fintype P] in
theorem frun_r_noMeas {L : Type} [DecidableEq L] (β had ph : L → Bool) (F : L → Fault)
    (Z : List (L × Op P)) (s : PSt P L × PSt P L) (hz : ∀ y ∈ Z, NoMeas y.2) :
    (STower.frun β had ph F Z s).1.r = s.1.r ∧ (STower.frun β had ph F Z s).2.r = s.2.r := by
  induction Z generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons y Z ih =>
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    obtain ⟨h1, h2⟩ := ih (fstepS (β y.1) (had y.1) (ph y.1) y.1 y.2 (F y.1) s)
      (fun y' hy' => hz y' (List.mem_cons_of_mem _ hy'))
    obtain ⟨h3, h4⟩ := fstepS_r_noMeas (β y.1) (had y.1) (ph y.1) y.1 (hz y List.mem_cons_self)
      (F y.1) s
    exact ⟨h1.trans h3, h2.trans h4⟩

omit [Fintype P] in
theorem frunS_congr {L : Type} [DecidableEq L] (β had ph : L → Bool) {F G : L → Fault}
    {Z : List (L × Op P)} (h : ∀ y ∈ Z, F y.1 = G y.1) (s : PSt P L × PSt P L) :
    STower.frun β had ph F Z s = STower.frun β had ph G Z s := by
  induction Z generalizing s with
  | nil => rfl
  | cons y Z ih =>
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    rw [h y List.mem_cons_self]
    exact ih (fun y' hy' => h y' (List.mem_cons_of_mem _ hy')) _

end FrameBlocks

/-! ### The ideal Heisenberg evolution of the converted circuit -/

section Ideal

variable {P : Type} [DecidableEq P]

omit [DecidableEq P] in
theorem map_labB_flag (B : List (Bool × Op P)) (n : ℕ) :
    (labB B n).map (fun y => (y.1.1, y.2)) = B := by
  induction B generalizing n with
  | nil => rfl
  | cons y B ih => simp [labB, ih]

variable {Out : Type} (D : STower.Circuit Out) (σ : D.Q → P) (path : D.Q → D.Q → List P)

theorem label_of_mem_blockD {x : D.L × Op D.Q} {hx : x ∈ D.prog} {z : Lab D σ path × Op P}
    (hz : z ∈ blockD D σ path x hx) : z.1.val.1 = x.1 := by
  have h : (z.1.val, z.2) ∈ rawBlock σ path x := by
    rw [← map_blockD D σ path x hx]
    exact List.mem_map_of_mem hz
  obtain ⟨w, -, hw⟩ := List.mem_map.mp h
  exact (congrArg (fun y => y.1.1) hw).symm

theorem map_flag_blockD (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    (blockD D σ path x hx).map (fun z => (z.1.val.2.1, z.2)) = blockOps σ path x.2 := by
  have e : (fun z : Lab D σ path × Op P => (z.1.val.2.1, z.2)) =
      (fun w : (D.L × Bool × ℕ) × Op P => (w.1.2.1, w.2)) ∘ fun y => (y.1.val, y.2) := rfl
  rw [e, ← List.map_map, map_blockD, rawBlock, List.map_map]
  exact map_labB_flag _ 0

theorem flag_lab (y : Lab D σ path) (h : y.val.2.1 = true) : y = mainLab D σ path y.val.1 := by
  obtain ⟨⟨l, b, n⟩, hy⟩ := y
  simp only at h
  subst h
  obtain ⟨z, hz, hze⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨x, -, hzx⟩ := List.mem_flatMap.mp hz
  obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hzx
  obtain ⟨-, -, h3⟩ := mem_labB hw
  rw [← hwz] at hze
  simp only [Prod.mk.injEq] at hze
  obtain ⟨-, h1⟩ := hze
  have hn : n = 0 := by
    have := h3 (by rw [h1])
    rwa [h1] at this
  subst hn
  rfl

/-- The character of the converted circuit reading the flagged locations with `a`. -/
def extA (a : D.L → Bool) (y : Lab D σ path) : Bool :=
  if y.val.2.1 then a y.val.1 else false

variable [Fintype P]

theorem flags_blockD (a : D.L → Bool) {x : D.L × Op D.Q} {hx : x ∈ D.prog} :
    ∀ z ∈ blockD D σ path x hx,
      (z.1.val.2.1 = true → (conv D σ path).basis z.1 = D.basis x.1 ∧
        (conv D σ path).had z.1 = D.had x.1 ∧ (conv D σ path).ph z.1 = D.ph x.1 ∧
        (conv D σ path).dg z.1 = D.dg x.1 ∧ extA D σ path a z.1 = a x.1) ∧
      (z.1.val.2.1 = false → (conv D σ path).basis z.1 = false ∧
        (conv D σ path).had z.1 = false ∧ (conv D σ path).ph z.1 = false ∧
        extA D σ path a z.1 = false) := by
  intro z hz
  have hl := label_of_mem_blockD D σ path hz
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [extA, h, hl]
  · simp [extA, h]

/-- **A block in the Heisenberg picture, moved to the sites** (no faults). -/
theorem sback_blockD (a : D.L → Bool) (hs : SafeWalks σ path) {x : D.L × Op D.Q}
    (hx : x ∈ D.prog) {o : P → Option D.Q} (hWF : WF σ o) (hok : OpOK σ o x.2) (v : PV D.Q)
    (hv : Supp σ (nextOcc σ o x.2) v.2.1 v.2.2) :
    sback (conv D σ path).basis (conv D σ path).had (conv D σ path).ph (conv D σ path).dg
        (extA D σ path a) 0 (blockD D σ path x hx) (some (pushW (nextOcc σ o x.2) v)) =
      (sstep (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) (a x.1) x.2 0 v).map (pushW o) ∧
      ∀ w, sstep (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) (a x.1) x.2 0 v = some w →
        Supp σ o w.2.1 w.2.2 := by
  erw [sback_flags _ _ _ _ _ (fun y : Lab D σ path => y.val.2.1) (D.basis x.1) (D.had x.1)
    (D.ph x.1) (D.dg x.1) (a x.1) _ (flags_blockD D σ path a), map_flag_blockD]
  obtain ⟨l, op⟩ := x
  simp only
  cases op with
  | cnot a' b' hab =>
    obtain ⟨ha, hb⟩ := hok
    have hσ : σ a' ≠ σ b' := fun h => hab (Option.some_injective _ (ha.symm.trans (h ▸ hb)))
    obtain ⟨k, u, w⟩ := v
    have hw0 : ∀ z ∈ path a' b', pushV o u z = false ∧ pushV o w z = false := by
      intro z hz
      have hn : o z = none := by
        rcases e : o z with _ | q
        · rfl
        · exact absurd (hWF z q e ▸ hz) ((hs a' b' hσ).2 q)
      exact ⟨pushV_of_none hn _, pushV_of_none hn _⟩
    change hF _ _ _ _ _ _ (some (k, pushV o u, pushV o w)) = _ ∧ _
    rw [hF_cnotBlock hs hab hσ _ _ _ _ _ k _ _ hw0, sstep_cnot0]
    refine ⟨?_, ?_⟩
    · simp only [Option.map_some, pushW, Option.some.injEq, Prod.mk.injEq, true_and]
      cases D.basis l <;> simp [pushV_addTo hWF ha hb, pushV_addTo hWF hb ha]
    · rintro w' hw'
      simp only [Option.some.injEq] at hw'
      subst hw'
      intro q hq
      have hqa : q ≠ a' := fun h => hq (h ▸ ha)
      have hqb : q ≠ b' := fun h => hq (h ▸ hb)
      obtain ⟨h1, h2⟩ := hv q hq
      simp only at h1 h2
      cases D.basis l <;> simp [addTo, Function.update_of_ne hqa, Function.update_of_ne hqb,
        h1, h2]
  | prep q =>
    simp only [blockOps, hF, List.foldr_cons, List.foldr_nil, Option.bind_some, ↓reduceIte]
    exact sstep_mapOp hWF hok _ _ _ _ _ 0 hv
  | meas q =>
    simp only [blockOps, hF, List.foldr_cons, List.foldr_nil, Option.bind_some, ↓reduceIte]
    exact sstep_mapOp hWF hok _ _ _ _ _ 0 hv
  | wait q =>
    simp only [blockOps, hF, List.foldr_cons, List.foldr_nil, Option.bind_some, ↓reduceIte]
    exact sstep_mapOp hWF hok _ _ _ _ _ 0 hv

omit [Fintype P] in
theorem progOf_cons (x : D.L × Op D.Q) (R : List (D.L × Op D.Q))
    (h : ∀ y ∈ x :: R, y ∈ D.prog) :
    progOf D σ path (x :: R) h = blockD D σ path x (h x List.mem_cons_self) ++
      progOf D σ path R (fun y hy => h y (List.mem_cons_of_mem _ hy)) := rfl

/-- **The ideal Heisenberg evolution of the converted circuit, moved to the sites**: the
evolution of the converted program of `R` is that of `R` read on the sites. -/
theorem sback_progOf (a : D.L → Bool) (hs : SafeWalks σ path) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (o : P → Option D.Q),
      WF σ o → OccOK σ o R → ∀ W : PW D.Q,
      (∀ w, W = some w → Supp σ (finalOcc σ o R) w.2.1 w.2.2) →
      sback (conv D σ path).basis (conv D σ path).had (conv D σ path).ph (conv D σ path).dg
          (extA D σ path a) 0 (progOf D σ path R hR) (W.map (pushW (finalOcc σ o R))) =
        (sback D.basis D.had D.ph D.dg a 0 R W).map (pushW o) ∧
        ∀ w, sback D.basis D.had D.ph D.dg a 0 R W = some w → Supp σ o w.2.1 w.2.2
  | [], _, o, _, _, W, hW => ⟨rfl, hW⟩
  | x :: R, hR, o, hWF, hok, W, hW => by
    obtain ⟨hok1, hok2⟩ := hok
    obtain ⟨ih1, ih2⟩ := sback_progOf a hs R (fun y hy => hR y (List.mem_cons_of_mem _ hy))
      (nextOcc σ o x.2) (hWF.nextOcc _) hok2 W hW
    rw [progOf_cons]
    erw [sback_append]
    rw [show finalOcc σ o (x :: R) =
      finalOcc σ (nextOcc σ o x.2) R from rfl, ih1, sback_cons]
    rcases e : sback D.basis D.had D.ph D.dg a 0 R W with _ | v
    · refine ⟨?_, by simp⟩
      erw [sback_none]
      rfl
    · have hv := ih2 v e
      rw [Option.map_some, Option.bind_some]
      exact sback_blockD D σ path a hs _ hWF hok1 v hv

end Ideal

/-! ### The Pauli frame of the converted circuit -/

section FrameConv

variable {P : Type} [DecidableEq P]

theorem supp_swapOps {x y : P} {op : Op P} (h : op ∈ swapOps x y) {z : P} (hz : z ∈ op.supp) :
    z = x ∨ z = y := by
  unfold swapOps at h
  split_ifs at h
  · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Op.supp] at hz <;> tauto

theorem supp_walk {p : P} {ws : List P} {S : List (P × P)}
    (hS : ∀ e ∈ S, e ∈ LocalFrame.walkSwaps p ws) {op : Op P}
    (h : op ∈ S.flatMap fun e => swapOps e.1 e.2) {z : P} (hz : z ∈ op.supp) :
    z = p ∨ z ∈ ws := by
  obtain ⟨e, he, hop⟩ := List.mem_flatMap.mp h
  obtain ⟨h1, h2⟩ := LocalFrame.mem_walkSwaps (hS e he)
  rcases supp_swapOps hop hz with rfl | rfl
  · exact h1
  · exact Or.inr h2

variable {Q : Type}

/-- The sites of the block of a `CNOT`: those of its qubits and of the walk. -/
theorem supp_cnotBlock {σ : Q → P} {path : Q → Q → List P} {a b : Q} {hab : a ≠ b}
    {y : Bool × Op P} (hy : y ∈ blockOps σ path (.cnot a b hab)) {z : P} (hz : z ∈ y.2.supp) :
    z = σ a ∨ z = σ b ∨ z ∈ path a b := by
  simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton]
    at hy
  rcases hy with ⟨p, hp, rfl⟩ | ⟨op, hop, rfl⟩ | rfl | ⟨op, hop, rfl⟩
  · simp only [Op.supp, List.mem_singleton] at hz
    exact Or.inr (Or.inr (hz ▸ hp))
  · rcases supp_walk (fun e he => he) hop hz with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · have he := walkEnd_mem (σ b) (path a b)
    unfold cnotTo at hz
    split_ifs at hz with h
    · simp only [Op.supp, List.mem_singleton] at hz
      exact Or.inl hz
    · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mp he)
  · rcases supp_walk (fun e he => List.mem_reverse.mp he) hop hz with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem noMeas_cnotBlock {σ : Q → P} {path : Q → Q → List P} {a b : Q} {hab : a ≠ b}
    {y : Bool × Op P} (hy : y ∈ blockOps σ path (.cnot a b hab)) : NoMeas y.2 := by
  simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton]
    at hy
  rcases hy with ⟨p, -, rfl⟩ | ⟨op, hop, rfl⟩ | rfl | ⟨op, hop, rfl⟩
  · trivial
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    exact noMeas_of_mem_swapOps h
  · exact noMeas_cnotTo _ _
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    exact noMeas_of_mem_swapOps h

theorem flagged_cnotBlock {σ : Q → P} {path : Q → Q → List P} {a b : Q} {hab : a ≠ b}
    {op : Op P} (hy : (true, op) ∈ blockOps σ path (.cnot a b hab)) :
    op = cnotTo (σ a) (LocalFrame.walkEnd (σ b) (path a b)) := by
  simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton,
    Prod.mk.injEq] at hy
  rcases hy with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h
  · exact absurd h (by decide)

variable [DecidableEq Q]

theorem RelV.fv_cnot {σ : Q → P} {o : P → Option Q} {v' : P → Bool} {v : Q → Bool}
    (hv : RelV σ o v' v) {a b : Q} (ha : o (σ a) = some a) (hb : o (σ b) = some b)
    (hab : a ≠ b) (hσ : σ a ≠ σ b) (c : Bool) :
    RelV σ o (fv c (.cnot (σ a) (σ b) hσ) v') (fv c (.cnot a b hab) v) := by
  have key : ∀ {x y : Q}, o (σ x) = some x → o (σ y) = some y →
      RelV σ o (addTo (σ x) (σ y) v') (addTo x y v) := by
    intro x y hx hy
    rw [addTo, addTo, hv x hx, hv y hy]
    exact hv.update hy _
  cases c
  · exact key ha hb
  · exact key hb ha

theorem fv_cnot_of_ne {a b : Q} (hab : a ≠ b) (c : Bool) (v : Q → Bool) {q : Q} (hqa : q ≠ a)
    (hqb : q ≠ b) : fv c (.cnot a b hab) v q = v q := by
  cases c <;> simp [fv, addTo, Function.update_of_ne hqa, Function.update_of_ne hqb]

end FrameConv

/-! ### The Pauli frame is additive -/

section Lin

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem step_add' (b : Bool) (l : L) (op : Op Q) (g g' : PF) (t t' : PSt Q L) :
    step b l op (g + g') false (t + t') = step b l op g false t + step b l op g' false t' :=
  step_add b l op g g' false false t t'

/-- **A location acts on the Pauli frame additively** in its fault and its input frame. -/
theorem fstepS_add (β h p : Bool) (l : L) (op : Op Q) (f f' : Fault)
    (s s' : PSt Q L × PSt Q L) :
    fstepS β h p l op (f + f') (s + s') = fstepS β h p l op f s + fstepS β h p l op f' s' := by
  cases op with
  | wait q =>
    cases p
    · cases h
      · simp only [fstepS, fstep, pstep, Bool.false_eq_true, ↓reduceIte, Prod.fst_add,
          Prod.snd_add, step_add', Prod.mk_add_mk]
      · simp only [fstepS, fstep, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add,
          Prod.mk_add_mk]
        congr 1 <;> ext x <;> simp only [PSt.add_v, PSt.add_r, Pi.add_apply,
          Function.update_apply] <;> split_ifs <;> grind
    · simp only [fstepS, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      congr 1 <;> ext x <;> simp only [PSt.add_v, PSt.add_r, Pi.add_apply,
          Function.update_apply] <;> split_ifs <;> grind
  | prep q => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]
  | cnot a b hab => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]
  | meas q => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]

/-- **The Pauli frame is additive** in the faults and the initial frame (Pauli faults propagate
linearly through Clifford locations). -/
theorem frun_add (β had ph : L → Bool) (F F' : L → Fault) (P : List (L × Op Q)) :
    ∀ s s' : PSt Q L × PSt Q L,
      STower.frun β had ph (F + F') P (s + s') =
        STower.frun β had ph F P s + STower.frun β had ph F' P s' := by
  induction P with
  | nil => intro s s'; rfl
  | cons x P ih =>
    intro s s'
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    rw [Pi.add_apply, fstepS_add, ih]

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_add_zero (s : PSt Q L × PSt Q L) : s + 0 = s := by
  obtain ⟨⟨v, r⟩, ⟨v', r'⟩⟩ := s
  refine Prod.ext (PSt.ext ?_ ?_) (PSt.ext ?_ ?_) <;> simp

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_zero_add (s : PSt Q L × PSt Q L) : 0 + s = s := by
  obtain ⟨⟨v, r⟩, ⟨v', r'⟩⟩ := s
  refine Prod.ext (PSt.ext ?_ ?_) (PSt.ext ?_ ?_) <;> simp

/-- Without faults the zero frame stays zero. -/
theorem frun_zero_zero (β had ph : L → Bool) (P : List (L × Op Q)) :
    STower.frun β had ph 0 P (0 : PSt Q L × PSt Q L) = 0 := by
  have h := frun_add β had ph 0 0 P 0 0
  rw [add_zero, pst_add_zero] at h
  set t := STower.frun β had ph 0 P (0 : PSt Q L × PSt Q L)
  have e1 : t.1.v = t.1.v + t.1.v := congrArg (fun s => s.1.v) h
  have e2 : t.1.r = t.1.r + t.1.r := congrArg (fun s => s.1.r) h
  have e3 : t.2.v = t.2.v + t.2.v := congrArg (fun s => s.2.v) h
  have e4 : t.2.r = t.2.r + t.2.r := congrArg (fun s => s.2.r) h
  rw [left_eq_add] at e1 e2 e3 e4
  exact Prod.ext (PSt.ext e1 e2) (PSt.ext e3 e4)

end Lin

section NoWait

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The Hadamard and phase flags of locations that are not waits are not read** by the Pauli
frame. -/
theorem frun_flags_irrel (β had ph had' ph' : L → Bool) (F : L → Fault) :
    ∀ (Z : List (L × Op Q)), (∀ y ∈ Z, ∀ q, y.2 ≠ .wait q) → ∀ s : PSt Q L × PSt Q L,
      STower.frun β had ph F Z s = STower.frun β had' ph' F Z s
  | [], _, _ => rfl
  | ⟨l, op⟩ :: Z, hZ, s => by
    simp only [STower.frun, List.foldl_cons] at *
    have e : fstepS (β l) (had l) (ph l) l op (F l) s =
        fstepS (β l) (had' l) (ph' l) l op (F l) s := by
      cases op with
      | wait q => exact absurd rfl (hZ _ List.mem_cons_self q)
      | _ => rfl
    rw [e]
    exact frun_flags_irrel β had ph had' ph' F Z (fun y hy => hZ y (List.mem_cons_of_mem _ hy)) _

end NoWait

theorem notWait_cnotBlock {P Q : Type} [DecidableEq P] {σ : Q → P} {path : Q → Q → List P}
    (hs : SafeWalks σ path) {a b : Q} {hab : a ≠ b} (hσ : σ a ≠ σ b) {y : Bool × Op P}
    (hy : y ∈ blockOps σ path (.cnot a b hab)) (q : P) : y.2 ≠ .wait q := by
  simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton]
    at hy
  rcases hy with ⟨p, -, rfl⟩ | ⟨op, hop, rfl⟩ | rfl | ⟨op, hop, rfl⟩
  · simp
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    unfold swapOps at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp
  · simp [cnotTo, (safe_facts hs hσ).2.2.1]
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    unfold swapOps at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp

/-! ### The fault of a location produced by the faults of its block -/

section FrameGlobal

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

omit [Fintype P] in
theorem blockD_single {l : D.L} {op : Op D.Q} (hop : ∀ a b hab, op ≠ .cnot a b hab)
    (hx : (l, op) ∈ D.prog) :
    blockD D σ path (l, op) hx = [(mainLab D σ path l, mapOp σ op)] := by
  have h := map_blockD D σ path (l, op) hx
  rw [rawBlock, blockOps_of_not_cnot σ path hop] at h
  simp only [labB, ↓reduceIte, List.map_cons, List.map_nil] at h
  obtain ⟨z, hz, hz'⟩ := List.map_eq_singleton_iff.mp h
  rw [hz]
  simp only [Prod.mk.injEq] at hz'
  exact congrArg (fun w => [w]) (Prod.ext (Subtype.ext hz'.1) hz'.2)

/-- The records of the two pictures at the flagged locations. -/
def RecRel {L' : Type} (s' : PSt P L' × PSt P L') (m : D.L → L')
    (s : PSt D.Q D.L × PSt D.Q D.L) : Prop :=
  ∀ l, s'.1.r (m l) = s.1.r l ∧ s'.2.r (m l) = s.2.r l

/-- **The Pauli frame of the faults of a block**, run from the zero frame. -/
noncomputable def bfr (F' : (conv D σ path).L → Fault) (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    PSt P (conv D σ path).L × PSt P (conv D σ path).L :=
  STower.frun (conv D σ path).basis (fun _ => false) (fun _ => false) F'
    (blockD D σ path x hx) 0

/-- **The fault of a location produced by the faults of its block**: for a `CNOT` from `a` to
`b`, the Pauli frame of the faults of its block (from the zero frame) read on the sites of `a`
and `b`; for any other location, the fault of its single converted location. It depends only on
the faults inside the block (`blkG_congr`). -/
noncomputable def blkG (F' : (conv D σ path).L → Fault) :
    (x : D.L × Op D.Q) → x ∈ D.prog → Fault
  | (l, .cnot a b h), hx =>
    ((((bfr D σ path F' (l, .cnot a b h) hx).1.v (σ a),
        (bfr D σ path F' (l, .cnot a b h) hx).1.v (σ b)), false),
     (((bfr D σ path F' (l, .cnot a b h) hx).2.v (σ a),
        (bfr D σ path F' (l, .cnot a b h) hx).2.v (σ b)), false))
  | (l, .prep _), _ => F' (mainLab D σ path l)
  | (l, .meas _), _ => F' (mainLab D σ path l)
  | (l, .wait _), _ => F' (mainLab D σ path l)

/-- **The fault of a location depends only on the faults of its block.** -/
theorem blkG_congr {F₁ F₂ : (conv D σ path).L → Fault} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (h : ∀ z ∈ blockD D σ path x hx, F₁ z.1 = F₂ z.1) :
    blkG D σ path F₁ x hx = blkG D σ path F₂ x hx := by
  obtain ⟨l, op⟩ := x
  have hm : (∀ a b hab, op ≠ .cnot a b hab) → F₁ (mainLab D σ path l) = F₂ (mainLab D σ path l) :=
    fun hop => by
      have := h _ (by rw [blockD_single D σ path hop hx]; exact List.mem_singleton_self _)
      exact this
  cases op with
  | prep q => exact hm fun _ _ _ e => by cases e
  | meas q => exact hm fun _ _ _ e => by cases e
  | wait q => exact hm fun _ _ _ e => by cases e
  | cnot a b hab =>
    have e : bfr D σ path F₁ (l, .cnot a b hab) hx = bfr D σ path F₂ (l, .cnot a b hab) hx :=
      QLocal.frunS_congr _ _ _ (fun y hy => h y hy) _
    simp only [blkG, e]

/-- Without faults in its block, a location has no fault. -/
theorem blkG_zero {x : D.L × Op D.Q} (hx : x ∈ D.prog) : blkG D σ path 0 x hx = 0 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => rfl
  | meas q => rfl
  | wait q => rfl
  | cnot a b hab =>
    have e : bfr D σ path 0 (l, .cnot a b hab) hx = 0 := frun_zero_zero _ _ _ _
    simp only [blkG, e]
    rfl

theorem bfr_v_notMem (F' : (conv D σ path).L → Fault) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {z : P} (hz : ∀ y ∈ blockD D σ path x hx, z ∉ y.2.supp) :
    (bfr D σ path F' x hx).1.v z = false ∧ (bfr D σ path F' x hx).2.v z = false := by
  have := frun_v_notMem (conv D σ path).basis (fun _ => false) (fun _ => false) F'
    (blockD D σ path x hx) 0 hz
  exact this

/-- **A block on the Pauli frame, moved to the sites, with its explicit fault**: the faults of
the converted circuit in the block of `x` act as the fault `blkG` of `x` (`frame_blockD` with
the fault made explicit, by the additivity of the frame, `frun_add`). -/
theorem frame_blockC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path)
    {x : D.L × Op D.Q} (hx : x ∈ D.prog) {o : P → Option D.Q}
    (hok : OpOK σ o x.2) (s' : PSt P (conv D σ path).L × PSt P (conv D σ path).L)
    (s : PSt D.Q D.L × PSt D.Q D.L) (h1 : RelV σ o s'.1.v s.1.v) (h2 : RelV σ o s'.2.v s.2.v)
    (hr : RecRel D s' (mainLab D σ path) s) :
      RelV σ (nextOcc σ o x.2) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s').1.v
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s).1.v ∧
      RelV σ (nextOcc σ o x.2) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s').2.v
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s).2.v ∧
      RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s') (mainLab D σ path)
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s) := by
  obtain ⟨l, op⟩ := x
  have single : (∀ a b hab, op ≠ .cnot a b hab) →
      RelV σ (nextOcc σ o op) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s').1.v
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s).1.v ∧
      RelV σ (nextOcc σ o op) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s').2.v
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s).2.v ∧
      RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s') (mainLab D σ path)
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s) := by
    intro hop
    rw [blockD_single D σ path hop hx]
    have hb : (conv D σ path).basis (mainLab D σ path l) = D.basis l := by simp [mainLab]
    have hh : (conv D σ path).had (mainLab D σ path l) = D.had l := by simp [mainLab]
    have hp : (conv D σ path).ph (mainLab D σ path l) = D.ph l := by simp [mainLab]
    change RelV σ _ (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s').1.v _ ∧
      RelV σ _ (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s').2.v _ ∧
      RecRel D (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s') _ _
    rw [hb, hh, hp]
    obtain ⟨e1, e2, e3, e4⟩ := fstepS_mapOp hok (D.basis l) (D.had l) (D.ph l) l
      (mainLab D σ path l) (F' (mainLab D σ path l)) h1 h2 (hr l).1 (hr l).2
    refine ⟨e1, e2, fun l' => ?_⟩
    by_cases hl : l' = l
    · subst hl; exact ⟨e3, e4⟩
    · have hm : mainLab D σ path l' ≠ mainLab D σ path l :=
        fun h => hl (mainLab_injective D σ path h)
      obtain ⟨f1, f2⟩ := fstepS_r_of_ne (D.basis l) (D.had l) (D.ph l) hm (mapOp σ op)
        (F' (mainLab D σ path l)) s'
      obtain ⟨g1, g2⟩ := fstepS_r_of_ne (D.basis l) (D.had l) (D.ph l) hl op
        (F' (mainLab D σ path l)) s
      exact ⟨f1.trans ((hr l').1.trans g1.symm), f2.trans ((hr l').2.trans g2.symm)⟩
  cases op with
  | prep q => exact single fun _ _ _ h => by cases h
  | meas q => exact single fun _ _ _ h => by cases h
  | wait q => exact single fun _ _ _ h => by cases h
  | cnot a b hab =>
    obtain ⟨ha, hb⟩ := hok
    have hσ : σ a ≠ σ b := fun h => hab (Option.some_injective _ (ha.symm.trans (h ▸ hb)))
    obtain ⟨-, -, -, hav, -⟩ := safe_facts hs hσ
    set Z := blockD D σ path (l, .cnot a b hab) hx
    have hmZ : ∀ y ∈ Z, (y.1.val.2.1, y.2) ∈ blockOps σ path (.cnot a b hab) := fun y hy => by
      rw [← map_flag_blockD D σ path (l, .cnot a b hab) hx]
      exact List.mem_map_of_mem (f := fun z : Lab D σ path × Op P => (z.1.val.2.1, z.2)) hy
    set t' := STower.frun (conv D σ path).basis (conv D σ path).had (conv D σ path).ph F' Z s'
    set t0 := bfr D σ path F' (l, .cnot a b hab) hx
    have hrec := frun_r_noMeas (conv D σ path).basis (conv D σ path).had (conv D σ path).ph F'
      Z s' fun y hy => noMeas_cnotBlock (hmZ y hy)
    have hD : ∀ g : Fault, fstepS (D.basis l) (D.had l) (D.ph l) l (.cnot a b hab) g s =
        pstep (D.basis l) l (.cnot a b hab) g false s := fun _ => rfl
    have hrecD : ∀ g : Fault, RecRel D t' (mainLab D σ path)
        (fstepS (D.basis l) (D.had l) (D.ph l) l (.cnot a b hab) g s) := by
      intro g l'
      rw [hD, pstep]
      cases hβ : D.basis l <;>
        simp only [step, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨hrec.1 ▸ (hr l').1, hrec.2 ▸ (hr l').2⟩
    -- the fault-free block acts as the `CNOT` on the sites
    have hfl := frun_flags (Λ := Lab D σ path) (conv D σ path).basis (conv D σ path).had
      (conv D σ path).ph
      (fun y : Lab D σ path => y.val.2.1) (D.basis l) 0 Z (fun y hy => by
        have hl := label_of_mem_blockD D σ path hy
        refine ⟨rfl, noMeas_cnotBlock (hmZ y hy), fun h => ⟨?_, ?_⟩, fun h => ?_⟩
        · simp [h, hl]
        · have hy' := hmZ y hy
          rw [show y.1.val.2.1 = true from h] at hy'
          refine ⟨_, _, (safe_facts hs hσ).2.2.1, (flagged_cnotBlock hy').trans ?_⟩
          simp [cnotTo, (safe_facts hs hσ).2.2.1]
        · simp [show y.1.val.2.1 = false from h]) s'
    have hZm : Z.map (fun z => (z.1.val.2.1, z.2)) = blockOps σ path (.cnot a b hab) :=
      map_flag_blockD D σ path (l, .cnot a b hab) hx
    rw [hZm] at hfl
    set t1 := STower.frun (conv D σ path).basis (conv D σ path).had (conv D σ path).ph 0 Z s'
    have hv1 : t1.1.v = fFl (D.basis l) false (blockOps σ path (.cnot a b hab)) s'.1.v :=
      congrArg (fun s => s.1.v) hfl
    have hv2 : t1.2.v = fFl (!D.basis l) true (blockOps σ path (.cnot a b hab)) s'.2.v :=
      congrArg (fun s => s.2.v) hfl
    -- additivity: the frame of the block is the fault-free frame plus the frame of the faults
    have hlin : t' = t1 + t0 := by
      have := frun_add (conv D σ path).basis (conv D σ path).had (conv D σ path).ph 0 F' Z s' 0
      rw [zero_add, pst_add_zero] at this
      refine this.trans (congrArg (t1 + ·) ?_)
      exact frun_flags_irrel _ _ _ _ _ _ _ (fun y hy q => notWait_cnotBlock hs hσ (hmZ y hy) q) _
    -- the frame of the faults vanishes off the sites of `a` and `b`
    have hoff : ∀ q, o (σ q) = some q → q ≠ a → q ≠ b →
        t0.1.v (σ q) = false ∧ t0.2.v (σ q) = false := by
      intro q hq hqa hqb
      refine bfr_v_notMem D σ path F' hx fun y hy hmem => ?_
      rcases supp_cnotBlock (hmZ y hy) hmem with h | h | h
      · exact hqa ((occ_eq_iff hq ha).mp h)
      · exact hqb ((occ_eq_iff hq hb).mp h)
      · exact hav q h
    have hgen : ∀ (β ba : Bool) (u' : P → Bool) (u : D.Q → Bool) (c0 : P → Bool),
        RelV σ o u' u →
        (∀ q, o (σ q) = some q → q ≠ a → q ≠ b → c0 (σ q) = false) →
        RelV σ o (fFl β ba (blockOps σ path (.cnot a b hab)) u' + c0)
          (fun z => fv β (.cnot a b hab) u z + (if z = a then c0 (σ a) else false) +
            (if z = b then c0 (σ b) else false)) := by
      intro β ba u' u c0 hu hc0 q hq
      rw [Pi.add_apply, fFl_cnotBlock hs hab hσ _ _ _ (hav q)]
      have e := (hu.fv_cnot ha hb hab hσ β) q hq
      rw [e]
      by_cases hqa : q = a
      · subst hqa
        simp [hab]
      · by_cases hqb : q = b
        · subst hqb
          simp [hqa]
        · simp [hqa, hqb, hc0 q hq hqa hqb]
    have hg : blkG D σ path F' (l, .cnot a b hab) hx =
        (((t0.1.v (σ a), t0.1.v (σ b)), false), ((t0.2.v (σ a), t0.2.v (σ b)), false)) := rfl
    refine ⟨?_, ?_, hrecD _⟩
    · rw [hlin, hD, pstep, hg]
      simp only [step_cnot_fault]
      rw [show (t1 + t0).1.v = t1.1.v + t0.1.v from rfl, hv1]
      exact hgen (D.basis l) false s'.1.v s.1.v t0.1.v h1 fun q hq hqa hqb =>
        (hoff q hq hqa hqb).1
    · rw [hlin, hD, pstep, hg]
      simp only [step_cnot_fault]
      rw [show (t1 + t0).2.v = t1.2.v + t0.2.v from rfl, hv2]
      exact hgen (!D.basis l) true s'.2.v s.2.v t0.2.v h2 fun q hq hqa hqb =>
        (hoff q hq hqa hqb).2

theorem exists_entry (l : D.L) : ∃ x ∈ D.prog, x.1 = l := List.mem_map.mp (D.complete l)

/-- The location of the program with the label `l`. -/
noncomputable def entry (l : D.L) : D.L × Op D.Q := Classical.choose (exists_entry D l)

theorem entry_mem (l : D.L) : entry D l ∈ D.prog := (Classical.choose_spec (exists_entry D l)).1

theorem entry_fst (l : D.L) : (entry D l).1 = l := (Classical.choose_spec (exists_entry D l)).2

theorem entry_eq {x : D.L × Op D.Q} (hx : x ∈ D.prog) : entry D x.1 = x :=
  List.inj_on_of_nodup_map D.nodup (entry_mem D x.1) hx (entry_fst D x.1)

/-- **The faults of `D` produced by the faults `F'` of the converted circuit**: the fault of a
location is the explicit fault `blkG` of its block. -/
noncomputable def convG (F' : (conv D σ path).L → Fault) (l : D.L) : Fault :=
  blkG D σ path F' (entry D l) (entry_mem D l)

theorem blkG_eq (F' : (conv D σ path).L → Fault) :
    ∀ {x y : D.L × Op D.Q} (_ : x = y) (hx : x ∈ D.prog) (hy : y ∈ D.prog),
      blkG D σ path F' x hx = blkG D σ path F' y hy
  | _, _, rfl, _, _ => rfl

theorem convG_of_mem (F' : (conv D σ path).L → Fault) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    convG D σ path F' x.1 = blkG D σ path F' x hx :=
  blkG_eq D σ path F' (entry_eq D hx) _ _

omit [Fintype P] in
theorem entry_block {l : D.L} {z : Lab D σ path × Op P}
    (hz : z ∈ blockD D σ path (entry D l) (entry_mem D l)) : z.1.val.1 = l :=
  (label_of_mem_blockD D σ path hz).trans (entry_fst D l)

/-- **The fault of a location reads only the faults of its block**: of the converted locations
with parent `l`. -/
theorem convG_congr {F₁ F₂ : (conv D σ path).L → Fault} {l : D.L}
    (h : ∀ y : (conv D σ path).L, y.val.1 = l → F₁ y = F₂ y) :
    convG D σ path F₁ l = convG D σ path F₂ l :=
  blkG_congr D σ path _ fun z hz => h z.1 (entry_block D σ path hz)

/-- **A location without faults in its block has no fault.** -/
theorem convG_eq_zero {F' : (conv D σ path).L → Fault} {l : D.L}
    (h : ∀ y : (conv D σ path).L, y.val.1 = l → F' y = 0) : convG D σ path F' l = 0 :=
  (convG_congr D σ path (F₂ := 0) h).trans (blkG_zero D σ path _)

/-- **The Pauli frame of the converted circuit, moved to the sites, with explicit faults**: the
faults of the converted program of `R` act as the faults `convG` of `R`. -/
theorem frame_progOfC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (o : P → Option D.Q),
      OccOK σ o R →
      ∀ (s' : PSt P (conv D σ path).L × PSt P (conv D σ path).L)
        (s : PSt D.Q D.L × PSt D.Q D.L), RelV σ o s'.1.v s.1.v → RelV σ o s'.2.v s.2.v →
      RecRel D s' (mainLab D σ path) s →
        RelV σ (finalOcc σ o R) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s').1.v
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s).1.v ∧
        RelV σ (finalOcc σ o R) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s').2.v
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s).2.v ∧
        RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s') (mainLab D σ path)
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s)
  | [], _, _, _, s', s, h1, h2, hr => ⟨h1, h2, hr⟩
  | x :: R, hR, o, hok, s', s, h1, h2, hr => by
    obtain ⟨hok1, hok2⟩ := hok
    have hx := hR x List.mem_cons_self
    obtain ⟨e1, e2, e3⟩ := frame_blockC D σ path F' hs hx hok1 s' s h1 h2 hr
    rw [← convG_of_mem D σ path F' hx] at e1 e2 e3
    obtain ⟨f1, f2, f3⟩ := frame_progOfC F' hs R
      (fun y hy => hR y (List.mem_cons_of_mem _ hy)) (nextOcc σ o x.2) hok2 _ _ e1 e2 e3
    rw [progOf_cons]
    erw [STower.frun_append]
    exact ⟨f1, f2, f3⟩

/-- **The frame records of the converted circuit** are those of `D` with the explicit faults
`convG`. -/
theorem frec_convC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path)
    (o₀ : P → Option D.Q) (hocc : OccOK σ o₀ D.prog) (l : D.L) :
    STower.Circuit.frec (conv D σ path) F' (mainLab D σ path l) =
      STower.Circuit.frec D (convG D σ path F') l := by
  obtain ⟨-, -, h3⟩ := frame_progOfC D σ path F' hs D.prog (fun _ h => h) o₀ hocc
    0 0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)
  have hb : (conv D σ path).basis (mainLab D σ path l) = D.basis l := by simp [mainLab]
  obtain ⟨r1, r2⟩ := h3 l
  change (if (conv D σ path).basis (mainLab D σ path l) then _ else _) =
    (if D.basis l then _ else _)
  rw [hb]
  split_ifs
  · exact r2
  · exact r1

/-- **The frame records of the converted circuit** are those of `D` with faults `G` confined to
the locations whose blocks have faults. -/
theorem exists_frec_conv (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path)
    (o₀ : P → Option D.Q) (hocc : OccOK σ o₀ D.prog) :
    ∃ G : D.L → Fault, (∀ l, G l ≠ 0 → ∃ y : (conv D σ path).L, y.val.1 = l ∧ F' y ≠ 0) ∧
      ∀ l, STower.Circuit.frec (conv D σ path) F' (mainLab D σ path l) =
        STower.Circuit.frec D G l := by
  refine ⟨convG D σ path F', fun l hl => ?_, frec_convC D σ path F' hs o₀ hocc⟩
  by_contra h
  push Not at h
  exact hl (convG_eq_zero D σ path h)

end FrameGlobal

/-! ### The refinement -/

section Refine

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

omit [Fintype P] in
theorem chiR_extA (a : D.L → Bool) (r : Lab D σ path → Bool) :
    chiR (extA D σ path a) r = chiR a (fun l => r (mainLab D σ path l)) := by
  unfold chiR
  symm
  refine Fintype.prod_of_injective (mainLab D σ path) (mainLab_injective D σ path) _ _
    (fun y hy => ?_) (fun l => ?_)
  · have : y.val.2.1 = false := by
      by_contra h
      exact hy ⟨_, (flag_lab D σ path y (by simpa using h)).symm⟩
    simp [extA, this]
  · simp [extA, mainLab]

omit [Fintype P] [DecidableEq P] in
theorem pushV_eq_zero_iff {o : P → Option D.Q} {u : D.Q → Bool}
    (hS : ∀ q, o (σ q) ≠ some q → u q = false) : pushV o u = 0 ↔ u = 0 := by
  refine ⟨fun h => funext fun q => ?_, fun h => h ▸ pushV_zero o⟩
  by_cases hq : o (σ q) = some q
  · rw [← pushV_of hq u, h]; rfl
  · exact hS q hq

/-- **The converted circuit has the ideal characters of `D`** at the flagged locations. -/
theorem fhat_recDist_conv (hs : SafeWalks σ path) (o₀ : P → Option D.Q) (hWF : WF σ o₀)
    (hocc : OccOK σ o₀ D.prog) (a : D.L → Bool) :
    fhat (STower.Circuit.recDist (conv D σ path) 0) (extA D σ path a) =
      fhat (STower.Circuit.recDist D 0) a := by
  refine Complex.ofReal_injective ?_
  rw [STower.Circuit.fourier_recDist, STower.Circuit.fourier_recDist]
  obtain ⟨h1, h2⟩ := sback_progOf D σ path a hs D.prog (fun _ h => h) o₀ hWF hocc
    (some (0, 0, 0)) (fun w hw => by
      cases hw
      exact fun _ _ => ⟨rfl, rfl⟩)
  have h0 : (some ((0, 0, 0) : PV D.Q)).map (pushW (finalOcc σ o₀ D.prog)) =
      some ((0, 0, 0) : PV P) := by
    simp only [Option.map_some, pushW, pushV_zero]
  rw [h0] at h1
  have e : STower.Circuit.heis (conv D σ path) 0 (extA D σ path a) =
      (STower.Circuit.heis D 0 a).map (pushW o₀) := h1
  rw [e]
  erw [STower.Circuit.pmatO_apply_zero (conv D σ path)]
  rw [STower.Circuit.pmatO_apply_zero]
  rcases hW : STower.Circuit.heis D 0 a with _ | ⟨k, u, v⟩
  · rfl
  · have hS := h2 _ hW
    simp only [Option.map_some, pushW]
    simp only [pushV_eq_zero_iff D σ fun q hq => (hS q hq).1]

/-- **The Born rule of the converted circuit**: with the faults `F'`, it is the Born rule of `D`
with faults `G` confined to the locations whose blocks have faults. -/
theorem bornLaw_conv [DecidableEq Out] (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) (F' : (conv D σ path).L → Fault) :
    ∃ G : D.L → Fault, (∀ l, G l ≠ 0 → ∃ y : (conv D σ path).L, y.val.1 = l ∧ F' y ≠ 0) ∧
      STower.Circuit.bornLaw (conv D σ path) F' = STower.Circuit.bornLaw D G := by
  classical
  obtain ⟨G, hG, hfr⟩ := exists_frec_conv D σ path F' hs o₀ hocc
  refine ⟨G, hG, ?_⟩
  set g : (Lab D σ path → Bool) → D.L → Bool := fun r' l => r' (mainLab D σ path l)
  set f : (Lab D σ path → Bool) → ℝ := STower.Circuit.recDist (conv D σ path) F'
  let μ : (D.L → Bool) → ℝ := fun r => ∑ r' with g r' = r, f r'
  have hμ : μ = STower.Circuit.recDist D G := by
    refine eq_of_fhat_eq fun a => ?_
    have hfr' : g (STower.Circuit.frec (conv D σ path) F') = STower.Circuit.frec D G :=
      funext hfr
    calc fhat μ a = ∑ r', f r' * chiR a (g r') := by
          unfold fhat
          simp only [μ, Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ g fun r' => f r' * chiR a (g r')]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' hr' => ?_
          rw [(Finset.mem_filter.mp hr').2]
      _ = fhat f (extA D σ path a) := by
          unfold fhat
          simp only [chiR_extA, g]
      _ = chiR a (STower.Circuit.frec D G) * fhat (STower.Circuit.recDist D 0) a := by
          simp only [f]
          rw [STower.Circuit.recDist_shift (conv D σ path) F', fhat_shift, chiR_extA,
            fhat_recDist_conv D σ path hs o₀ hWF hocc]
          exact congrArg (fun r => chiR a r * _) hfr'
      _ = fhat (STower.Circuit.recDist D G) a := by
          rw [STower.Circuit.recDist_shift D G, fhat_shift]
  funext x
  rw [STower.Circuit.bornLaw_eq, STower.Circuit.bornLaw_eq, ← hμ]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [μ]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun r' hr' => ?_
    have : (conv D σ path).readout r' = x := by
      change D.readout (g r') = x
      rw [(Finset.mem_filter.mp hr').2, hx]
    exact ite_eq_left this
  · refine Finset.sum_eq_zero fun r' hr' => ?_
    have : (conv D σ path).readout r' ≠ x := by
      change D.readout (g r') ≠ x
      rw [(Finset.mem_filter.mp hr').2]
      exact hx
    simp [this]

variable [Fintype Out] [DecidableEq Out]

/-- **The conversion as a location refinement** (Gottesman, Section 15.2.1): every location of
the converted circuit is attributed to the location of `D` whose block it belongs to, and a fault
in a block acts as a fault of its location. Hypotheses: the walks are safe and every location of
`D` other than a preparation acts on the occupants of its sites (`OccOK`, from the occupancy
`o₀`). -/
noncomputable def refinement (hs : SafeWalks σ path) (o₀ : P → Option D.Q) (hWF : WF σ o₀)
    (hocc : OccOK σ o₀ D.prog) : LocationRefinement (snoisy (conv D σ path)) (snoisy D) where
  parent y := y.val.1
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := bornLaw_conv D σ path hs o₀ hWF hocc F.val
    refine ⟨⟨G, fun l hl => ?_⟩, h.symm⟩
    by_contra hne
    obtain ⟨y, hy, hFy⟩ := hG l hne
    by_cases hΦ : y ∈ Φ
    · exact hl (Finset.mem_image.mpr ⟨y, hΦ, hy⟩)
    · exact hFy (F.property y hΦ)

/-- **The conversion keeps the ideal outcome distribution.** -/
theorem snoisy_conv_ideal (hs : SafeWalks σ path) (o₀ : P → Option D.Q) (hWF : WF σ o₀)
    (hocc : OccOK σ o₀ D.prog) : (snoisy (conv D σ path)).ideal = (snoisy D).ideal := by
  obtain ⟨r', hr'⟩ := (refinement D σ path hs o₀ hWF hocc).sim (Φ := ∅) ⟨0, fun _ _ => rfl⟩
  rw [← (snoisy (conv D σ path)).out_empty ⟨0, fun _ _ => rfl⟩]
  exact hr'.symm.trans ((snoisy D).out_eq_ideal r' (Finset.image_empty _))

/-- The locations attributed to a location of `D` are those of its block. -/
theorem card_fiber_refinement_le (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) {A : ℕ}
    (hA : ∀ x ∈ D.prog, (blockOps σ path x.2).length ≤ A) (l : D.L) :
    #((refinement D σ path hs o₀ hWF hocc).fiber l) ≤ A := by
  classical
  obtain ⟨⟨l', op⟩, hmem, hl'⟩ := List.mem_map.mp (D.complete l)
  simp only at hl'
  subst hl'
  let T := ((labB (blockOps σ path op) 0).map Prod.fst).toFinset
  refine (Finset.card_le_card_of_injOn (fun y : (conv D σ path).L => y.val.2) (t := T)
    (fun y hy => ?_) (fun y hy y' hy' he => ?_)).trans ?_
  · have hpar : y.val.1 = l' := LocationRefinement.mem_fiber.mp (Finset.mem_coe.mp hy)
    obtain ⟨z, hz, hze⟩ := List.mem_map.mp (List.mem_toFinset.mp y.property)
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
    obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hzx
    have hxl : x.1 = l' := by rw [← hpar, ← hze, ← hwz]
    have hxi : x = (l', op) := List.inj_on_of_nodup_map D.nodup hx hmem hxl
    subst hxi
    rw [Finset.mem_coe, List.mem_toFinset]
    refine List.mem_map.mpr ⟨w, hw, ?_⟩
    change w.1 = y.val.2
    rw [← hze, ← hwz]
  · have hpar : y.val.1 = l' := LocationRefinement.mem_fiber.mp (Finset.mem_coe.mp hy)
    have hpar' : y'.val.1 = l' := LocationRefinement.mem_fiber.mp (Finset.mem_coe.mp hy')
    exact Subtype.ext (Prod.ext (hpar.trans hpar'.symm) he)
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.length_map (f := Prod.snd), map_snd_labB, List.length_map]
    exact hA _ hmem

end Refine

/-! ### Preparations before use -/

section Prep

variable {Q L : Type}

/-- The qubits prepared by a program. -/
def prepsOf (A : List (L × Op Q)) : Set Q :=
  {q | ∃ x ∈ A, x.2 = .prep q}

theorem prepFirstH_append {had : L → Bool} {S : Set Q} {A B : List (L × Op Q)}
    (hA : PrepFirstH had S A) (hB : PrepFirstH had (S ∪ prepsOf A) B) :
    PrepFirstH had S (A ++ B) := by
  induction A generalizing S with
  | nil => exact hB.mono fun q hq => by simpa [prepsOf] using hq
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    have hsub : ∀ S' : Set Q, S ⊆ S' → (∀ q, op = .prep q → q ∈ S') →
        S ∪ prepsOf ((l, op) :: A) ⊆ S' ∪ prepsOf A := by
      intro S' h1 h2 q hq
      rcases hq with hq | ⟨y, hy, hyq⟩
      · exact Or.inl (h1 hq)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl (h2 q hyq)
        · exact Or.inr ⟨y, hy, hyq⟩
    cases op with
    | prep q => exact ih hA (hB.mono (hsub _ (Set.subset_insert _ _) fun q' h => by
        cases h; exact Set.mem_insert _ _))
    | cnot a b h => exact ⟨hA.1, hA.2.1, ih hA.2.2 (hB.mono (hsub _ subset_rfl fun _ h => by
        cases h))⟩
    | meas q => exact ⟨hA.1, ih hA.2 (hB.mono (hsub _ subset_rfl fun _ h => by cases h))⟩
    | wait q => exact ⟨hA.1, ih hA.2 (hB.mono (hsub _ subset_rfl fun _ h => by cases h))⟩

/-- A program whose qubits are all prepared acts on prepared qubits. -/
theorem prepFirstH_of_supp {had : L → Bool} {S : Set Q} :
    ∀ {B : List (L × Op Q)}, (∀ y ∈ B, ∀ z ∈ y.2.supp, z ∈ S) → PrepFirstH had S B
  | [], _ => trivial
  | ⟨l, op⟩ :: B, h => by
    have hB : PrepFirstH had S B := prepFirstH_of_supp fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 := h _ List.mem_cons_self
    cases op with
    | prep q => exact hB.mono (Set.subset_insert _ _)
    | cnot a b _ => exact ⟨h0 a (by simp [Op.supp]), h0 b (by simp [Op.supp]), hB⟩
    | meas q => exact ⟨h0 q (by simp [Op.supp]), hB⟩
    | wait q => exact ⟨fun _ => h0 q (by simp [Op.supp]), hB⟩

theorem prepFirstH_preps {had : L → Bool} (f : Q → L) :
    ∀ (ws : List Q) {S : Set Q}, PrepFirstH had S (ws.map fun p => (f p, Op.prep p))
  | [], _ => trivial
  | _ :: ws, _ => prepFirstH_preps f ws

theorem prepFirstH_map {Λ Λ' : Type} {had : Λ → Bool} {had' : Λ' → Bool} (f : Λ → Λ') :
    ∀ {S : Set Q} {Z : List (Λ × Op Q)}, (∀ z ∈ Z, had z.1 = had' (f z.1)) →
      PrepFirstH had' S (Z.map fun z => (f z.1, z.2)) → PrepFirstH had S Z
  | _, [], _, _ => trivial
  | _, ⟨l, op⟩ :: Z, hZ, h => by
    have hZ' := fun z hz => hZ z (List.mem_cons_of_mem _ hz)
    have h0 := hZ _ List.mem_cons_self
    cases op with
    | prep q => exact (prepFirstH_map f (S := insert q _) hZ' h : PrepFirstH had _ Z)
    | cnot a b _ => exact ⟨h.1, h.2.1, prepFirstH_map f hZ' h.2.2⟩
    | meas q => exact ⟨h.1, prepFirstH_map f hZ' h.2⟩
    | wait q => exact ⟨fun hh => h.1 (h0 ▸ hh), prepFirstH_map f hZ' h.2⟩

/-- **Acting on prepared qubits** (`CSSTower.PrepFirstS`) implies it for the gates too. -/
theorem prepFirstH_of_prepFirstS {had : L → Bool} :
    ∀ {S : Set Q} {R : List (L × Op Q)}, PrepFirstS S R → PrepFirstH had S R
  | _, [], _ => trivial
  | _, ⟨l, op⟩ :: R, h => by
    cases op with
    | prep q => exact prepFirstH_of_prepFirstS (R := R) h
    | cnot a b _ => exact ⟨h.1, h.2.1, prepFirstH_of_prepFirstS h.2.2⟩
    | meas q => exact ⟨h.1, prepFirstH_of_prepFirstS h.2⟩
    | wait q => exact ⟨fun _ => h.1, prepFirstH_of_prepFirstS h.2⟩

end Prep

section PrepConv

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

theorem gates_conv (y : (conv D σ path).L) :
    (conv D σ path).gates y = (y.val.2.1 && D.gates y.val.1) := by
  simp only [STower.Circuit.gates]
  cases y.val.2.1 <;> simp

/-- **The converted circuit acts on prepared sites**, Hadamard and phase gates included, if `D`
acts on prepared qubits. -/
theorem prepFirstH_progOf (hs : SafeWalks σ path) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (S : Set D.Q) (S' : Set P),
      (∀ q ∈ S, σ q ∈ S') →
      PrepFirstH D.gates S R → PrepFirstH (conv D σ path).gates S' (progOf D σ path R hR)
  | [], _, _, _, _, _ => trivial
  | ⟨l, op⟩ :: R, hR, S, S', hSS, hP => by
    rw [progOf_cons]
    have hx := hR _ List.mem_cons_self
    refine prepFirstH_append ?_ ?_
    · refine prepFirstH_map (Λ' := Bool) (had' := fun b => b && D.gates l)
        (fun y : Lab D σ path => y.val.2.1) (fun z hz => ?_) ?_
      · rw [gates_conv, label_of_mem_blockD D σ path hz]
      · rw [map_flag_blockD]
        cases op with
        | prep q => exact trivial
        | meas q => exact ⟨hSS q hP.1, trivial⟩
        | wait q =>
          refine ⟨fun h => hSS q (hP.1 ?_), trivial⟩
          simpa using h
        | cnot a b hab =>
          simp only [blockOps, List.append_assoc]
          refine prepFirstH_append (prepFirstH_preps (fun _ => false) _)
            (prepFirstH_of_supp fun y hy z hz => ?_)
          have hy' : y ∈ blockOps σ path (.cnot a b hab) := by
            simp only [blockOps, List.append_assoc]
            exact List.mem_append_right _ hy
          rcases supp_cnotBlock hy' hz with rfl | rfl | h
          · exact Or.inl (hSS a hP.1)
          · exact Or.inl (hSS b hP.2.1)
          · exact Or.inr ⟨(false, .prep z), by simpa using h, rfl⟩
    · have hR' : ∀ y ∈ R, y ∈ D.prog := fun y hy => hR y (List.mem_cons_of_mem _ hy)
      cases op with
      | prep q =>
        refine prepFirstH_progOf hs R hR' _ _ (fun q' hq' => ?_) hP
        rcases hq' with rfl | hq'
        · refine Or.inr ⟨(mainLab D σ path l, .prep (σ q')), ?_, rfl⟩
          rw [blockD_single D σ path (fun _ _ _ h => by cases h) hx]
          exact List.mem_singleton_self _
        · exact Or.inl (hSS q' hq')
      | cnot a b hab =>
        exact prepFirstH_progOf hs R hR' _ _ (fun q hq => Or.inl (hSS q hq)) hP.2.2
      | meas q =>
        exact prepFirstH_progOf hs R hR' _ _ (fun q hq => Or.inl (hSS q hq)) hP.2
      | wait q =>
        exact prepFirstH_progOf hs R hR' _ _ (fun q hq => Or.inl (hSS q hq)) hP.2

theorem prepFirstH_conv (hs : SafeWalks σ path) (hD : PrepFirstH D.gates ∅ D.prog) :
    PrepFirstH (conv D σ path).gates ∅ (conv D σ path).prog :=
  prepFirstH_progOf D σ path hs D.prog (fun _ h => h) ∅ ∅ (fun _ h => h.elim) hD

end PrepConv

/-! ### Reused sites: a criterion for `OccOK` -/

section Owners

variable {Q P L Ω : Type}

/-- **Sites shared only across owners**: two qubits on one site both have owners, and these are
distinct (a qubit without owner has a site of its own). -/
def SlotOK (σ : Q → P) (own : Q → Option Ω) : Prop :=
  ∀ z z', z ≠ z' → σ z = σ z' → ∃ ω ω', own z = some ω ∧ own z' = some ω' ∧ ω ≠ ω'

/-- **The owned qubits act in runs**: scanning the labels (tagged by `tag`) and the qubits of a
program, every qubit is unowned or owned by the tag of its location, and a tag seen before is
not resumed after another one. -/
def OwnOK (own : Q → Option Ω) (tag : L → Ω) : Set Ω → Option Ω → List (L × List Q) → Prop
  | _, _, [] => True
  | seen, cur, y :: R => (∀ z ∈ y.2, own z = none ∨ own z = some (tag y.1)) ∧
      (cur ≠ some (tag y.1) → tag y.1 ∉ seen) ∧
      OwnOK own tag (insert (tag y.1) seen) (some (tag y.1)) R

theorem ownOK_seg {own : Q → Option Ω} {tag : L → Ω} {ω : Ω} {rest : List (L × List Q)} :
    ∀ (Y : List (L × List Q)) (seen : Set Ω) (cur : Option Ω),
      (∀ y ∈ Y, tag y.1 = ω ∧ ∀ z ∈ y.2, own z = none ∨ own z = some ω) →
      (cur ≠ some ω → ω ∉ seen) →
      OwnOK own tag seen cur rest → OwnOK own tag (insert ω seen) (some ω) rest →
      OwnOK own tag seen cur (Y ++ rest)
  | [], _, _, _, _, h, _ => h
  | y :: Y, seen, cur, hY, hω, _, h' => by
    obtain ⟨h1, h2⟩ := hY y List.mem_cons_self
    refine ⟨fun z hz => h1 ▸ h2 z hz, fun h => h1 ▸ hω (h1 ▸ h), ?_⟩
    rw [h1]
    refine ownOK_seg Y _ _ (fun y' hy' => hY y' (List.mem_cons_of_mem _ hy'))
      (fun h => absurd rfl h) h' ?_
    rwa [Set.insert_eq_of_mem (Set.mem_insert ω seen)]

/-- **Runs from segments**: a program made of segments with distinct tags, each acting on
unowned qubits and on qubits owned by its tag, has its owned qubits acting in runs. -/
theorem ownOK_flatMap {own : Q → Option Ω} {tag : L → Ω} :
    ∀ (segs : List (Ω × List (L × List Q))), (segs.map Prod.fst).Nodup →
      (∀ sg ∈ segs, ∀ y ∈ sg.2, tag y.1 = sg.1 ∧ ∀ z ∈ y.2, own z = none ∨ own z = some sg.1) →
      ∀ (seen : Set Ω) (cur : Option Ω), (∀ sg ∈ segs, sg.1 ∉ seen) →
      OwnOK own tag seen cur (segs.flatMap Prod.snd)
  | [], _, _, _, _, _ => trivial
  | sg :: segs, hnd, hseg, seen, cur, hseen => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hseg' := fun sg' hsg' => hseg sg' (List.mem_cons_of_mem _ hsg')
    rw [List.flatMap_cons]
    refine ownOK_seg sg.2 seen cur (hseg sg List.mem_cons_self)
      (fun _ => hseen sg List.mem_cons_self)
      (ownOK_flatMap segs hnd.2 hseg' seen cur fun sg' hsg' =>
        hseen sg' (List.mem_cons_of_mem _ hsg'))
      (ownOK_flatMap segs hnd.2 hseg' _ _ fun sg' hsg' h => ?_)
    rcases Set.mem_insert_iff.mp h with h | h
    · exact hnd.1 (h ▸ List.mem_map_of_mem hsg')
    · exact hseen sg' (List.mem_cons_of_mem _ hsg') h

variable [DecidableEq P]

/-- **The criterion for `OccOK`**: if the sites are shared only across owners (`SlotOK`), the
owned qubits act in runs (`OwnOK`) and the program acts on prepared qubits, then every location
acts on the occupants of its sites. -/
theorem occOK_of_own {σ : Q → P} {own : Q → Option Ω} {tag : L → Ω} (hslot : SlotOK σ own) :
    ∀ (R : List (L × Op Q)) (o : P → Option Q) (S : Set Q) (seen : Set Ω) (cur : Option Ω),
      PrepFirstS S R → OwnOK own tag seen cur (R.map fun x => (x.1, x.2.supp)) →
      (∀ z ∈ S, own z = none → o (σ z) = some z) →
      (∀ z ∈ S, ∀ ω, own z = some ω → ω ∈ seen ∧ (cur = some ω → o (σ z) = some z)) →
      OccOK σ o R
  | [], _, _, _, _, _, _, _, _ => trivial
  | ⟨l, op⟩ :: R, o, S, seen, cur, hP, hO, h1, h2 => by
    obtain ⟨hsupp, hcur, hO'⟩ := hO
    set τ := tag l
    have key : ∀ z ∈ S, z ∈ op.supp → o (σ z) = some z := by
      intro z hz hzs
      rcases hsupp z hzs with hn | hs
      · exact h1 z hz hn
      · obtain ⟨hseen, hc⟩ := h2 z hz τ hs
        by_cases e : cur = some τ
        · exact hc e
        · exact absurd hseen (hcur e)
    have hstay : ∀ z ∈ S, ∀ ω, own z = some ω → (some τ = some ω → o (σ z) = some z) := by
      intro z hz ω hω e
      obtain ⟨hseen, hc⟩ := h2 z hz ω hω
      have e' : ω = τ := (Option.some_injective _ e).symm
      subst e'
      by_cases e2 : cur = some τ
      · exact hc e2
      · exact absurd hseen (hcur e2)
    have gen : ∀ S' : Set Q, PrepFirstS S' R → (∀ z ∈ S', z ∈ S ∨ op = .prep z) →
        (∀ z ∈ S', own z = none → nextOcc σ o op (σ z) = some z) →
        (∀ z ∈ S', ∀ ω, own z = some ω →
          ω ∈ insert τ seen ∧ (some τ = some ω → nextOcc σ o op (σ z) = some z)) →
        OccOK σ (nextOcc σ o op) R := fun S' hP' _ g1 g2 =>
      occOK_of_own hslot R _ S' _ _ hP' hO' g1 g2
    cases op with
    | prep q =>
      refine ⟨trivial, gen (insert q S) hP (fun z hz => ?_) (fun z hz hn => ?_)
        (fun z hz ω hω => ?_)⟩
      · rcases hz with rfl | hz
        · exact Or.inr rfl
        · exact Or.inl hz
      · simp only [nextOcc]
        by_cases e : z = q
        · subst e; simp
        · rcases hz with rfl | hz
          · exact absurd rfl e
          · have hne : σ z ≠ σ q := fun h => by
              obtain ⟨ω, -, hω, -, -⟩ := hslot z q e h
              rw [hn] at hω
              cases hω
            rw [Function.update_of_ne hne]
            exact h1 z hz hn
      · simp only [nextOcc]
        have hq := hsupp q (by simp [Op.supp])
        by_cases e : z = q
        · subst e
          refine ⟨?_, fun _ => by simp⟩
          rcases hq with hq | hq
          · rw [hq] at hω; exact absurd hω (by simp)
          · rw [hq] at hω
            exact (Option.some_injective _ hω) ▸ Set.mem_insert _ _
        · rcases hz with rfl | hz
          · exact absurd rfl e
          · refine ⟨Set.mem_insert_of_mem _ (h2 z hz ω hω).1, fun eτ => ?_⟩
            have hne : σ z ≠ σ q := fun h => by
              obtain ⟨ω₁, ω₂, hω₁, hω₂, hne⟩ := hslot z q e h
              have e1 : ω₁ = τ := by
                rw [hω] at hω₁
                exact (Option.some_injective _ hω₁).symm.trans (Option.some_injective _ eτ).symm
              rcases hq with hq | hq
              · rw [hq] at hω₂; cases hω₂
              · rw [hq] at hω₂
                exact hne (e1.trans (Option.some_injective _ hω₂))
            rw [Function.update_of_ne hne]
            exact hstay z hz ω hω eτ
    | cnot a b hab =>
      refine ⟨⟨key a hP.1 (by simp [Op.supp]), key b hP.2.1 (by simp [Op.supp])⟩,
        gen S hP.2.2 (fun z hz => Or.inl hz) (fun z hz hn => h1 z hz hn)
        (fun z hz ω hω => ⟨Set.mem_insert_of_mem _ (h2 z hz ω hω).1, hstay z hz ω hω⟩)⟩
    | meas q =>
      refine ⟨key q hP.1 (by simp [Op.supp]),
        gen S hP.2 (fun z hz => Or.inl hz) (fun z hz hn => h1 z hz hn)
        (fun z hz ω hω => ⟨Set.mem_insert_of_mem _ (h2 z hz ω hω).1, hstay z hz ω hω⟩)⟩
    | wait q =>
      refine ⟨key q hP.1 (by simp [Op.supp]),
        gen S hP.2 (fun z hz => Or.inl hz) (fun z hz hn => h1 z hz hn)
        (fun z hz ω hω => ⟨Set.mem_insert_of_mem _ (h2 z hz ω hω).1, hstay z hz ω hω⟩)⟩

/-- The criterion from the empty occupancy, for a program acting on prepared qubits. -/
theorem occOK_none {σ : Q → P} {own : Q → Option Ω} {tag : L → Ω} (hslot : SlotOK σ own)
    {R : List (L × Op Q)} (hP : PrepFirstS ∅ R)
    (hO : OwnOK own tag ∅ none (R.map fun x => (x.1, x.2.supp))) : OccOK σ (fun _ => none) R :=
  occOK_of_own hslot R _ ∅ ∅ none hP hO (fun _ h => h.elim) fun _ h => h.elim

omit [DecidableEq P] in
theorem wf_none (σ : Q → P) : WF σ (fun _ => none) := fun _ _ h => by cases h

/-- Turning waits into preparations keeps the labels and the qubits of the locations. -/
theorem map_supp_fixP {Q : Type} [DecidableEq Q] :
    ∀ (T : Finset Q) (R : List (L × Op Q)),
      (fixP T R).map (fun x => (x.1, x.2.supp)) = R.map fun x => (x.1, x.2.supp)
  | _, [] => rfl
  | T, ⟨l, op⟩ :: R => by
    cases op with
    | prep q => simp only [fixP, List.map_cons, map_supp_fixP]
    | cnot a b h => simp only [fixP, List.map_cons, map_supp_fixP]
    | meas q => simp only [fixP, List.map_cons, map_supp_fixP]
    | wait q =>
      simp only [fixP]
      split_ifs
      · rw [List.map_cons, List.map_cons, map_supp_fixP]
      · rw [List.map_cons, List.map_cons, map_supp_fixP]
        rfl

end Owners

end QLocal
