/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Walk
import FTQCLean.FT.Threshold.AGP.Grid.Track

/-!
# The schedule of the simulation of a scheduled CSS circuit

A CSS circuit `C` with a schedule `σ` (`CSSTower.Walk`) has a simulation `FT(C)` with the placed
gadgets of the `[[7, 1, 3]]` code (`AGP.Grid.ft`). The gadget of a location of the time step `t` at
the position `p` starts at the time step `T t`, where `T` is the period of the gadgets, in the cell
of the position `p` (`AGP.Grid.orig`). This file defines the schedule of `FT(C)`
(`AGP.Grid.lift`) and proves that its qubits follow it (`AGP.Grid.walk_ft`).

## Main definitions

* `AGP.Grid.mvS`, `AGP.Grid.mvQ`: a schedule and a state of a qubit moved in space and time.
* `AGP.Grid.orig`: the origin of the cell of a position.
* `AGP.Grid.lift`: the schedule of `FT(C)`.

## Main statements

* `AGP.Grid.walk_local`: the walk of the qubits of a gadget at its place in a circuit.
* `AGP.Grid.not_isLink_of_walk`: a measured qubit is not used again.
* `AGP.Grid.walk_ft`: **the qubits of the simulation follow its schedule.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Section 15.2.2.
-/

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost wend_cons wend_append walk_append)

/-! ### A gadget at its place -/

section Local

/-- A schedule moved by `T` time steps and by the displacement `p`. -/
def mvS (T : ℕ) (p : ℤ × ℤ) (σ : Sch) : Sch := (σ.1, T + σ.2.1, p + σ.2.2)

/-- A state of a qubit moved by `T` time steps and by the displacement `p`. -/
def mvQ (T : ℕ) (p : ℤ × ℤ) (x : QSt) : QSt :=
  x.map fun y => y.map fun z => (T + z.1, p + z.2)

@[simp]
theorem mvQ_live (T : ℕ) (p : ℤ × ℤ) (t : ℕ) (p' : ℤ × ℤ) :
    mvQ T p (live t p') = live (T + t) (p + p') := rfl

theorem getD_set (s : List QSt) {i : ℕ} (hi : i < s.length) (x : QSt) (j : ℕ) :
    (s.set i x).getD j none = if j = i then x else s.getD j none := by
  by_cases h : j = i
  · subst h
    simp [hi]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem lt_of_getD {s : List QSt} {i : ℕ} {x : Option (ℕ × ℤ × ℤ)}
    (h : s.getD i none = some x) : i < s.length := by
  by_contra hi
  rw [List.getD_eq_default _ _ (not_lt.mp hi)] at h
  exact absurd h (by simp)

variable {X : Type} [DecidableEq X] {ι : ℕ → X} {n T : ℕ} {p₀ : ℤ × ℤ}

/-- **One location of a gadget at its place.** -/
theorem lstep_spec (hι : Set.InjOn ι (Set.Iio n)) {e : Ent} {s₀ s₁ : List QSt}
    (hn : s₀.length = n) (h : lstep e s₀ = some s₁) {s : X → QSt}
    (hs : ∀ i < n, s (ι i) = mvQ T p₀ (s₀.getD i none)) :
    WPre (mvS T p₀ (esch e)) s (e.1.place ι) ∧ s₁.length = n ∧
      (∀ i < n, wpost (mvS T p₀ (esch e)) s (e.1.place ι) (ι i) = mvQ T p₀ (s₁.getD i none)) ∧
      ∀ x, (∀ i < n, x ≠ ι i) → wpost (mvS T p₀ (esch e)) s (e.1.place ι) x = s x := by
  subst hn
  obtain ⟨o, m, d, t, p⟩ := e
  -- the change of one qubit
  have one : ∀ (q : ℕ) (x : QSt), q < s₀.length →
      (∀ i < s₀.length, Function.update s (ι q) (mvQ T p₀ x) (ι i) =
        mvQ T p₀ ((s₀.set q x).getD i none)) ∧
      ∀ y, (∀ i < s₀.length, y ≠ ι i) → Function.update s (ι q) (mvQ T p₀ x) y = s y := by
    refine fun q x hq => ⟨fun i hi => ?_, fun y hy => Function.update_of_ne (hy q hq) _ _⟩
    rw [getD_set s₀ hq]
    by_cases hiq : i = q
    · rw [hiq, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h => hiq (hι hi hq h)), ite_eq_right hiq, hs i hi]
  cases o with
  | prep0 q | prepP q =>
    simp only [lstep] at h
    split_ifs at h with hc
    obtain ⟨hq, hx⟩ := hc
    obtain rfl := Option.some_inj.mp h
    obtain ⟨h1, h2⟩ := one q (live (t + 1) p) hq
    exact ⟨by rw [Op.place, WPre, hs q hq, hx]; rfl, by simp, h1, h2⟩
  | restG q | restM q =>
    simp only [lstep] at h
    split_ifs at h with hx
    have hq := lt_of_getD hx
    obtain rfl := Option.some_inj.mp h
    obtain ⟨h1, h2⟩ := one q (live (t + 1) (p + unit d)) hq
    have he : wpost (mvS T p₀ (d, t, p)) s (.wait (ι q)) =
        Function.update s (ι q) (mvQ T p₀ (live (t + 1) (p + unit d))) := by
      simp only [wpost, mvS, mvQ_live, add_assoc]
    refine ⟨by rw [Op.place, WPre, hs q hq, hx]; rfl, by simp, fun i hi => ?_, fun y hy => ?_⟩
    · exact (congrFun he _).trans (h1 i hi)
    · exact (congrFun he _).trans (h2 y hy)
  | measZ q | measX q =>
    simp only [lstep] at h
    split_ifs at h with hc
    obtain ⟨hd, hx⟩ := hc
    have hq := lt_of_getD hx
    obtain rfl := Option.some_inj.mp h
    obtain ⟨h1, h2⟩ := one q (some none) hq
    exact ⟨⟨hd, by rw [hs q hq, hx]; rfl⟩, by simp, h1, h2⟩
  | cnot c a =>
    simp only [lstep] at h
    split_ifs at h with hc
    obtain ⟨hd, hca, hx, hy⟩ := hc
    have hq := lt_of_getD hx
    have hq' := lt_of_getD hy
    obtain rfl := Option.some_inj.mp h
    have hne : ι c ≠ ι a := fun h => hca (hι hq hq' h)
    have hp : Op.place ι (.cnot c a) = .cnot (ι c) (ι a) hne := dite_eq_right hne
    have he : wpost (mvS T p₀ (d, t, p)) s (.cnot (ι c) (ι a) hne) =
        Function.update (Function.update s (ι c) (mvQ T p₀ (live (t + 1) p))) (ι a)
          (mvQ T p₀ (live (t + 1) (p + unit d))) := by
      simp only [wpost, mvS, mvQ_live, add_assoc]
    rw [hp]
    refine ⟨⟨hd, by rw [hs c hq, hx]; rfl, ?_⟩, by simp, fun i hi => ?_, fun y hy => ?_⟩
    · rw [hs a hq', hy]
      simp only [mvS, esch, mvQ_live, add_assoc]
    · refine (congrFun he _).trans ?_
      rw [getD_set _ (by simpa using hq'), getD_set _ hq]
      by_cases hia : i = a
      · rw [hia, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (fun h => hia (hι hi hq' h)), ite_eq_right hia,
          (one c _ hq).1 i hi, getD_set _ hq]
    · refine (congrFun he _).trans ?_
      rw [Function.update_of_ne (hy a hq'), Function.update_of_ne (hy c hq)]

/-- **The walk of the qubits of a gadget at its place in a circuit.** -/
theorem walk_local {Lab : Type} {σ : Lab → Sch} (hι : Set.InjOn ι (Set.Iio n)) :
    ∀ (l : List Ent) (P : List (Lab × CSSTower.Op X)),
      List.Forall₂ (fun e x => x.2 = e.1.place ι ∧ σ x.1 = mvS T p₀ (esch e)) l P →
    ∀ (s₀ s₁ : List QSt), s₀.length = n → lwalk l s₀ = some s₁ →
    ∀ s : X → QSt, (∀ i < n, s (ι i) = mvQ T p₀ (s₀.getD i none)) →
      Walk σ s P ∧ (∀ i < n, wend σ s P (ι i) = mvQ T p₀ (s₁.getD i none)) ∧
        ∀ x, (∀ i < n, x ≠ ι i) → wend σ s P x = s x
  | _, _, .nil, s₀, s₁, _, h, s, hs => by
    obtain rfl : s₀ = s₁ := Option.some_inj.mp h
    exact ⟨trivial, hs, fun _ _ => rfl⟩
  | _, _, .cons (a := e) (b := x) (l₁ := l) (l₂ := P) hx hP, s₀, s₁, hn, h, s, hs => by
    rw [lwalk] at h
    split at h
    · rename_i s' hs'
      obtain ⟨h1, h2, h3, h4⟩ := lstep_spec (T := T) (p₀ := p₀) hι hn hs' hs
      obtain ⟨h5, h6, h7⟩ := walk_local hι l P hP s' s₁ h2 h _ h3
      rw [wend_cons, Walk, hx.1, hx.2]
      exact ⟨⟨h1, h5⟩, h6, fun y hy => (h7 y hy).trans (h4 y hy)⟩
    · exact absurd h (by simp)

end Local

/-! ### The schedule of the simulation -/

/-- **The origin of the cell of a position**: cells of `7 × 4` sites on the grid; on the two lines
slots of `7` columns, in which the positions `(x, 0)` and `(x, 1)` are neighbours. -/
def orig (tw : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if tw then (7 * (2 * p.1 + p.2), 0) else (7 * p.1, 4 * p.2)

theorem orig_add (tw : Bool) (p : ℤ × ℤ) (d : Option (Fin 4)) :
    orig tw (p + unit d) = orig tw p + cellOff tw d := by
  have key : ∀ d : Option (Fin 4), orig tw (unit d) = cellOff tw d := by
    revert tw
    decide +kernel
  rw [← key d]
  cases tw <;> ext <;> simp [orig] <;> ring

/-- The displacement of the cell of the qubit `q` during a location with the direction `d`. -/
def opOff {Q : Type} [DecidableEq Q] (tw : Bool) (d : Option (Fin 4)) :
    CSSTower.Op Q → Q → ℤ × ℤ
  | .cnot a _ _, q => if q = a then 0 else cellOff tw d
  | .wait _, _ => cellOff tw d
  | .prep _, _ | .meas _, _ => 0

section Circuit

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q)) (β : L → Bool)
  (g : L → Option (Fin 4) × Bool) (tw : Bool)

/-- The displacement of the cell of the qubit `q` during the location `l`. -/
def offAt (σ : L → Sch) (l : L) (q : Q) : ℤ × ℤ :=
  match P.lookup l with
  | some op => opOff tw (σ l).1 op q
  | none => 0

/-- **The schedule of `FT(C)`**: the gadget of a location of the time step `t` at the position `p`
starts at the time step `T t` in the cell of `p`; the EC gadget of an outgoing link follows in the
cell where the location has left its qubit. -/
def lift (σ : L → Sch) : Site P β g tw → Sch
  | Sum.inl (k, e) => mvS (period tw * (σ k.val.1).2.1)
      (orig tw (σ k.val.1).2.2 + offAt P tw σ k.val.1 k.val.2) (esch ((ecL tw).get e))
  | Sum.inr ⟨j, i⟩ => mvS (period tw * (σ j).2.1) (orig tw (σ j).2.2)
      (esch ((gadAt P β g tw j).get i))

variable {P β g tw}

/-- The program of a gadget as the list of its locations at their places. -/
theorem forall₂_finRange {Lab X : Type} {σ : Lab → Sch} {ι : ℕ → X} [DecidableEq X] {T : ℕ}
    {p₀ : ℤ × ℤ} {l : List Ent} (f : Fin l.length → Lab × CSSTower.Op X)
    (hf : ∀ i, (f i).2 = (l.get i).1.place ι ∧ σ (f i).1 = mvS T p₀ (esch (l.get i))) :
    List.Forall₂ (fun e x => x.2 = e.1.place ι ∧ σ x.1 = mvS T p₀ (esch e)) l
      ((List.finRange l.length).map f) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
  simpa using hf ⟨i, h1⟩

theorem row7_getD (t : ℕ) (p : ℤ × ℤ) (y : ℤ) {i : ℕ} (hi : i < 7) :
    (row7 t p y).getD i none = live t (p + ((i : ℤ), y)) := by
  rw [row7, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]

theorem length_row7 (t : ℕ) (p : ℤ × ℤ) (y : ℤ) : (row7 t p y).length = 7 := by simp [row7]

theorem at7_add {X : Type} (B : ℕ → X) (b : ℕ) {i : ℕ} (hi : i < 7) :
    Compile.at7 B (7 * b + i) = (B b, ⟨i, hi⟩) := by
  have h1 : (7 * b + i) / 7 = b := by omega
  have h2 : Fin.ofNat 7 (7 * b + i) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
  rw [Compile.at7, h1, h2]

/-- **The walk of the qubits of an EC gadget in a circuit.** -/
theorem walk_ecProg (σ : L → Sch) (k : CSSTower.Lnk P) {s : CSSTower.FQ P → QSt} {T : ℕ}
    {p₀ : ℤ × ℤ} (hT : T = period tw * (σ k.val.1).2.1)
    (hp : p₀ = orig tw (σ k.val.1).2.2 + offAt P tw σ k.val.1 k.val.2)
    (hd : ∀ i : Fin 7, s (Sum.inl k.val.2, i) = live (T + tA tw) (p₀ + ((i : ℤ), rowX tw)))
    (ha : ∀ h c i, s (CSSTower.eb k h c, i) = none) :
    Walk (lift P β g tw σ) s (ecProg P β g tw k) ∧
      (∀ i : Fin 7, wend (lift P β g tw σ) s (ecProg P β g tw k) (Sum.inl k.val.2, i) =
        live (T + period tw) (p₀ + ((i : ℤ), rowD tw))) ∧
      ∀ x : CSSTower.FQ P, x.1 ≠ Sum.inl k.val.2 → (∀ h c, x.1 ≠ CSSTower.eb k h c) →
        wend (lift P β g tw σ) s (ecProg P β g tw k) x = s x := by
  subst hT hp
  have hι : Set.InjOn (Compile.at7 (ecBlk (L := L) k.val.2 k)) (Set.Iio 21) :=
    at7_injOn (m := 3) (ecBlk_injOn k.val.2 k)
  have hblk : ∀ n < 21, ∃ b < 3, ∃ i, ∃ hi : i < 7, n = 7 * b + i := fun n hn =>
    ⟨n / 7, by omega, n % 7, by omega, by omega⟩
  obtain ⟨h1, h2, h3⟩ := walk_local (σ := lift P β g tw σ) hι (ecL tw) (ecProg P β g tw k)
    (T := period tw * (σ k.val.1).2.1)
    (p₀ := orig tw (σ k.val.1).2.2 + offAt P tw σ k.val.1 k.val.2)
    (forall₂_finRange _ fun e => ⟨rfl, rfl⟩) _ _ (by simp [length_row7, qs]) (ec_walk tw) s
    (fun n hn => by
      obtain ⟨b, hb, i, hi, rfl⟩ := hblk n hn
      rw [at7_add _ b hi]
      interval_cases b
      · rw [ecBlk, hd ⟨i, hi⟩, List.getD_append _ _ _ _ (by rw [length_row7]; omega), mul_zero,
          zero_add, row7_getD _ _ _ hi, zero_add]
        rfl
      · refine (ha _ _ _).trans ?_
        rw [List.getD_append_right _ _ _ _ (by rw [length_row7]; omega), length_row7, qs,
          List.getD_replicate _ (by omega)]
        rfl
      · refine (ha _ _ _).trans ?_
        rw [List.getD_append_right _ _ _ _ (by rw [length_row7]; omega), length_row7, qs,
          List.getD_replicate _ (by omega)]
        rfl)
  refine ⟨h1, fun i => ?_, fun x hx hx' => h3 x fun n hn => ?_⟩
  · have h := h2 (7 * 0 + i.val) (by omega)
    rw [at7_add _ 0 i.isLt, List.getD_append _ _ _ _ (by rw [length_row7]; omega), mul_zero,
      zero_add, row7_getD _ _ _ i.isLt, zero_add] at h
    exact h
  · obtain ⟨b, hb, i, hi, rfl⟩ := hblk n hn
    rw [at7_add _ b hi]
    intro h
    have h := congrArg Prod.fst h
    interval_cases b
    · exact hx h
    · exact hx' _ _ h
    · exact hx' _ _ h

/-- **The walk of the qubits of the EC gadgets of the outgoing links.** -/
theorem walk_trail (σ : L → Sch) (l : L) {T : ℕ} (hT : T = period tw * (σ l).2.1) :
    ∀ (qs : List Q), qs.Nodup → ∀ s : CSSTower.FQ P → QSt,
      (∀ q ∈ qs, BitTower.IsLink (CSSTower.skel P) (l, q) → ∀ i : Fin 7, s (Sum.inl q, i) =
        live (T + tA tw) (orig tw (σ l).2.2 + offAt P tw σ l q + ((i : ℤ), rowX tw))) →
      (∀ k : CSSTower.Lnk P, k.val.1 = l → k.val.2 ∈ qs → ∀ h c i,
        s (CSSTower.eb k h c, i) = none) →
      let E := DagExRec.trailingECs (ecProg P β g tw) l qs
      Walk (lift P β g tw σ) s E ∧
        (∀ q ∈ qs, BitTower.IsLink (CSSTower.skel P) (l, q) → ∀ i : Fin 7,
          wend (lift P β g tw σ) s E (Sum.inl q, i) =
            live (T + period tw) (orig tw (σ l).2.2 + offAt P tw σ l q + ((i : ℤ), rowD tw))) ∧
        ∀ x : CSSTower.FQ P, (∀ q ∈ qs, x.1 ≠ Sum.inl q) →
          (∀ k : CSSTower.Lnk P, k.val.1 = l → ∀ h c, x.1 ≠ CSSTower.eb k h c) →
          wend (lift P β g tw σ) s E x = s x
  | [], _, s, _, _ => ⟨trivial, fun q hq => absurd hq (by simp), fun _ _ _ => rfl⟩
  | q₀ :: qs, hnd, s, hd, ha => by
    obtain ⟨hq₀, hnd⟩ := List.nodup_cons.mp hnd
    have hsplit : DagExRec.trailingECs (ecProg P β g tw) l (q₀ :: qs) =
        DagExRec.trailingECs (ecProg P β g tw) l [q₀] ++
          DagExRec.trailingECs (ecProg P β g tw) l qs := by
      simp [DagExRec.trailingECs]
    intro E
    change Walk _ s (DagExRec.trailingECs (ecProg P β g tw) l (q₀ :: qs)) ∧ _
    by_cases hk₀ : BitTower.IsLink (CSSTower.skel P) (l, q₀)
    · have hone : DagExRec.trailingECs (ecProg P β g tw) l [q₀] =
          ecProg P β g tw ⟨(l, q₀), hk₀⟩ := by
        simp [DagExRec.trailingECs, hk₀]
      have hE : E = ecProg P β g tw ⟨(l, q₀), hk₀⟩ ++
          DagExRec.trailingECs (ecProg P β g tw) l qs := by rw [← hone, ← hsplit]
      obtain ⟨h1, h2, h3⟩ := walk_ecProg (β := β) (g := g) σ ⟨(l, q₀), hk₀⟩ hT rfl
        (hd q₀ List.mem_cons_self hk₀) (ha ⟨(l, q₀), hk₀⟩ rfl List.mem_cons_self)
      have hne : ∀ q ∈ qs, q ≠ q₀ := fun q hq h => hq₀ (h ▸ hq)
      obtain ⟨h4, h5, h6⟩ := walk_trail σ l hT qs hnd
        (wend (lift P β g tw σ) s (ecProg P β g tw ⟨(l, q₀), hk₀⟩))
        (fun q hq hk i => (h3 _ (fun h => hne q hq (Sum.inl.inj h)) (fun h c he => by
          simp [CSSTower.eb] at he)).trans (hd q (List.mem_cons_of_mem _ hq) hk i))
        (fun k hk hq h c i => (h3 _ (by simp [CSSTower.eb]) (fun h' c' he => by
          simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq] at he
          exact hne _ hq (congrArg (fun k => k.val.2) he.1))).trans
            (ha k hk (List.mem_cons_of_mem _ hq) h c i))
      change Walk _ s E ∧ _
      rw [hE, walk_append, wend_append]
      refine ⟨⟨h1, h4⟩, fun q hq hk i => ?_, fun x hx hx' => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [h6 _ (fun q' hq' h => hne q' hq' (Sum.inl.inj h).symm) (by simp [CSSTower.eb])]
          exact h2 i
        · exact h5 q hq hk i
      · rw [h6 x (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hx']
        exact h3 x (hx q₀ List.mem_cons_self) (hx' _ rfl)
    · have hone : DagExRec.trailingECs (ecProg P β g tw) l [q₀] = [] := by
        simp [DagExRec.trailingECs, hk₀]
      obtain ⟨h4, h5, h6⟩ := walk_trail σ l hT qs hnd s
        (fun q hq => hd q (List.mem_cons_of_mem _ hq))
        (fun k hk hq => ha k hk (List.mem_cons_of_mem _ hq))
      have hE : E = DagExRec.trailingECs (ecProg P β g tw) l qs := by
        rw [show E = _ from hsplit, hone, List.nil_append]
      change Walk _ s E ∧ _
      rw [hE]
      refine ⟨h4, fun q hq hk i => ?_, fun x hx hx' =>
        h6 x (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hx'⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd hk hk₀
      · exact h5 q hq hk i

/-! ### Measured qubits -/

omit [DecidableEq L] in
/-- A measured qubit has no further location. -/
theorem firstUse_of_walk {σ : L → Sch} : ∀ {P : List (L × CSSTower.Op Q)} {s : Q → QSt},
    Walk σ s P → ∀ {q}, s q = some none → BitTower.firstUse (CSSTower.skel P) q = none
  | [], _, _, _, _ => rfl
  | (l, op) :: P, s, h, q, hq => by
    have hs : q ∉ op.supp := fun hm => by
      have h1 := h.1
      cases op <;> simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hm
      · subst hm
        exact absurd (hq.symm.trans h1) (by simp)
      · rcases hm with rfl | rfl
        · exact absurd (hq.symm.trans h1.2.1) (by simp)
        · exact absurd (hq.symm.trans h1.2.2) (by simp)
      · subst hm
        exact absurd (hq.symm.trans h1.2) (by simp)
      · subst hm
        exact absurd (hq.symm.trans h1) (by simp)
    rw [CSSTower.firstUse_skel_cons, ite_eq_right hs]
    exact firstUse_of_walk h.2 ((CSSTower.wpost_of_notMem hs).trans hq)

/-- **A measured qubit is not used again.** -/
theorem not_isLink_of_walk (hP : (P.map Prod.fst).Nodup) {σ : L → Sch} {s : Q → QSt}
    (h : Walk σ s P) {l : L} {q : Q} (hx : (l, .meas q) ∈ P) :
    ¬ BitTower.IsLink (CSSTower.skel P) (l, q) := by
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem hx
  intro hk
  have h1 := (walk_append.mp h).2.2
  have h2 := firstUse_of_walk h1 (q := q) (by simp [wpost])
  have h3 := hk.2
  rw [CSSTower.skel_append, CSSTower.skel_cons, BitTower.nextUse_append _ (by
    rw [List.map_append, List.nodup_append] at hP
    rw [CSSTower.map_fst_skel]
    exact fun hm => hP.2.2 _ hm _ (by simp) rfl), h2] at h3
  exact absurd h3 (by simp)

/-! ### The walk of the simulation -/

/-- The states of the seven qubits of a block at the first time step of the next location. -/
def up (tw : Bool) (x : QSt) (i : Fin 7) : QSt :=
  x.map fun y => y.map fun z => (period tw * z.1, orig tw z.2 + ((i : ℤ), rowD tw))

@[simp]
theorem up_live (t : ℕ) (p : ℤ × ℤ) (i : Fin 7) :
    up tw (live t p) i = live (period tw * t) (orig tw p + ((i : ℤ), rowD tw)) := rfl

theorem offAt_eq (hP : (P.map Prod.fst).Nodup) {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P)
    (σ : L → Sch) (q : Q) : offAt P tw σ l q = opOff tw (σ l).1 op q := by
  rw [offAt, Compile.lookup_eq_of_mem hP hx]

/-- **The walk of the qubits of the gadget of a location in a circuit.** -/
theorem walk_gadProg (hP : (P.map Prod.fst).Nodup) {σ : L → Sch} (hg : ∀ l, (g l).1 = (σ l).1)
    {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P) {s₀ : Q → QSt} (h₀ : WPre (σ l) s₀ op)
    {s : CSSTower.FQ P → QSt} (hs : ∀ q ∈ op.supp, ∀ i, s (Sum.inl q, i) = up tw (s₀ q) i) :
    Walk (lift P β g tw σ) s (gadProg P β g tw l) ∧
      ((∀ q, op ≠ .meas q) → ∀ q ∈ op.supp, ∀ i : Fin 7,
        wend (lift P β g tw σ) s (gadProg P β g tw l) (Sum.inl q, i) =
          live (period tw * (σ l).2.1 + tA tw)
            (orig tw (σ l).2.2 + offAt P tw σ l q + ((i : ℤ), rowX tw))) ∧
      ∀ x : CSSTower.FQ P, (∀ q ∈ op.supp, x.1 ≠ Sum.inl q) →
        wend (lift P β g tw σ) s (gadProg P β g tw l) x = s x := by
  have hB : gadBlkAt P l = gadBlk op := gadBlkAt_eq hP hx
  have hG : gadAt P β g tw l = gadE tw (β l) (g l) op := gadAt_eq hP hx
  -- the walk on `m` blocks
  have key := fun (m : ℕ) (hB' : Set.InjOn (gadBlkAt P l) (Set.Iio m)) =>
    walk_local (σ := lift P β g tw σ) (at7_injOn hB') (gadAt P β g tw l) (gadProg P β g tw l)
      (T := period tw * (σ l).2.1) (p₀ := orig tw (σ l).2.2)
      (forall₂_finRange _ fun e => ⟨rfl, rfl⟩)
  -- one block
  have one : ∀ q, op.supp = [q] → (∀ n, gadBlk (L := L) (Lk := CSSTower.Lnk P) op n = Sum.inl q) →
      ∀ x y : List QSt, x.length = 7 → lwalk (gadE tw (β l) (g l) op) x = some y →
      (∀ i : Fin 7, up tw (s₀ q) i =
        mvQ (period tw * (σ l).2.1) (orig tw (σ l).2.2) (x.getD i none)) →
      Walk (lift P β g tw σ) s (gadProg P β g tw l) ∧
        (∀ i : Fin 7, wend (lift P β g tw σ) s (gadProg P β g tw l) (Sum.inl q, i) =
          mvQ (period tw * (σ l).2.1) (orig tw (σ l).2.2) (y.getD i none)) ∧
        ∀ x : CSSTower.FQ P, (∀ q ∈ op.supp, x.1 ≠ Sum.inl q) →
          wend (lift P β g tw σ) s (gadProg P β g tw l) x = s x := by
    intro q hq hb x y hxl hw hs'
    have hι : ∀ i, ∀ hi : i < 7, Compile.at7 (gadBlkAt P l) i = (Sum.inl q, ⟨i, hi⟩) :=
      fun i hi => by
        have h := at7_add (gadBlkAt P l) 0 hi
        rw [mul_zero, zero_add, congrFun hB, hb] at h
        exact h
    obtain ⟨h1, h2, h3⟩ := key 1 (injOn_one _) x y hxl (hG ▸ hw) s fun i hi => by
      rw [hι i hi, hs q (by simp [hq]) ⟨i, hi⟩, hs' ⟨i, hi⟩]
    refine ⟨h1, fun i => ?_, fun x hx => h3 x fun i hi h => ?_⟩
    · rw [← h2 i i.isLt, hι i i.isLt]
    · exact hx q (by simp [hq]) (congrArg Prod.fst (h.trans (hι i hi)))
  cases op with
  | prep q =>
    obtain ⟨h1, h2, h3⟩ := one q rfl (fun _ => rfl) _ _ (by simp [qs]) (prep_walk tw (β l) _)
      fun i => by
        rw [show s₀ q = none from h₀, qs, List.getD_replicate _ i.isLt]
        rfl
    refine ⟨h1, fun _ q' hq' i => ?_, h3⟩
    obtain rfl : q' = q := by simpa [CSSTower.Op.supp] using hq'
    rw [h2, row7_getD _ _ _ i.isLt, mvQ_live, zero_add, offAt_eq hP hx, opOff, add_zero]
  | wait q =>
    obtain ⟨h1, h2, h3⟩ := one q rfl (fun _ => rfl) _ _ (length_row7 ..) (go_walk tw _ _)
      fun i => by
        rw [show s₀ q = _ from h₀, row7_getD _ _ _ i.isLt, up_live, mvQ_live, zero_add, add_zero]
    refine ⟨h1, fun _ q' hq' i => ?_, h3⟩
    obtain rfl : q' = q := by simpa [CSSTower.Op.supp] using hq'
    rw [h2, row7_getD _ _ _ i.isLt, mvQ_live, offAt_eq hP hx, opOff, hg, add_assoc]
  | meas q =>
    obtain ⟨h1, -, h3⟩ := one q rfl (fun _ => rfl) _ _ (length_row7 ..) (meas_walk tw (β l))
      fun i => by
        rw [h₀.2, row7_getD _ _ _ i.isLt, up_live, mvQ_live, zero_add, add_zero]
    exact ⟨h1, fun h => absurd rfl (h q), h3⟩
  | cnot a c hac =>
    obtain ⟨hd, ha, hc⟩ := h₀
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hd
    have hι : ∀ b < 2, ∀ i, ∀ hi : i < 7, Compile.at7 (gadBlkAt P l) (7 * b + i) =
        (Sum.inl (if b = 0 then a else c), ⟨i, hi⟩) := fun b _ i hi => by
      rw [at7_add _ b hi, hB, gadBlk]
    have hw := cnot_walk tw (g l).2 d
    obtain ⟨h1, h2, h3⟩ := key 2 (hB ▸ gadBlk_cnot_injOn hac)
      (row7 0 0 (rowD tw) ++ row7 0 (cellOff tw (some d)) (rowD tw)) _
      (by simp [length_row7]) (by rw [hG, gadE, hg, hd]; exact hw) s fun n hn => by
        obtain ⟨b, hb, i, hi, rfl⟩ : ∃ b < 2, ∃ i, ∃ _ : i < 7, n = 7 * b + i :=
          ⟨n / 7, by omega, n % 7, by omega, by omega⟩
        rw [hι b hb i hi]
        interval_cases b
        · rw [ite_eq_left rfl, hs a (by simp [CSSTower.Op.supp]) ⟨i, hi⟩, ha,
            List.getD_append _ _ _ _ (by rw [length_row7]; omega), mul_zero, zero_add,
            row7_getD _ _ _ hi, up_live, mvQ_live, zero_add, add_zero]
        · rw [ite_eq_right one_ne_zero, hs c (by simp [CSSTower.Op.supp]) ⟨i, hi⟩, hc,
            List.getD_append_right _ _ _ _ (by rw [length_row7]; omega), length_row7,
            show 7 * 1 + i - 7 = i by omega, row7_getD _ _ _ hi, up_live, mvQ_live, add_zero,
            orig_add, hd, add_assoc]
    refine ⟨h1, fun _ q hq i => ?_, fun x hx' => h3 x fun n hn h => ?_⟩
    · rw [offAt_eq hP hx, opOff]
      by_cases hqa : q = a
      · have h := h2 (7 * 0 + i) (by omega)
        rw [hι 0 two_pos i i.isLt, ite_eq_left rfl, mul_zero, zero_add,
          List.getD_append _ _ _ _ (by rw [length_row7]; omega), row7_getD _ _ _ i.isLt, mvQ_live,
          zero_add] at h
        rw [hqa, ite_eq_left rfl, add_zero]
        exact h
      · obtain rfl : q = c := by simpa [CSSTower.Op.supp, hqa] using hq
        have h := h2 (7 * 1 + i) (by omega)
        rw [hι 1 one_lt_two i i.isLt, ite_eq_right one_ne_zero,
          List.getD_append_right _ _ _ _ (by rw [length_row7]; omega), length_row7,
          show 7 * 1 + i.val - 7 = i by omega, row7_getD _ _ _ i.isLt, mvQ_live] at h
        rw [ite_eq_right hqa, hd, add_assoc]
        exact h
    · obtain ⟨b, hb, i, hi, rfl⟩ : ∃ b < 2, ∃ i, ∃ _ : i < 7, n = 7 * b + i :=
        ⟨n / 7, by omega, n % 7, by omega, by omega⟩
      rw [hι b hb i hi] at h
      refine hx' _ ?_ (congrArg Prod.fst h)
      simp only [CSSTower.Op.supp]
      split_ifs <;> simp

omit [DecidableEq L] in
/-- The cell of a qubit after a location. -/
theorem exists_wpost (tw : Bool) {σ : Sch} {s : Q → QSt} {op : CSSTower.Op Q} (h : WPre σ s op)
    {q : Q} (hq : q ∈ op.supp) (hm : ∀ q', op ≠ .meas q') : ∃ p,
    wpost σ s op q = live (σ.2.1 + 1) p ∧ orig tw p = orig tw σ.2.2 + opOff tw σ.1 op q := by
  cases op with
  | prep q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    exact ⟨σ.2.2, by simp [wpost], by simp [opOff]⟩
  | wait q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    exact ⟨σ.2.2 + unit σ.1, by simp [wpost], orig_add tw _ _⟩
  | meas q' => exact absurd rfl (hm q')
  | cnot a c hac =>
    by_cases hqa : q = a
    · subst hqa
      exact ⟨σ.2.2, by simp [wpost, Function.update_of_ne hac], by simp [opOff]⟩
    · obtain rfl : q = c := by simpa [CSSTower.Op.supp, hqa] using hq
      exact ⟨σ.2.2 + unit σ.1, by simp [wpost], by rw [orig_add, opOff, ite_eq_right hqa]⟩

/-- **The qubits of the simulation follow its schedule**, from any part of the program on. -/
theorem walk_ft_aux (hP : (P.map Prod.fst).Nodup) {σ : L → Sch} (hg : ∀ l, (g l).1 = (σ l).1) :
    ∀ (rest pre : List (L × CSSTower.Op Q)), pre ++ rest = P →
    ∀ (s₀ : Q → QSt) (s : CSSTower.FQ P → QSt), Walk σ s₀ rest →
      (∀ q j, BitTower.firstUse (CSSTower.skel rest) q = some j → ∀ i : Fin 7,
        s (Sum.inl q, i) = up tw (s₀ q) i) →
      (∀ k : CSSTower.Lnk P, k.val.1 ∈ rest.map Prod.fst → ∀ h c i,
        s (CSSTower.eb k h c, i) = none) →
      Walk (lift P β g tw σ) s (rest.flatMap (blkProg P β g tw))
  | [], _, _, _, _, _, _, _ => trivial
  | (l, op) :: rest, pre, hpre, s₀, s, hw, hd, ha => by
    have hx : (l, op) ∈ P := hpre ▸ by simp
    have hl : l ∉ rest.map Prod.fst := by
      have h := hP
      rw [← hpre, List.map_append] at h
      exact (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
    obtain ⟨h1, h2, h3⟩ := walk_gadProg (β := β) (tw := tw) hP hg hx hw.1 (s := s) fun q hq i =>
      hd q l (by rw [CSSTower.firstUse_skel_cons, ite_eq_left hq]) i
    have hm : ∀ q ∈ op.supp, BitTower.IsLink (CSSTower.skel P) (l, q) → ∀ q', op ≠ .meas q' := by
      rintro q hq hk q' rfl
      obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
      have h4 := firstUse_of_walk hw.2 (q := q) (by simp [wpost])
      have h5 := hk.2
      rw [(CSSTower.link_facts hP hpre).1 q, h4] at h5
      exact absurd h5 (by simp)
    obtain ⟨h4, h5, h6⟩ := walk_trail (β := β) (g := g) (tw := tw) σ l rfl op.supp
      (CSSTower.Op.supp_nodup op) (wend (lift P β g tw σ) s (gadProg P β g tw l))
      (fun q hq hk i => h2 (hm q hq hk) q hq i)
      (fun k hk _ h c i => (h3 _ fun q _ => by simp [CSSTower.eb]).trans
        (ha k (by simp [hk]) h c i))
    rw [List.flatMap_cons, blkProg, List.append_assoc, walk_append, walk_append]
    refine ⟨h1, h4, walk_ft_aux hP hg rest (pre ++ [(l, op)]) (by simpa using hpre) _ _ hw.2
      (fun q j hj i => ?_) fun k hk h c i => ?_⟩
    · by_cases hq : q ∈ op.supp
      · obtain ⟨hk, -⟩ := CSSTower.link_of hP hpre hq hj
        have hmq := hm q hq hk
        rw [h5 q hq hk i, offAt_eq hP hx]
        obtain ⟨p, h7, h8⟩ := exists_wpost tw hw.1 hq hmq
        rw [h7, up_live, h8, mul_add, mul_one]
      · rw [h6 _ (fun q' hq' h => hq (by rw [Sum.inl.inj h]; exact hq'))
            (fun k _ h c => by simp [CSSTower.eb]),
          h3 _ (fun q' hq' h => hq (by rw [Sum.inl.inj h]; exact hq')),
          CSSTower.wpost_of_notMem hq]
        exact hd q j (by rw [CSSTower.firstUse_skel_cons, ite_eq_right hq, hj]) i
    · rw [h6 _ (fun q _ => by simp [CSSTower.eb]) (fun k' hk' h' c' he => ?_),
        h3 _ (fun q _ => by simp [CSSTower.eb])]
      · exact ha k (by simp [hk]) h c i
      · simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq] at he
        exact hl (by rw [← hk', ← he.1]; exact hk)

/-- **The qubits of the simulation follow its schedule** (Gottesman, Definition 10.1). -/
theorem walk_ft (hP : (P.map Prod.fst).Nodup) {σ : L → Sch} (hg : ∀ l, (g l).1 = (σ l).1)
    (hw : Walk σ (fun _ => none) P) :
    Walk (lift P β g tw σ) (fun _ => none) (ftProg P β g tw) :=
  walk_ft_aux hP hg P [] rfl _ _ hw (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

end Circuit

end Grid

end AGP
