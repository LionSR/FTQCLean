/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Apart
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Inject

/-!
# Routing a program of CSS operations on two lines

Every program of preparations, `CNOT`s, measurements and waits is carried out on two adjacent rows
of the square grid. The qubit with the number `x` has the site `(x, 0)`. The row `1` is free, and
the first qubit of a `CNOT` travels along it to the site above the second qubit, acts, and returns.
The operations of the program are carried out one after the other; each takes the same time `τ`, and
all other qubits rest. So the routed program is placed on the grid and on two lines, and has at most
`τ |Q|` locations for one of the program (Gottesman, Section 15.2.2: with neighbour interactions,
distant qubits are brought together by exchanges).

A qubit that the program never prepares is an input qubit. It arrives at its site at the time `0`.

## Main definitions

* `AGP.Grid.REnt`: a location with its schedule, the operation of the program that it carries out,
  if any, and its rank in time.
* `AGP.Grid.OneUse`: a program that prepares a qubit at most at its first location and measures it
  at most at its last one.
* `AGP.Grid.route`, `AGP.Grid.births`: **the routed program**; the arrivals of the input qubits.
* `AGP.Grid.Seg`: a part of a routed program between two time steps, with the states of the qubits
  before and after it.

## Main statements

* `AGP.Grid.seg_route`: **the routed program is a walk of the qubits on two lines, on disjoint
  sites.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090, Section 2; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk WPre wpost wend)

variable {Q L : Type}

/-! ### Entries -/

/-- **A location of a routed program**: its schedule, its operation, the location of the program
that it carries out, if any, and its rank in time. -/
abbrev REnt (Q L : Type) : Type := Sch × CSSTower.Op Q × Option L × ℕ

/-- The site of a qubit. -/
def home (e : Q → ℕ) (q : Q) : ℤ × ℤ := (e q, 0)

theorem home_injective {e : Q → ℕ} (he : Function.Injective e) : Function.Injective (home e) :=
  fun q q' h => he (by simpa [home] using h)

/-- The rests of the qubits of a list at the time `t`. -/
def restR (k : ℕ) (e : Q → ℕ) (t : ℕ) (R : List Q) : List (REnt Q L) :=
  R.map fun q => ((none, t, home e q), .wait q, none, k)

/-- The entries as a program whose labels are the entries. -/
def prg (E : List (REnt Q L)) : List (REnt Q L × CSSTower.Op Q) := E.map fun x => (x, x.2.1)

theorem prg_append (E E' : List (REnt Q L)) : prg (E ++ E') = prg E ++ prg E' := List.map_append

/-- The states of the qubits at the time `t`: those marked by `B` are at their sites, the others
have the states `s`. -/
def hst (e : Q → ℕ) (t : ℕ) (B : Q → Bool) (s : Q → QSt) (q : Q) : QSt :=
  if B q then live t (home e q) else s q

section Seg

variable [DecidableEq Q]

/-- **A part of a routed program between the times `a` and `b`** that changes the states of the
qubits from `s` to `s'`: a walk of the qubits, on disjoint sites of the two lines. -/
def Seg (a b : ℕ) (s s' : Q → QSt) (E : List (REnt Q L)) : Prop :=
  (Walk (fun x : REnt Q L => x.1) s (prg E) ∧ wend (fun x : REnt Q L => x.1) s (prg E) = s') ∧
    (∀ x ∈ E, a ≤ x.1.2.1 ∧ x.1.2.1 < b) ∧ E.Pairwise (fun x y => Sep x.1 y.1) ∧
    ∀ x ∈ E, ∀ p, Covers x.1 p → p.2 = 0 ∨ p.2 = 1

theorem Seg.append {a b c : ℕ} {s s' s'' : Q → QSt} {E E' : List (REnt Q L)}
    (h : Seg a b s s' E) (h' : Seg b c s' s'' E') (hab : a ≤ b) (hbc : b ≤ c) :
    Seg a c s s'' (E ++ E') := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := h'
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_, List.pairwise_append.mpr ⟨h4, h4', fun x hx y hy ht => ?_⟩,
    fun x hx => ?_⟩
  · rw [prg_append, CSSTower.walk_append, h2]
    exact ⟨h1, h1'⟩
  · rw [prg_append, CSSTower.wend_append, h2, h2']
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(h3 x hx).1, (h3 x hx).2.trans_le hbc⟩
    · exact ⟨hab.trans (h3' x hx).1, (h3' x hx).2⟩
  · have := (h3 x hx).2
    have := (h3' y hy).1
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact h5 x hx
    · exact h5' x hx

theorem Seg.nil (a : ℕ) (s : Q → QSt) : Seg a a s s ([] : List (REnt Q L)) :=
  ⟨⟨trivial, rfl⟩, by simp, List.Pairwise.nil, by simp⟩

theorem covers_rest {t : ℕ} {p r : ℤ × ℤ} : Covers (none, t, p) r ↔ r = p :=
  ⟨fun h => h.elim id fun h => h.trans (add_zero p), .inl⟩

/-- The rests at one time step. -/
theorem seg_rest {e : Q → ℕ} (he : Function.Injective e) (k t : ℕ) :
    ∀ (R : List Q) (s : Q → QSt), R.Nodup → (∀ q ∈ R, s q = live t (home e q)) →
      Seg t (t + 1) s (fun q => if q ∈ R then live (t + 1) (home e q) else s q)
        (restR k e t R : List (REnt Q L))
  | [], s, _, _ => by
    refine ⟨⟨trivial, ?_⟩, by simp [restR], List.Pairwise.nil, by simp [restR]⟩
    funext q
    simp [prg, restR]
  | q₀ :: R, s, hR, hs => by
    obtain ⟨h0, hR⟩ := List.nodup_cons.mp hR
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := seg_rest he k t R
      (Function.update s q₀ (live (t + 1) (home e q₀))) hR fun q hq => by
        have hne : q ≠ q₀ := fun h => h0 (h ▸ hq)
        rw [Function.update_of_ne hne]
        exact hs q (List.mem_cons_of_mem _ hq)
    have hpost : wpost (none, t, home e q₀) s (.wait q₀) =
        Function.update s q₀ (live (t + 1) (home e q₀)) :=
      congrArg (fun p => Function.update s q₀ (live (t + 1) p)) (add_zero _)
    refine ⟨⟨⟨hs q₀ List.mem_cons_self, ?_⟩, ?_⟩, ?_, List.pairwise_cons.mpr ⟨?_, h4⟩, ?_⟩
    · change Walk _ (wpost (none, t, home e q₀) s (.wait q₀)) _
      rw [hpost]
      exact h1
    · change wend _ (wpost (none, t, home e q₀) s (.wait q₀)) _ = _
      rw [hpost]
      refine h2.trans (funext fun q => ?_)
      by_cases hq : q = q₀
      · subst hq
        simp [h0]
      · simp [hq]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_rfl, Nat.lt_succ_self t⟩
      · exact h3 x hx
    · intro x hx _ p hp hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      rw [covers_rest] at hp hp'
      exact h0 (home_injective he (hp.symm.trans hp') ▸ hq)
    · intro x hx p hp
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [covers_rest] at hp
        exact .inl (hp ▸ rfl)
      · exact h5 x hx p hp

variable {e : Q → ℕ} {U : List Q}

/-- **One time step**: a location `x`, and the rests of the qubits marked by `B`. -/
theorem seg_slice (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U) (k : ℕ) {t : ℕ}
    {x : REnt Q L} {B : Q → Bool} {s s' : Q → QSt} (hx : WPre x.1 s x.2.1) (ht : x.1.2.1 = t)
    (hB : ∀ q, B q = true →
      s q = live t (home e q) ∧ q ∉ x.2.1.supp ∧ ¬ Covers x.1 (home e q))
    (hl : ∀ p, Covers x.1 p → p.2 = 0 ∨ p.2 = 1)
    (hs' : ∀ q, s' q = if B q then live (t + 1) (home e q) else wpost x.1 s x.2.1 q) :
    Seg t (t + 1) s s' (x :: restR k e t (U.filter B)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := seg_rest (L := L) he k t (U.filter B)
    (wpost x.1 s x.2.1) (hU.filter _) fun q hq => by
      obtain ⟨h1, h2, -⟩ := hB q (List.mem_filter.mp hq).2
      rw [CSSTower.wpost_of_notMem h2, h1]
  refine ⟨⟨⟨hx, h1⟩, ?_⟩, ?_, List.pairwise_cons.mpr ⟨?_, h4⟩, ?_⟩
  · refine Eq.trans (show wend _ s (prg (x :: _)) = wend _ (wpost x.1 s x.2.1) (prg _) from rfl)
      (h2.trans (funext fun q => ?_))
    rw [hs' q]
    simp [List.mem_filter, hall q]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨ht.ge, by omega⟩
    · exact h3 y hy
  · intro y hy _ p hp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    rw [covers_rest] at hp'
    exact (hB q (List.mem_filter.mp hq).2).2.2 (hp' ▸ hp)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl
    · exact h5 y hy

/-- The rests of the qubits marked by `B` during `n` time steps. -/
def idle (k : ℕ) (e : Q → ℕ) (U : List Q) (B : Q → Bool) : ℕ → ℕ → List (REnt Q L)
  | _, 0 => []
  | t, n + 1 => restR k e t (U.filter B) ++ idle k e U B (t + 1) n

theorem seg_idle (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U) (k : ℕ)
    (B : Q → Bool) (s : Q → QSt) : ∀ n t : ℕ,
    Seg t (t + n) (hst e t B s) (hst e (t + n) B s) (idle k e U B t n : List (REnt Q L))
  | 0, t => Seg.nil t _
  | n + 1, t => by
    have h := seg_rest (L := L) he k t (U.filter B) (hst e t B s) (hU.filter _) fun q hq => by
      rw [hst, ite_eq_left (List.mem_filter.mp hq).2]
    have h1 : (fun q => if q ∈ U.filter B then live (t + 1) (home e q) else hst e t B s q) =
        hst e (t + 1) B s := by
      funext q
      cases hq : B q <;> simp [hst, List.mem_filter, hall q, hq]
    rw [h1] at h
    have h2 := seg_idle he hU hall k B s n (t + 1)
    rw [show t + 1 + n = t + (n + 1) by ring] at h2
    exact h.append h2 (Nat.le_succ t) (by omega)

/-- **The qubit `a` moves along a list of directions**, while the qubits marked by `B` rest. -/
def trip (k : ℕ) (e : Q → ℕ) (U : List Q) (B : Q → Bool) (a : Q) :
    ℕ → ℤ × ℤ → List (Option (Fin 4)) → List (REnt Q L)
  | _, _, [] => []
  | t, p, d :: ds => (((d, t, p), .wait a, none, k) :: restR k e t (U.filter B)) ++
      trip k e U B a (t + 1) (p + unit d) ds

/-- The moves from `p` along a list of directions stay on the two lines and off the sites of the
qubits marked by `B`. -/
def OkPath (e : Q → ℕ) (B : Q → Bool) : ℤ × ℤ → List (Option (Fin 4)) → Prop
  | _, [] => True
  | p, d :: ds => (∀ r, r = p ∨ r = p + unit d →
      (r.2 = 0 ∨ r.2 = 1) ∧ ∀ q, B q = true → r ≠ home e q) ∧ OkPath e B (p + unit d) ds

theorem seg_trip (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U) (k : ℕ)
    {B : Q → Bool} {a : Q} (ha : B a = false) (s : Q → QSt) :
    ∀ (ds : List (Option (Fin 4))) (t : ℕ) (p : ℤ × ℤ), OkPath e B p ds →
      Seg t (t + ds.length) (Function.update (hst e t B s) a (live t p))
        (Function.update (hst e (t + ds.length) B s) a (live (t + ds.length) (dest p ds)))
        (trip k e U B a t p ds : List (REnt Q L))
  | [], t, p, _ => Seg.nil t _
  | d :: ds, t, p, h => by
    have h1 : Seg t (t + 1) (Function.update (hst e t B s) a (live t p))
        (Function.update (hst e (t + 1) B s) a (live (t + 1) (p + unit d)))
        (((d, t, p), .wait a, none, k) :: restR k e t (U.filter B) : List (REnt Q L)) := by
      refine seg_slice he hU hall k (Function.update_self ..) rfl (fun q hq => ?_)
        (fun r hr => (h.1 r hr).1) fun q => ?_
      · have hqa : q ≠ a := fun h => by simp [h, ha] at hq
        refine ⟨?_, by simpa [CSSTower.Op.supp] using hqa, fun hr => (h.1 _ hr).2 q hq rfl⟩
        rw [Function.update_of_ne hqa, hst, ite_eq_left hq]
      · by_cases hqa : q = a
        · subst hqa
          simp [ha, wpost]
        · cases hq : B q <;> simp [hst, hq, wpost, Function.update_of_ne hqa]
    have h2 := seg_trip he hU hall k ha s ds (t + 1) (p + unit d) h.2
    rw [show t + 1 + ds.length = t + (d :: ds).length by simp; ring] at h2
    exact h1.append h2 (Nat.le_succ t) (by simp)

end Seg

/-! ### The path of a `CNOT` -/

theorem dest_append (p : ℤ × ℤ) (l l' : List (Option (Fin 4))) :
    dest p (l ++ l') = dest (dest p l) l' :=
  List.foldl_append

theorem dest_replicate (d : Option (Fin 4)) : ∀ (m : ℕ) (p : ℤ × ℤ),
    dest p (List.replicate m d) = p + (m : ℤ) • unit d
  | 0, p => by simp [dest]
  | m + 1, p => by
    rw [List.replicate_succ]
    refine (dest_replicate d m (p + unit d)).trans ?_
    push_cast
    rw [add_smul, one_smul, add_assoc, add_comm (unit d)]

theorem okPath_replicate {e : Q → ℕ} {B : Q → Bool} {d : Option (Fin 4)} (hd : (unit d).2 = 0)
    {ds : List (Option (Fin 4))} : ∀ (m : ℕ) (p : ℤ × ℤ), p.2 = 1 →
      OkPath e B (p + (m : ℤ) • unit d) ds → OkPath e B p (List.replicate m d ++ ds)
  | 0, p, _, h => by simpa using h
  | m + 1, p, hp, h => by
    have hp' : (p + unit d).2 = 1 := by rw [Prod.snd_add, hd, hp, add_zero]
    refine ⟨fun r hr => ?_, okPath_replicate hd m (p + unit d) hp' ?_⟩
    · have hr1 : r.2 = 1 := by
        rcases hr with rfl | rfl
        · exact hp
        · exact hp'
      exact ⟨.inr hr1, fun q _ h => by simp [h, home] at hr1⟩
    · have e1 : p + unit d + (m : ℤ) • unit d = p + ((m + 1 : ℕ) : ℤ) • unit d := by
        push_cast
        rw [add_smul, one_smul, add_assoc, add_comm (unit d)]
      rwa [e1]

/-- The number of columns between two qubits. -/
def gap (e : Q → ℕ) (a c : Q) : ℕ := ((e c : ℤ) - e a).natAbs

/-- The direction of the travel from the column of `a` to that of `c`. -/
def toward (e : Q → ℕ) (a c : Q) : Option (Fin 4) := if e a < e c then some 0 else some 1

/-- **The way of `a` to the site above `c`**: to the row `1`, and along it. -/
def goPath (e : Q → ℕ) (a c : Q) : List (Option (Fin 4)) :=
  some 2 :: List.replicate (gap e a c) (toward e a c)

/-- **The way back.** -/
def backPath (e : Q → ℕ) (a c : Q) : List (Option (Fin 4)) :=
  List.replicate (gap e a c) (toward e c a) ++ [some 3]

theorem unit_toward (e : Q → ℕ) (a c : Q) : (unit (toward e a c)).2 = 0 := by
  unfold toward
  split_ifs <;> rfl

theorem add_gap (e : Q → ℕ) (a c : Q) (y : ℤ) :
    ((e a : ℤ), y) + (gap e a c : ℤ) • unit (toward e a c) = ((e c : ℤ), y) := by
  unfold toward gap
  split_ifs with h
  · simp only [unit, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq, and_true]
    omega
  · simp only [unit, Prod.smul_mk, smul_eq_mul, mul_neg, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero, Prod.mk.injEq, and_true]
    omega

theorem gap_comm (e : Q → ℕ) (a c : Q) : gap e a c = gap e c a := by
  unfold gap
  omega

theorem dest_goPath (e : Q → ℕ) (a c : Q) : dest (home e a) (goPath e a c) = ((e c : ℤ), 1) := by
  change dest (home e a + unit (some 2)) (List.replicate _ _) = _
  rw [dest_replicate, show home e a + unit (some 2) = ((e a : ℤ), 1) by simp [home, unit],
    add_gap]

theorem dest_backPath (e : Q → ℕ) (a c : Q) :
    dest ((e c : ℤ), 1) (backPath e a c) = home e a := by
  rw [backPath, dest_append, dest_replicate, gap_comm, add_gap]
  simp [dest, unit, home]

theorem okPath_goPath {e : Q → ℕ} (he : Function.Injective e) {B : Q → Bool} {a : Q}
    (ha : B a = false) (c : Q) : OkPath e B (home e a) (goPath e a c) := by
  have h1 : home e a + unit (some 2) = ((e a : ℤ), 1) := by simp [home, unit]
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases hr with rfl | rfl
    · exact ⟨.inl rfl, fun q hq h => by simp [← home_injective he h, ha] at hq⟩
    · exact ⟨.inr (by simp [home, unit]), fun q _ h => by simp [home, unit] at h⟩
  · rw [h1]
    have h := okPath_replicate (e := e) (B := B) (unit_toward e a c) (ds := []) (gap e a c)
      ((e a : ℤ), 1) rfl trivial
    rwa [List.append_nil] at h

theorem okPath_backPath {e : Q → ℕ} (he : Function.Injective e) {B : Q → Bool} {a : Q}
    (ha : B a = false) (c : Q) : OkPath e B ((e c : ℤ), 1) (backPath e a c) := by
  refine okPath_replicate (unit_toward e c a) _ _ rfl ?_
  rw [gap_comm, add_gap]
  refine ⟨fun r hr => ?_, trivial⟩
  rcases hr with rfl | rfl
  · exact ⟨.inr rfl, fun q _ h => by simp [home] at h⟩
  · refine ⟨.inl (by simp [unit]), fun q hq h => ?_⟩
    have h2 : home e a = home e q := by simpa [home, unit] using h
    simp [← home_injective he h2, ha] at hq

/-! ### The routed program -/

section Route

variable [DecidableEq Q]

/-- The marks without the qubit `a`. -/
def off (A : Q → Bool) (a q : Q) : Bool := A q && decide (q ≠ a)

/-- The qubits in the register after an operation. -/
def regAfter (A : Q → Bool) : CSSTower.Op Q → Q → Bool
  | .prep q => Function.update A q true
  | .meas q => Function.update A q false
  | _ => A

/-- **A one-qubit operation of the program**, and rests up to the end of its time. -/
def one (e : Q → ℕ) (U : List Q) (τ k T : ℕ) (A : Q → Bool) (l : L) (op : CSSTower.Op Q) (q : Q) :
    List (REnt Q L) :=
  (((none, T, home e q), op, some l, k) :: restR k e T (U.filter (off A q))) ++
    idle k e U (regAfter A op) (T + 1) (τ - 1)

/-- **A `CNOT` of the program**: the first qubit travels to the site above the second one, acts,
and returns; the other qubits rest up to the end of its time. -/
def two (e : Q → ℕ) (U : List Q) (τ k T : ℕ) (A : Q → Bool) (l : L) (a c : Q) (h : a ≠ c) :
    List (REnt Q L) :=
  (trip k e U (off A a) a T (home e a) (goPath e a c) ++
    ((((some 3, T + (gap e a c + 1), ((e c : ℤ), 1)), .cnot a c h, some l, k) ::
      restR k e (T + (gap e a c + 1)) (U.filter (off (off A a) c))) ++
    trip k e U (off A a) a (T + (gap e a c + 1) + 1) ((e c : ℤ), 1) (backPath e a c))) ++
    idle k e U A (T + (gap e a c + 1) + 1 + (gap e a c + 1)) (τ - (2 * gap e a c + 3))

/-- **The locations of one operation of the program.** -/
def rblk (e : Q → ℕ) (U : List Q) (τ k T : ℕ) (A : Q → Bool) (l : L) :
    CSSTower.Op Q → List (REnt Q L)
  | .cnot a c h => two e U τ k T A l a c h
  | .prep q => one e U τ k T A l (.prep q) q
  | .meas q => one e U τ k T A l (.meas q) q
  | .wait q => one e U τ k T A l (.wait q) q

/-- **The routed program** from the time `T` with the qubits `A` in the register: the operations of
the program one after the other, each during the time `τ`. -/
def route (e : Q → ℕ) (U : List Q) (τ : ℕ) (rk : L → ℕ) :
    ℕ → (Q → Bool) → List (L × CSSTower.Op Q) → List (REnt Q L)
  | _, _, [] => []
  | T, A, x :: P => rblk e U τ (rk x.1 + 1) T A x.1 x.2 ++
      route e U τ rk (T + τ) (regAfter A x.2) P

/-- **The input qubits arrive** at the time `0` from the row `1`. -/
def births (e : Q → ℕ) (R : List Q) : List (REnt Q L) :=
  R.map fun q => ((some 2, 0, home e q), .prep q, none, 0)

variable {e : Q → ℕ} {U : List Q} {τ : ℕ}

theorem seg_births (he : Function.Injective e) : ∀ (R : List Q) (s : Q → QSt), R.Nodup →
    (∀ q ∈ R, s q = none) →
      Seg 0 1 s (fun q => if q ∈ R then live 1 (home e q) else s q)
        (births e R : List (REnt Q L))
  | [], s, _, _ => by
    refine ⟨⟨trivial, ?_⟩, by simp [births], List.Pairwise.nil, by simp [births]⟩
    funext q
    simp [prg, births]
  | q₀ :: R, s, hR, hs => by
    obtain ⟨h0, hR⟩ := List.nodup_cons.mp hR
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := seg_births he R
      (Function.update s q₀ (live (0 + 1) (home e q₀))) hR fun q hq => by
        have hne : q ≠ q₀ := fun h => h0 (h ▸ hq)
        rw [Function.update_of_ne hne]
        exact hs q (List.mem_cons_of_mem _ hq)
    refine ⟨⟨⟨hs q₀ List.mem_cons_self, h1⟩, ?_⟩, ?_, List.pairwise_cons.mpr ⟨?_, h4⟩, ?_⟩
    · refine h2.trans (funext fun q => ?_)
      by_cases hq : q = q₀
      · subst hq
        simp [h0]
      · simp [hq]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_rfl, Nat.one_pos⟩
      · exact h3 x hx
    · intro x hx _ p hp hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hne : e q₀ ≠ e q := fun h => h0 (he h ▸ hq)
      have key : ∀ q' : Q, Covers (some 2, 0, home e q') p → p.1 = e q' := fun q' h => by
        rcases h with rfl | rfl <;> simp [home, unit]
      exact hne (by exact_mod_cast (key q₀ hp).symm.trans (key q hp'))
    · intro x hx p hp
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hp with rfl | rfl <;> simp [home, unit]
      · exact h5 x hx p hp

/-- **A program that prepares a qubit at most at its first location and measures it at most at its
last one.** -/
def OneUse (P : List (L × CSSTower.Op Q)) : Prop :=
  P.Pairwise fun x y => ∀ q ∈ x.2.supp, q ∈ y.2.supp → y.2 ≠ .prep q ∧ x.2 ≠ .meas q

/-- The states of the qubits outside the register after an operation. -/
def outAfter (s : Q → QSt) : CSSTower.Op Q → Q → QSt
  | .meas q => Function.update s q (some none)
  | _ => s

theorem seg_one (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U) (hτ : 1 ≤ τ)
    (k T : ℕ) {A : Q → Bool} (l : L) (s : Q → QSt) {op : CSSTower.Op Q} {q : Q}
    (h : (op = .prep q ∧ A q = false ∧ s q = none) ∨ (op = .meas q ∧ A q = true) ∨
      (op = .wait q ∧ A q = true)) :
    Seg T (T + τ) (hst e T A s) (hst e (T + τ) (regAfter A op) (outAfter s op))
      (one e U τ k T A l op q) := by
  have h1 : Seg T (T + 1) (hst e T A s) (hst e (T + 1) (regAfter A op) (outAfter s op))
      (((none, T, home e q), op, some l, k) :: restR k e T (U.filter (off A q)) :
        List (REnt Q L)) := by
    have hsupp : op.supp = [q] := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    refine seg_slice he hU hall k ?_ rfl (fun q' hq' => ?_) (fun p hp => ?_) fun q' => ?_
    · rcases h with ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · simpa [WPre, hst, h2] using h3
      · exact ⟨rfl, by simp [hst, h2]⟩
      · simp [WPre, hst, h2]
    · obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp hq'
      have h3 : q' ≠ q := of_decide_eq_true h3
      refine ⟨by rw [hst, ite_eq_left h2], by simpa [hsupp] using h3, fun hc => ?_⟩
      rw [covers_rest] at hc
      exact h3 (home_injective he hc)
    · rw [covers_rest] at hp
      exact .inl (hp ▸ rfl)
    · by_cases hq : q' = q
      · subst hq
        rcases h with ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
          simp [hst, regAfter, outAfter, off, wpost, unit, h2]
      · rcases h with ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases hA : A q' <;>
          simp [hst, regAfter, outAfter, off, wpost, hq, hA]
  have h2 := seg_idle (L := L) he hU hall k (regAfter A op) (outAfter s op) (τ - 1) (T + 1)
  rw [show T + 1 + (τ - 1) = T + τ by omega] at h2
  exact h1.append h2 (Nat.le_succ T) (by omega)

theorem seg_two (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U)
    (k T : ℕ) {A : Q → Bool} (l : L) (s : Q → QSt) {a c : Q} (hac : a ≠ c) (ha : A a = true)
    (hc : A c = true) (hτ : 2 * gap e a c + 3 ≤ τ) :
    Seg T (T + τ) (hst e T A s) (hst e (T + τ) A s) (two e U τ k T A l a c hac) := by
  have hoff : off A a a = false := by simp [off]
  have hst_a : ∀ t, Function.update (hst e t (off A a) s) a (live t (home e a)) = hst e t A s :=
    fun t => by
      funext q
      by_cases hq : q = a
      · subst hq
        simp [hst, ha]
      · cases hA : A q <;> simp [hst, off, hq, hA]
  have hlen : (goPath e a c).length = gap e a c + 1 := by simp [goPath]
  have hlen' : (backPath e a c).length = gap e a c + 1 := by simp [backPath]
  have h1 := seg_trip (L := L) he hU hall k hoff s (goPath e a c) T (home e a)
    (okPath_goPath he hoff c)
  rw [hst_a, hlen, dest_goPath] at h1
  set t := T + (gap e a c + 1)
  have hcu : ((e c : ℤ), (1 : ℤ)) + unit (some 3) = home e c := by simp [home, unit]
  have h2 : Seg t (t + 1) (Function.update (hst e t (off A a) s) a (live t ((e c : ℤ), 1)))
      (Function.update (hst e (t + 1) (off A a) s) a (live (t + 1) ((e c : ℤ), 1)))
      (((some 3, t, ((e c : ℤ), 1)), .cnot a c hac, some l, k) ::
        restR k e t (U.filter (off (off A a) c)) : List (REnt Q L)) := by
    refine seg_slice he hU hall k ⟨by simp, Function.update_self .., ?_⟩ rfl (fun q hq => ?_)
      (fun p hp => ?_) fun q => ?_
    · rw [Function.update_of_ne hac.symm, hst, ite_eq_left (by simp [off, hc, hac.symm])]
      exact congrArg (live t) hcu.symm
    · obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp hq
      have h3 : q ≠ c := of_decide_eq_true h3
      have h4 : q ≠ a := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
      refine ⟨by rw [Function.update_of_ne h4, hst, ite_eq_left h2],
        by simp [CSSTower.Op.supp, h3, h4], fun hr => ?_⟩
      rcases hr with hr | hr
      · simp [home] at hr
      · exact h3 (home_injective he (hr.trans hcu))
    · rcases hp with rfl | rfl
      · exact .inr rfl
      · exact .inl (by simp [unit])
    · by_cases hqc : q = c
      · subst hqc
        rw [Function.update_of_ne hac.symm, hst, ite_eq_left (by simp [off, hc, hac.symm]),
          ite_eq_right (by simp [off])]
        simp [wpost, hcu]
      · by_cases hqa : q = a
        · subst hqa
          simp [off, wpost, hac]
        · cases hA : A q <;> simp [hst, off, wpost, hqa, hqc, hA]
  have h3 := seg_trip (L := L) he hU hall k hoff s (backPath e a c) (t + 1) ((e c : ℤ), 1)
    (okPath_backPath he hoff c)
  rw [hlen', dest_backPath, hst_a] at h3
  have h4 := seg_idle (L := L) he hU hall k A s (τ - (2 * gap e a c + 3))
    (t + 1 + (gap e a c + 1))
  rw [show t + 1 + (gap e a c + 1) + (τ - (2 * gap e a c + 3)) = T + τ by omega] at h4
  exact (h1.append (h2.append h3 (by omega) (by omega)) (by omega) (by omega)).append h4
    (by omega) (by omega)

/-- **The states of the qubits fit a program**: a qubit in the register is not prepared again; a
qubit outside the register is prepared at its first location, and it has not been used before or
is not used any more. -/
def Fit (A : Q → Bool) (s : Q → QSt) (P : List (L × CSSTower.Op Q)) : Prop :=
  ∀ q, (A q = true → ∀ x ∈ P, x.2 ≠ .prep q) ∧
    (A q = false → BS5Inj.FirstPrep P q ∧ (s q = none ∨ ∀ x ∈ P, q ∉ x.2.supp))

theorem firstPrep_of_notMem {q : Q} : ∀ {P : List (L × CSSTower.Op Q)},
    (∀ x ∈ P, q ∉ x.2.supp) → BS5Inj.FirstPrep P q
  | [], _ => trivial
  | x :: P, h => by
    rw [BS5Inj.firstPrep_cons_of_notMem (h x List.mem_cons_self)]
    exact firstPrep_of_notMem fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Fit.reg {A : Q → Bool} {s : Q → QSt} {x : L × CSSTower.Op Q}
    {P : List (L × CSSTower.Op Q)} (h : Fit A s (x :: P)) {q : Q} (hq : q ∈ x.2.supp)
    (hx : x.2 ≠ .prep q) : A q = true := by
  by_contra hA
  have h1 := ((h q).2 (by simpa using hA)).1
  rw [BS5Inj.FirstPrep, ite_eq_left hq] at h1
  exact hx h1

theorem Fit.tail {A : Q → Bool} {s : Q → QSt} {x : L × CSSTower.Op Q}
    {P : List (L × CSSTower.Op Q)} (ho : OneUse (x :: P)) (h : Fit A s (x :: P)) :
    Fit (regAfter A x.2) (outAfter s x.2) P := by
  have ho1 := (List.pairwise_cons.mp ho).1
  intro q
  by_cases hq : q ∈ x.2.supp
  · have hprep : ∀ y ∈ P, y.2 ≠ .prep q := fun y hy h1 =>
      (ho1 y hy q hq (by simp [h1, CSSTower.Op.supp])).1 h1
    refine ⟨fun _ => hprep, fun hA => ?_⟩
    obtain ⟨l, op⟩ := x
    have hm : op = .meas q := by
      cases op with
      | prep q' =>
        obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
        simp [regAfter] at hA
      | meas q' =>
        obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
        rfl
      | wait q' | cnot a c _ =>
        have := h.reg hq (by simp)
        simp [regAfter, this] at hA
    have hno : ∀ y ∈ P, q ∉ y.2.supp := fun y hy h1 => (ho1 y hy q hq h1).2 hm
    exact ⟨firstPrep_of_notMem hno, .inr hno⟩
  · have hA : regAfter A x.2 q = A q := by
      obtain ⟨l, op⟩ := x
      cases op <;> simp_all [regAfter, CSSTower.Op.supp]
    have hs : outAfter s x.2 q = s q := by
      obtain ⟨l, op⟩ := x
      cases op <;> simp_all [outAfter, CSSTower.Op.supp]
    rw [hA, hs]
    refine ⟨fun h1 y hy => (h q).1 h1 y (List.mem_cons_of_mem _ hy), fun h1 => ?_⟩
    obtain ⟨h2, h3⟩ := (h q).2 h1
    rw [BS5Inj.firstPrep_cons_of_notMem hq] at h2
    exact ⟨h2, h3.imp_right fun h y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **The routed program is a walk of the qubits on two lines**, and its locations at the same time
use disjoint sites. -/
theorem seg_route (he : Function.Injective e) (hU : U.Nodup) (hall : ∀ q, q ∈ U)
    (hτ : ∀ a c, 2 * gap e a c + 3 ≤ τ) (rk : L → ℕ) : ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ)
    (A : Q → Bool) (s : Q → QSt), OneUse P → Fit A s P →
      ∃ s', Seg T (T + τ * P.length) (hst e T A s) s' (route e U τ rk T A P)
  | [], T, A, s, _, _ => ⟨_, Seg.nil T _⟩
  | (l, op) :: P, T, A, s, ho, h => by
    obtain ⟨s', h1⟩ := seg_route he hU hall hτ rk P (T + τ) (regAfter A op) (outAfter s op)
      (List.pairwise_cons.mp ho).2 (h.tail ho)
    have h2 : Seg T (T + τ) (hst e T A s) (hst e (T + τ) (regAfter A op) (outAfter s op))
        (rblk e U τ (rk l + 1) T A l op) := by
      have hτ1 : ∀ q : Q, 1 ≤ τ := fun q => by have := hτ q q; omega
      cases op with
      | prep q =>
        have hA : A q = false := by
          by_contra hA
          exact (h q).1 (by simpa using hA) _ List.mem_cons_self rfl
        refine seg_one he hU hall (hτ1 q) _ T l s (.inl ⟨rfl, hA, ?_⟩)
        exact (((h q).2 hA).2).resolve_right fun h1 =>
          h1 _ List.mem_cons_self (by simp [CSSTower.Op.supp])
      | meas q =>
        exact seg_one he hU hall (hτ1 q) _ T l s (.inr (.inl ⟨rfl, h.reg (q := q)
          (by simp [CSSTower.Op.supp]) (by simp)⟩))
      | wait q =>
        exact seg_one he hU hall (hτ1 q) _ T l s (.inr (.inr ⟨rfl, h.reg (q := q)
          (by simp [CSSTower.Op.supp]) (by simp)⟩))
      | cnot a c hac =>
        exact seg_two he hU hall _ T l s hac (h.reg (q := a) (by simp [CSSTower.Op.supp])
          (by simp)) (h.reg (q := c) (by simp [CSSTower.Op.supp]) (by simp)) (hτ a c)
    refine ⟨s', ?_⟩
    rw [show T + τ + τ * P.length = T + τ * ((l, op) :: P).length by simp; ring] at h1
    exact h2.append h1 (Nat.le_add_right _ _) (by simp; nlinarith [Nat.zero_le (τ * P.length)])

end Route

end Grid

end AGP
