/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.SpreadGadgets
import FTQCLean.FT.Tower.BitThreshold

/-!
# An unconditional local-architecture threshold: the concatenated bit tower on two lines

Gottesman's Sections 15.2.1–15.2.3 make a concatenated protocol local: every gate between two
qubits is preceded by SWAP gates that bring the qubits together and followed by SWAP gates that
take them back, and the SWAP gates run through ancillas reserved for them (the safe SWAP of
Figure 11.2, the second line of Figure 15.3), so that a fault in a SWAP gate damages at most one
data qubit, which belongs to the gate. The threshold theorems of
`FTQCLean.FT.Assumptions.LocalArchitecture` (`strip_toleratesRate_localTower`) and
`FTQCLean.FT.Assumptions.SelfSimilarLayout` (`strip_toleratesRate_selfSimilar`) are stated in the
additive Pauli-frame model, in which a location acts linearly on frames. In that model an error
correction with classical feedback is not a location (its correction is a non-linear function of
the frame), and the level reductions `R k` of those theorems are hypotheses that the library does
not instantiate. This file proves the local threshold in a circuit model where the level
reductions are constructed: the bit circuits of `FTQCLean.FT.Tower.Circuit`,
concatenated with the repetition code of length `2 t + 1` (`BitTower.ft`), whose every level is
an unconditional `LevelReduction` (`BitTower.levelReduction`). No hypothesis on the levels
remains.

## The construction

* **Routed blocks** (`LocalBitTower.routed`). A two-bit gate on the data bits `a`, `b` placed on
  the wires `home a`, `home b` becomes: SWAP gates moving the content of `home b` along a walk
  `q₁, …, qₘ`, the gate on `home a` and `qₘ`, and the same SWAP gates in reverse order. Each SWAP
  gate records the wire `qᵢ` whose content it moves out of the way (its *occupant*).
  `routed_x_of_notMem`, `routed_x_occupant`, `routed_ideal`: whatever the faults, wires off the
  walk are untouched; the content of an occupant is restored when the two SWAP gates that move it
  are not faulty; without faults the block is the gate.
* **The conversion** (`LocalBitTower.conv`). Every location of a bit circuit `D` is replaced by its
  block on the physical bits `P`; one-bit locations and measurements are placed on the home wire
  of their bit. The conversion is again a bit circuit, so `FT` can be applied to it.
* **Safe layouts** (`LocalBitTower.SafeLayout`): the walks avoid the home wires of all data bits.
  Then the conversion is a `LocationRefinement` of `D` (`LocalBitTower.refinement`, Gottesman's
  argument of Section 15.2.1): a fault anywhere in the block of a location acts as a fault of that
  location, since the SWAP gates touch no other data bit. The fiber of a location is its block.
* **Two lines of bits** (`LocalBitTower.stripConv`): data bit `q` at `(pos q, false)` on the
  bottom line, the top line `(j, true)` reserved for SWAP gates. To bring `b` next to `a`, `b`
  steps up and walks along the top line to `(pos a, true)`: `1 + |pos a - pos b|` SWAP gates.
  Every two-bit location of the result acts on a vertical pair `(j, false), (j, true)` or on
  neighbours `(j, true), (j ± 1, true)` of the top line (`StripNN`): nearest neighbours on two
  lines offset by half a site (`Geometry.StripAdj`, Figure 15.3), and on a `2 × N` patch of the
  square lattice (`Geometry.GridAdj`, Figure 15.2).
* **The self-similar tower** (`LocalBitTower.tower`): `C_{k+1}` is the strip conversion of
  `FT(C_k)`, the bit `(q, i)` of `FT(C_k)` placed at `n · pos q + i`, so that the block of a bit
  of level `k` occupies `n` consecutive sites (Figure 15.3). Since the two-bit locations of a
  converted level act at distance at most `2`, the transversal gates of the next level act at
  distance at most `2 n`, and every block of every level has at most `A = 4 n + 3` locations
  (`2 n r₀ + 3` at the first level, `r₀` the range of the logical circuit).

## Main results

* `LocalBitTower.tower_toleratesRate`: **the local threshold, unconditionally.** For every bit
  circuit `C` with gates of range at most `r₀`, every `t ≥ 1` and every `p ≥ 0` with
  `C(A₀, t + 1) A^(t + 1) p^t < 1`, `A₀ = 9 (2 t + 1)` (the exRecs of `FT`) and
  `A = 2 (2 t + 1) max r₀ 2 + 3` (the routed blocks), the local tower tolerates the rate `p`.
* `LocalBitTower.local_toleratesRate_three`: for `t = 1` and a logical circuit laid out on the
  two lines (`r₀ ≤ 2`), every rate `p < 1 / 78975 = 1 / (C(27, 2) · 15²)` is tolerated: the
  threshold `p_th / A²` of Section 15.2.3 with `p_th = 1 / 351` and `A = 15`.
* `LocalBitTower.isNN_tower`: every two-bit location of every level `k ≥ 1` acts on nearest
  neighbours of the two lines (and of the square lattice).
* `LocalBitTower.localize_toleratesRate`: any bit circuit `C` is first converted to the two lines
  (the logical level, `stripConv C`, has the ideal outcome of `C`: `noisy_stripConv_ideal`), and
  the local tower above it tolerates every rate below `1 / 78975` for `t = 1`.

## Restrictions (explicit)

* The bit-flip model of `FTQCLean.FT.Tower.Circuit` (classical reading: von Neumann's noisy
  circuits; quantum reading: computational-basis circuits with bit-flip faults). The local
  architecture is the same for a quantum code, but the unconditional level reductions of the
  library for quantum codes (`FTQCLean.FT.Tower.QuantumThreshold`) are for a different circuit
  class; their conversion is not done here.
* Classical processing (controls, majority votes) is noiseless and non-local, as in the book.
* The bound `A` is crude: the blocks of SWAP gates are not shared between gates, and the
  physical layout encodes the ancillas of the top line at the next level as well.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.1 (safe SWAP gates, Figure 11.2), Section 15.2.2 (Figures 15.2, 15.3),
Section 15.2.3 (the threshold `p_th / A²`), with Definitions 10.6, 14.9 and Theorem 10.4.
-/

open Finset BitTower

namespace LocalBitTower

/-! ### SWAP gates and gates on wires -/

section Instrs

variable {P K : Type} [DecidableEq P]

/-- The SWAP gate on the wires `u` and `v` (a wait location if `u = v`). -/
def swapI (u v : P) : Instr P K :=
  if h : u = v then .wait u else .swap u v h

/-- The two-bit gate `g` on the wires `u` and `v` (a wait location if `u = v`). -/
def gateI (u v : P) (g : Bool → Bool → Bool × Bool) : Instr P K :=
  if h : u = v then .wait u else .gate2 u v h g

/-- A location that is not a measurement. -/
def NoMeas : Instr P K → Prop
  | .meas _ _ => False
  | _ => True

theorem noMeas_swapI (u v : P) : NoMeas (swapI u v : Instr P K) := by
  unfold swapI; split_ifs <;> trivial

theorem noMeas_gateI (u v : P) (g : Bool → Bool → Bool × Bool) :
    NoMeas (gateI u v g : Instr P K) := by
  unfold gateI; split_ifs <;> trivial

variable [DecidableEq K]

/-- A location that is not a measurement does not write the register. -/
theorem apply_r_of_noMeas {ins : Instr P K} (h : NoMeas ins) (o : Option Fault) (s : St P K) :
    (ins.apply o s).r = s.r := by
  cases ins <;> cases o <;> first | exact absurd h id | rfl

omit [DecidableEq K] in
theorem supp_swapI (u v : P) : ∀ z ∈ (swapI u v : Instr P K).supp, z = u ∨ z = v := by
  unfold swapI; split_ifs <;> simp [Instr.wait, Instr.swap, Instr.supp]

omit [DecidableEq K] in
theorem supp_gateI (u v : P) (g : Bool → Bool → Bool × Bool) :
    ∀ z ∈ (gateI u v g : Instr P K).supp, z = u ∨ z = v := by
  unfold gateI; split_ifs <;> simp [Instr.wait, Instr.supp]

/-- A location leaves the bits off its support alone. -/
theorem apply_x_of_notMem {ins : Instr P K} {z : P} (h : z ∉ ins.supp) (o : Option Fault)
    (s : St P K) : (ins.apply o s).x z = s.x z :=
  Instr.applyC_x_of_notMem h o s.r s

theorem swapI_none {u v : P} (h : u ≠ v) (s : St P K) :
    ((swapI u v : Instr P K).apply none s).x =
      Function.update (Function.update s.x u (s.x v)) v (s.x u) := by
  simp [swapI, h, Instr.swap, Instr.apply, Instr.applyC, Instr.qact]

theorem swapI_some {u v : P} (h : u ≠ v) (w : Fault) (s : St P K) :
    ((swapI u v : Instr P K).apply (some w) s).x =
      Function.update (Function.update s.x u w.1) v w.2 := by
  simp [swapI, h, Instr.swap, Instr.apply, Instr.applyC, Instr.qfault]

theorem gateI_none {u v : P} (h : u ≠ v) (g : Bool → Bool → Bool × Bool) (s : St P K) :
    ((gateI u v g : Instr P K).apply none s).x =
      Function.update (Function.update s.x u (g (s.x u) (s.x v)).1) v (g (s.x u) (s.x v)).2 := by
  simp [gateI, h, Instr.apply, Instr.applyC, Instr.qact]

end Instrs

/-! ### Runs of lists of locations -/

section Runs

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- A run leaves alone the bits outside the supports of its locations. -/
theorem run_x_of_notMem {l : List (L × Instr Q K)} {z : Q} (h : ∀ x ∈ l, z ∉ x.2.supp)
    (F : L → Option Fault) (s : St Q K) : (run l F s).x z = s.x z := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact apply_x_of_notMem (h x List.mem_cons_self) _ _

/-- A run without measurements leaves the register alone. -/
theorem run_r_of_noMeas {l : List (L × Instr Q K)} (h : ∀ x ∈ l, NoMeas x.2)
    (F : L → Option Fault) (s : St Q K) : (run l F s).r = s.r := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact apply_r_of_noMeas (h x List.mem_cons_self) _ _

/-- Relabelling the locations of a run: `run` of `l` with labels `(l₀, y)` and faults `F` is the
run of `l` with the faults `F (l₀, ·)`. -/
theorem run_map_label {L' : Type} (l₀ : L') (X : List (L × Instr Q K))
    (F : L' × L → Option Fault) (s : St Q K) :
    run (X.map fun y => ((l₀, y.1), y.2)) F s = run X (fun y => F (l₀, y)) s := by
  induction X generalizing s with
  | nil => rfl
  | cons x X ih => rw [List.map_cons, run_cons, run_cons, ih]

end Runs

/-! ### Labelled blocks and routed gates -/

section Routed

variable {P K : Type}

/-- The locations of a block, labelled by their position (from `n`) and their occupant. -/
def labBlock : List (Instr P K × Option P) → ℕ → List ((ℕ × Option P) × Instr P K)
  | [], _ => []
  | y :: B, n => ((n, y.2), y.1) :: labBlock B (n + 1)

@[simp]
theorem labBlock_nil (n : ℕ) : labBlock ([] : List (Instr P K × Option P)) n = [] := rfl

@[simp]
theorem labBlock_cons (y : Instr P K × Option P) (B : List (Instr P K × Option P)) (n : ℕ) :
    labBlock (y :: B) n = ((n, y.2), y.1) :: labBlock B (n + 1) := rfl

theorem labBlock_append (B B' : List (Instr P K × Option P)) (n : ℕ) :
    labBlock (B ++ B') n = labBlock B n ++ labBlock B' (n + B.length) := by
  induction B generalizing n with
  | nil => simp
  | cons y B ih =>
    rw [List.cons_append, labBlock_cons, labBlock_cons, ih, List.length_cons, List.cons_append]
    congr 3
    omega

theorem length_labBlock (B : List (Instr P K × Option P)) (n : ℕ) :
    (labBlock B n).length = B.length := by
  induction B generalizing n with
  | nil => rfl
  | cons y B ih => simp [ih]

theorem mem_labBlock {B : List (Instr P K × Option P)} {n : ℕ}
    {x : (ℕ × Option P) × Instr P K} (h : x ∈ labBlock B n) :
    (x.2, x.1.2) ∈ B ∧ n ≤ x.1.1 ∧ x.1.1 < n + B.length := by
  induction B generalizing n with
  | nil => simp at h
  | cons y B ih =>
    rw [labBlock_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, le_rfl, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, by omega, by simp; omega⟩

theorem nodup_labBlock (B : List (Instr P K × Option P)) (n : ℕ) :
    ((labBlock B n).map Prod.fst).Nodup := by
  induction B generalizing n with
  | nil => simp
  | cons y B ih =>
    rw [labBlock_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih (n + 1)⟩
    obtain ⟨x, hx, hx'⟩ := List.mem_map.mp h
    have := (mem_labBlock hx).2.1
    rw [hx'] at this
    simp at this

variable [DecidableEq P]

/-- **The routed block of a two-bit gate** `g` with first bit on the wire `ha`: the content of
the wire `p` (the second bit) is moved by SWAP gates along the walk `qs`, the gate acts on `ha`
and the end of the walk, and the SWAP gates are undone. Every SWAP gate records the wire whose
content it moves out of the way. -/
def routed (ha : P) (g : Bool → Bool → Bool × Bool) : P → List P → List (Instr P K × Option P)
  | p, [] => [(gateI ha p g, none)]
  | p, q :: qs => (swapI p q, some q) :: (routed ha g q qs ++ [(swapI p q, some q)])

theorem length_routed (ha : P) (g : Bool → Bool → Bool × Bool) (p : P) (qs : List P) :
    (routed (K := K) ha g p qs).length = 2 * qs.length + 1 := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp [routed, ih]; ring

theorem noMeas_routed (ha : P) (g : Bool → Bool → Bool × Bool) (p : P) (qs : List P) :
    ∀ y ∈ (routed (K := K) ha g p qs), NoMeas y.1 := by
  induction qs generalizing p with
  | nil => simp [routed, noMeas_gateI]
  | cons q qs ih =>
    intro y hy
    simp only [routed, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact noMeas_swapI _ _
    · exact ih q y hy
    · exact noMeas_swapI _ _

/-- The locations of a routed block act on `ha`, `p` and the walk. -/
theorem supp_routed (ha : P) (g : Bool → Bool → Bool × Bool) (p : P) (qs : List P) :
    ∀ y ∈ (routed (K := K) ha g p qs), ∀ z ∈ y.1.supp, z = ha ∨ z ∈ p :: qs := by
  induction qs generalizing p with
  | nil =>
    intro y hy z hz
    simp only [routed, List.mem_singleton] at hy
    subst hy
    rcases supp_gateI ha p g z hz with h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ List.mem_cons_self)
  | cons q qs ih =>
    intro y hy z hz
    simp only [routed, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · rcases supp_swapI p q z hz with h | h <;> simp [h]
    · rcases ih q y hy z hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases supp_swapI p q z hz with h | h <;> simp [h]

/-- The two-bit locations of a routed block are the SWAP gates of the walk and the gate on `ha`
and the end of the walk. -/
theorem gate2_mem_routed (ha : P) (g : Bool → Bool → Bool × Bool) (p : P) (qs : List P) :
    ∀ y ∈ (routed (K := K) ha g p qs), ∀ u v h g', y.1 = .gate2 u v h g' →
      (u, v) ∈ LocalFrame.walkSwaps p qs ∨ (u = ha ∧ v = LocalFrame.walkEnd p qs) := by
  induction qs generalizing p with
  | nil =>
    intro y hy u v h g' hy'
    simp only [routed, List.mem_singleton] at hy
    subst hy
    unfold gateI at hy'
    split_ifs at hy' with hh
    · simp [Instr.wait] at hy'
    · simp only [Instr.gate2.injEq] at hy'
      exact Or.inr ⟨hy'.1.symm, hy'.2.1.symm⟩
  | cons q qs ih =>
    intro y hy u v h g' hy'
    have hs : ∀ (x : Instr P K), x = swapI p q → x = .gate2 u v h g' → (u, v) = (p, q) := by
      intro _ hx hx'
      subst hx
      unfold swapI at hx'
      split_ifs at hx' with hh
      · simp [Instr.wait] at hx'
      · simp only [Instr.swap, Instr.gate2.injEq] at hx'
        rw [hx'.1, hx'.2.1]
    simp only [routed, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact Or.inl (by rw [hs _ rfl hy']; simp [LocalFrame.walkSwaps])
    · rcases ih q y hy u v h g' hy' with h1 | h1
      · exact Or.inl (by simp [LocalFrame.walkSwaps, h1])
      · exact Or.inr (by simpa [LocalFrame.walkEnd] using h1)
    · exact Or.inl (by rw [hs _ rfl hy']; simp [LocalFrame.walkSwaps])

theorem labBlock_routed_cons (ha : P) (g : Bool → Bool → Bool × Bool) (p q : P) (qs : List P)
    (n : ℕ) :
    labBlock (routed (K := K) ha g p (q :: qs)) n =
      ((n, some q), swapI p q) :: (labBlock (routed ha g q qs) (n + 1) ++
        [((n + 1 + (2 * qs.length + 1), some q), swapI p q)]) := by
  rw [routed, labBlock_cons, labBlock_append, length_routed]
  rfl

variable [DecidableEq K] (ha : P) (g : Bool → Bool → Bool × Bool)

/-- **A routed block leaves the wires off its walk alone**, whatever its faults. -/
theorem routed_x_of_notMem (p : P) (qs : List P) (n : ℕ) (o : ℕ × Option P → Option Fault)
    (s : St P K) {z : P} (hza : z ≠ ha) (hz : z ∉ p :: qs) :
    (run (labBlock (routed ha g p qs) n) o s).x z = s.x z := by
  refine run_x_of_notMem (fun x hx hzx => ?_) o s
  have h1 := (mem_labBlock hx).1
  rcases supp_routed ha g p qs _ h1 z hzx with h | h
  · exact hza h
  · exact hz h

/-- A routed block does not write the register. -/
theorem routed_r (p : P) (qs : List P) (n : ℕ) (o : ℕ × Option P → Option Fault) (s : St P K) :
    (run (labBlock (routed ha g p qs) n) o s).r = s.r :=
  run_r_of_noMeas (fun _ hx => noMeas_routed ha g p qs _ (mem_labBlock hx).1) o s

/-- **The content of an occupant is restored** when the SWAP gates that move it (those recording
it as their occupant) are not faulty, whatever the other faults. -/
theorem routed_x_occupant (p : P) (qs : List P) (hnd : (ha :: p :: qs).Nodup) {c : P}
    (hc : c ∈ qs) (n : ℕ) (o : ℕ × Option P → Option Fault) (ho : ∀ k, o (k, some c) = none)
    (s : St P K) : (run (labBlock (routed ha g p qs) n) o s).x c = s.x c := by
  induction qs generalizing p n s with
  | nil => simp at hc
  | cons q qs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hap, haq, haqs⟩, ⟨hpq, hpqs⟩, hqqs, hqs⟩ := hnd
    rw [labBlock_routed_cons, run_cons, run_append]
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [run_cons, run_nil, ho, swapI_none hpq, Function.update_self,
        routed_x_of_notMem ha g c qs _ o _ (Ne.symm hap) (by simp [hpq, hpqs]), ho,
        swapI_none hpq, Function.update_of_ne hpq, Function.update_self]
    · set s1 := (swapI p q : Instr P K).apply (o (n, some q)) s
      have hcp : c ≠ p := fun h => hpqs (h ▸ hc')
      have hcq : c ≠ q := fun h => hqqs (h ▸ hc')
      rw [run_cons, run_nil, apply_x_of_notMem]
      · rw [ih q (by simp [haq, haqs, hqqs, hqs]) hc' (n + 1) s1]
        exact apply_x_of_notMem (fun h => by rcases supp_swapI p q c h with h | h <;> contradiction)
          _ _
      · exact fun h => by rcases supp_swapI p q c h with h | h <;> contradiction

/-- **Without faults a routed block is its gate**: the gate `g` on the contents of `ha` and `p`,
every other wire unchanged. -/
theorem routed_ideal (p : P) (qs : List P) (hnd : (ha :: p :: qs).Nodup) (n : ℕ)
    (o : ℕ × Option P → Option Fault) (ho : ∀ y, o y = none) (s : St P K) :
    (run (labBlock (routed ha g p qs) n) o s).x ha = (g (s.x ha) (s.x p)).1 ∧
      (run (labBlock (routed ha g p qs) n) o s).x p = (g (s.x ha) (s.x p)).2 ∧
      ∀ z, z ≠ ha → z ≠ p → (run (labBlock (routed ha g p qs) n) o s).x z = s.x z := by
  induction qs generalizing p n s with
  | nil =>
    have hap : ha ≠ p := by simpa using hnd
    simp only [routed, labBlock_cons, labBlock_nil, run_cons, run_nil, ho, gateI_none hap]
    refine ⟨?_, ?_, fun z hza hzp => ?_⟩
    · rw [Function.update_of_ne hap, Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne hzp, Function.update_of_ne hza]
  | cons q qs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hap, haq, haqs⟩, ⟨hpq, hpqs⟩, hqqs, hqs⟩ := hnd
    rw [labBlock_routed_cons, run_cons, run_append, run_cons, run_nil, ho, ho]
    set s1 := (swapI p q : Instr P K).apply none s with hs1
    have hs1x : s1.x = Function.update (Function.update s.x p (s.x q)) q (s.x p) :=
      swapI_none hpq s
    obtain ⟨i1, i2, i3⟩ := ih q (by simp [haq, haqs, hqqs, hqs]) (n + 1) s1
    set s2 := run (labBlock (routed ha g q qs) (n + 1)) o s1
    have e1 : s1.x ha = s.x ha := by
      rw [hs1x, Function.update_of_ne haq, Function.update_of_ne hap]
    have e2 : s1.x q = s.x p := by rw [hs1x, Function.update_self]
    have e3 : s1.x p = s.x q := by rw [hs1x, Function.update_of_ne hpq, Function.update_self]
    rw [swapI_none hpq]
    refine ⟨?_, ?_, fun z hza hzp => ?_⟩
    · rw [Function.update_of_ne haq, Function.update_of_ne hap, i1, e1, e2]
    · rw [Function.update_of_ne hpq, Function.update_self, i2, e1, e2]
    · by_cases hzq : z = q
      · subst hzq
        rw [Function.update_self, i3 p (Ne.symm hap) hpq, e3]
      · rw [Function.update_of_ne hzq, Function.update_of_ne hzp, i3 z hza hzq, hs1x,
          Function.update_of_ne hzq, Function.update_of_ne hzp]

end Routed

/-! ### The conversion of a bit circuit -/

section Conv

variable {Q P K L : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq K] [DecidableEq L]

/-- **The block replacing a location**: a one-bit location or a measurement on the home wire of
its bit, a two-bit gate routed along the walk `path a b` from the home wire of `b`. -/
def blockOf (home : Q ↪ P) (path : Q → Q → List P) : Instr Q K → List (Instr P K × Option P)
  | .gate q f => [(.gate (home q) f, none)]
  | .gate2 a b _ g => routed (home a) g (home b) (path a b)
  | .meas q c => [(.meas (home q) c, none)]

/-- The program of the converted circuit, with the labels `(l, k, occupant)`: the location `k`
of the block of the location `l`. -/
def rawProg (home : Q ↪ P) (path : Q → Q → List P) (prog : List (L × Instr Q K)) :
    List ((L × ℕ × Option P) × Instr P K) :=
  prog.flatMap fun x => (labBlock (blockOf home path x.2) 0).map fun y => ((x.1, y.1), y.2)

omit [DecidableEq Q] [DecidableEq K] [DecidableEq L] in
theorem mem_rawProg {home : Q ↪ P} {path : Q → Q → List P} {prog : List (L × Instr Q K)}
    {y : (L × ℕ × Option P) × Instr P K} (h : y ∈ rawProg home path prog) :
    ∃ x ∈ prog, ∃ z ∈ labBlock (blockOf home path x.2) 0, y = ((x.1, z.1), z.2) := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact ⟨x, hx, z, hz, rfl⟩

omit [DecidableEq Q] [DecidableEq P] [DecidableEq K] in
theorem labBlock_label_unique {B : List (Instr P K × Option P)} {n : ℕ}
    {y y' : (ℕ × Option P) × Instr P K} (hy : y ∈ labBlock B n) (hy' : y' ∈ labBlock B n)
    (h : y.1.1 = y'.1.1) : y = y' := by
  induction B generalizing n with
  | nil => simp at hy
  | cons b B ih =>
    rw [labBlock_cons, List.mem_cons] at hy hy'
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · rfl
    · have := (mem_labBlock hy').2.1; simp only at h; omega
    · have := (mem_labBlock hy).2.1; simp only at h; omega
    · exact ih hy hy'

omit [DecidableEq Q] [DecidableEq K] [DecidableEq L] in
theorem nodup_rawProg (home : Q ↪ P) (path : Q → Q → List P) {prog : List (L × Instr Q K)}
    (hP : (prog.map Prod.fst).Nodup) : ((rawProg home path prog).map Prod.fst).Nodup := by
  rw [rawProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [List.map_map]
    have h := nodup_labBlock (blockOf home path x.2) 0
    have : (labBlock (blockOf home path x.2) 0).map (Prod.fst ∘ fun y => ((x.1, y.1), y.2)) =
        ((labBlock (blockOf home path x.2) 0).map Prod.fst).map (Prod.mk x.1) := by
      rw [List.map_map]; rfl
    rw [this]
    exact h.map (Prod.mk_right_injective x.1)
  · have hpw : prog.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
    refine hpw.imp fun {x y} hne z hz hz' => hne ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨w', hw', he⟩ := List.mem_map.mp hz'
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw
    obtain ⟨u', -, rfl⟩ := List.mem_map.mp hw'
    exact (congrArg Prod.fst he).symm

omit [DecidableEq Q] [DecidableEq P] [DecidableEq K] [DecidableEq L] in
/-- A run of a program relabelled into a finite set of labels. -/
theorem run_pmap {α : Type} [DecidableEq α] [DecidableEq Q] [DecidableEq K] {S : Finset α}
    (l : List (α × Instr Q K)) (H : ∀ y ∈ l, y.1 ∈ S) (F : S → Option Fault) (s : St Q K) :
    run (l.pmap (fun y (h : y.1 ∈ S) => ((⟨y.1, h⟩ : S), y.2)) H) F s =
      run l (fun y => if h : y ∈ S then F ⟨y, h⟩ else none) s := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    rw [List.pmap_cons, run_cons, run_cons, ih, dite_eq_left (H y List.mem_cons_self)]

variable {Out : Type}

/-- The labels of the converted circuit. -/
abbrev Lab (D : BitCircuit Out) (home : D.Q ↪ P) (path : D.Q → D.Q → List P) : Finset
    (D.L × ℕ × Option P) :=
  ((rawProg home path D.prog).map Prod.fst).toFinset

/-- **The conversion of a bit circuit** `D` to the physical bits `P`: every location is replaced
by its block (`blockOf`); the register and the readout are those of `D`. -/
def conv [Fintype P] (D : BitCircuit Out) (home : D.Q ↪ P) (path : D.Q → D.Q → List P) :
    BitCircuit Out where
  Q := P
  K := D.K
  L := Lab D home path
  prog := (rawProg home path D.prog).pmap (fun y h => ((⟨y.1, h⟩ : Lab D home path), y.2))
    fun _ hy => List.mem_toFinset.mpr (List.mem_map_of_mem hy)
  nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    convert nodup_rawProg home path D.nodup using 1
    simp [List.map_pmap]
  complete l := by
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp (List.mem_toFinset.mp l.property)
    refine List.mem_map.mpr ⟨(l, y.2), List.mem_pmap.mpr ⟨y, hy, ?_⟩, rfl⟩
    congr 1
    exact Subtype.ext hyl
  readout := D.readout

theorem run_conv [Fintype P] (D : BitCircuit Out) (home : D.Q ↪ P) (path : D.Q → D.Q → List P)
    (F : (conv D home path).L → Option Fault) (s : St P D.K) :
    run (conv D home path).prog F s =
      run (rawProg home path D.prog) (fun y => if h : y ∈ Lab D home path then F ⟨y, h⟩
        else none) s :=
  run_pmap _ _ F s

end Conv

/-! ### Safe layouts: the conversion is a location refinement -/

section Safe

variable {Q P K L : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq K] [DecidableEq L]

/-- **A safe layout for a program**: for every two-bit gate on `a` and `b`, the home wires of `a`
and `b` and the walk are pairwise distinct, and the walk avoids the home wires of all bits (it
runs through wires reserved for SWAP gates, Gottesman, Section 15.2.1). -/
def SafeFor (home : Q ↪ P) (path : Q → Q → List P) (prog : List (L × Instr Q K)) : Prop :=
  ∀ x ∈ prog, ∀ a b h g, x.2 = .gate2 a b h g →
    (home a :: home b :: path a b).Nodup ∧ ∀ d, home d ∉ path a b

/-- **One block of a safe layout acts as its location**: the home wires carry the bits of the
coarse location, made faulty (with the outputs read off the block) if one location of the block
is faulty. -/
theorem block_step (home : Q ↪ P) (path : Q → Q → List P) (ins : Instr Q K)
    (hsafe : ∀ a b h g, ins = .gate2 a b h g →
      (home a :: home b :: path a b).Nodup ∧ ∀ d, home d ∉ path a b)
    (o : ℕ × Option P → Option Fault) (s' : St P K) (s : St Q K)
    (hx : ∀ q, s'.x (home q) = s.x q) (hr : s'.r = s.r) :
    ∃ v : Option Fault, (v ≠ none → ∃ y, o y ≠ none) ∧
      (∀ q, (run (labBlock (blockOf home path ins) 0) o s').x (home q) = (ins.apply v s).x q) ∧
      (run (labBlock (blockOf home path ins) 0) o s').r = (ins.apply v s).r := by
  cases ins with
  | gate q f =>
    refine ⟨o (0, none), fun h => ⟨_, h⟩, ?_⟩
    rcases ho : o (0, none) with _ | w <;> refine ⟨fun q' => ?_, ?_⟩ <;>
      simp [blockOf, ho, Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, Instr.ract,
        Instr.rfault, Function.update_apply, home.injective.eq_iff, hx, hr]
  | meas q c =>
    refine ⟨o (0, none), fun h => ⟨_, h⟩, ?_⟩
    rcases ho : o (0, none) with _ | w <;> refine ⟨fun q' => ?_, ?_⟩ <;>
      simp [blockOf, ho, Instr.apply, Instr.applyC, Instr.qact, Instr.qfault, Instr.ract,
        Instr.rfault, Function.update_apply, home.injective.eq_iff, hx, hr]
  | gate2 a b hab g =>
    obtain ⟨hnd, havoid⟩ := hsafe a b hab g rfl
    have hr' := routed_r (home a) g (home b) (path a b) 0 o s'
    simp only [blockOf]
    by_cases hall : ∀ y, o y = none
    · obtain ⟨i1, i2, i3⟩ := routed_ideal (home a) g (home b) (path a b) hnd 0 o hall s'
      refine ⟨none, fun h => absurd rfl h, fun q => ?_, ?_⟩
      · simp only [Instr.apply, Instr.applyC, Instr.qact]
        by_cases hqb : q = b
        · subst hqb
          rw [i2, Function.update_self, hx, hx]
        · by_cases hqa : q = a
          · subst hqa
            rw [i1, Function.update_of_ne hqb, Function.update_self, hx, hx]
          · rw [i3 _ (fun h => hqa (home.injective h)) (fun h => hqb (home.injective h)),
              Function.update_of_ne hqb, Function.update_of_ne hqa, hx]
      · rw [hr']; exact hr
    · simp only [not_forall] at hall
      set fin := run (labBlock (routed (home a) g (home b) (path a b)) 0) o s'
      refine ⟨some (fin.x (home a), fin.x (home b)), fun _ => hall, fun q => ?_, ?_⟩
      · simp only [Instr.apply, Instr.applyC, Instr.qfault]
        by_cases hqb : q = b
        · subst hqb
          rw [Function.update_self]
        · by_cases hqa : q = a
          · subst hqa
            rw [Function.update_of_ne hqb, Function.update_self]
          · rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
            refine (routed_x_of_notMem (home a) g (home b) (path a b) 0 o s'
              (fun h => hqa (home.injective h)) ?_).trans (hx q)
            simp only [List.mem_cons, not_or]
            exact ⟨fun h => hqb (home.injective h), havoid q⟩
      · rw [hr']; exact hr

omit [DecidableEq L] in
/-- **The simulation by a safe layout** (Lemma 14.5 for a location refinement): for every choice
of faults of the converted program there are faults of the original program, at locations whose
block contains a faulty location, under which the home wires carry the bits of the original run
and the registers agree. -/
theorem exists_coarse (home : Q ↪ P) (path : Q → Q → List P) :
    ∀ (prog : List (L × Instr Q K)), (prog.map Prod.fst).Nodup → SafeFor home path prog →
      ∀ (F : L × ℕ × Option P → Option Fault) (s' : St P K) (s : St Q K),
        (∀ q, s'.x (home q) = s.x q) → s'.r = s.r →
        ∃ Fc : L → Option Fault, (∀ l, Fc l ≠ none → ∃ y, F (l, y) ≠ none) ∧
          (∀ q, (run (rawProg home path prog) F s').x (home q) = (run prog Fc s).x q) ∧
          (run (rawProg home path prog) F s').r = (run prog Fc s).r
  | [], _, _, _, s', s, hx, hr => ⟨fun _ => none, fun _ h => absurd rfl h, hx, hr⟩
  | x :: prog, hnd, hsafe, F, s', s, hx, hr => by
    classical
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨v, hv, hx1, hr1⟩ := block_step home path x.2
      (fun a b h g he => hsafe x List.mem_cons_self a b h g he) (fun y => F (x.1, y)) s' s hx hr
    obtain ⟨Fc, hFc, hx2, hr2⟩ := exists_coarse home path prog hnd.2
      (fun y hy => hsafe y (List.mem_cons_of_mem _ hy)) F _ _ hx1 hr1
    have hrun : run (x :: prog) (Function.update Fc x.1 v) s = run prog Fc (x.2.apply v s) := by
      rw [run_cons, Function.update_self]
      exact run_congr (fun y hy => Function.update_of_ne
        (fun h => hnd.1 (by rw [← h]; exact List.mem_map_of_mem hy)) _ _) _
    have hraw : rawProg home path (x :: prog) =
        (labBlock (blockOf home path x.2) 0).map (fun y => ((x.1, y.1), y.2)) ++
          rawProg home path prog := rfl
    refine ⟨Function.update Fc x.1 v, fun l hl => ?_, fun q => ?_, ?_⟩
    · by_cases hlx : l = x.1
      · subst hlx
        rw [Function.update_self] at hl
        exact hv hl
      · rw [Function.update_of_ne hlx] at hl
        exact hFc l hl
    · rw [hrun, hraw, run_append, run_map_label]
      exact hx2 q
    · rw [hrun, hraw, run_append, run_map_label]
      exact hr2

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The conversion by a safe layout is a location refinement** (Gottesman, Section 15.2.1): a
location of the converted circuit is attributed to the location whose block it belongs to, and
a fault in it acts as a fault of that location. The field `sim` is proved. -/
noncomputable def refinement [Fintype P] (D : BitCircuit Out) (home : D.Q ↪ P)
    (path : D.Q → D.Q → List P) (hsafe : SafeFor home path D.prog) :
    LocationRefinement (noisy (conv D home path)) (noisy D) where
  parent y := y.val.1
  sim {Φ} F := by
    classical
    obtain ⟨Fc, hFc, -, hr⟩ := exists_coarse home path D.prog D.nodup hsafe
      (fun y => if h : y ∈ Lab D home path then F.val ⟨y, h⟩ else none) St.init St.init
      (fun _ => rfl) rfl
    refine ⟨⟨Fc, fun l hl => ?_⟩, ?_⟩
    · by_contra hne
      obtain ⟨y, hy⟩ := hFc l hne
      by_cases hmem : (l, y) ∈ Lab D home path
      · rw [dite_eq_left hmem] at hy
        by_cases hΦ : (⟨(l, y), hmem⟩ : (conv D home path).L) ∈ Φ
        · exact hl (mem_image.mpr ⟨_, hΦ, rfl⟩)
        · exact hy (F.property _ hΦ)
      · rw [dite_eq_right hmem] at hy
        exact hy rfl
    · have h1 := run_conv D home path F.val St.init
      change PauliFrame.pointDistOn (D.readout (run D.prog Fc St.init).r) =
        PauliFrame.pointDistOn (D.readout (run (conv D home path).prog F.val St.init).r)
      rw [← hr]
      exact congrArg (fun s => PauliFrame.pointDistOn (D.readout s.r)) h1.symm

/-- The locations attributed to a location of `D` are those of its block: at most `A` when every
block has at most `A` locations. -/
theorem card_fiber_refinement_le [Fintype P] (D : BitCircuit Out) (home : D.Q ↪ P)
    (path : D.Q → D.Q → List P) (hsafe : SafeFor home path D.prog) {A : ℕ}
    (hA : ∀ x ∈ D.prog, (blockOf home path x.2).length ≤ A) (l : D.L) :
    #((refinement D home path hsafe).fiber l) ≤ A := by
  classical
  obtain ⟨⟨l', ins⟩, hmem, hl'⟩ := List.mem_map.mp (D.complete l)
  simp only at hl'
  subst hl'
  let T := ((labBlock (blockOf home path ins) 0).map Prod.fst).toFinset
  refine (card_le_card_of_injOn (fun y : (conv D home path).L => y.val.2) (t := T)
    (fun y hy => ?_) (fun y hy y' hy' he => ?_)).trans ?_
  · have hpar := LocationRefinement.mem_fiber.mp (mem_coe.mp hy)
    have hy0 := List.mem_map.mp (List.mem_toFinset.mp y.property)
    obtain ⟨x, hx, z, hz, he⟩ := mem_rawProg hy0.choose_spec.1
    have hy1 := hy0.choose_spec.2
    have hxl : x.1 = l' := by
      change y.val.1 = l' at hpar
      rw [← hpar, ← hy1, he]
    have hxi : x = (l', ins) := List.inj_on_of_nodup_map D.nodup hx hmem hxl
    subst hxi
    rw [Finset.mem_coe, List.mem_toFinset]
    refine List.mem_map.mpr ⟨z, hz, ?_⟩
    change z.1 = y.val.2
    rw [← hy1, he]
  · have hpar := LocationRefinement.mem_fiber.mp (mem_coe.mp hy)
    have hpar' := LocationRefinement.mem_fiber.mp (mem_coe.mp hy')
    change y.val.1 = l' at hpar
    change y'.val.1 = l' at hpar'
    exact Subtype.ext (Prod.ext (hpar.trans hpar'.symm) he)
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, length_labBlock]
    exact hA _ hmem

end Safe

/-! ### Two lines of bits -/

section Strip

variable {Q K : Type} {N : ℕ}

/-- The wire `x` of `Fin N`, reduced modulo `N` (the identity below `N`). -/
def wrap (i : Fin N) (x : ℕ) : Fin N :=
  ⟨x % N, Nat.mod_lt _ i.pos⟩

theorem val_wrap (i : Fin N) {x : ℕ} (hx : x < N) : (wrap i x : ℕ) = x :=
  Nat.mod_eq_of_lt hx

/-- The home wire of a bit on two lines: the site `pos q` of the bottom line. -/
def stripHome (pos : Q ↪ Fin N) : Q ↪ Fin N × Bool :=
  ⟨fun q => (pos q, false), fun _ _ h => pos.injective (congrArg Prod.fst h)⟩

@[simp]
theorem stripHome_apply (pos : Q ↪ Fin N) (q : Q) : stripHome pos q = (pos q, false) :=
  rfl

/-- **The walk of `b` toward `a` on two lines**: up to the top line, then along the top line by
unit steps to `(pos a, true)`, the neighbour of the home wire of `a`. -/
def stripPath (pos : Q ↪ Fin N) (a b : Q) : List (Fin N × Bool) :=
  ((pos b : ℕ) :: LocalFrame.steps (pos b) (pos a)).map fun x => (wrap (pos a) x, true)

theorem lt_of_mem_steps {u v : Fin N} {x : ℕ} (h : x ∈ (u : ℕ) :: LocalFrame.steps u v) :
    x < N := by
  rcases List.mem_cons.mp h with rfl | h
  · exact u.isLt
  · have := LineSpread.mem_steps h
    omega

theorem length_stripPath (pos : Q ↪ Fin N) (a b : Q) :
    (stripPath pos a b).length = 1 + ((pos a : ℕ) - pos b + (pos b - pos a)) := by
  simp [stripPath, LocalFrame.length_steps]
  omega

/-- The two-line layout is safe: its walks run on the top line, which holds no data. -/
theorem safeFor_strip (pos : Q ↪ Fin N) {L : Type} (prog : List (L × Instr Q K)) :
    SafeFor (stripHome pos) (stripPath pos) prog := by
  intro x _ a b hab g _
  have hne : (pos a : ℕ) ≠ pos b := fun h => hab (pos.injective (Fin.ext h))
  refine ⟨?_, fun d hd => ?_⟩
  · rw [stripHome_apply, stripHome_apply, stripPath]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · exact hne (congrArg (fun z : Fin N × Bool => (z.1 : ℕ)) h)
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h
        exact Bool.noConfusion (congrArg Prod.snd h)
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h
      exact Bool.noConfusion (congrArg Prod.snd h)
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (LineSpread.nodup_steps _ _)
    have h1 := val_wrap (pos a) (lt_of_mem_steps hx)
    have h2 := val_wrap (pos a) (lt_of_mem_steps hy)
    have := congrArg (fun z : Fin N × Bool => (z.1 : ℕ)) hxy
    simp only at this
    omega
  · rw [stripHome_apply, stripPath] at hd
    obtain ⟨_, _, h⟩ := List.mem_map.mp hd
    exact Bool.noConfusion (congrArg Prod.snd h)

theorem walkEnd_stripPath (pos : Q ↪ Fin N) (a b : Q) :
    LocalFrame.walkEnd (stripHome pos b) (stripPath pos a b) = (pos a, true) := by
  rw [stripPath, List.map_cons, LocalFrame.walkEnd,
    LocalFrame.walkEnd_map (fun x : ℕ => (wrap (pos a) x, true)), LocalFrame.walkEnd_steps]
  exact Prod.ext (Fin.ext (val_wrap (pos a) (pos a).isLt)) rfl

/-- **Nearest neighbours on two lines**: a vertical pair `(j, false)`, `(j, true)`, or two
neighbours `(j, true)`, `(j ± 1, true)` of the top line. -/
def StripNN (u v : Fin N × Bool) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = true ∧ v.2 = true ∧ Geometry.LineAdj (u.1 : ℕ) v.1)

/-- The index of a wire of the two lines in the numbering of `Geometry.StripAdj`. -/
def stripIdx (u : Fin N × Bool) : ℕ :=
  2 * u.1 + (if u.2 then 1 else 0)

/-- The row of a wire of the two lines on the square lattice. -/
def lane (u : Fin N × Bool) : ℕ :=
  if u.2 then 1 else 0

theorem StripNN.stripAdj {u v : Fin N × Bool} (h : StripNN u v) :
    Geometry.StripAdj (stripIdx u) (stripIdx v) := by
  unfold StripNN at h
  unfold Geometry.StripAdj Geometry.LineAdj stripIdx
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1]
    cases hu : u.2 <;> cases hv : v.2 <;> simp_all
  · unfold Geometry.LineAdj at h3
    simp only [h1, h2, ite_true]
    omega

theorem StripNN.gridAdj {u v : Fin N × Bool} (h : StripNN u v) :
    Geometry.GridAdj ((u.1 : ℕ), lane u) ((v.1 : ℕ), lane v) := by
  unfold StripNN at h
  unfold Geometry.GridAdj lane
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨congrArg Fin.val h1, ?_⟩
    cases hu : u.2 <;> cases hv : v.2 <;> simp_all
  · right
    exact ⟨by simp [h1, h2], h3⟩

theorem StripNN.dist_le {u v : Fin N × Bool} (h : StripNN u v) :
    stripIdx u - stripIdx v + (stripIdx v - stripIdx u) ≤ 2 := by
  have := h.stripAdj
  unfold Geometry.StripAdj Geometry.LineAdj at this
  omega

theorem walk_stripPath (pos : Q ↪ Fin N) (a b : Q) :
    LocalFrame.Walk StripNN (stripHome pos b) (stripPath pos a b) := by
  have key : ∀ (l : List ℕ) (u : ℕ), LocalFrame.Walk Geometry.LineAdj u l →
      (∀ x ∈ u :: l, x < N) →
      LocalFrame.Walk StripNN (wrap (pos a) u, true) (l.map fun x => (wrap (pos a) x, true)) := by
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons q l ih =>
      intro u hw hlt
      refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, ih q hw.2 fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩
      rw [val_wrap _ (hlt u List.mem_cons_self),
        val_wrap _ (hlt q (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact hw.1
  rw [stripPath, List.map_cons]
  refine ⟨Or.inl ⟨?_, by simp [stripHome]⟩, key _ _ (LocalFrame.walk_steps _ _)
    fun x hx => lt_of_mem_steps hx⟩
  exact Fin.ext (val_wrap (pos a) (pos b).isLt).symm

variable {Out : Type}

/-- **The conversion of a bit circuit to two lines of bits** (Figure 15.3): the bit `q` on the
site `pos q` of the bottom line, the SWAP gates on the top line. -/
def stripConv (D : BitCircuit Out) (pos : D.Q ↪ Fin N) : BitCircuit Out :=
  conv D (stripHome pos) (stripPath pos)

theorem mem_conv_prog {P : Type} [DecidableEq P] [Fintype P]
    {D : BitCircuit Out} {home : D.Q ↪ P} {path : D.Q → D.Q → List P}
    {x : (conv D home path).L × Instr P D.K} (hx : x ∈ (conv D home path).prog) :
    ∃ x₀ ∈ D.prog, ∃ occ, (x.2, occ) ∈ blockOf home path x₀.2 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hx
  obtain ⟨x₀, hx₀, z, hz, rfl⟩ := mem_rawProg hy
  exact ⟨x₀, hx₀, z.1.2, (mem_labBlock hz).1⟩

/-- **Every two-bit location of a circuit converted to two lines acts on nearest neighbours**. -/
theorem isNN_stripConv (D : BitCircuit Out) (pos : D.Q ↪ Fin N) :
    ∀ x ∈ (stripConv D pos).prog, ∀ u v h g, x.2 = .gate2 u v h g → StripNN u v := by
  intro x hx u v h g hxg
  obtain ⟨x₀, -, occ, hmem⟩ := mem_conv_prog hx
  revert hmem
  cases x₀.2 with
  | gate q f =>
    intro hmem; simp only [blockOf, List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1] at hxg; cases hxg
  | meas q c =>
    intro hmem; simp only [blockOf, List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1] at hxg; cases hxg
  | gate2 a b hab g' =>
    intro hmem
    rcases gate2_mem_routed (K := D.K) (stripHome pos a) g' (stripHome pos b) (stripPath pos a b)
      _ hmem u v h g hxg with h1 | ⟨rfl, rfl⟩
    · exact LocalFrame.Walk.rel_of_mem (walk_stripPath pos a b) h1
    · rw [walkEnd_stripPath]
      exact Or.inl ⟨rfl, by simp [stripHome]⟩

/-- The sites of the two lines `Fin N × Bool`, numbered `2 j + lane` in `Fin (2 N)`. -/
def stripPos (N : ℕ) : Fin N × Bool ↪ Fin (2 * N) :=
  ⟨fun u => ⟨stripIdx u, by unfold stripIdx; split_ifs <;> omega⟩, fun u v h => by
    have h' : stripIdx u = stripIdx v := congrArg Fin.val h
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    unfold stripIdx at h'
    cases u2 <;> cases v2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at h' <;>
      [exact Prod.ext (Fin.ext (show (u1 : ℕ) = v1 by omega)) rfl; omega; omega;
        exact Prod.ext (Fin.ext (show (u1 : ℕ) = v1 by omega)) rfl]⟩

/-- The two-bit locations of a range-`r` program act on bits whose positions differ by at most
`r`. -/
def RangeLe {L : Type} (f : Q → ℕ) (prog : List (L × Instr Q K)) (r : ℕ) : Prop :=
  ∀ x ∈ prog, ∀ a b h g, x.2 = .gate2 a b h g → f a - f b + (f b - f a) ≤ r

/-- **A circuit converted to two lines has range `2`** in the numbering `stripPos`. -/
theorem rangeLe_stripConv (D : BitCircuit Out) (pos : D.Q ↪ Fin N) :
    RangeLe (fun u => (stripPos N u : ℕ)) (stripConv D pos).prog 2 :=
  fun x hx u v h g hxg => (isNN_stripConv D pos x hx u v h g hxg).dist_le

/-- The block of a location of range at most `R` has at most `2 R + 3` locations. -/
theorem length_blockOf_strip (pos : Q ↪ Fin N) (ins : Instr Q K) {R : ℕ}
    (hR : ∀ a b h g, ins = .gate2 a b h g → (pos a : ℕ) - pos b + (pos b - pos a) ≤ R) :
    (blockOf (stripHome pos) (stripPath pos) ins).length ≤ 2 * R + 3 := by
  cases ins with
  | gate q f => simp [blockOf]
  | meas q c => simp [blockOf]
  | gate2 a b hab g =>
    have := hR a b hab g rfl
    simp only [blockOf, length_routed, length_stripPath]
    omega

end Strip

/-! ### The self-similar tower on two lines -/

section Tower

variable (t : ℕ) {Q : Type} {N : ℕ}

/-- The position of the bit `(q, i)` of `FT(C)`: `n · pos q + i`, so that the block of a bit
occupies `n = 2 t + 1` consecutive sites. -/
def ftPos (pos : Q ↪ Fin N) : Q × Fin (2 * t + 1) ↪ Fin (N * (2 * t + 1)) :=
  ⟨fun x => finProdFinEquiv (pos x.1, x.2), fun x y h => by
    have h' := finProdFinEquiv.injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (pos.injective h'.1) h'.2⟩

theorem val_ftPos (pos : Q ↪ Fin N) (x : Q × Fin (2 * t + 1)) :
    (ftPos t pos x : ℕ) = x.2 + (2 * t + 1) * pos x.1 :=
  finProdFinEquiv_apply_val _

variable {t}

theorem dist_mul (n a b : ℕ) : n * a - n * b + (n * b - n * a) = n * (a - b + (b - a)) := by
  rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, Nat.mul_add]

/-- The two-bit locations of `FT(C)` are transversal: the range is multiplied by `n`. -/
theorem rangeLe_ft {Out : Type} (C : BitCircuit Out) (pos : C.Q ↪ Fin N) {r : ℕ}
    (h : RangeLe (fun q => (pos q : ℕ)) C.prog r) :
    RangeLe (fun x => (ftPos t pos x : ℕ)) (ft t C).prog ((2 * t + 1) * r) := by
  intro x hx u v huv g hxg
  rw [ft_prog, ftProg] at hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hx with hx | hx
  · unfold gadList at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    revert hxg
    cases hyi : y.2 with
    | gate q f => intro hxg; simp [lift] at hxg
    | meas q c => intro hxg; simp [lift] at hxg
    | gate2 a b hab g2 =>
      intro hxg
      simp only [lift] at hxg
      injection hxg with h1 h2
      subst h1 h2
      simp only [val_ftPos]
      rw [Nat.add_sub_add_left, Nat.add_sub_add_left, dist_mul]
      exact Nat.mul_le_mul_left _ (h y hy a b hab g2 hyi)
  · exfalso
    unfold ecsOf at hx
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hx
    split_ifs at hq
    · unfold ecList measPhase corrPhase at hq
      rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq <;>
        simp at hxg
    · cases hq

variable (t) {Out : Type}

/-- A bit circuit with its bits placed on the sites `Fin N` of a line. -/
structure Placed (Out : Type) where
  /-- The circuit. -/
  C : BitCircuit Out
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a bit. -/
  pos : C.Q ↪ Fin N

/-- **One level of the local tower**: `FT(C)` with the bit `(q, i)` at `n · pos q + i`, converted
to two lines; its bits are the sites of the two lines, numbered by `stripPos`. -/
def step (X : Placed Out) : Placed Out where
  C := stripConv (ft t X.C) (ftPos t X.pos)
  N := 2 * (X.N * (2 * t + 1))
  pos := stripPos (X.N * (2 * t + 1))

/-- **The self-similar local tower** (Gottesman, Section 15.2.2, Figure 15.3): the placed logical
circuit at level `0`, and at level `k + 1` the conversion to two lines of `FT` of the level `k`. -/
def tower (X : Placed Out) : ℕ → Placed Out
  | 0 => X
  | k + 1 => step t (tower X k)

theorem tower_succ_C (X : Placed Out) (k : ℕ) :
    (tower t X (k + 1)).C = stripConv (ft t (tower t X k).C) (ftPos t (tower t X k).pos) :=
  rfl

/-- **Every level has range at most `max r₀ 2`**, where `r₀` is the range of the logical
circuit. -/
theorem rangeLe_tower (X : Placed Out) {r₀ : ℕ} (h0 : RangeLe (fun q => (X.pos q : ℕ)) X.C.prog r₀)
    (k : ℕ) : RangeLe (fun q => ((tower t X k).pos q : ℕ)) (tower t X k).C.prog (max r₀ 2) := by
  cases k with
  | zero => exact fun x hx a b h g hg => (h0 x hx a b h g hg).trans (le_max_left _ _)
  | succ k =>
    exact fun x hx a b h g hg =>
      (rangeLe_stripConv (ft t (tower t X k).C) (ftPos t (tower t X k).pos) x hx a b h g hg).trans
        (le_max_right _ _)

/-- **Every two-bit location of every level `k ≥ 1` acts on nearest neighbours of the two lines**
(and of the square lattice, `StripNN.gridAdj`). -/
theorem isNN_tower (X : Placed Out) (k : ℕ) :
    ∀ x ∈ (tower t X (k + 1)).C.prog, ∀ u v h g, x.2 = .gate2 u v h g →
      StripNN (N := (tower t X k).N * (2 * t + 1)) u v :=
  isNN_stripConv _ _

variable [Fintype Out] [DecidableEq Out]

/-- The location refinement of the level `k + 1` of the tower by `FT` of the level `k`. -/
noncomputable def levelRefinement (X : Placed Out) (k : ℕ) :
    LocationRefinement (noisy (tower t X (k + 1)).C) (noisy (ft t (tower t X k).C)) :=
  refinement (ft t (tower t X k).C) (stripHome (ftPos t (tower t X k).pos))
    (stripPath (ftPos t (tower t X k).pos)) (safeFor_strip _ _)

/-- The size of the blocks of the tower: `A = 2 n max r₀ 2 + 3`. -/
abbrev blockBound (r₀ : ℕ) : ℕ :=
  2 * ((2 * t + 1) * max r₀ 2) + 3

theorem card_fiber_levelRefinement_le (X : Placed Out) {r₀ : ℕ}
    (h0 : RangeLe (fun q => (X.pos q : ℕ)) X.C.prog r₀) (k : ℕ) (L : (ft t (tower t X k).C).L) :
    #((levelRefinement t X k).fiber L) ≤ blockBound t r₀ :=
  card_fiber_refinement_le _ _ _ _ (fun x hx => length_blockOf_strip _ x.2
    fun a b h g hg => rangeLe_ft (tower t X k).C (tower t X k).pos (rangeLe_tower t X h0 k)
      x hx a b h g hg) L

variable {I : Type} [Fintype I]

/-- **The local threshold theorem, unconditionally** (Gottesman, Sections 15.2.2 and 15.2.3).
Let `X` be a bit circuit with its bits on a line, with two-bit gates of range at most `r₀`, and
`t` the number of bit flips corrected by the repetition code. In the tower whose every level is
`FT` of the level below converted to nearest-neighbour gates on two lines, every rate `p ≥ 0`
with `C(A₀, t + 1) A^(t + 1) p^t < 1` is tolerated, where `A₀ = 9 (2 t + 1)` bounds the exRecs
and `A = 2 (2 t + 1) max r₀ 2 + 3` the routed blocks. No level reduction is assumed: they are
`BitTower.levelReduction` refined by the conversion (`refinement`). -/
theorem tower_toleratesRate (X : Placed Out) {r₀ : ℕ}
    (h0 : RangeLe (fun q => (X.pos q : ℕ)) X.C.prog r₀) {p : ℝ} (hp : 0 ≤ p)
    (hθ : ((exRecBound t).choose (t + 1) : ℝ) * (blockBound t r₀ : ℝ) ^ (t + 1) * p ^ t < 1) :
    ToleratesRate (Loc := fun k => (tower t X k).C.L) I (fun k => noisy (tower t X k).C) p :=
  toleratesRate_of_refine (Loc := fun k => (tower t X k).C.L)
    (fun k => noisy (tower t X k).C) (fun k => noisy (ft t (tower t X k).C))
    (fun k => levelReduction t (tower t X k).C) (fun k => levelRefinement t X k)
    (fun k j => (tower t X k).C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le t (tower t X k).C j _)
    (fun k L => card_fiber_levelRefinement_le t X h0 k L) hp hθ

/-- **The local threshold `p_th / A²` for the 3-bit repetition code** (Section 15.2.3, `t = 1`):
for a logical circuit of range at most `2` on the line, every rate `p < 1 / 78975` is tolerated,
`78975 = C(27, 2) · 15²` with `p_th = 1 / 351` the threshold of the non-local tower
(`BitTower.towerThreshold_one`) and `A = 15` the size of the routed blocks. -/
theorem local_toleratesRate_three (X : Placed Out)
    (h0 : RangeLe (fun q => (X.pos q : ℕ)) X.C.prog 2) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < 1 / 78975) :
    ToleratesRate (Loc := fun k => (tower 1 X k).C.L) I (fun k => noisy (tower 1 X k).C) p := by
  refine tower_toleratesRate 1 X h0 hp ?_
  have h351 : ((exRecBound 1).choose (1 + 1) : ℝ) = 351 := by
    norm_num [exRecBound, Nat.choose_two_right]
  have hA : (blockBound 1 2 : ℝ) = 15 := by norm_num [blockBound]
  rw [h351, hA]
  norm_num
  linarith

end Tower

/-! ### Any circuit: the logical level on two lines -/

section Localize

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}

/-- **The conversion keeps the ideal outcome**: without faults, the circuit converted to two lines
has the outcome distribution of the original circuit. -/
theorem noisy_stripConv_ideal (C : BitCircuit Out) (pos : C.Q ↪ Fin N) :
    (noisy (stripConv C pos)).ideal = (noisy C).ideal := by
  obtain ⟨r', hr'⟩ := (refinement C (stripHome pos) (stripPath pos) (safeFor_strip pos _)).sim
    (Φ := ∅) ⟨fun _ => none, fun _ _ => rfl⟩
  rw [← (noisy (stripConv C pos)).out_empty ⟨fun _ => none, fun _ _ => rfl⟩]
  exact hr'.symm.trans ((noisy C).out_eq_ideal r' (image_empty _))

/-- A bit circuit laid out on two lines as the logical level of the local tower. -/
def localized (C : BitCircuit Out) (pos : C.Q ↪ Fin N) : Placed Out where
  C := stripConv C pos
  N := 2 * N
  pos := stripPos N

/-- **The local threshold for every bit circuit** (`t = 1`): lay the logical circuit `C` out on
two lines (its bits anywhere on the line, `pos`), and build the local tower on it. Every rate
`p < 1 / 78975` is tolerated: for every `ε > 0`, all high enough levels, under every adversarial
local stochastic noise of rate at most `p`, have an outcome distribution within `ε` of the ideal
outcome distribution of `C`. Every location of every level acts on nearest neighbours of two
lines (`isNN_tower`). -/
theorem localize_toleratesRate (C : BitCircuit Out) (pos : C.Q ↪ Fin N) {I : Type} [Fintype I]
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / 78975) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (tower 1 (localized C pos) l).C) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (noisy C).ideal ≤ ε := by
  have h := local_toleratesRate_three (I := I) (localized C pos)
    (rangeLe_stripConv C pos) hp hlt
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl ν hν
  rwa [show (noisy (tower 1 (localized C pos) 0).C).ideal = (noisy C).ideal from
    noisy_stripConv_ideal C pos] at this

/-- Every bit circuit has a placement on a line (by an enumeration of its bits), so the local
threshold applies to every bit circuit. -/
theorem localize_toleratesRate' (C : BitCircuit Out) {I : Type} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hlt : p < 1 / 78975) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (tower 1 (localized C (Fintype.equivFin C.Q).toEmbedding) l).C) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (noisy C).ideal ≤ ε :=
  localize_toleratesRate C _ hp hlt

end Localize

/-! ### A concrete circuit (non-vacuity) -/

/-- **The local tower of a concrete circuit** (non-vacuity): the 9-location circuit
`BitTower.demo` (a `NAND`, classical feedback and a `CNOT`), laid out on two lines, outputs its
ideal outcome `(1, 0, 1)` with probability tending to `1` at the rate `10⁻⁵`, on circuits whose
every two-bit location acts on nearest neighbours. -/
theorem demo_local_toleratesRate :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (tower 1 (localized demo (Fintype.equivFin demo.Q).toEmbedding)
        l).C) Unit, (∀ L, ν.rate L ≤ 1 / 100000) →
        totalVariationDistance ν.out (PauliFrame.pointDistOn (true, false, true)) ≤ ε := by
  have h := localize_toleratesRate' (I := Unit) demo (p := 1 / 100000) (by norm_num) (by norm_num)
  rwa [noisy_ideal, demo_outcome] at h

end LocalBitTower
