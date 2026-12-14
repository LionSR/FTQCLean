/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LocalBitTower

/-!
# Fault tolerance on a single line of bits: spread gadgets and a distance-5 code, unconditionally

Gottesman's Section 15.2.2 ends with a protocol on a *single* line of qubits: "we give up on the
safe SWAP concept and simply accept that a single faulty SWAP gate can create two errors in a
block. We'll need to be able to correct both of those errors, which means we need to concatenate
a QECC that corrects two errors per block (i.e., a distance 5 code). [...] rigorously proving
that this works requires the concept of gadgets with a spread" (Section 16.3, a heading only in
the 2026 draft). `FTQCLean.FT.Assumptions.SpreadGadgets` (`LineSpread.toleratesRate_lineTower`)
states the threshold of such a protocol in the additive Pauli-frame model, with the level
reductions of the *spectator circuits* as a hypothesis (in the frame model an error correction
with classical feedback is not a location, and they are not constructed there). This file
constructs the protocol and proves its threshold, with no hypothesis on the levels, for the bit
circuits of `FTQCLean.FT.Tower.Circuit` and the repetition code of length `2 t + 1`.

## The construction

* **The single line** (`LineBitTower.lineConv`, `LineBitTower.linePath`): the bits of a circuit are
  the sites of a line (`e : Q ≃ Fin M`), and a two-bit gate on `a`, `b` is the routed block of
  `FTQCLean.FT.Tower.LocalBitTower` whose walk moves `b` along the line, through the other bits, to
  the neighbour of `a` (`LocalFrame.steps`). Every two-bit location of the result acts on
  neighbours of the line (`isNN_lineConv`).
* **The tower** (`LineBitTower.ltower`): `C_{k+1}` is the line conversion of `FT(C_k)`, the bit
  `(q, i)` of `FT(C_k)` on the site `i + n · e q`, so that the blocks are consecutive segments
  of the line. When `C_k` acts on neighbours of the line, the walks of the transversal gates of
  `FT(C_k)` stay inside the two blocks of the gate (`fst_mem_of_mem_linePath`).

## Spread gadgets

A SWAP gate of the walk of the slice `i` of a transversal gate passes the bit `(a, i')` or
`(b, i')` of the slice `i'`: a fault there damages two bits of the gadget, possibly in one
block (the *spread* of the gadget). The conversion is therefore not a location refinement, but
a **spread refinement** (`SpreadRefinement`): a location of the line circuit is attributed to the
gadget location it belongs to and, for a SWAP gate, to the gadget location of the slice of the
bit it moves out of the way (`par`, `sib`); every location has at most two parents, both in the
same gadget (`lineRefinement`, whose `sim` is proved: `exists_line_sim`). A spread refinement
composes with a level reduction (`SpreadRefinement.refine`) provided the parents of a location
never lie in the extended rectangles of two different locations; a malignant set of `t + 1`
locations is then reached by `⌈(t + 1) / 2⌉` faults of the line circuit, and the enumerator of the
composed reduction is at most `C(A₀, t + 1) B^(t + 1) q^⌈(t + 1) / 2⌉` (`enumerator_refine_le`).
For the distance-3 code (`t = 1`) this exponent is `1` and there is no threshold
(`LineSpread.exists_single_fault_maj_ne` is the corresponding frame-model counterexample); for
the **distance-5 code** (`t = 2`) it is `2`.

## Main results

* `LineBitTower.ltower_toleratesRate`: the line tower with the repetition code of length
  `2 t + 1` tolerates every rate `p` with `c p^(t / 2) < 1`, where
  `c = C(9 n, t + 1) (n (2 n - 1))^(t + 1)`; for `t ≥ 2` this is a positive threshold.
* `LineBitTower.line_toleratesRate_five`: **the distance-5 code on one line** (`t = 2`): every
  rate `p < 1 / 1293063750` is tolerated, `1293063750 = C(45, 3) · 45³`.
* `LineBitTower.lineLocalize_toleratesRate`: for every bit circuit, laid out on the line by the
  plain SWAP conversion at the logical level (`noisy_lineConv_ideal`), the line tower with the
  distance-5 code reaches every accuracy below this rate, relative to the ideal outcome of the
  circuit. Every two-bit location of every level acts on neighbours of one line.

## Restrictions (explicit)

* The bit-flip model of `FTQCLean.FT.Tower.Circuit` and the repetition code (the quantum
  distance-5 code of the book is not constructed).
* The counting is crude (`B = n (2 n - 1)` locations attributed to a gadget location), hence the
  small threshold; the point is its existence with a distance-5 code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.2 (p. 284: a single line of qubits and a distance-5 code), Section 16.3 (gadgets
with a spread), Definitions 10.6, 14.7, Lemma 14.5, Theorem 14.6.
-/

open Finset BitTower LocalBitTower

namespace LineBitTower

/-! ### Spread refinements -/

section Spread

variable {LocM LocN Loc₀ Out : Type*} [Fintype Out]

/-- **A spread refinement** of the noisy circuit `N` by the noisy circuit `M`: every location of
`M` is attributed to a set of locations of `N` (its `parents`), and a realization of `M` whose
faults are confined to `Φ` has the outcome distribution of a realization of `N` whose faults are
confined to the parents of `Φ`. A location refinement is the case of one parent; a faulty SWAP
gate that damages two bits of a gadget has two. -/
structure SpreadRefinement [DecidableEq LocN] (M : NoisyCircuit LocM Out)
    (N : NoisyCircuit LocN Out) where
  /-- The locations of `N` a location of `M` is attributed to. -/
  parents : LocM → Finset LocN
  /-- Faults of `M` act as faults of their parents. -/
  sim : ∀ {Φ : Finset LocM} (r : M.Real Φ),
    ∃ r' : N.Real (Φ.biUnion parents), N.out r' = M.out r

namespace SpreadRefinement

variable [DecidableEq LocN] [Fintype LocM] [DecidableEq LocM] {M : NoisyCircuit LocM Out}
  {N : NoisyCircuit LocN Out} (F : SpreadRefinement M N)

/-- The locations of `M` that have `l` as a parent. -/
def fiber (l : LocN) : Finset LocM :=
  univ.filter fun x => l ∈ F.parents x

omit [DecidableEq LocM] in
theorem mem_fiber {l : LocN} {x : LocM} : x ∈ F.fiber l ↔ l ∈ F.parents x := by
  simp [fiber]

/-- The *lifts* of a set `S` of locations of `N`: a choice, for every element of `S`, of a
location of `M` of which it is a parent. -/
def lifts (S : Finset LocN) : Finset (Finset LocM) :=
  (S.pi fun l => F.fiber l).image fun f => S.attach.image fun l => f l.val l.property

theorem subset_biUnion_of_mem_lifts {S : Finset LocN} {T : Finset LocM} (h : T ∈ F.lifts S) :
    S ⊆ T.biUnion F.parents := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  intro l hl
  exact mem_biUnion.mpr ⟨f l hl, mem_image.mpr ⟨⟨l, hl⟩, mem_attach _ _, rfl⟩,
    (F.mem_fiber).mp (mem_pi.mp hf l hl)⟩

theorem card_lifts_le {B : ℕ} (hB : ∀ l, #(F.fiber l) ≤ B) (S : Finset LocN) :
    #(F.lifts S) ≤ B ^ #S :=
  calc #(F.lifts S) ≤ #(S.pi fun l => F.fiber l) := card_image_le
    _ = ∏ l ∈ S, #(F.fiber l) := card_pi _ _
    _ ≤ ∏ _l ∈ S, B := prod_le_prod fun l _ => hB l
    _ = B ^ #S := prod_const B

/-- **A lift is at least half as large** when every location has at most two parents. -/
theorem card_le_two_mul_of_mem_lifts (hσ : ∀ x, #(F.parents x) ≤ 2) {S : Finset LocN}
    {T : Finset LocM} (h : T ∈ F.lifts S) : #S ≤ 2 * #T :=
  calc #S ≤ #(T.biUnion F.parents) := card_le_card (F.subset_biUnion_of_mem_lifts h)
    _ ≤ ∑ x ∈ T, #(F.parents x) := card_biUnion_le
    _ ≤ ∑ _x ∈ T, 2 := sum_le_sum fun x _ => hσ x
    _ = 2 * #T := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The composition of a spread refinement with a level reduction** (gadgets with a spread).
If `N` simulates `N₀` by `R`, whose malignant sets of `L` lie in the extended rectangle `G L`,
and the parents of a location of `M` never lie in the extended rectangles of two different
locations of `N₀` (`hsep`), then `M` simulates `N₀`: a location is bad when it is bad for the
parents of the faults, and its malignant sets are the lifts of those of `R`. -/
def refine {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N N₀) (G : Loc₀ → Finset LocN)
    (hG : ∀ L, ∀ S ∈ R.malignant L, S ⊆ G L)
    (hsep : ∀ x, ∀ l ∈ F.parents x, ∀ l' ∈ F.parents x, l ≠ l' → ∀ L L', l ∈ G L → l' ∈ G L' →
      L = L') : LevelReduction M N₀ where
  bad Φ := R.bad (Φ.biUnion F.parents)
  malignant L := (R.malignant L).biUnion F.lifts
  sim r := by
    obtain ⟨r₁, h₁⟩ := F.sim r
    obtain ⟨r₀, h₀⟩ := R.sim r₁
    exact ⟨r₀, h₀.trans h₁⟩
  exists_disjoint_witness Φ := by
    classical
    obtain ⟨g, hg, hd⟩ := R.exists_disjoint_witness (Φ.biUnion F.parents)
    have hex : ∀ L ∈ R.bad (Φ.biUnion F.parents), ∀ l ∈ g L, ∃ x ∈ Φ, l ∈ F.parents x :=
      fun L hL l hl => mem_biUnion.mp ((hg L hL).2 hl)
    let pick : ∀ L ∈ R.bad (Φ.biUnion F.parents), ∀ l ∈ g L, LocM := fun L hL l hl =>
      Classical.choose (hex L hL l hl)
    have hpick : ∀ L hL l hl, pick L hL l hl ∈ Φ ∧ l ∈ F.parents (pick L hL l hl) :=
      fun L hL l hl => Classical.choose_spec (hex L hL l hl)
    refine ⟨fun L => if hL : L ∈ R.bad (Φ.biUnion F.parents) then
      (g L).attach.image fun l => pick L hL l.val l.property else ∅, fun L hL => ?_,
      fun L hL L' hL' hne => ?_⟩
    · simp only [hL, ↓reduceDIte]
      refine ⟨mem_biUnion.mpr ⟨g L, (hg L hL).1, mem_image.mpr ⟨fun l hl => pick L hL l hl,
        mem_pi.mpr fun l hl => F.mem_fiber.mpr (hpick L hL l hl).2, rfl⟩⟩, fun x hx => ?_⟩
      obtain ⟨l, -, rfl⟩ := mem_image.mp hx
      exact (hpick L hL l.val l.property).1
    · simp only [hL, hL', ↓reduceDIte]
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨l, -, rfl⟩ := mem_image.mp hx
      obtain ⟨l', -, hl'⟩ := mem_image.mp hx'
      have h1 := (hpick L hL l.val l.property).2
      have h2 := (hpick L' hL' l'.val l'.property).2
      rw [hl'] at h2
      by_cases hll : l'.val = l.val
      · exact disjoint_left.mp (hd L hL L' hL' hne) l.property (hll ▸ l'.property)
      · exact hne (hsep _ _ h1 _ h2 (Ne.symm hll) L L' (hG L _ (hg L hL).1 l.property)
          (hG L' _ (hg L' hL').1 l'.property))

/-- **The enumerator of the composed reduction.** If the malignant sets of `R` have `s`
elements, every location has at most two parents and every location of `N` is a parent of at
most `B` locations of `M`, then a composed malignant set has at least `⌈s / 2⌉` elements and,
for `0 ≤ q ≤ 1`, the enumerator is at most `#(R.malignant L) B^s q^⌈s / 2⌉`. -/
theorem enumerator_refine_le {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N N₀)
    (G : Loc₀ → Finset LocN) (hG : ∀ L, ∀ S ∈ R.malignant L, S ⊆ G L)
    (hsep : ∀ x, ∀ l ∈ F.parents x, ∀ l' ∈ F.parents x, l ≠ l' → ∀ L L', l ∈ G L → l' ∈ G L' →
      L = L')
    {B s : ℕ} (hB : ∀ l, #(F.fiber l) ≤ B) (hσ : ∀ x, #(F.parents x) ≤ 2)
    (hs : ∀ L, ∀ S ∈ R.malignant L, #S = s) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : Loc₀) :
    (F.refine R G hG hsep).enumerator L q ≤
      #(R.malignant L) * (B : ℝ) ^ s * q ^ ((s + 1) / 2) := by
  unfold LevelReduction.enumerator
  change ∑ T ∈ (R.malignant L).biUnion F.lifts, q ^ #T ≤ _
  have hT : ∀ T ∈ (R.malignant L).biUnion F.lifts, q ^ #T ≤ q ^ ((s + 1) / 2) := by
    intro T hT
    obtain ⟨S, hS, hTS⟩ := mem_biUnion.mp hT
    have := F.card_le_two_mul_of_mem_lifts hσ hTS
    rw [hs L S hS] at this
    exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  refine (sum_le_sum hT).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hq : 0 ≤ q ^ ((s + 1) / 2) := pow_nonneg hq0 _
  have hcard : (#((R.malignant L).biUnion F.lifts) : ℝ) ≤ #(R.malignant L) * (B : ℝ) ^ s := by
    have h1 : #((R.malignant L).biUnion F.lifts) ≤ #(R.malignant L) * B ^ s :=
      calc #((R.malignant L).biUnion F.lifts) ≤ ∑ S ∈ R.malignant L, #(F.lifts S) :=
            card_biUnion_le
        _ ≤ ∑ S ∈ R.malignant L, B ^ s := sum_le_sum fun S hS => by
            rw [← hs L S hS]; exact F.card_lifts_le hB S
        _ = #(R.malignant L) * B ^ s := by rw [sum_const, smul_eq_mul]
    exact_mod_cast h1
  nlinarith

end SpreadRefinement

end Spread

/-! ### Routed blocks: a wire is preserved when its SWAP gates are not faulty -/

section Preserve

variable {P K : Type} [DecidableEq P] [DecidableEq K]

/-- A wire other than the two wires of the gate keeps its content through a routed block when the
SWAP gates recording it as their occupant are not faulty, whatever the other faults. -/
theorem routed_x_preserve (ha p : P) (g : Bool → Bool → Bool × Bool) (qs : List P)
    (hnd : (ha :: p :: qs).Nodup) (n : ℕ) (o : ℕ × Option P → Option Fault) (s : St P K) {z : P}
    (hza : z ≠ ha) (hzp : z ≠ p) (ho : ∀ k, o (k, some z) = none) :
    (run (labBlock (routed ha g p qs) n) o s).x z = s.x z := by
  by_cases hz : z ∈ qs
  · exact routed_x_occupant ha g p qs hnd hz n o ho s
  · exact routed_x_of_notMem ha g p qs n o s hza (by simp [hzp, hz])

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
/-- Without faults, the conversion with every bit on its own wire (`home = id`) runs as the
original program, whenever the walks of its gates avoid their two wires. -/
theorem run_rawProg_ideal (path : Q → Q → List Q) :
    ∀ (prog : List (L × Instr Q K)),
      (∀ x ∈ prog, ∀ a b h g, x.2 = .gate2 a b h g → (a :: b :: path a b).Nodup) →
      ∀ s : St Q K, run (rawProg (Function.Embedding.refl Q) path prog) (fun _ => none) s =
        run prog (fun _ => none) s
  | [], _, s => rfl
  | x :: prog, hnd, s => by
    have hraw : rawProg (Function.Embedding.refl Q) path (x :: prog) =
        (labBlock (blockOf (Function.Embedding.refl Q) path x.2) 0).map
          (fun y => ((x.1, y.1), y.2)) ++ rawProg (Function.Embedding.refl Q) path prog := rfl
    rw [hraw, run_append, run_map_label, run_cons,
      run_rawProg_ideal path prog (fun y hy => hnd y (List.mem_cons_of_mem _ hy))]
    congr 1
    rcases hx : x.2 with ⟨q, f⟩ | ⟨a, b, hab, g⟩ | ⟨q, c⟩
    · rfl
    · have hn := hnd x List.mem_cons_self a b hab g hx
      obtain ⟨i1, i2, i3⟩ := routed_ideal (K := K) a g b (path a b) hn 0 _ (fun _ => rfl) s
      change run (labBlock (routed a g b (path a b)) 0) (fun _ => none) s = _
      ext z
      · simp only [Instr.apply, Instr.applyC, Instr.qact]
        by_cases hzb : z = b
        · subst hzb; rw [i2, Function.update_self]
        · by_cases hza : z = a
          · subst hza; rw [i1, Function.update_of_ne hzb, Function.update_self]
          · rw [i3 z hza hzb, Function.update_of_ne hzb, Function.update_of_ne hza]
      · rw [routed_r]; rfl
    · rfl

end Preserve

/-! ### A single line of bits -/

section Line

variable {Q : Type} {M : ℕ}

/-- **The walk of `b` toward `a` on a single line**: through the sites strictly between them, by
unit steps, to the neighbour `tgt` of `a`. -/
def linePath (e : Q ≃ Fin M) (a b : Q) : List Q :=
  (LocalFrame.steps (e b) (LineSpread.tgt (e a) (e b))).map fun x => e.symm (wrap (e a) x)

theorem lt_of_mem_lineSteps {u v : Fin M} {x : ℕ}
    (h : x ∈ (v : ℕ) :: LocalFrame.steps v (LineSpread.tgt u v)) : x < M := by
  rcases List.mem_cons.mp h with rfl | h
  · exact v.isLt
  · have h1 := LineSpread.mem_steps h
    have h2 := u.isLt
    have h3 := v.isLt
    unfold LineSpread.tgt at h1
    split_ifs at h1 <;> omega

/-- The sites of the walk lie strictly between `a` and `b`. -/
theorem mem_linePath {e : Q ≃ Fin M} {a b w : Q} (hab : a ≠ b) (hw : w ∈ linePath e a b) :
    min (e a : ℕ) (e b) < e w ∧ (e w : ℕ) < max (e a : ℕ) (e b) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hne : (e a : ℕ) ≠ e b := fun h => hab (e.injective (Fin.ext h))
  have hlt := lt_of_mem_lineSteps (List.mem_cons_of_mem _ hx)
  rw [Equiv.apply_symm_apply, val_wrap _ hlt]
  exact LineSpread.mem_steps_tgt hne hx

theorem length_linePath (e : Q ≃ Fin M) {a b : Q} (hab : a ≠ b) :
    (linePath e a b).length = (e a : ℕ) - e b + (e b - e a) - 1 := by
  have hne : (e a : ℕ) ≠ e b := fun h => hab (e.injective (Fin.ext h))
  simp only [linePath, List.length_map, LocalFrame.length_steps, LineSpread.tgt]
  split_ifs <;> omega

theorem map_lineSteps (e : Q ≃ Fin M) (a b : Q) :
    b :: linePath e a b =
      ((e b : ℕ) :: LocalFrame.steps (e b) (LineSpread.tgt (e a) (e b))).map
        fun x => e.symm (wrap (e a) x) := by
  rw [List.map_cons, linePath]
  congr 1
  rw [eq_comm, Equiv.symm_apply_eq]
  exact Fin.ext (val_wrap _ (e b).isLt)

theorem nodup_linePath (e : Q ≃ Fin M) {a b : Q} (hab : a ≠ b) :
    (a :: b :: linePath e a b).Nodup := by
  rw [List.nodup_cons]
  refine ⟨fun h => ?_, ?_⟩
  · rcases List.mem_cons.mp h with h | h
    · exact hab h
    · have := mem_linePath hab h
      omega
  · rw [map_lineSteps]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (LineSpread.nodup_steps _ _)
    have h1 := val_wrap (e a) (lt_of_mem_lineSteps hx)
    have h2 := val_wrap (e a) (lt_of_mem_lineSteps hy)
    have := congrArg Fin.val (e.symm.injective hxy)
    omega

theorem walkEnd_linePath (e : Q ≃ Fin M) (a b : Q) :
    (e (LocalFrame.walkEnd b (linePath e a b)) : ℕ) = LineSpread.tgt (e a) (e b) := by
  rw [show LocalFrame.walkEnd b (linePath e a b) =
      LocalFrame.walkEnd (e.symm (wrap (e a) (e b))) (linePath e a b) by
    rw [show e.symm (wrap (e a) (e b)) = b from (Equiv.symm_apply_eq _).mpr
      (Fin.ext (val_wrap _ (e b).isLt))]]
  rw [linePath, LocalFrame.walkEnd_map (fun x => e.symm (wrap (e a) x)), LocalFrame.walkEnd_steps,
    Equiv.apply_symm_apply, val_wrap]
  have h1 := (e a).isLt
  have h2 := (e b).isLt
  unfold LineSpread.tgt
  split_ifs <;> omega

theorem walk_linePath (e : Q ≃ Fin M) (a b : Q) :
    LocalFrame.Walk (fun u v => Geometry.LineAdj (e u : ℕ) (e v)) b (linePath e a b) := by
  have key : ∀ (l : List ℕ) (u : ℕ), LocalFrame.Walk Geometry.LineAdj u l → (∀ x ∈ u :: l, x < M) →
      LocalFrame.Walk (fun u v => Geometry.LineAdj (e u : ℕ) (e v)) (e.symm (wrap (e a) u))
        (l.map fun x => e.symm (wrap (e a) x)) := by
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons q l ih =>
      intro u hw hlt
      refine ⟨?_, ih q hw.2 fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩
      dsimp only
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, val_wrap _ (hlt u List.mem_cons_self),
        val_wrap _ (hlt q (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact hw.1
  have hb : e.symm (wrap (e a) (e b)) = b :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (val_wrap _ (e b).isLt))
  have := key _ _ (LocalFrame.walk_steps (e b) (LineSpread.tgt (e a) (e b)))
    fun x hx => lt_of_mem_lineSteps hx
  rwa [hb] at this

variable {Out : Type}

/-- **The conversion of a bit circuit to a single line** (Gottesman, Section 15.2.2): the bits are
the sites of the line, and a two-bit gate moves its second bit through the bits between them by
plain SWAP gates. -/
def lineConv (D : BitCircuit Out) (e : D.Q ≃ Fin M) : BitCircuit Out :=
  conv D (Function.Embedding.refl D.Q) (linePath e)

/-- The two-bit locations of a program act on neighbours of the line. -/
def LineNN {K L : Type} (e : Q ≃ Fin M) (prog : List (L × Instr Q K)) : Prop :=
  ∀ x ∈ prog, ∀ a b h g, x.2 = .gate2 a b h g → Geometry.LineAdj (e a : ℕ) (e b)

/-- **Every two-bit location of a circuit converted to a line acts on neighbours of the line.** -/
theorem isNN_lineConv (D : BitCircuit Out) (e : D.Q ≃ Fin M) :
    LineNN (K := D.K) e (lineConv D e).prog := by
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
    rcases gate2_mem_routed (K := D.K) a g' b (linePath e a b) _ hmem u v h g hxg with
      h1 | ⟨rfl, rfl⟩
    · exact LocalFrame.Walk.rel_of_mem (walk_linePath e a b) h1
    · rw [walkEnd_linePath]
      have hne : (e u : ℕ) ≠ e b := fun h' => hab (e.injective (Fin.ext h'))
      unfold Geometry.LineAdj LineSpread.tgt
      split_ifs <;> omega

/-- **The plain SWAP conversion to a line keeps the ideal outcome.** -/
theorem noisy_lineConv_ideal [Fintype Out] [DecidableEq Out] (C : BitCircuit Out)
    (e : C.Q ≃ Fin M) : (noisy (lineConv C e)).ideal = (noisy C).ideal := by
  suffices h : (run (lineConv C e).prog (fun _ => none) St.init).r =
      (run C.prog (fun _ => none) St.init).r by
    rw [noisy_ideal, noisy_ideal]
    exact congrArg (fun r => PauliFrame.pointDistOn (C.readout r)) h
  refine (congrArg St.r (run_conv C (Function.Embedding.refl C.Q) (linePath e) (fun _ => none)
    St.init)).trans ?_
  have : (fun y => if h : y ∈ Lab C (Function.Embedding.refl C.Q) (linePath e) then
      (fun _ => (none : Option Fault)) (⟨y, h⟩ : (lineConv C e).L) else none) = fun _ => none := by
    funext y; split_ifs <;> rfl
  rw [this, run_rawProg_ideal (linePath e) C.prog fun x _ a b hab g _ => nodup_linePath e hab]

end Line

/-! ### The placement of `FT(C)` on the line -/

section Placement

variable (t : ℕ) {Q : Type} {N : ℕ}

/-- The site of the bit `(q, i)` of `FT(C)`: `i + n · e q`. -/
def ftEquiv (e : Q ≃ Fin N) : Q × Fin (2 * t + 1) ≃ Fin (N * (2 * t + 1)) :=
  (e.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem val_ftEquiv (e : Q ≃ Fin N) (x : Q × Fin (2 * t + 1)) :
    (ftEquiv t e x : ℕ) = x.2 + (2 * t + 1) * e x.1 := by
  simp [ftEquiv, finProdFinEquiv_apply_val]

theorem block_of_between {n A W i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (h1 : i + n * A < i' + n * W) (h2 : i' + n * W < i + n * A + n) : W = A ∨ W = A + 1 := by
  rcases lt_trichotomy W A with h | h | h
  · exfalso
    have := Nat.mul_le_mul_left n (show W + 1 ≤ A by omega)
    rw [mul_add, mul_one] at this
    omega
  · exact Or.inl h
  · rcases Nat.lt_or_ge W (A + 2) with h' | h'
    · right; omega
    · exfalso
      have := Nat.mul_le_mul_left n h'
      rw [mul_add] at this
      omega

variable {t}

/-- **The walks of the transversal gates stay in their two blocks**: when `a` and `b` are
neighbours of the line, the walk of the slice `i` of a gate on `a` and `b` passes only bits of
the blocks of `a` and `b`. -/
theorem fst_mem_of_mem_linePath (e : Q ≃ Fin N) {a b : Q} (hadj : Geometry.LineAdj (e a : ℕ) (e b))
    (i : Fin (2 * t + 1)) {w : Q × Fin (2 * t + 1)}
    (hw : w ∈ linePath (ftEquiv t e) (a, i) (b, i)) : w.1 = a ∨ w.1 = b := by
  have hab : a ≠ b := fun h => by subst h; unfold Geometry.LineAdj at hadj; omega
  have hm := mem_linePath (e := ftEquiv t e) (fun h => hab (congrArg Prod.fst h)) hw
  rw [val_ftEquiv, val_ftEquiv, val_ftEquiv] at hm
  simp only at hm
  have hi := i.isLt
  have hi' := w.2.isLt
  unfold Geometry.LineAdj at hadj
  rcases hadj with hadj | hadj
  · have h1 : i + (2 * t + 1) * e a < w.2 + (2 * t + 1) * e w.1 := by
      have := hm.1; rw [← hadj] at this; rw [mul_add, mul_one] at this; omega
    have h2 : w.2 + (2 * t + 1) * e w.1 < i + (2 * t + 1) * e a + (2 * t + 1) := by
      have := hm.2; rw [← hadj] at this; rw [mul_add, mul_one] at this; omega
    rcases block_of_between hi hi' h1 h2 with h | h
    · exact Or.inl (e.injective (Fin.ext h))
    · exact Or.inr (e.injective (Fin.ext (h.trans hadj)))
  · have h1 : i + (2 * t + 1) * e b < w.2 + (2 * t + 1) * e w.1 := by
      have := hm.1; rw [← hadj] at this; rw [mul_add, mul_one] at this; omega
    have h2 : w.2 + (2 * t + 1) * e w.1 < i + (2 * t + 1) * e b + (2 * t + 1) := by
      have := hm.2; rw [← hadj] at this; rw [mul_add, mul_one] at this; omega
    rcases block_of_between hi hi' h1 h2 with h | h
    · exact Or.inr (e.injective (Fin.ext h))
    · exact Or.inl (e.injective (Fin.ext (h.trans hadj)))

/-- The walk of a transversal gate between neighbouring blocks has `n - 1` sites. -/
theorem length_linePath_ft (e : Q ≃ Fin N) {a b : Q} (hadj : Geometry.LineAdj (e a : ℕ) (e b))
    (i : Fin (2 * t + 1)) : (linePath (ftEquiv t e) (a, i) (b, i)).length = 2 * t := by
  have hab : a ≠ b := fun h => by subst h; unfold Geometry.LineAdj at hadj; omega
  rw [length_linePath _ (fun h => hab (congrArg Prod.fst h)), val_ftEquiv, val_ftEquiv]
  simp only
  unfold Geometry.LineAdj at hadj
  rcases hadj with hadj | hadj <;> rw [← hadj] <;> rw [mul_add, mul_one] <;> omega

end Placement

/-! ### Runs of converted programs without two-bit gates -/

section NoGate2

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- A program without two-bit gates is converted location by location. -/
theorem run_rawProg_noGate2 (path : Q → Q → List Q) :
    ∀ (prog : List (L × Instr Q K)), (∀ x ∈ prog, ∀ a b h g, x.2 ≠ .gate2 a b h g) →
      ∀ (F : L × ℕ × Option Q → Option Fault) (s : St Q K),
        run (rawProg (Function.Embedding.refl Q) path prog) F s =
          run prog (fun l => F (l, 0, none)) s
  | [], _, _, _ => rfl
  | x :: prog, hng, F, s => by
    have hraw : rawProg (Function.Embedding.refl Q) path (x :: prog) =
        (labBlock (blockOf (Function.Embedding.refl Q) path x.2) 0).map
          (fun y => ((x.1, y.1), y.2)) ++ rawProg (Function.Embedding.refl Q) path prog := rfl
    rw [hraw, run_append, run_map_label, run_cons,
      run_rawProg_noGate2 path prog (fun y hy => hng y (List.mem_cons_of_mem _ hy))]
    congr 1
    rcases hx : x.2 with ⟨q, f⟩ | ⟨a, b, hab, g⟩ | ⟨q, c⟩
    · rfl
    · exact absurd hx (hng x List.mem_cons_self a b hab g)
    · rfl

end NoGate2

/-! ### The line conversion of `FT(C)` is a spread refinement -/

section Sim

variable (t : ℕ) {Out : Type} (C : BitCircuit Out)

/-- The gadget location of the slice of the bit `w` in the gadget of the site `s` (`s` itself for
an EC location): the second parent of a SWAP gate of the walk of `s` that moves `w` out of the
way. -/
def sib : Site t C.prog → C.Q × Fin (2 * t + 1) → Site t C.prog
  | Sum.inl x, _ => Sum.inl x
  | Sum.inr ⟨j, _⟩, w => Sum.inr ⟨j, w.2⟩

/-- **The parents of a location of the line circuit**: the site `s` of `FT(C)` whose block it
belongs to and, for a SWAP gate with occupant `w`, the gadget location of the slice of `w`. -/
def par (s : Site t C.prog) : Option (C.Q × Fin (2 * t + 1)) → Finset (Site t C.prog)
  | none => {s}
  | some w => {s, sib t C s w}

theorem par_none (s : Site t C.prog) : par t C s none = {s} :=
  rfl

theorem par_some (s : Site t C.prog) (w : C.Q × Fin (2 * t + 1)) :
    par t C s (some w) = {s, sib t C s w} :=
  rfl

/-- The labels of the locations of the line circuit: a site, a position in its block, an
occupant. -/
abbrev PLab : Type :=
  Site t C.prog × ℕ × Option (C.Q × Fin (2 * t + 1))

/-- A site of `FT(C)` is *charged* by the faults `F` of the line circuit when it is a parent of a
faulty location. -/
def Charged (F : PLab t C → Option Fault) (s : Site t C.prog) : Prop :=
  ∃ s' k occ, F (s', k, occ) ≠ none ∧ s ∈ par t C s' occ

variable {t C}

theorem charged_self {F : PLab t C → Option Fault} {s : Site t C.prog} {k : ℕ}
    {occ : Option (C.Q × Fin (2 * t + 1))} (h : F (s, k, occ) ≠ none) : Charged t C F s :=
  ⟨s, k, occ, h, by cases occ <;> simp [par]⟩

theorem charged_sib {F : PLab t C → Option Fault} {j : C.L} {i : Fin (2 * t + 1)} {k : ℕ}
    {w : C.Q × Fin (2 * t + 1)} (h : F (DagExRec.Site.gad j i, k, some w) ≠ none) :
    Charged t C F (DagExRec.Site.gad j w.2) :=
  ⟨_, k, some w, h, by simp [par, sib, DagExRec.Site.gad]⟩

variable {N : ℕ} (e : C.Q ≃ Fin N)

/-- **One transversal gadget on the line** (the heart of the spread analysis). Let the two-bit
gate `g` act on neighbours `a`, `b` of the line. The line conversion of its transversal gadget,
with any faults `F`, ends in the state of the transversal gadget in which the slices whose
gadget location is charged are faulty (with the outputs of the line circuit) and the others are
ideal: an uncharged slice is never touched by a faulty location, since a faulty SWAP gate moving
one of its bits charges it. -/
theorem run_gadget (j : C.L) {a b : C.Q} (hab : a ≠ b) (g : Bool → Bool → Bool × Bool)
    (hadj : Geometry.LineAdj (e a : ℕ) (e b)) (F : PLab t C → Option Fault)
    (s : St (C.Q × Fin (2 * t + 1)) ((C.K ⊕ C.Q) × Fin (2 * t + 1))) :
    ∃ Fc : Site t C.prog → Option Fault,
      (∀ i, Fc (DagExRec.Site.gad j i) ≠ none → Charged t C F (DagExRec.Site.gad j i)) ∧
      run (rawProg (Function.Embedding.refl _) (linePath (ftEquiv t e))
        (gadList t C.prog j (.gate2 a b hab g))) F s =
        run (gadList t C.prog j (.gate2 a b hab g)) Fc s := by
  classical
  set path := linePath (ftEquiv t e) with hpath
  have hnd : ∀ i : Fin (2 * t + 1), ((a, i) :: (b, i) :: path (a, i) (b, i)).Nodup :=
    fun i => nodup_linePath _ (fun h => hab (congrArg Prod.fst h))
  have hin : ∀ i : Fin (2 * t + 1), ∀ w ∈ path (a, i) (b, i), w.1 = a ∨ w.1 = b :=
    fun i w hw => fst_mem_of_mem_linePath e hadj i hw
  -- the physical run, slice by slice
  have phys : ∀ (is : List (Fin (2 * t + 1))), is.Nodup →
      ∀ s : St (C.Q × Fin (2 * t + 1)) ((C.K ⊕ C.Q) × Fin (2 * t + 1)),
      (∀ i', ¬Charged t C F (DagExRec.Site.gad j i') →
        (run (rawProg (Function.Embedding.refl _) path (is.map fun i =>
            (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s).x (a, i') =
          (if i' ∈ is then (g (s.x (a, i')) (s.x (b, i'))).1 else s.x (a, i')) ∧
        (run (rawProg (Function.Embedding.refl _) path (is.map fun i =>
            (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s).x (b, i') =
          (if i' ∈ is then (g (s.x (a, i')) (s.x (b, i'))).2 else s.x (b, i'))) ∧
      (∀ q i, q ≠ a → q ≠ b →
        (run (rawProg (Function.Embedding.refl _) path (is.map fun i =>
            (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s).x (q, i) = s.x (q, i)) ∧
      (run (rawProg (Function.Embedding.refl _) path (is.map fun i =>
          (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s).r = s.r := by
    intro is
    induction is with
    | nil =>
      intro _ s
      refine ⟨fun i' _ => ?_, fun _ _ _ _ => rfl, rfl⟩
      rw [ite_eq_right List.not_mem_nil, ite_eq_right List.not_mem_nil]
      exact ⟨rfl, rfl⟩
    | cons i'' is ih =>
      intro hnd' s
      rw [List.nodup_cons] at hnd'
      set s1 := run (labBlock (routed (a, i'') g (b, i'') (path (a, i'') (b, i''))) 0)
        (fun y => F (DagExRec.Site.gad j i'', y)) s with hs1
      have hstep : run (rawProg (Function.Embedding.refl _) path ((i'' :: is).map fun i =>
          (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s =
          run (rawProg (Function.Embedding.refl _) path (is.map fun i =>
            (DagExRec.Site.gad j i, lift t i (.gate2 a b hab g)))) F s1 := by
        rw [List.map_cons]
        change run ((labBlock (routed (a, i'') g (b, i'') (path (a, i'') (b, i''))) 0).map
          (fun y => ((DagExRec.Site.gad j i'', y.1), y.2)) ++ _) F s = _
        rw [run_append, run_map_label]
        rfl
      obtain ⟨ih1, ih2, ih3⟩ := ih hnd'.2 s1
      rw [hstep]
      refine ⟨fun i' hi' => ?_, fun q i hqa hqb => ?_, ?_⟩
      · rw [(ih1 i' hi').1, (ih1 i' hi').2]
        by_cases hii : i' = i''
        · subst hii
          have hall : ∀ y, F (DagExRec.Site.gad j i', y) = none := fun y => by
            by_contra h
            exact hi' (charged_self h)
          obtain ⟨r1, r2, -⟩ := routed_ideal (K := (C.K ⊕ C.Q) × Fin (2 * t + 1)) (a, i') g (b, i')
            _ (hnd i') 0 _ hall s
          rw [ite_eq_right hnd'.1, ite_eq_right hnd'.1, ite_eq_left List.mem_cons_self,
            ite_eq_left List.mem_cons_self]
          exact ⟨r1, r2⟩
        · have hpres : ∀ z : C.Q × Fin (2 * t + 1), z.2 = i' → s1.x z = s.x z := by
            intro z hz
            refine routed_x_preserve (a, i'') (b, i'') g _ (hnd i'') 0 _ s ?_ ?_ fun k => ?_
            · intro h; rw [h] at hz; exact hii hz.symm
            · intro h; rw [h] at hz; exact hii hz.symm
            · by_contra h
              exact hi' (hz ▸ charged_sib h)
          rw [hpres (a, i') rfl, hpres (b, i') rfl]
          simp [List.mem_cons, hii]
      · rw [ih2 q i hqa hqb]
        refine routed_x_of_notMem (a, i'') g (b, i'') _ 0 _ s (fun h => hqa (congrArg Prod.fst h))
          fun h => ?_
        rcases List.mem_cons.mp h with h | h
        · exact hqb (congrArg Prod.fst h)
        · rcases hin i'' _ h with h' | h' <;> simp_all
      · rw [ih3]
        exact routed_r _ _ _ _ _ _ _
  obtain ⟨h1, h2, h3⟩ := phys (List.finRange (2 * t + 1)) (List.nodup_finRange _) s
  set fin := run (rawProg (Function.Embedding.refl _) path
    (gadList t C.prog j (.gate2 a b hab g))) F s with hfin
  let Fc : Site t C.prog → Option Fault := fun site =>
    if Charged t C F site then some (fin.x (a, idx t C.prog site), fin.x (b, idx t C.prog site))
    else none
  refine ⟨Fc, fun i h => ?_, ?_⟩
  · by_contra hc
    exact h (ite_eq_right hc)
  obtain ⟨c1, -⟩ := slice_run_gadList t (Instr.gate2 a b hab g)
    (fun i => (DagExRec.Site.gad j i : Site t C.prog)) Fc
    (List.finRange (2 * t + 1)) (List.nodup_finRange _) s
  have hcoarse : ∀ q i', (run (gadList t C.prog j (.gate2 a b hab g)) Fc s).x (q, i') =
      ((Instr.gate2 a b hab g).applyC (Fc (DagExRec.Site.gad j i')) (dec t s.r)
        (slice t i' s)).x q := by
    intro q i'
    have := congrArg (fun z => St.x z q) (c1 i')
    simpa [slice, List.mem_finRange, gadList] using this
  have h3' : fin.r = s.r := h3
  refine St.ext (funext fun ⟨q, i'⟩ => ?_) ?_
  · rw [hcoarse]
    by_cases hC : Charged t C F (DagExRec.Site.gad j i')
    · have hF : Fc (DagExRec.Site.gad j i') = some (fin.x (a, i'), fin.x (b, i')) :=
        ite_eq_left hC
      rw [hF]
      simp only [Instr.applyC, Instr.qfault, slice]
      by_cases hqb : q = b
      · subst hqb; rw [Function.update_self]
      · by_cases hqa : q = a
        · subst hqa; rw [Function.update_of_ne hqb, Function.update_self]
        · rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
          exact h2 q i' hqa hqb
    · have hF : Fc (DagExRec.Site.gad j i') = none := ite_eq_right hC
      rw [hF]
      simp only [Instr.applyC, Instr.qact, slice]
      obtain ⟨e1, e2⟩ := h1 i' hC
      simp only [List.mem_finRange, ite_true] at e1 e2
      by_cases hqb : q = b
      · subst hqb; rw [Function.update_self]; exact e2
      · by_cases hqa : q = a
        · subst hqa; rw [Function.update_of_ne hqb, Function.update_self]; exact e1
        · rw [Function.update_of_ne hqb, Function.update_of_ne hqa]
          exact h2 q i' hqa hqb
  · rw [h3', run_r_of_noMeas (fun x hx => ?_) Fc s]
    unfold gadList at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    trivial

variable (t C) in
/-- The part of `FT(C)` simulating the location `x` of `C`: its gadget and the EC gadgets of its
outgoing links. -/
abbrev blk (x : C.L × Instr C.Q C.K) : List (Site t C.prog × FInstr t C.Q C.K) :=
  gadList t C.prog x.1 x.2 ++ ecsOf t C.prog x.1 x.2.supp

theorem not_gate2_of_mem_ecsOf {l : C.L} {qs : List C.Q}
    {y : Site t C.prog × FInstr t C.Q C.K} (hy : y ∈ ecsOf t C.prog l qs)
    (u v : C.Q × Fin (2 * t + 1)) (h : u ≠ v) (g : Bool → Bool → Bool × Bool) :
    y.2 ≠ .gate2 u v h g := by
  unfold ecsOf at hy
  obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hy
  split_ifs at hq
  · unfold ecList measPhase corrPhase at hq
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq <;>
      simp
  · cases hq

/-- **The simulation of the line circuit by `FT(C)`** (Lemma 14.5 for the spread refinement): for
every choice of faults of the line conversion of `FT(C)` there are faults of `FT(C)`, at charged
sites only, under which `FT(C)` ends in the same state. -/
theorem exists_line_sim (hNN : LineNN (K := C.K) e C.prog) (F : PLab t C → Option Fault) :
    ∀ (P' : List (C.L × Instr C.Q C.K)), (P'.map Prod.fst).Nodup → (∀ x ∈ P', x ∈ C.prog) →
      ∀ s : St (C.Q × Fin (2 * t + 1)) ((C.K ⊕ C.Q) × Fin (2 * t + 1)),
        ∃ Fc : Site t C.prog → Option Fault, (∀ site, Fc site ≠ none → Charged t C F site) ∧
          run (rawProg (Function.Embedding.refl _) (linePath (ftEquiv t e))
            (P'.flatMap (blk t C))) F s = run (P'.flatMap (blk t C)) Fc s
  | [], _, _, s => ⟨fun _ => none, fun _ h => absurd rfl h, rfl⟩
  | x :: P', hnd, hsub, s => by
    classical
    rw [List.map_cons, List.nodup_cons] at hnd
    set path := linePath (ftEquiv t e) with hpath
    obtain ⟨Fc1, hFc1, hrun1⟩ : ∃ Fc1 : Site t C.prog → Option Fault,
        (∀ i, Fc1 (DagExRec.Site.gad x.1 i) ≠ none → Charged t C F (DagExRec.Site.gad x.1 i)) ∧
        run (rawProg (Function.Embedding.refl _) path (gadList t C.prog x.1 x.2)) F s =
          run (gadList t C.prog x.1 x.2) Fc1 s := by
      rcases hx2 : x.2 with ⟨q, f⟩ | ⟨a, b, hab, g⟩ | ⟨q, c⟩
      · refine ⟨fun site => F (site, 0, none), fun i h => charged_self h,
          run_rawProg_noGate2 path _ (fun y hy u v h g => ?_) F s⟩
        unfold gadList at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        simp [lift]
      · exact run_gadget e x.1 hab g (hNN x (hsub x List.mem_cons_self) a b hab g hx2) F s
      · refine ⟨fun site => F (site, 0, none), fun i h => charged_self h,
          run_rawProg_noGate2 path _ (fun y hy u v h g => ?_) F s⟩
        unfold gadList at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        simp [lift]
    set s1 := run (gadList t C.prog x.1 x.2) Fc1 s with hs1
    have hrun2 := run_rawProg_noGate2 path (ecsOf t C.prog x.1 x.2.supp)
      (fun y hy u v h g => not_gate2_of_mem_ecsOf hy u v h g) F s1
    set s2 := run (ecsOf t C.prog x.1 x.2.supp) (fun site => F (site, 0, none)) s1 with hs2
    obtain ⟨Fc3, hFc3, hrun3⟩ := exists_line_sim hNN F P' hnd.2
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) s2
    let Fc : Site t C.prog → Option Fault := fun site =>
      if owner t C.prog site = x.1 then (if site.isLeft then F (site, 0, none) else Fc1 site)
      else Fc3 site
    have e1 : run (gadList t C.prog x.1 x.2) Fc s = s1 := by
      refine run_congr (fun y hy => ?_) s
      unfold gadList at hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      simp [Fc, owner, DagExRec.Site.gad]
    have e2 : run (ecsOf t C.prog x.1 x.2.supp) Fc s1 = s2 := by
      refine run_congr (fun y hy => ?_) s1
      obtain ⟨k, c, hk, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
      rw [he]
      simp [Fc, owner, hk, DagExRec.Site.ec]
    have e3 : run (P'.flatMap (blk t C)) Fc s2 = run (P'.flatMap (blk t C)) Fc3 s2 := by
      refine run_congr (fun y hy => ?_) s2
      obtain ⟨x', hx', hy'⟩ := List.mem_flatMap.mp hy
      have ho := owner_of_mem_block (List.mem_map_of_mem (f := Prod.fst) hy')
      have hne : x'.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      simp [Fc, ho, hne]
    refine ⟨Fc, fun site hsite => ?_, ?_⟩
    · simp only [Fc] at hsite
      split_ifs at hsite with ho hl
      · exact charged_self hsite
      · rcases site with site | ⟨j, i⟩
        · simp at hl
        · change j = x.1 at ho
          subst ho
          exact hFc1 i hsite
      · exact hFc3 site hsite
    · have hraw : rawProg (Function.Embedding.refl _) path ((x :: P').flatMap (blk t C)) =
          rawProg (Function.Embedding.refl _) path (gadList t C.prog x.1 x.2) ++
            rawProg (Function.Embedding.refl _) path (ecsOf t C.prog x.1 x.2.supp) ++
            rawProg (Function.Embedding.refl _) path (P'.flatMap (blk t C)) := by
        simp only [rawProg, List.flatMap_cons, List.flatMap_append, List.append_assoc]
      rw [hraw, run_append, run_append, hrun1, hrun2, hrun3, List.flatMap_cons, run_append,
        run_append, e1, e2, e3]

/-- The two-bit locations of `FT(C)` are transversal gates of two-bit locations of `C`. -/
theorem gate2_mem_ft {x : Site t C.prog × FInstr t C.Q C.K} (hx : x ∈ (ft t C).prog)
    {u v : C.Q × Fin (2 * t + 1)} {h : u ≠ v} {g : Bool → Bool → Bool × Bool}
    (hxg : x.2 = .gate2 u v h g) :
    ∃ y ∈ C.prog, ∃ a b hab, ∃ i : Fin (2 * t + 1), y.2 = .gate2 a b hab g ∧ u = (a, i) ∧
      v = (b, i) := by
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
      injection hxg with h1 h2 h3
      exact ⟨y, hy, a, b, hab, i, by rw [hyi, h3], h1.symm, h2.symm⟩
  · exact absurd hxg (not_gate2_of_mem_ecsOf hx u v h g)

/-- **The blocks of the line circuit have at most `4 t + 1 = 2 n - 1` locations** when `C` acts
on neighbours of the line. -/
theorem length_blockOf_line (hNN : LineNN (K := C.K) e C.prog) :
    ∀ x ∈ (ft t C).prog,
      (blockOf (Function.Embedding.refl _) (linePath (ftEquiv t e)) x.2).length ≤ 4 * t + 1 := by
  intro x hx
  rcases hx2 : x.2 with ⟨q, f⟩ | ⟨u, v, huv, g⟩ | ⟨q, c⟩
  · simp [blockOf]
  · obtain ⟨y, hy, a, b, hab, i, hyi, rfl, rfl⟩ := gate2_mem_ft hx hx2
    simp only [blockOf, Function.Embedding.refl_apply, length_routed,
      length_linePath_ft e (hNN y hy a b hab g hyi) i]
    omega
  · simp [blockOf]

end Sim

/-! ### The number of locations attributed to a site -/

section Count

variable {P : Type} [DecidableEq P] [Fintype P] {Out : Type}

/-- The locations of the block of a location number at most `A` when every block does. -/
theorem card_site_le (D : BitCircuit Out) (home : D.Q ↪ P) (path : D.Q → D.Q → List P) {A : ℕ}
    (hA : ∀ x ∈ D.prog, (blockOf home path x.2).length ≤ A) (l : D.L) :
    #(univ.filter fun y : (conv D home path).L => y.val.1 = l) ≤ A := by
  classical
  obtain ⟨⟨l', ins⟩, hmem, hl'⟩ := List.mem_map.mp (D.complete l)
  simp only at hl'
  subst hl'
  let T := ((labBlock (blockOf home path ins) 0).map Prod.fst).toFinset
  refine (card_le_card_of_injOn (fun y : (conv D home path).L => y.val.2) (t := T)
    (fun y hy => ?_) (fun y hy y' hy' he => ?_)).trans ?_
  · have hpar : y.val.1 = l' := (mem_filter.mp (mem_coe.mp hy)).2
    have hy0 := List.mem_map.mp (List.mem_toFinset.mp y.property)
    obtain ⟨x, hx, z, hz, he⟩ := mem_rawProg hy0.choose_spec.1
    have hy1 := hy0.choose_spec.2
    have hxl : x.1 = l' := by rw [← hpar, ← hy1, he]
    have hxi : x = (l', ins) := List.inj_on_of_nodup_map D.nodup hx hmem hxl
    subst hxi
    rw [Finset.mem_coe, List.mem_toFinset]
    refine List.mem_map.mpr ⟨z, hz, ?_⟩
    change z.1 = y.val.2
    rw [← hy1, he]
  · have hpar : y.val.1 = l' := (mem_filter.mp (mem_coe.mp hy)).2
    have hpar' : y'.val.1 = l' := (mem_filter.mp (mem_coe.mp hy')).2
    exact Subtype.ext (Prod.ext (hpar.trans hpar'.symm) he)
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, length_labBlock]
    exact hA _ hmem

end Count

/-! ### The spread refinement and the level reduction of one level -/

section Level

variable (t : ℕ) {Out : Type} (C : BitCircuit Out) {N : ℕ} (e : C.Q ≃ Fin N)

variable {t C} in
/-- **The parents of a location never lie in the exRecs of two different locations**: two
distinct parents are gadget locations of the same location of `C`. -/
theorem par_sep (s : Site t C.prog) (occ : Option (C.Q × Fin (2 * t + 1))) :
    ∀ l ∈ par t C s occ, ∀ l' ∈ par t C s occ, l ≠ l' → ∀ L L',
      l ∈ C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L (fun _ => false) →
      l' ∈ C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L' (fun _ => false) →
      L = L' := by
  intro l hl l' hl' hne L L' hL hL'
  cases occ with
  | none =>
    rw [par_none, mem_singleton] at hl hl'
    exact absurd (hl.trans hl'.symm) hne
  | some w =>
    rcases s with x | ⟨j, i⟩
    · rw [par_some, mem_insert, mem_singleton] at hl hl'
      simp only [sib, or_self] at hl hl'
      exact absurd (hl.trans hl'.symm) hne
    · have hgad : ∀ l ∈ par t C (Sum.inr ⟨j, i⟩) (some w), ∀ L,
          l ∈ C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L
            (fun _ => false) → j = L := by
        intro l hl L hL
        rw [par_some, mem_insert, mem_singleton] at hl
        rw [DagExRec.Wiring.mem_exRec] at hL
        rcases hl with rfl | rfl
        · exact (C.wiring.inExRec_gad (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L _ j
            i).mp hL
        · exact (C.wiring.inExRec_gad (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L _ j
            w.2).mp hL
      exact (hgad l hl L hL).symm.trans (hgad l' hl' L' hL')

/-- The number of sites that a location of the line circuit can have as parents' siblings: the
sites of one gadget. -/
def siteGroup : Site t C.prog → Finset (Site t C.prog)
  | Sum.inl x => {Sum.inl x}
  | Sum.inr ⟨j, _⟩ => univ.image fun i => (Sum.inr ⟨j, i⟩ : Site t C.prog)

variable {t C} in
theorem mem_siteGroup_of_mem_par {l s : Site t C.prog} {occ : Option (C.Q × Fin (2 * t + 1))}
    (h : l ∈ par t C s occ) : s ∈ siteGroup t C l := by
  cases occ with
  | none =>
    rw [par_none, mem_singleton] at h
    subst h
    rcases l with x | ⟨j, i⟩ <;> simp [siteGroup]
  | some w =>
    rw [par_some, mem_insert, mem_singleton] at h
    rcases h with rfl | h
    · rcases l with x | ⟨j, i⟩ <;> simp [siteGroup]
    · rcases s with x | ⟨j, i⟩
      · simp only [sib] at h
        subst h
        simp [siteGroup]
      · simp only [sib] at h
        subst h
        simp [siteGroup]

theorem card_siteGroup_le (l : Site t C.prog) : #(siteGroup t C l) ≤ 2 * t + 1 := by
  rcases l with x | ⟨j, i⟩
  · simp [siteGroup]
  · exact card_image_le.trans (by simp)

variable {t C} in
theorem card_par_le (s : Site t C.prog) (occ : Option (C.Q × Fin (2 * t + 1))) :
    #(par t C s occ) ≤ 2 := by
  cases occ with
  | none => rw [par_none, card_singleton]; omega
  | some w => rw [par_some]; exact (card_insert_le _ _).trans (by rw [card_singleton])

variable [Fintype Out] [DecidableEq Out]

/-- **The line conversion of `FT(C)` is a spread refinement of `FT(C)`** (gadgets with a spread):
every location is attributed to the site of its block and, for a SWAP gate, to the gadget
location of the slice of the bit it moves (`par`). The field `sim` is proved
(`exists_line_sim`), for every circuit `C` acting on neighbours of the line. -/
noncomputable def lineRefinement (hNN : LineNN (K := C.K) e C.prog) :
    SpreadRefinement (noisy (lineConv (ft t C) (ftEquiv t e))) (noisy (ft t C)) where
  parents y := par t C y.val.1 y.val.2.2
  sim {Φ} F := by
    obtain ⟨Fc, hFc, heq⟩ := exists_line_sim e hNN
      (fun y : (ft t C).L × ℕ × Option (ft t C).Q =>
        if h : y ∈ Lab (ft t C) (Function.Embedding.refl _) (linePath (ftEquiv t e)) then
          F.val ⟨y, h⟩ else none) C.prog C.nodup (fun _ h => h) St.init
    refine ⟨⟨Fc, fun site hs => ?_⟩, ?_⟩
    · by_contra hne
      obtain ⟨s', k, occ, hF, hmem⟩ := hFc site hne
      dsimp only at hF
      split_ifs at hF with hl
      · have hΦ : (⟨(s', k, occ), hl⟩ : (lineConv (ft t C) (ftEquiv t e)).L) ∈ Φ := by
          by_contra h
          exact hF (F.property _ h)
        exact hs (mem_biUnion.mpr ⟨_, hΦ, hmem⟩)
      · exact hF rfl
    · have h1 := run_conv (ft t C) (Function.Embedding.refl _) (linePath (ftEquiv t e)) F.val
        St.init
      change PauliFrame.pointDistOn ((ft t C).readout
          (run (C.prog.flatMap (blk t C)) Fc St.init).r) =
        PauliFrame.pointDistOn ((ft t C).readout
          (run (lineConv (ft t C) (ftEquiv t e)).prog F.val St.init).r)
      rw [← heq]
      exact congrArg (fun st => PauliFrame.pointDistOn ((ft t C).readout st.r)) h1.symm

variable {C}

/-- **At most `n (4 t + 1)` locations of the line circuit have a given parent**: those of the
blocks of the sites of one gadget. -/
theorem card_fiber_lineRefinement_le (hNN : LineNN (K := C.K) e C.prog) (l : Site t C.prog) :
    #((lineRefinement t C e hNN).fiber l) ≤ (2 * t + 1) * (4 * t + 1) := by
  have hsub : (lineRefinement t C e hNN).fiber l ⊆ (siteGroup t C l).biUnion fun s : (ft t C).L =>
      univ.filter fun y : (lineConv (ft t C) (ftEquiv t e)).L => y.val.1 = s := by
    intro y hy
    have hy' : l ∈ par t C y.val.1 y.val.2.2 := (lineRefinement t C e hNN).mem_fiber.mp hy
    exact mem_biUnion.mpr ⟨y.val.1, mem_siteGroup_of_mem_par hy', mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun s _ =>
    card_site_le (ft t C) _ _ (length_blockOf_line e hNN) s).trans ?_)
  exact Nat.mul_le_mul_right _ (card_siteGroup_le t C l)

/-- **One level of the line tower**: the line conversion of `FT(C)` simulates `C`, with the
malignant sets of `BitTower.levelReduction` reached through the spread refinement. -/
noncomputable def lineLevelReduction (hNN : LineNN (K := C.K) e C.prog) :
    LevelReduction (noisy (lineConv (ft t C) (ftEquiv t e))) (noisy C) :=
  (lineRefinement t C e hNN).refine (levelReduction t C)
    (fun L => C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L fun _ => false)
    (fun _ _ hS => (mem_powersetCard.mp hS).1) fun y => par_sep y.val.1 y.val.2.2

/-- The constant of the level map of the line tower:
`c = C(9 n, t + 1) (n (4 t + 1))^(t + 1)`, `n = 2 t + 1`. -/
noncomputable abbrev lineConst : ℝ :=
  ((exRecBound t).choose (t + 1) : ℝ) * (((2 * t + 1) * (4 * t + 1) : ℕ) : ℝ) ^ (t + 1)

/-- **The enumerator of one level of the line tower**: for `0 ≤ q ≤ 1` the rate after reduction is
at most `c q^⌈(t + 1) / 2⌉`: a malignant set of `t + 1` locations of `FT(C)` is reached by at
least `⌈(t + 1) / 2⌉` faults of the line circuit, since a fault has at most two parents. -/
theorem enumerator_lineLevelReduction_le (hNN : LineNN (K := C.K) e C.prog) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : C.L) :
    (lineLevelReduction t e hNN).enumerator L q ≤ lineConst t * q ^ (t / 2 + 1) := by
  have h := (lineRefinement t C e hNN).enumerator_refine_le (levelReduction t C)
    (fun L => C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L fun _ => false)
    (fun _ _ hS => (mem_powersetCard.mp hS).1) (fun y => par_sep y.val.1 y.val.2.2)
    (B := (2 * t + 1) * (4 * t + 1)) (s := t + 1) (card_fiber_lineRefinement_le t e hNN)
    (fun y => card_par_le y.val.1 y.val.2.2) (fun _ _ hS => (mem_powersetCard.mp hS).2) hq0 hq1 L
  refine h.trans ?_
  have hexp : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
  rw [hexp]
  have hmal : (#((levelReduction t C).malignant L) : ℝ) ≤ (exRecBound t).choose (t + 1) := by
    have hc : #((levelReduction t C).malignant L) =
        (#(C.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) L
          fun _ => false)).choose (t + 1) := by
      rw [levelReduction_malignant]
      exact card_powersetCard _ _
    rw [hc]
    exact_mod_cast Nat.choose_le_choose _ (card_exRec_le t C L _)
  have hq : 0 ≤ (((2 * t + 1) * (4 * t + 1) : ℕ) : ℝ) ^ (t + 1) * q ^ (t / 2 + 1) := by
    positivity
  unfold lineConst
  nlinarith

end Level

/-! ### The tower on one line -/

section Tower

variable (t : ℕ) {Out : Type}

/-- A bit circuit with its bits identified with the sites `Fin N` of a line. -/
structure LPlaced (Out : Type) where
  /-- The circuit. -/
  C : BitCircuit Out
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a bit. -/
  e : C.Q ≃ Fin N

/-- **One level of the line tower**: `FT(C)`, the bit `(q, i)` on the site `i + n · e q`,
converted to the single line. -/
def lstep (X : LPlaced Out) : LPlaced Out where
  C := lineConv (ft t X.C) (ftEquiv t X.e)
  N := X.N * (2 * t + 1)
  e := ftEquiv t X.e

/-- **The tower on a single line** (Gottesman, Section 15.2.2): the logical circuit at level `0`,
and at level `k + 1` the line conversion of `FT` of the level `k`. -/
def ltower (X : LPlaced Out) : ℕ → LPlaced Out
  | 0 => X
  | k + 1 => lstep t (ltower X k)

/-- **Every level of the line tower acts on neighbours of the line**, given that the logical
circuit does. -/
theorem lineNN_ltower (X : LPlaced Out) (h0 : LineNN (K := X.C.K) X.e X.C.prog) :
    ∀ k, LineNN (K := (ltower t X k).C.K) (ltower t X k).e (ltower t X k).C.prog
  | 0 => h0
  | k + 1 => isNN_lineConv (ft t (ltower t X k).C) (ftEquiv t (ltower t X k).e)

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

theorem one_le_lineConst : 1 ≤ lineConst t := by
  have h1 : (1 : ℝ) ≤ (exRecBound t).choose (t + 1) := by
    exact_mod_cast Nat.choose_pos (show t + 1 ≤ 9 * (2 * t + 1) by omega)
  have h2 : (1 : ℝ) ≤ (((2 * t + 1) * (4 * t + 1) : ℕ) : ℝ) ^ (t + 1) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  unfold lineConst
  nlinarith

/-- **The threshold theorem on a single line, unconditionally** (Gottesman, Section 15.2.2, with
the spread gadgets of Section 16.3). Let `X` be a bit circuit acting on neighbours of a line. In
the tower whose every level is `FT` (repetition code of length `2 t + 1`) of the level below,
converted to nearest-neighbour gates on the same line with plain SWAP gates, every rate `p ≥ 0`
with `c p^(t / 2) < 1` is tolerated, `c = C(9 n, t + 1) (n (4 t + 1))^(t + 1)`. For `t ≥ 2`
(distance `5` and more) this is a positive threshold; no level reduction is assumed. -/
theorem ltower_toleratesRate (X : LPlaced Out) (h0 : LineNN (K := X.C.K) X.e X.C.prog) {p : ℝ}
    (hp : 0 ≤ p) (hθ : lineConst t * p ^ (t / 2) < 1) :
    ToleratesRate (Loc := fun k => (ltower t X k).C.L) I (fun k => noisy (ltower t X k).C) p := by
  have hp1 : p ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ p ^ (t / 2) := one_le_pow₀ h.le
    nlinarith [one_le_lineConst t]
  refine toleratesRate_of_levelReduces (Loc := fun k => (ltower t X k).C.L)
    (fun k => noisy (ltower t X k).C) (c := lineConst t) (t := t / 2)
    (by linarith [one_le_lineConst t]) hp hθ fun k q hq hqp => ?_
  exact (lineLevelReduction t (ltower t X k).e (lineNN_ltower t X h0 k)).levelReduces fun L =>
    enumerator_lineLevelReduction_le t (ltower t X k).e (lineNN_ltower t X h0 k) hq
      (hqp.trans hp1) L

/-- The constant for the distance-5 repetition code (`t = 2`): `C(45, 3) · 45³ = 1293063750`. -/
theorem lineConst_two : lineConst 2 = 1293063750 := by
  norm_num [lineConst, exRecBound, Nat.choose]

/-- **The distance-5 code on a single line** (Gottesman, Section 15.2.2, p. 284): with the
repetition code of length `5`, the line tower of a bit circuit acting on neighbours of the line
tolerates every rate `p < 1 / 1293063750`, although a single faulty SWAP gate can damage two
bits of a block. -/
theorem line_toleratesRate_five (X : LPlaced Out) (h0 : LineNN (K := X.C.K) X.e X.C.prog)
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / 1293063750) :
    ToleratesRate (Loc := fun k => (ltower 2 X k).C.L) I (fun k => noisy (ltower 2 X k).C) p := by
  refine ltower_toleratesRate 2 X h0 hp ?_
  rw [lineConst_two]
  norm_num
  linarith

/-- A bit circuit converted to the line by plain SWAP gates, as the logical level of the line
tower. -/
def lineLocalized {N : ℕ} (C : BitCircuit Out) (e : C.Q ≃ Fin N) : LPlaced Out where
  C := lineConv C e
  N := N
  e := e

/-- **Fault tolerance on a single line for every bit circuit** (`t = 2`): lay the logical circuit
`C` out on the line (any enumeration `e` of its bits, gates routed by plain SWAP gates), and
build the line tower with the distance-5 repetition code on it. For every rate
`p < 1 / 1293063750` and every `ε > 0`, all high enough levels, under every adversarial local
stochastic noise of rate at most `p`, have an outcome distribution within `ε` of the ideal
outcome distribution of `C`. Every two-bit location of every level acts on neighbours of the
line (`lineNN_ltower`). -/
theorem lineLocalize_toleratesRate {N : ℕ} (C : BitCircuit Out) (e : C.Q ≃ Fin N) {p : ℝ}
    (hp : 0 ≤ p) (hlt : p < 1 / 1293063750) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (ltower 2 (lineLocalized C e) l).C) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (noisy C).ideal ≤ ε := by
  have h := line_toleratesRate_five (I := I) (lineLocalized C e) (isNN_lineConv C e) hp hlt
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl ν hν
  rwa [show (noisy (ltower 2 (lineLocalized C e) 0).C).ideal = (noisy C).ideal from
    noisy_lineConv_ideal C e] at this

end Tower

/-! ### A concrete circuit (non-vacuity) -/

/-- **The line tower of a concrete circuit** (non-vacuity): the 9-location circuit
`BitTower.demo`, laid out on a single line and concatenated with the distance-5 repetition code,
outputs its ideal outcome `(1, 0, 1)` with probability tending to `1` at the rate `10⁻¹⁰`, on
circuits whose every two-bit location acts on neighbours of one line. -/
theorem demo_line_toleratesRate :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (ltower 2 (lineLocalized demo (Fintype.equivFin demo.Q)) l).C) Unit,
        (∀ L, ν.rate L ≤ 1 / 10000000000) →
        totalVariationDistance ν.out (PauliFrame.pointDistOn (true, false, true)) ≤ ε := by
  have h := lineLocalize_toleratesRate (I := Unit) demo (Fintype.equivFin demo.Q)
    (p := 1 / 10000000000) (by norm_num) (by norm_num)
  rwa [noisy_ideal, demo_outcome] at h

end LineBitTower
