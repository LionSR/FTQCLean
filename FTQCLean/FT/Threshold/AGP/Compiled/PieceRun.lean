/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Tape
import FTQCLean.FT.Threshold.AGP.Compiled.SpecPlace

/-!
# A list of AGP locations placed in a CSS circuit is a frame run with its tape

A gadget or an EC gadget of `FT(C)` (`AGP.Compile.ft`) is a list of AGP locations placed on the
qubits of its blocks. In one picture, with no faults and a tape, its run in `FT(C)` is read on
its qubits as the frame run of its locations with their tape bits made faults
(`AGP.pieceRun`), from the bits of the state on its qubits (`AGP.run_piece`); the record of a
measurement read in the picture, when no later location acts on the measured qubit, is the final
bit of that qubit.

The frame run is additive (`FrameCircuit.run_xor`), so an additive function of it is the sum of
its values on single bits of the input (`AGP.sum_run_ofBits`) and on single tape bits
(`AGP.sum_run_tapeVec`). This is how a property of a gadget at every input and every tape is
checked on finitely many runs.

## Main definitions

* `AGP.tapeVec`, `AGP.pieceRun`: the tape of a list of locations as faults, and its frame run.
* `AGP.ofBits`: the number with the given bits below `N`.
* `AGP.wd`: the seven bits of a frame state from a position, as a word.

## Main statements

* `AGP.run_piece`: **a placed list of locations runs as its frame run with its tape**.
* `AGP.sum_run_ofBits`, `AGP.sum_run_tapeVec`: additive functions of the frame run on single bits.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Definition 10.6.
-/

namespace AGP

open FrameCircuit

/-! ### The frame run of a list of locations with its tape -/

/-- **The tape of a list of locations as fault components** in the picture `p`: the bit `ω a` at a
location whose outcome is a tape bit, `0` elsewhere. -/
def tapeVec (os : List Op) (p : Pic) (ω : ℕ → Bool) (a : ℕ) : ℕ :=
  if (os.getD a (.restG 0)).isTape p && decide (a < os.length) then (ω a).toNat else 0

/-- **The frame run of a list of locations** in the picture `p` with the tape `ω`, from the state
`x`: the locations with their tape bits made faults. -/
def pieceRun (os : List Op) (p : Pic) (ω : ℕ → Bool) (x : ℕ) : ℕ :=
  run (tapeVec os p ω) (stepsFrom p 0 (os.map (Op.tapeOp p))) x

/-- **A placed list of locations runs as its frame run with its tape**: the locations `os` placed
along a map `ι` of qubits injective on a set `U` of qubits below `m` holding all their qubits,
with labels `lab` injective on their numbers and the bases of the picture `p`, run with no faults
and the tape `ω` from a state whose bits on `U` are those of `x`, give on `U` the bits of the
frame run from `x`; when no later location acts on a measured qubit, the record of a measurement
read in the picture is the final bit of its qubit. -/
theorem run_piece {X L' : Type} [DecidableEq X] [DecidableEq L'] (m : ℕ) [NeZero m]
    (os : List Op) (hok : ∀ o ∈ os, o.IsCSSOn m) {ι : ℕ → X} {U : Set ℕ}
    (hUm : ∀ q ∈ U, q < m) (hU : ∀ o ∈ os, ∀ q ∈ o.qubits, q ∈ U) (hι : Set.InjOn ι U)
    {lab : ℕ → L'} (hlab : Set.InjOn lab {a | a < os.length}) (p : Pic) {β : L' → Bool}
    (hβ : ∀ a < os.length, β (lab a) = p.basis (os.getD a (.restG 0)).basis) (ω : L' → Bool)
    {s : CSSTower.PSt X L'} {x : ℕ} (hx : ∀ q ∈ U, s.v (ι q) = x.testBit q) :
    (∀ q ∈ U, (CSSTower.run β ((List.range os.length).map fun a =>
        (lab a, (os.getD a (.restG 0)).place ι)) 0 ω s).v (ι q) =
      (pieceRun os p (fun a => ω (lab a)) x).testBit q) ∧
    (IsMeasuredLast os → ∀ a < os.length, ∀ q, (os.getD a (.restG 0)).measuredIn p = some q →
      (CSSTower.run β ((List.range os.length).map fun a =>
        (lab a, (os.getD a (.restG 0)).place ι)) 0 ω s).r (lab a) =
      (pieceRun os p (fun a => ω (lab a)) x).testBit q) := by
  let s₂ : CSSTower.PSt (Fin m) ℕ := ⟨fun q => x.testBit q, fun a => s.r (lab a)⟩
  let β₂ : ℕ → Bool := fun a => p.basis (os.getD a (.restG 0)).basis
  let ω₂ : ℕ → Bool := fun a => ω (lab a)
  have hloc : cssProg m id 0 os = (List.range os.length).map fun a =>
      (id a, (os.getD a (.restG 0)).place (Fin.ofNat m)) := by
    rw [cssProg_eq_map, List.range_eq_range']
    refine List.map_congr_left fun a _ => ?_
    rw [Nat.sub_zero]
  have hιm : Set.InjOn (fun q : ℕ => (Fin.ofNat m q : Fin m)) U := fun a ha b hb h => by
    have := congrArg Fin.val h
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hUm a ha), Nat.mod_eq_of_lt (hUm b hb)] using this
  have hget : ∀ a (ha : a < os.length), os.getD a (.restG 0) = os[a] := fun a ha =>
    List.getD_eq_getElem _ _ ha
  have hagree := run_place_agree hι hιm hlab (Set.injOn_id _) (fun a => os.getD a (.restG 0))
    (List.range os.length) (fun a ha => List.mem_range.mp ha)
    (fun a ha q hq => by
      rw [hget a (List.mem_range.mp ha)] at hq
      exact hU _ (List.getElem_mem _) q hq)
    (β₁ := β) (β₂ := β₂) (fun a ha => hβ a (List.mem_range.mp ha)) (F₁ := 0) (F₂ := 0)
    (fun _ _ => rfl) (ω₁ := ω) (ω₂ := ω₂) (fun _ _ => rfl) (s₁ := s) (s₂ := s₂)
    (fun q hq => by
      change s.v (ι q) = x.testBit (Fin.ofNat m q : ℕ)
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hUm q hq), hx q hq])
    (fun _ _ => rfl)
  have hh : ∀ i (hi : i < os.length), os[i].IsCSSOn m ∧ β₂ (id (0 + i)) = p.basis os[i].basis ∧
      (0 : ℕ → CSSTower.PF) (id (0 + i)) = os[i].pf p ((fun _ => 0) (0 + i)) ∧
      tapeVec os p ω₂ (0 + i) =
        if os[i].isTape p then (ω₂ (id (0 + i))).toNat else (fun _ => 0) (0 + i) := by
    intro i hi
    rw [Nat.zero_add]
    refine ⟨hok _ (List.getElem_mem _), ?_, ?_, ?_⟩
    · change p.basis (os.getD i (.restG 0)).basis = _
      rw [hget i hi]
    · rw [Op.pf_zero]
      rfl
    · unfold tapeVec
      rw [hget i hi]
      cases os[i].isTape p
      · rfl
      · simp only [Bool.true_and, decide_eq_true hi, ↓reduceIte]
        rfl
  have hrun : ∀ q : Fin m, (CSSTower.run β₂ (cssProg m id 0 os) 0 ω₂ s₂).v q =
      (pieceRun os p (fun a => ω (lab a)) x).testBit q := fun q =>
    run_cssProg_tape (lbl := id) p (fun _ => 0) (tapeVec os p ω₂) (β := β₂) (F := 0) (ω := ω₂)
      0 os hh (s := s₂) (x := x) (fun _ => rfl) q
  rw [hloc] at hrun
  have hval : ∀ q < m, ((Fin.ofNat m q : Fin m) : ℕ) = q := fun q hq => by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hq]
  refine ⟨fun q hq => ?_, fun hlast a ha q hq => ?_⟩
  · rw [hagree.1 q hq]
    have := hrun (Fin.ofNat m q)
    rw [hval q (hUm q hq)] at this
    exact this
  · rw [hagree.2 a ha]
    have hq' : os[a].measuredIn p = some q := by rwa [← hget a ha]
    have hr := run_r_eq_v (lbl := id) p (fun _ => 0) (β := β₂) (F := 0) (ω := ω₂) 0 os
      (fun i hi => ⟨(hh i hi).1, (hh i hi).2.1, (hh i hi).2.2.1⟩) hlast
      (fun i _ j _ h => by simpa using h) ha hq' s₂
    rw [hloc, Nat.zero_add] at hr
    have hqm : q < m := (hok _ (List.getElem_mem ha)).1 q (Op.mem_qubits_of_measuredIn hq')
    have h2 := hrun (Fin.ofNat m q)
    rw [hval q hqm] at h2
    rw [← h2, ← hr]

/-! ### Additive functions of the frame run -/

/-- **The number with the bits `f q` below `N`.** -/
def ofBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N + 1 => ofBits f N ^^^ (if f N then 2 ^ N else 0)

/-- The bits of `AGP.ofBits`. -/
theorem testBit_ofBits (f : ℕ → Bool) (N q : ℕ) :
    (ofBits f N).testBit q = (decide (q < N) && f q) := by
  induction N with
  | zero => simp [ofBits]
  | succ N ih =>
    rw [ofBits, Nat.testBit_xor, ih]
    by_cases hq : q = N
    · subst hq
      split_ifs with h <;> simp [h, Nat.testBit_two_pow_self]
    · have e : decide (q < N + 1) = decide (q < N) := decide_eq_decide.mpr (by omega)
      rw [e]
      split_ifs <;> simp [Nat.testBit_two_pow_of_ne (Ne.symm hq)]

variable {W : Type} [AddCommGroup W]

/-- **An additive function of a run without faults is the sum over the input bits.** -/
theorem sum_run_ofBits (G : ℕ → W) (hG : ∀ a b, G (a ^^^ b) = G a + G b)
    (ss : List Step) (f : ℕ → Bool) (N : ℕ) :
    G (run (fun _ => 0) ss (ofBits f N)) =
      ∑ q ∈ Finset.range N, if f q then G (run (fun _ => 0) ss (2 ^ q)) else 0 := by
  have h0 : G 0 = 0 := by
    have := hG 0 0
    rw [Nat.xor_self] at this
    exact add_eq_left.mp this.symm
  induction N with
  | zero => simp [ofBits, run_zero_zero, h0]
  | succ N ih =>
    rw [ofBits, run_zero_xor, hG, ih, Finset.sum_range_succ]
    split_ifs <;> simp [run_zero_zero, h0]

/-- **An additive function of the run of fault components `0` or `1` below `n` from `0` is the sum
over the single components.** -/
theorem sum_run_tapeVec (G : ℕ → W) (hG : ∀ a b, G (a ^^^ b) = G a + G b)
    (ss : List Step) (φ : ℕ → ℕ) (n : ℕ) (hφ : ∀ a, φ a = 0 ∨ (a < n ∧ φ a = 1)) :
    G (run φ ss 0) =
      ∑ a ∈ Finset.range n, if φ a = 1 then G (run (fun j => if j = a then 1 else 0) ss 0)
        else 0 := by
  have h0 : G 0 = 0 := by
    have := hG 0 0
    rw [Nat.xor_self] at this
    exact add_eq_left.mp this.symm
  induction n generalizing φ with
  | zero =>
    have : φ = fun _ => 0 := funext fun a => by
      rcases hφ a with h | ⟨h, -⟩
      · exact h
      · omega
    subst this
    simp [run_zero_zero, h0]
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℕ, ψ = fun a => if a = n then 0 else φ a := ⟨_, rfl⟩
    obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → ℕ, χ = fun a => if a = n then φ n else 0 := ⟨_, rfl⟩
    have e : φ = fun a => ψ a ^^^ χ a := funext fun a => by
      subst hψ hχ
      by_cases h : a = n
      · subst h
        simp
      · simp [h]
    have hsplit : run φ ss 0 = run ψ ss 0 ^^^ run χ ss 0 := by
      have := run_xor ψ χ ss 0 0
      rw [Nat.xor_self, ← e] at this
      exact this
    have hψc : ∀ a, ψ a = 0 ∨ (a < n ∧ ψ a = 1) := fun a => by
      subst hψ
      by_cases h : a = n
      · simp [h]
      · rcases hφ a with h' | ⟨h1, h2⟩
        · simp [h, h']
        · exact Or.inr ⟨by omega, by simp [h, h2]⟩
    have hlast : G (run χ ss 0) =
        if φ n = 1 then G (run (fun j => if j = n then 1 else 0) ss 0) else 0 := by
      rcases hφ n with h | ⟨-, h⟩
      · have : χ = fun _ => 0 := by
          subst hχ
          funext a
          split_ifs <;> simp [h]
        rw [this, run_zero_zero, h0, h]
        rfl
      · have : χ = fun j => if j = n then 1 else 0 := by
          subst hχ
          funext a
          rw [h]
        rw [this, h]
        rfl
    rw [hsplit, hG, ih ψ hψc, Finset.sum_range_succ, hlast]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ n := by
      have := Finset.mem_range.mp ha
      omega
    subst hψ
    simp only [hne, ↓reduceIte]

/-- The tape of a list of locations has components `0` or `1` below its length. -/
theorem tapeVec_cases (os : List Op) (p : Pic) (ω : ℕ → Bool) (a : ℕ) :
    tapeVec os p ω a = 0 ∨ (a < os.length ∧ tapeVec os p ω a = 1) := by
  unfold tapeVec
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases ω a
    · exact Or.inl rfl
    · exact Or.inr ⟨h.2, rfl⟩
  · exact Or.inl rfl

/-- **The seven bits of a frame state from the position `b`**, as a word. -/
def wd (y b : ℕ) : CSSTower.W7 :=
  fun i => y.testBit (b + i)

/-- The word of a sum of states is the sum of the words. -/
theorem wd_xor (y z b : ℕ) : wd (y ^^^ z) b = wd y b + wd z b := by
  funext i
  simp [wd, Nat.testBit_xor, Bool.add_eq_xor]

end AGP
