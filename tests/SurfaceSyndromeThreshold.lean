import FTQCLean.FT.Surface.Register.Thresholds.Buffered

/-! Public-entry regressions for extraction, live recovery and live factories. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceUniversal PatchRegister Register Register.Logical Register.Factory
  Memory.Extraction
open LatticeSurgery.Seam (Patches OldZ incoming)

namespace SurfaceSyndromeThresholdTest

-- A second H converts the injected phase into a measurable bias. The
-- first readout determines which gate runs before the second readout.
private def program : Circuit 2 (F2 × F2) 7 :=
  .gate (.had 1) <| .gate (.phase 1) <| .gate (.had 1) <|
    .gate (.cnot 1 0 (by decide)) <|
    .measure 1 fun b =>
    .gate (if b = 0 then .phase 0 else .had 0) <|
    .measure 0 fun c => .output (b, c)

-- One actual edge at distance two. Its ancilla and data marks are
-- distinct outputs of exactly one two-wire location.
private def edge : (pairRound 1).sz.Edge :=
  ⟨(.inl (0, 0), MemoryDraw.corner 1), by simp [pairRound, MemoryDraw.corner, capH, openRepCheck]⟩

example (f : Memory.Extraction.Draw (Patches 1) (OldZ 1)) :
    let S := (pairRound 1).sz
    let a := link (S.color edge)
    (S.mark f a (.inl edge.val.1), S.mark f a (.inr edge.val.2)) =
      f (.inl edge.val.1) a := by
  intro S a
  have h : edge ∈ S.gates (S.color edge) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  exact S.paired_mark f h

example (m : ℕ) (f : Memory.Extraction.Draw (Patches m) (SurfaceMergeXCheck m))
    (t : Color) (w : ((pairRound m).sx.stage t).Free) :
    (pairRound m).sx.mark f (link t) w.val = (f w.val (link t)).1 :=
  (pairRound m).sx.idle_mark f t w

example : (clock 2).length = 64 := clock_length 2

example (f : MemoryDraw 2 2) (r : Memory.Reports 2 2) :
    runPrefix 1 (fun i p => (pairRound 2).native (atRound f i) p.1 p.2) r (Fin.last 2) =
      (pairRound 2).run f r (Fin.last 2) := (pairRound 2).native_run f r _

-- Arbitrary marks outside the physical gate and idle addresses do
-- not change the matrix or the failure predicate.
example (f g : MemoryDraw 2 2) (h : (pairRound 2).Agree f g) :
    MemoryDraw.circuit f = MemoryDraw.circuit g ∧
    (MemoryDraw.induced f).Fails = (MemoryDraw.induced g).Fails :=
  ⟨MemoryDraw.circuit_congr h, congrArg Memory.Fault.Fails (MemoryDraw.induced_congr h)⟩

-- Good physical waiting preserves even an entangled spectator.
open scoped Kronecker in
example {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} (f : MemoryDraw m m)
    {i j : Fin n} (ne : i ≠ j) (good : ¬ (MemoryDraw.induced f).Fails)
    (ρ : Matrix (SurfReg n m × R) (SurfReg n m × R) ℂ)
    (herm : ρ.IsHermitian) (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m) :
    (∑ t, (MemoryDraw.gate f .idle i j t ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
      (MemoryDraw.gate f .idle i j t ⊗ₖ (1 : Matrix R R ℂ))ᴴ) = ρ := by
  simpa [MemoryDraw.gate, Memory.Gate.ideal, Memory.Gate.matrix, onPatch_one,
    Matrix.one_kronecker_one] using (MemoryDraw.resolves f ne good).channel () ρ herm enc

-- At distance three a single false terminal report has a unit-weight
-- tape outside the exact good-step invariant.
example :
    let ψ := Hold.initial (resetZero 2)
    let s := MemoryDraw.wrong 1
    let out := MemoryDraw.expanded 0 (readFault s) 0 (MemoryDraw.terminalTape 2 s) *ᵥ ψ
    mass out = 1 ∧ out ∉ (incoming 2).codeSpace :=
  MemoryDraw.read_obstruction 2 1 (Hold.initial_mem (resetZero 2))
    (Hold.initial_unit (resetZero 2))

-- Try one extra noisy terminal Z readout layer. Only the marked corner
-- has a nonidentity fault. Count the Born mass of tapes violating the
-- exact code-space postcondition, without conditioning on any report.
private abbrev TermLoc (a : ℕ) := (pairRound (a + 1)).sz.readout.Location

private noncomputable def terminalCorner (a : ℕ) : TermLoc a :=
  (pairRound (a + 1)).sz.readout.locationAt (.inl (MemoryDraw.checkCorner a))

open scoped Classical in
private noncomputable def lost (a T : ℕ) (S : Finset (TermLoc a)) : ℝ :=
  let K := MemoryDraw.expanded (0 : MemoryDraw (a + 1) T)
    (if terminalCorner a ∈ S then readFault (MemoryDraw.wrong a) else 0) 0
  let ψ := Hold.initial (resetZero (a + 1))
  ∑ r, if K r *ᵥ ψ ∈ (incoming (a + 1)).codeSpace then 0 else mass (K r *ᵥ ψ)

open scoped Classical in
private theorem lost_eq (a T : ℕ) (S : Finset (TermLoc a)) :
    lost a T S = if terminalCorner a ∈ S then 1 else 0 := by
  obtain ⟨_, _, enc, _, total, one, out⟩ := MemoryDraw.unit_failure a T
  by_cases h : terminalCorner a ∈ S
  · simp only [lost, ite_eq_left h]
    apply le_antisymm
    · refine le_trans ?_ total.le
      apply sum_le_sum
      intro r _
      split
      · exact mass_nonneg _
      · exact le_rfl
    · let t := MemoryDraw.terminalTape T (MemoryDraw.wrong a)
      refine le_trans ?_ (single_le_sum ?_ (mem_univ t))
      · exact le_of_eq (by simp only [t, ite_eq_right out, one])
      · exact fun _ _ => ite_nonneg le_rfl (mass_nonneg _)
  · simp only [lost, ite_eq_right h, MemoryDraw.perfect_terminal]
    apply sum_eq_zero
    intro r _
    obtain ⟨c, g⟩ := MemoryDraw.clean_law r
    rw [ite_eq_left (show _ ∈ (incoming (a + 1)).codeSpace by
      rw [g _ enc]
      exact Submodule.smul_mem _ c enc)]

open scoped Classical in
example (a T : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    let q := fun _ : TermLoc a => p
    IsLocalStochastic (faultWeight q) q ∧
      (∑ S, faultWeight q S * lost a T S) = p := by
  intro q
  refine ⟨isLocalStochastic_faultWeight (fun _ => h₀) (fun _ => h₁), ?_⟩
  simp only [lost_eq, mul_ite, mul_one, mul_zero, ← sum_filter]
  simpa [q] using sum_faultWeight_superset q {terminalCorner a}

-- No requirement on either the acceptance flag or the earlier
-- outcomes. The same private tape has the same subprobability.
example {m : ℕ} (D : Physical.Panel m) (p : Children m)
    (r : Physical.Realization.Tested (raw (Physical.ports D) p)) :
    (Physical.raw D p).prob (encode m prep) r = (Factory.candidate (Physical.ports D) p).weight r :=
  (Physical.raw D p).prob_eq _ r

example (s : TreeDraw 1 1) :
    Physical.report 1 s = Memory.Extraction.report 1 s := Physical.report_eq _ _

open Sweep.Latency.Concurrent

open scoped Classical in
example {K r : ℕ} (f : Finset (Syndrome.Location K r 2 7))
    (L : Syndrome.FaultLabels Unit K r 2 7) (e : Syndrome.Location K r 2 7) :
    let x := (Syndrome.table K r 2 7).place e
    (Syndrome.draw (fun _ => f) L ()).stamp x.1 x.2 = if e ∈ f then L.pauli () e else 0 :=
  Syndrome.at_location (fun _ => f) L () e

-- Arbitrary joint noise with both Pauli labels and seam faults.
-- The input state need only be normalized.
open scoped Classical in
example (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ K r, ∀ {Ω : Type} [Fintype Ω]
      (path : Ω → Finset (Syndrome.Location K r 2 7))
      (L : Syndrome.FaultLabels Ω K r 2 7)
      (μ : Ω → ℝ) (p : Syndrome.Location K r 2 7 → ℝ),
      (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p → (∀ l, p l ≤ Syndrome.rate) →
      ∀ ψ : Logical.State 2, mass ψ = 1 →
        statDist (Syndrome.output path L (by decide) program μ ψ) (program.law ψ) ≤ ε := by
  obtain ⟨_, _, _, result⟩ := Syndrome.uniform_threshold
  obtain ⟨K, r, _, _, _, _, bound⟩ := result 2 7 (by decide) ε hε he
  refine ⟨K, r, ?_⟩
  intro Ω _ path L μ p nonneg noise small ψ unit
  exact ((bound program path L).2 μ p nonneg noise small ψ unit).2.2

-- Compute the ideal probability of the joint zero result through
-- the actual logical columns and the two conditioned reads.
private noncomputable def gate (g : Logical.Gate 2) := linearMap g.column

private noncomputable def finish : Logical.State 2 →ₗ[ℂ] Logical.State 2 :=
  (linearMap (readColumn 0 0)).comp <| (gate (.phase 0)).comp <|
    (linearMap (readColumn 1 0)).comp <| (gate (.cnot 1 0 (by decide))).comp <|
      gate (.had 1)

private theorem pick (ψ : Logical.State 2) :
    program.law ψ (0, 0) = mass (finish (gate (.phase 1) (gate (.had 1) ψ))) := by
  have two : (univ : Finset F2) = {0, 1} := by
    ext b
    rcases F2.eq_zero_or_eq_one b with rfl|rfl <;> simp
  simp only [program, Circuit.law, two, sum_insert (notMem_singleton.mpr zero_ne_one),
    sum_singleton, Prod.mk.injEq, zero_ne_one, and_true, and_false, ↓reduceIte, add_zero]
  rfl

private def axis (b : F2) : Logical.Bits 2 := Function.update 0 1 b

private theorem axis_zero : axis 0 = 0 := by unfold axis; exact Function.update_eq_self ..

private theorem finish_axis (b : F2) :
    finish (Logical.ket (axis b)) = invRoot • Logical.ket 0 := by
  have a : Function.update (axis b) 1 0 = 0 := by
    simp only [axis, Function.update_idem]
    exact axis_zero
  have d : Function.update (axis b) 1 1 = axis 1 := Function.update_idem ..
  have h : Function.update (0 : Logical.Bits 2) 0 0 = 0 := Function.update_eq_self ..
  have k : (1 : Fin 2) ≠ 0 := by decide
  simp only [finish, gate, LinearMap.comp_apply, linear_ket, Logical.Gate.column, a, d,
    map_smul, map_add, readColumn, Pi.zero_apply, add_zero, h, Function.update_of_ne k]
  simp [axis, invRoot, linear_ket, Logical.Gate.column, readColumn, h]

private theorem before :
    gate (.phase 1) (gate (.had 1) (Logical.ket 0)) =
      invRoot • (Logical.ket (axis 0) + tPhase • Logical.ket (axis 1)) := by
  have x (b : F2) : axis b 1 = b := Function.update_self ..
  rw [gate, gate, linear_ket, Logical.Gate.column]
  change linearMap _ (invRoot • (Logical.ket (axis 0) +
    ((-1 : ℂ) ^ (0 : F2).val) • Logical.ket (axis 1))) = _
  simp [map_smul, linear_ket, Logical.Gate.column, x, tPhase]

private theorem bias : program.law (Logical.ket 0) (0, 0) = (2 + Real.sqrt 2) / 4 := by
  have root : Complex.normSq invRoot = (2 : ℝ)⁻¹ := by
    rw [invRoot, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have phase : Complex.normSq tPhase = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have h : tPhase.re = Real.sqrt 2 / 2 := by
    rw [Complex.exp_re]
    simp [Real.cos_pi_div_four]
  have z : Complex.normSq (1 + tPhase) = 2 + Real.sqrt 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im] at phase ⊢
    linarith
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  rw [pick, before, map_smul, map_add, map_smul, finish_axis, finish_axis]
  rw [show invRoot • (invRoot • Logical.ket (0 : Logical.Bits 2) +
    tPhase • invRoot • Logical.ket 0) =
    (invRoot * invRoot * (1 + tPhase)) • Logical.ket 0 by module]
  rw [mass_smul, unit, map_mul, map_mul, root, z]
  ring

-- A closed instantiation with positive independent physical noise and
-- arbitrary fault values, including those on both outputs of a CNOT.
open scoped Classical in
example :
    ∃ K r, ∀ L : Syndrome.FaultLabels (Finset (Syndrome.Location K r 2 7)) K r 2 7,
      let actual := Syndrome.output id L (by decide) program
        (faultWeight fun _ => Syndrome.rate) (Logical.ket 0)
      statDist actual (program.law (Logical.ket 0)) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 + Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Syndrome.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Syndrome.Location K r 2 7 → ℝ := fun _ => Syndrome.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le)
      (fun _ => by unfold p Syndrome.rate; norm_num)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  obtain ⟨hn, hi, tv⟩ := (use program id L).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl) _ unit
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias] at b
  exact ⟨tv, b.trans tv⟩

-- Evaluate the same controller through the live register, including
-- nonzero physical noise at all eleven terminal locations per coordinate.
-- The interference probability is sensitive to the phase of the
-- supplied T state and to the later classical branch.
open scoped Classical in
example :
    ∃ K r, ∀ L : Live.FaultLabels (Finset (Live.Location K r 2 7)) K r 2 7,
      let actual := Live.output id L (by decide) program
        (faultWeight fun _ => Live.rate) (Logical.ket 0)
      statDist actual (program.law (Logical.ket 0)) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 + Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Live.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Live.Location K r 2 7 → ℝ := fun _ => Live.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le)
      (fun _ => by unfold p Live.rate Live.q; norm_num)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  obtain ⟨hn, hi, tv⟩ := (use program id L).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl) _ unit
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias] at b
  exact ⟨tv, b.trans tv⟩

-- A final X fault at the corner leaves the register outside the
-- code with probability p. Use the reported bit and the actual T load,
-- including the entire prior draw and an arbitrary continuation.
open scoped Classical in
example {K r n k : ℕ} (hk : 0 < K) (L : Syndrome.FaultLabels Bool K r n k)
    (u v : Relay.RowIndex K r n k) {i j : Fin (n + 1)} (h : i ≠ j)
    {p : ℝ} (hp : 0 < p) (high : p ≤ 1) {s : Patch (K + 1)} (ok : Bell.Delivered s)
    {V : Bell.Follow (n + 1) (K + 1)} (hv : Bell.Homogeneous V)
    {ψ : SurfReg (n + 1) (K + 1) → ℂ}
    (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) (unit : mass ψ = 1) :
    let I := Live.Corner.tick L u h true
    (∀ t, 0 < mass (I.op t *ᵥ ψ) → I.op t *ᵥ ψ ∉ surfRegCode (n + 1) (K + 1)) ∧
    (∑ b, bernoulliWeight p b *
      (Live.Corner.tick L u h b).eval (fun _ => (Live.Corner.next L u v i s .t b).eval V) ψ) =
      ((Act.read i .t).ideal (K + 1)).eval V ψ :=
  (Live.Corner.experiment L u h hk hp high v .t ok hv enc unit).2.2

example {m : ℕ} (f : Patches m → Bell.Pulse → Stamp)
    (c : Bell.Sheet m → Bell.Sheet m) (r : Bell.Sheet m) :
    Bell.Native.run f c r = (Bell.packet f).terminal c r := Bell.Native.run_eq f c r

-- Cover the entire live factory and register ledger with positive
-- independent rates and arbitrary physical Pauli labels.
open scoped Classical in
example :
    ∃ K r, ∀ L : Relay.FaultLabels (Finset (Relay.Location K r 2 7)) K r 2 7,
      let actual := Relay.output id L (by decide) program
        (faultWeight fun _ => Live.rate) (Logical.ket 0)
      statDist actual (program.law (Logical.ket 0)) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 + Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Relay.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Relay.Location K r 2 7 → ℝ := fun _ => Live.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le)
      (fun _ => by unfold p Live.rate Live.q; norm_num)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  obtain ⟨hn, hi, tv⟩ := (use program id L).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl) _ unit
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias] at b
  exact ⟨tv, b.trans tv⟩

-- The first H consumes one sweep and one action. Then a T request
-- consumes its sweep and the W concurrent production sweeps. Every
-- possible controller bit stream therefore loads reserved root one.
private def firstLoad (W : ℕ) := 5 + W * 2

private theorem reached (W : ℕ) (bits : ℕ → F2) :
    firstLoad W ∈ requests W bits (program.compile Sweep.Latency.selectSite) 0 := by
  exact List.mem_cons_self ..

private theorem loaded (K W : ℕ) (R : Relay.Roots K 7) :
    Relay.Clock.lookup 2 W R (firstLoad W) = R 1 := by
  have h : firstLoad W < Sweep.Latency.steps 2 W 7 := by
    unfold firstLoad Sweep.Latency.steps Sweep.Latency.count Sweep.Latency.pairs Sweep.width
    norm_num
    omega
  let u : Fin (Sweep.Latency.steps 2 W 7) := ⟨firstLoad W, h⟩
  have g : group u = 1 := by
    apply Fin.ext
    change firstLoad W / block 2 W = 1
    have e : firstLoad W = 2 + block 2 W := by
      unfold firstLoad block Sweep.Latency.pairs Sweep.width
      omega
    rw [e, Nat.add_div_right _ (block_pos ..), Nat.div_eq_of_lt]
    unfold block Sweep.Latency.pairs Sweep.width
    omega
  exact (Relay.Clock.lookup_at R u).trans (congrArg R g)

-- One genuine fault at a fixed factory address. The actual T supply
-- for the first injection is outside the code on an event of mass p.
-- The full adaptive output still has exactly the right interference.
example :
    ∃ (K r : ℕ) (i : Fin 4), ∀ (p : ℝ), 0 < p → p ≤ 1 →
      let W := Timing.ticks K (r + 1)
      let f := Relay.Corner.path K r 2 (1 : Fin (8 * 7)) i
      let L := Relay.Corner.labels K r 2 7
      let S := Relay.roots f L true
      (∀ bits, firstLoad W ∈ requests W bits (program.compile Sweep.Latency.selectSite) 0) ∧
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun R => Target.supply (Relay.Clock.lookup 2 W R (firstLoad W)).ket .t ∉
        (surfaceCode (K + 1)).toStabCode.codeSpace) ∧
      Relay.output f L (by decide) program (bernoulliWeight p) (Logical.ket 0) (0, 0) =
        (2 + Real.sqrt 2) / 4 := by
  obtain ⟨K, r, i, all⟩ := Relay.Corner.experiment (n := 2) (k := 7) (by decide) (by decide)
  refine ⟨K, r, i, ?_⟩
  intro p hp h1 W f L S
  obtain ⟨noise, mass, off, law⟩ := all 1 p hp h1
  refine ⟨reached W, noise, mass, off.mono ?_, ?_⟩
  · intro R hR
    rw [loaded]
    exact hR.2
  · rw [(law program).2]
    exact bias

section ScannedSurgery

-- Expand the protected clock through the first three register actions.
-- The off-code packet is loaded immediately before a scheduled ZZ merge.
private def firstH : Act 3 := .gate .had 2 0 (by decide)
private def zzPair : Pair 3 := ⟨0, 2, by decide, false⟩
private def firstZZ : Act 3 := .merge zzPair

private theorem emitted :
    ∃ V : F2 → F2 → F2 → Controller 3 1 (F2 × F2) 53,
      program.compile Sweep.Latency.selectSite =
        .step 0 firstH fun b => .step 0 (.read 0 .t) fun c => .step 0 firstZZ (V b c) := by
  exact ⟨_, rfl⟩

open Sweep.Latency (compile insert)
open Relay (Packet RegisterKet)
open Relay.Clock (lookup)

example (K W : ℕ) (R : Relay.Roots K 7)
    (D : Relay.Clock.Bank 2 (K + 1)) (hn : 0 < 2) :
    ∃ U : F2 → F2 → F2 → RegisterKet 2 (K + 1) → F2 × F2 → ℝ,
      ∀ ψ y, D.run (lookup 2 W R) (compile hn W program) 0 ψ y =
        D.empty.wait hn 0 0 2 (fun φ =>
          (D.use 2 (Packet.zero _) firstH).eval (fun b χ =>
            D.empty.wait hn 3 0 2 (D.empty.wait hn 5 2 (W * 2) (fun ξ =>
              (D.use (firstLoad W) (R 1) (.read 0 .t)).eval (fun c η =>
                D.empty.wait hn (firstLoad W + 1) 0 2 (fun θ =>
                  (D.use (firstLoad W + 1 + 2) (Packet.zero _) firstZZ).eval
                    (fun d ζ => U b c d ζ y) θ) η) ξ)) χ) φ) ψ := by
  obtain ⟨V, hv⟩ := emitted
  refine ⟨fun b c d => D.run (lookup 2 W R) (insert hn W (V b c d))
    (firstLoad W + 1 + 2 + 1), ?_⟩
  intro ψ y
  unfold compile
  rw [hv]
  erw [Relay.Clock.Bank.short (k := 55) D _ hn W 0 0 firstH (by trivial)]
  simp only [Relay.Clock.Bank.extended,
    Relay.Clock.Bank.short D _ hn W _ 0 firstZZ (by trivial)]
  have e : lookup 2 W R (0 + Sweep.width 2 + 1 + Sweep.width 2 + W * Sweep.width 2) =
      R 1 := loaded K W R
  simp only [e]
  rfl

private def zzSite (K r : ℕ) : Relay.RowIndex K r 2 7 :=
  ⟨firstLoad (Timing.ticks K r) + 1 + 2, by
    unfold firstLoad Sweep.Latency.steps Sweep.Latency.count Sweep.Latency.pairs Sweep.width
    omega⟩

-- Use exactly that scheduled row. The native surgery with this row's
-- marks, data waits and feedback is the actual visible instrument.
example {K r : ℕ} (f : Unit → Finset (Scanned.Location K r 2 7))
    (L : Scanned.FaultLabels Unit K r 2 7) :
    let s := Scanned.row f L () (zzSite K r)
    (Scanned.driver f L ()).use (firstLoad (Timing.ticks K r) + 1 + 2)
      (Packet.zero _) firstZZ =
        ⟨Bell.MergeTape (K + 1) (K + 1), Merged.surgery zzPair s.merge s.last,
          Bell.parity, Merged.surgery_tp _ _ _⟩ := by
  intro s
  have e : Scanned.atRow f L () (zzSite K r).val = s := dite_eq_left (zzSite K r).isLt
  exact congrArg (fun v => Scanned.actual v (Packet.zero _) firstZZ) e

open Scanned.Wiring

-- Force a correlated Pauli on a real bridge CNOT. The two outputs
-- are supplied by just one event in the complete register alphabet.
example {K r : ℕ} (a : Relay.PortIndex K r 2 7) (i : Fin (K + 1 + 1)) :
    let S := (Merged.checks (K + 1)).sx
    let e := bridgeX K
    let u : Scanned.Location K r 2 7 := xLink a i e
    let path := fun _ : Unit => ({u} : Finset (Scanned.Location K r 2 7))
    let L : Scanned.FaultLabels Unit K r 2 7 := fun _ _ => ((1, 0), (1, 1))
    let f := circuit (padded path) (expand L) () a
    let t := link (S.color e)
    let g := xDraw (atRound f i)
    (S.mark g t (.inl e.val.1), S.mark g t (.inr e.val.2)) = ((1, 0), (1, 1)) := by
  intro S e u path L f t g
  exact (jointX path L () a i e).trans (ite_eq_left (mem_singleton_self u))

-- The exact bounded-support result applies to both extraction
-- circuits at once, including arbitrary cross-wire marks.
example :
    ∃ K r, ∀ (p : Finset (Scanned.Location K r 2 7)) (_h : #p ≤ 2)
      (L : Scanned.FaultLabels Unit K r 2 7),
      Scanned.evaluate (fun _ => p) L (by decide) program () (encode (K + 1) (Logical.ket 0))
        (0, 0) = (2 + Real.sqrt 2) / 4 := by
  obtain ⟨K, r, ok⟩ := Scanned.bounded_support 2 7 2 (by decide)
  refine ⟨K, r, fun p h L => ?_⟩
  rw [(ok program (fun _ => p) L () h).2]
  exact bias

end ScannedSurgery

-- This time the caller supplies only a pair of Pauli marks per physical
-- site. The intermediate X checks have their own circuit locations.
open scoped Classical in
example :
    ∃ K r, ∀ L : Scanned.FaultLabels (Finset (Scanned.Location K r 2 7)) K r 2 7,
      let actual := Scanned.output id L (by decide) program
        (faultWeight fun _ => Live.rate) (Logical.ket 0)
      statDist actual (program.law (Logical.ket 0)) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 + Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Scanned.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Scanned.Location K r 2 7 → ℝ := fun _ => Live.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le)
      (fun _ => by unfold p Live.rate Live.q; norm_num)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  obtain ⟨hn, hi, tv⟩ := (use program id L).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl) _ unit
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias] at b
  exact ⟨tv, b.trans tv⟩

-- The native computation receives the off-code packet too.
example :
    ∃ (K r : ℕ) (i : Fin 4), ∀ (p : ℝ), 0 < p → p ≤ 1 →
      let W := Timing.ticks K (r + 1)
      let f := Scanned.Corner.path K r 2 (1 : Fin (8 * 7)) i
      let L := Scanned.Corner.labels K r 2 7
      let S := Scanned.roots f L true
      (∀ bits, firstLoad W ∈ requests W bits (program.compile Sweep.Latency.selectSite) 0) ∧
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun R => Target.supply (Relay.Clock.lookup 2 W R (firstLoad W)).ket .t ∉
        (surfaceCode (K + 1)).toStabCode.codeSpace) ∧
      Scanned.output f L (by decide) program (bernoulliWeight p) (Logical.ket 0) (0, 0) =
        (2 + Real.sqrt 2) / 4 := by
  obtain ⟨K, r, i, all⟩ := Scanned.Corner.experiment (n := 2) (k := 7) (by decide) (by decide)
  refine ⟨K, r, i, ?_⟩
  intro p hp h1 W f L S
  obtain ⟨noise, mass, off, law⟩ := all 1 p hp h1
  refine ⟨reached W, noise, mass, off.mono ?_, ?_⟩
  · intro R hR
    rw [loaded]
    exact hR.2
  · rw [(law program).2]
    exact bias

section PreparedComputation

-- The rate is usable at Lean's default recursion depth. The caller
-- need not expand its large closed powers to prove positivity.
example (d : ℕ) : 0 < Prepared.rate ^ d := pow_pos Prepared.rate_pos d

-- The work patch starts outside the code after a single preparation
-- fault. The same full program still has its exact phase bias.
example :
    ∃ K r, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let f := Prepared.Corner.path K r 2 (k := 7) (by decide)
      let L : Prepared.FaultLabels Bool K r 2 7 := Prepared.Route.marks
      let S := Prepared.batch f L true
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun x => Prepared.input f L true x.1 (Logical.ket 0) ∉
        surfRegCode 3 (K + 1)) ∧
      Prepared.output f L (by decide) program (bernoulliWeight p) (Logical.ket 0) (0, 0) =
        (2 + Real.sqrt 2) / 4 := by
  obtain ⟨K, r, all⟩ := Prepared.Corner.experiment (n := 2) (k := 7) (by decide) (by decide)
  refine ⟨K, r, ?_⟩
  intro p hp h1 f L S
  obtain ⟨noise, full, off, law⟩ := all p hp h1
  refine ⟨noise, full, off.mono ?_, ?_⟩
  · exact fun _ h => h.2 (Logical.ket 0) (by simp [mass, Logical.ket, Pi.single_apply])
  exact (congrFun ((law program).2 (Logical.ket 0)) (0, 0)).trans bias

-- Positive independent faults on every location, with the labels
-- free to depend on the entire fault set.
open scoped Classical in
example :
    ∃ K r, ∀ L : Prepared.FaultLabels (Finset (Prepared.Location K r 2 7)) K r 2 7,
      let actual := Prepared.output id L (by decide) program
        (faultWeight fun _ => Prepared.rate) (Logical.ket 0)
      statDist actual (program.law (Logical.ket 0)) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 + Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Prepared.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Prepared.Location K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le)
      (fun _ => Prepared.rate_le_one)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  obtain ⟨hn, hi, tv⟩ := (use program id L).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl) _ unit
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias] at b
  exact ⟨tv, b.trans tv⟩

-- The two chosen physical faults can be anywhere, including both
-- preparation circuits and the controlled gates of the factory.
example :
    ∃ K r, ∀ (p : Finset (Prepared.Location K r 2 7)) (_h : #p ≤ 2)
      (L : Prepared.FaultLabels Unit K r 2 7),
      Prepared.evaluate (fun _ => p) L (by decide) program () (Logical.ket 0) (0, 0) =
        (2 + Real.sqrt 2) / 4 := by
  obtain ⟨K, r, ok⟩ := Prepared.bounded_support 2 7 2 (by decide)
  refine ⟨K, r, ?_⟩
  intro p hp L
  rw [(ok program (fun _ => p) L () hp).2, bias]

-- A genuine two-wire CZ in the preparation of Y. Both outgoing
-- marks are attached to one physical occurrence.
open Initialization.Fold in
example {K r : ℕ} (a : Relay.PortIndex K r 2 7) :
    let i := owner (m := K + 1) (.inl (0, Fin.last _))
    let u : Prepared.Location K r 2 7 := Prepared.Route.yGate a i
    let f := fun _ : Unit => ({u} : Finset (Prepared.Location K r 2 7))
    let L : Prepared.FaultLabels Unit K r 2 7 := fun _ _ => ((1, 0), (1, 1))
    let g := after (Prepared.Route.yPath f a) (Prepared.Route.yBits L a) ()
    (leg g i.val, leg g (tau (K + 1) i.val)) = ((1, 0), (1, 1)) := by
  intro i u f L g
  have ne : i.val ≠ tau (K + 1) i.val := by
    let x : SurfaceQubit (K + 1) := .inl (0, Fin.last _)
    have h : x ≠ tau (K + 1) x := by
      change (Sum.inl (0, Fin.last (K + 1)) : SurfaceQubit (K + 1)) ≠
        Sum.inl (Fin.last (K + 1), 0)
      intro e
      have h0 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj e)).1
      simp at h0
    intro he
    apply h
    have eq : x = i.val := ((wires x i).mp rfl).elim id (fun d => d.trans he.symm)
    rw [eq, he.symm]
  exact (Prepared.Route.folded f L () a i ne).trans (ite_eq_left (mem_singleton_self u))

end PreparedComputation

section BasisComputation

-- Change the target of H–T–H to one. The resulting sign reverses
-- the joint bias. This catches replacing an input by encoded zero.
private theorem bias_one : program.law (Logical.ket (axis 1)) (0, 0) =
    (2 - Real.sqrt 2) / 4 := by
  have first :
      gate (.phase 1) (gate (.had 1) (Logical.ket (axis 1))) =
        invRoot • (Logical.ket (axis 0) - tPhase • Logical.ket (axis 1)) := by
    have x (b : F2) : axis b 1 = b := Function.update_self ..
    have up (b : F2) : Function.update (axis 1) 1 b = axis b := Function.update_idem ..
    have hv : (1 : F2).val = 1 := by decide
    rw [gate, gate, linear_ket, Logical.Gate.column, up, up]
    simp [linear_ket, Logical.Gate.column, x, hv, invRoot, tPhase, sub_eq_add_neg]
  have root : Complex.normSq invRoot = (2 : ℝ)⁻¹ := by
    rw [invRoot, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have phase : Complex.normSq tPhase = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have h : tPhase.re = Real.sqrt 2 / 2 := by
    rw [Complex.exp_re]
    simp [Real.cos_pi_div_four]
  have z : Complex.normSq (1 - tPhase) = 2 - Real.sqrt 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at phase ⊢
    linarith
  rw [pick, first, map_smul, map_sub, map_smul, finish_axis, finish_axis]
  rw [show invRoot • (invRoot • Logical.ket (0 : Logical.Bits 2) -
    tPhase • invRoot • Logical.ket 0) =
    (invRoot * invRoot * (1 - tPhase)) • Logical.ket 0 by module]
  rw [mass_smul, Prepared.Basis.unit, map_mul, map_mul, root, z]
  ring

-- Strike that same raw input at its last feedback pulse. Every
-- positive tape is off-code, with the entire fault probability kept.
example :
    ∃ K r, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let f := Prepared.Basis.Strike.path K r (k := 7) (by decide) (1 : Fin 2)
      let L : Prepared.FaultLabels Bool K r 2 7 := Prepared.Route.marks
      let S := Prepared.Basis.batch f L (axis 1) true
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun t => Prepared.Basis.input (by decide) t.1 ∉ surfRegCode 3 (K + 1)) ∧
      Prepared.Basis.output f L (axis 1) (by decide) (by decide) program
        (bernoulliWeight p) (0, 0) = (2 - Real.sqrt 2) / 4 := by
  obtain ⟨K, r, all⟩ := Prepared.Basis.Strike.experiment (n := 2) (k := 7)
    (by decide) (by decide)
  refine ⟨K, r, ?_⟩
  intro p hp h1 f L S
  obtain ⟨noise, full, off, law⟩ := all 1 (axis 1) p hp h1
  exact ⟨noise, full, off.mono fun _ h => h.2, (congrFun (law program).2 (0, 0)).trans bias_one⟩

-- Charge noisy data, all work, replacement and factory preparations
-- together with both extraction scans, surgery and readout.
open scoped Classical in
example :
    ∃ K r, ∀ L : Prepared.FaultLabels (Finset (Prepared.Location K r 2 7)) K r 2 7,
      let actual := Prepared.Basis.output id L (axis 1) (by decide) (by decide) program
        (faultWeight fun _ => Prepared.rate)
      statDist actual (program.law (Logical.ket (axis 1))) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Prepared.Basis.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Prepared.Location K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le) (fun _ => Prepared.rate_le_one)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  obtain ⟨hn, hi, tv⟩ := (use program id L (axis 1)).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  exact ⟨tv, b.trans tv⟩

end BasisComputation

section TimedComputation

open LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

-- No instruction can leave a lone data or work patch exposed.
example : Timed.Pad.width 2 = 3 ∧ Timed.Pad.width 3 = 3 ∧ Timed.Pad.width 0 = 1 := by decide

-- Raw encoder, one growth step, one 15-to-1 level, eight controller
-- slots. The first root ends at the last pulse of slot zero.
example :
    Timed.span 2 = 69 ∧ Timed.duration 1 1 = 79176 ∧ Timed.start 1 1 = 79745 ∧
    Timed.launch 1 0 + Timed.duration 1 1 = 79814 ∧ Timed.depth 1 1 1 = 80297 := by decide

-- H is followed immediately by the T load and its first ZZ merge.
-- The padded register has the work patch at zero and the target at three.
example :
    ∃ tail : F2 → Controller 4 1 (F2 × F2) 53,
      ((Timed.Pad.choose 2).source program).compile Sweep.Latency.selectSite =
        .step 0 (.gate .had 3 0 (by decide)) (fun _ =>
          .step 0 (.read 0 .t) (fun _ =>
            .step 0 (.merge ⟨0, 3, by decide, false⟩) tail)) := by
  exact ⟨_, rfl⟩

-- An X on the final data corner occurs one pulse before the register
-- starts. This input misses the code with the full fault probability.
example :
    ∃ K r, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let f := Prepared.Basis.Strike.path K r (k := 7) (by decide) (2 : Fin 3)
      let S := Timed.Strike.draw (k := 7) (by decide) K r (2 : Fin 3)
        ((Timed.Pad.choose 2).bits (axis 1))
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun v => Prepared.Basis.input (by decide) v ∉ surfRegCode 4 (K + 1)) ∧
      Timed.outputLaw f Prepared.Route.marks (axis 1) (by decide) program
        (bernoulliWeight p) (0, 0) = (2 - Real.sqrt 2) / 4 := by
  obtain ⟨K, r, all⟩ := Timed.Strike.experiment (n := 2) (k := 7) (by decide)
  refine ⟨K, r, ?_⟩
  intro p hp h1 f S
  obtain ⟨_, _, full, off, law⟩ := all (2 : Fin 3) (axis 1) p hp h1
  exact ⟨full, off, (congrFun (law program).2 (0, 0)).trans bias_one⟩

-- Here the fault is on the actual T-load detector. Its word changes on
-- every preparation tape at the same instant the packet is delivered.
example :
    ∃ K r, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let j : Fin (8 * 7) := 1
      let f := Timed.Detected.path K r 3 j
      Timed.Calendar.instant (by decide) (Timed.Detected.key K r 3 j) + 1 =
        Timed.launch K 1 + Timed.duration K r ∧
      (∀ v : Prepared.Stock K r 3 7, ∀ y,
        Timed.word y (Timed.Detected.lines v j (Fin.succ 0)).station.base.feedback =
          y + Pi.single (Prepared.Route.corner K) 1) ∧
      Timed.outputLaw f Prepared.Route.marks (axis 1) (by decide) program
        (bernoulliWeight p) (0, 0) = (2 - Real.sqrt 2) / 4 := by
  obtain ⟨K, r, all⟩ := Timed.Detected.experiment (k := 7) 2 (by decide)
  refine ⟨K, r, ?_⟩
  intro p hp h1 j f
  obtain ⟨_, timing, flip, law⟩ := all j p hp h1
  exact ⟨timing, flip, (congrFun (law program (axis 1)).2 (0, 0)).trans bias_one⟩

-- Charge noisy data, all work, replacement and factory preparations
-- together with both extraction scans, surgery and readout.
open scoped Classical in
example :
    ∃ K r, ∀ L : Timed.Marks (Finset (Timed.Space K r 2 7)) K r 2 7,
      let actual := Timed.outputLaw id L (axis 1) (by decide) program
        (faultWeight fun _ => Prepared.rate)
      statDist actual (program.law (Logical.ket (axis 1))) ≤ 1 / 1000 ∧
        |actual (0, 0) - (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Timed.uniform_threshold
  obtain ⟨K, r, _, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, fun L => ?_⟩
  let p : Timed.Space K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le) (fun _ => Prepared.rate_le_one)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  obtain ⟨hn, hi, tv⟩ := (use program id L (axis 1)).2 _ p noise.nonneg
    (by rwa [h]) (fun _ => le_rfl)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  exact ⟨tv, b.trans tv⟩

-- Even a width-zero circuit with a positive budget may return early.
example :
    ∃ K r, ∀ {Ω : Type} (path : Ω → Finset (Timed.Space K r 0 1))
      (L : Timed.Marks Ω K r 0 1) (ω : Ω), #(path ω) ≤ 1 →
      Timed.simulate path L 0 (by decide) (.output true) ω true = 1 := by
  obtain ⟨K, r, all⟩ := Timed.bounded_support 0 1 1 (by decide)
  refine ⟨K, r, ?_⟩
  intro Ω path L ω h
  rw [(all (.output true) path L ω h 0).2, Circuit.law, ite_eq_left rfl]
  exact Prepared.Basis.unit _

end TimedComputation

section AllocatedComputation

open LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
open Timed.SpaceTime

-- At one growth stage and one factory level the launch ceiling
-- is strict. Early supplies need a larger reservation.
example : overlap 1 1 = 1148 ∧ RootPlan.capacity 1 1 = 1156 ∧ Epoch.count 1 1 = 146 := by
  decide

-- Eight launches in a short run. The longer run attains the
-- ceiling with no extra bank at the half-open endpoint.
example : (∃ t, #(alive 1 1 1 t) = 8) ∧ (∃ t, #(alive 1 1 144 t) = 1148) :=
  ⟨attained 1 1 1, attained 1 1 144⟩

private theorem injected {s : PatchWire.Transcript.Log 4 56 (F2 × F2)}
    (h : PatchWire.Transcript.Follows
      (((Timed.Pad.choose 2).source program).compile Sweep.Latency.selectSite) s) :
    s.1 1 = some (.read 0 .t) ∧ s.1 2 = some (.merge ⟨0, 3, by decide, false⟩) := by
  obtain ⟨tail, e⟩ : ∃ tail : F2 → Controller 4 1 (F2 × F2) 53,
      ((Timed.Pad.choose 2).source program).compile Sweep.Latency.selectSite =
        .step 0 (.gate .had 3 0 (by decide)) (fun _ =>
          .step 0 (.read 0 .t) (fun _ =>
            .step 0 (.merge ⟨0, 3, by decide, false⟩) tail)) := ⟨_, rfl⟩
  rw [e] at h
  cases h with
  | next _ _ _ _ g =>
    cases g with
    | next _ _ _ _ f =>
      cases f
      exact ⟨rfl, rfl⟩

-- The physical register actually loads the selected result into
-- the next ZZ scan. Follow the same wire to its destructive read.
example {K r : ℕ} {Ω : Type} (path : Ω → Finset (Timed.Space K r 2 7))
    (M : Timed.Marks Ω K r 2 7) (ω : Ω)
    (v : PatchWire.RunLog.Tape path M (axis 1) (by decide) program ω)
    (q : PatchWire.Q K) :
    let R := PatchWire.RunLog.register path M (axis 1) (by decide) program ω v
    let c := R.route.contact (2, 0)
    let a := PatchWire.emit
      (PatchWire.RunLog.device path M (axis 1) (by decide) program ω v 1).parcel.source q
    let C := PatchWire.RunLog.plan path M (axis 1) (by decide) program ω v
    let z := Wiring.Global.pulse c.dst (c.rename q) .readX
    c.surgery = true ∧ C.wire a = C.wire z ∧ C.retires z := by
  intro R c a C z
  have h := injected (PatchWire.RunLog.valid path M (axis 1) (by decide) program ω v)
  obtain ⟨merge, _, through, retire⟩ :=
    PatchWire.RunLog.loaded path M (axis 1) (by decide) program ω v (j := 1) (l := 2)
      ⟨0, 3, by decide, false⟩ rfl h.1 h.2 q
  exact ⟨merge, (C.continuous through).1, retire⟩

-- One positive-rate implementation bounds both the width of every
-- branch and the output bias after forgetting wire reservations.
open scoped Classical in
example :
    ∃ K r T, Resources K r 2 7 T ∧
      ∀ M : Timed.Marks (Finset (Timed.Space K r 2 7)) K r 2 7,
        let actual := Timed.SpaceTime.outputLaw id M (axis 1) (by decide) program
          (faultWeight fun _ => Prepared.rate)
        (∀ ω v, ((Timed.SpaceTime.execute id M (axis 1) (by decide) program ω).value
          v).1.qubitCount ≤ (3 : ℝ) * unitSpace T) ∧
        |actual (0, 0) - (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨pos, _, _, bound⟩ := Timed.SpaceTime.uniform_threshold
  obtain ⟨K, r, resources, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, _, resources, fun M => ?_⟩
  let p : Timed.Space K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => pos.le) (fun _ => Prepared.rate_le_one)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  obtain ⟨plans, result⟩ := use program id M (axis 1)
  obtain ⟨_, hn, hi, tv⟩ := result _ p noise.nonneg (by rwa [h]) (fun _ => le_rfl)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  refine ⟨fun ω v => ?_, b.trans tv⟩
  have f := ((plans ω).budget v).qubits
  norm_num at f
  exact f

-- Strict improvement keeps the first one-bit solution. With no
-- compatible word the same four candidate tests leave zero.
open SurfaceComputation.Window in
example :
    let H : Matrix (Fin 1) (Fin 2) F2 := fun _ _ => 1
    let best := Search.solve H (Equiv.refl _) (fun _ => 1)
    best 0 = 1 ∧ best 1 = 0 := by decide

open SurfaceComputation.Window in
example :
    let H : Matrix (Fin 1) (Fin 2) F2 := 0
    let best := Search.solve H (Equiv.refl _) (fun _ => 1)
    best 0 = 0 ∧ best 1 = 0 := by decide

-- The local solve does not cost an additional loss in threshold rate.
example : Buffered.rate = Prepared.rate := Buffered.rate_eq

-- The T target and its neighbour are active together on the
-- last input layer. A store at one cannot overwrite the other.
open Buffered.Feedback in
example (K r : ℕ) (a : Storage K r 3) :
    let input := fun i : Fin 3 => Basis.site (Basis.atData K r (k := 7) (by decide) i)
    ∀ x, load (store a (input 0) x) (input 0) = x ∧
      load (store a (input 0) x) (input 1) = load a (input 1) := by
  intro input x
  have h (i : Fin 3) : active (input i) (Timed.start K r - 1) := by
    have due : Epoch.due (input i) = Timed.start K r := Epoch.data (by decide) i
    have e := (Epoch.ready (input i)).1
    have c : 0 < Timed.Calendar.cost (input i) := by
      unfold Timed.Calendar.cost Timed.scan
      omega
    unfold active
    omega
  refine ⟨read_back a (h 0) x, unchanged a (h 0) (h 1) ?_ x⟩
  intro e
  have bad : (0 : Fin 3) = 1 :=
    (Basis.atData K r (k := 7) (by decide)).injective (Basis.unique _ _ e)
  exact absurd bad (by decide)

-- The new tape drives the same measured load and surgery wire.
example {K r : ℕ} {Ω : Type} (path : Ω → Finset (Timed.Space K r 2 7))
    (M : Timed.Marks Ω K r 2 7) (ω : Ω)
    (v : PatchWire.RunLog.Tape path M (Buffered.Input.mk (axis 1)) (by decide) program ω)
    (q : PatchWire.Q K) :
    let R := PatchWire.RunLog.register path M (Buffered.Input.mk (axis 1)) (by decide) program ω v
    let c := R.route.contact (2, 0)
    let a := PatchWire.emit
      (PatchWire.RunLog.device path M (Buffered.Input.mk (axis 1))
        (by decide) program ω v 1).parcel.source
      q
    let C := PatchWire.RunLog.plan path M (Buffered.Input.mk (axis 1)) (by decide) program ω v
    let z := Wiring.Global.pulse c.dst (c.rename q) .readX
    c.surgery = true ∧ C.wire a = C.wire z ∧ C.retires z := by
  intro R c a C z
  have h := injected
    (PatchWire.RunLog.valid path M (Buffered.Input.mk (axis 1)) (by decide) program ω v)
  obtain ⟨merge, _, through, retire⟩ :=
    PatchWire.RunLog.loaded path M (Buffered.Input.mk (axis 1)) (by decide) program ω v
      (j := 1) (l := 2)
      ⟨0, 3, by decide, false⟩ rfl h.1 h.2 q
  exact ⟨merge, (C.continuous through).1, retire⟩

-- The selected input is the T target. Every positive branch sees
-- both detector endpoints and exhibits a spurious residual if the
-- carry is cleared. The averaged output retains the exact bias.
example :
    ∃ K r, 4 ≤ K + 2 ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      let a := Prepared.Basis.atData K r (k := 7) (by decide)
        (⟨2, by decide⟩ : Fin (Timed.Pad.width 2))
      let f := Buffered.Boundary.path a
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      Epoch.time (Buffered.Boundary.key a) < Timed.start K r ∧
      Buffered.Boundary.Exercised (by decide) program (axis 1) a ∧
      let x := (Timed.Pad.choose 2).bits (axis 1)
      ∃ C, Buffered.Feedback.Running f Prepared.Route.marks x C ∧
        (∀ u, 0 < Buffered.Feedback.weight f Prepared.Route.marks x C true u →
          Buffered.Boundary.Seen a x u) ∧
        Buffered.Feedback.law (n := 2) f Prepared.Route.marks (axis 1) C (by decide) program
          (bernoulliWeight p) (0, 0) = (2 - Real.sqrt 2) / 4 ∧
        Buffered.Compiled.law f Prepared.Route.marks (axis 1) (by decide) program
          (bernoulliWeight p) (0, 0) = (2 - Real.sqrt 2) / 4 := by
  obtain ⟨K, r, big, trial⟩ := Buffered.Boundary.experiment 2 (k := 7) (by decide)
  refine ⟨K, r, big, ?_⟩
  intro p hp h1 a f
  obtain ⟨noise, deadline, use⟩ := trial ⟨2, by decide⟩ p hp h1
  obtain ⟨w, law⟩ := use program (axis 1)
  let x := (Timed.Pad.choose 2).bits (axis 1)
  obtain ⟨C, run⟩ := Buffered.Feedback.running f Prepared.Route.marks x
  refine ⟨noise, deadline, w, C, run, ?_, ?_, ?_⟩
  · intro u pos
    rw [run.weights] at pos
    exact Buffered.Boundary.positive a x big u pos
  · rw [Buffered.Feedback.same_law _ _ _ _ _ _ run]
    exact (congrFun law (0, 0)).trans bias_one
  rw [Buffered.Compiled.agrees_law]
  exact (congrFun law (0, 0)).trans bias_one

-- Use the full-history cutoff on every location. The same implementation
-- controls preparation storage, layout and output bias.
open scoped Classical in
example :
    ∃ K r T, Buffered.Short K ∧ Resources K r 2 7 T ∧
      ∀ M : Timed.Marks (Finset (Timed.Space K r 2 7)) K r 2 7,
        let actual := Buffered.layoutLaw id M (axis 1) (by decide) program
          (faultWeight fun _ => Prepared.rate)
        (Buffered.Feedback.bits K r 3 : ℝ) ≤ (12 * T + 28) * (3 * unitSpace T) ∧
        (∀ ω v, ((Buffered.execute id M (axis 1) (by decide) program ω).value
          v).1.qubitCount ≤ (3 : ℝ) * unitSpace T) ∧
        |actual (0, 0) - (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨_, _, _, bound⟩ := Buffered.uniform_threshold
  obtain ⟨K, r, short, resources, _, _, _, use⟩ := bound 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  refine ⟨K, r, _, short, resources, fun M => ?_⟩
  let p : Timed.Space K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => Prepared.rate_pos.le) (fun _ => Prepared.rate_le_one)
  have h : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  obtain ⟨plans, result⟩ := use program id M (axis 1)
  obtain ⟨_, hn, hi, tv⟩ := result _ p noise.nonneg (by rwa [h])
    (fun _ => Buffered.rate_eq.ge)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  have bits := (plans ∅).feedback.size
  norm_num [Timed.Pad.width] at bits
  refine ⟨bits, fun ω v => ?_, b.trans tv⟩
  have f := ((plans ω).budget v).qubits
  norm_num at f
  exact f

-- Use the bank itself for the adaptive output law. One fixed driver
-- handles both fault-free and faulty draws, before any private outcome.
open scoped Classical in
example :
    ∃ K r T, Resources K r 2 7 T ∧
      (Buffered.Feedback.bits K r 3 : ℝ) ≤ (12 * T + 28) * (3 * unitSpace T) ∧
      ∀ M : Timed.Marks (Finset (Timed.Space K r 2 7)) K r 2 7,
        ∃ C, Buffered.Feedback.Running id M ((Timed.Pad.choose 2).bits (axis 1)) C ∧
          let μ := faultWeight fun _ : Timed.Space K r 2 7 => Prepared.rate
          let actual := Buffered.Feedback.law id M (axis 1) C (by decide) program μ
          actual = Buffered.layoutLaw id M (axis 1) (by decide) program μ ∧
            |actual (0, 0) - (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨_, _, _, choose⟩ := Buffered.bank_threshold
  obtain ⟨K, r, _, plan, size, use⟩ := choose 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  norm_num [Timed.Pad.width] at size
  refine ⟨K, r, _, plan, size, fun M => ?_⟩
  obtain ⟨C, run, programs⟩ := use id M (axis 1)
  let p : Timed.Space K r 2 7 → ℝ := fun _ => Prepared.rate
  have noise : IsLocalStochastic (faultWeight p) p :=
    isLocalStochastic_faultWeight (fun _ => Prepared.rate_pos.le) (fun _ => Prepared.rate_le_one)
  have he : fiberWeight id (faultWeight p) = faultWeight p := by
    funext u
    simp [fiberWeight, sum_filter]
  obtain ⟨eq, hn, hi, tv⟩ := (programs program).2 _ p noise.nonneg (by rwa [he]) (fun _ => le_rfl)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  exact ⟨C, run, eq, b.trans tv⟩

-- The physical simulator sees only the marked gate occurrences,
-- even when two noise models have different hidden seed spaces.
example {K r : ℕ} {Ω Δ : Type}
    (path : Ω → Finset (Timed.Space K r 2 7)) (M : Timed.Marks Ω K r 2 7)
    (q : Δ → Finset (Timed.Space K r 2 7)) (N : Timed.Marks Δ K r 2 7)
    (ω : Ω) (δ : Δ) (s : path ω = q δ) (h : ∀ i ∈ path ω, M ω i = N δ i) :
    Buffered.simulate path M (axis 1) (by decide) program ω =
      Buffered.simulate q N (axis 1) (by decide) program δ :=
  Buffered.Compiled.same_draw path M _ _ _ q N ω δ s h

-- One fixed compiler, before specifying the physical law. The joint
-- distribution of marked gates may be correlated. No separate fault
-- map, seed space or choice of controller is needed by this client.
open Buffered.Compiled in
example :
    ∃ K r T, Resources K r 2 7 T ∧
      (Buffered.Feedback.bits K r 3 : ℝ) ≤ (12 * T + 28) * (3 * unitSpace T) ∧
      ∀ μ : Pattern (Timed.Space K r 2 7) → ℝ, (∀ z, 0 ≤ μ z) → (∑ z, μ z) = 1 →
        (∀ S : Finset (Timed.Space K r 2 7),
          (∑ z with S ⊆ events z, μ z) ≤ Prepared.rate ^ S.card) →
        |(∑ z, μ z * Buffered.Compiled.run (axis 1) (by decide) program z (0, 0)) -
          (2 - Real.sqrt 2) / 4| ≤ 1 / 1000 := by
  obtain ⟨_, _, _, choose⟩ := Buffered.compiled_threshold
  obtain ⟨K, r, _, plan, size, _, use⟩ := choose 2 7 (by decide) (1 / 1000)
    (by norm_num) (by norm_num)
  norm_num [Timed.Pad.width] at size
  refine ⟨K, r, _, plan, size, ?_⟩
  intro μ pos total bound
  have noise : IsLocalStochastic (fiberWeight events μ) (fun _ => Prepared.rate) := by
    refine ⟨fun _ => sum_nonneg fun z _ => pos z, ?_, ?_⟩
    · simpa using (sum_fiberWeight_filter events μ (fun _ => True)).trans (by simpa using total)
    intro S
    rw [sum_fiberWeight_filter events μ (fun A => S ⊆ A), prod_const]
    exact bound S
  obtain ⟨_, _, result⟩ := use program events marks (axis 1) μ
  obtain ⟨hn, hi, tv⟩ := result _ pos noise (fun _ => le_rfl)
  have b := abs_sum_sub_le_statDist (hn.sum_eq_one.trans hi.sum_eq_one.symm) {(0, 0)}
  rw [sum_singleton, sum_singleton, bias_one] at b
  simpa only [Buffered.Compiled.law, round_trip] using b.trans tv

end AllocatedComputation

end SurfaceSyndromeThresholdTest
