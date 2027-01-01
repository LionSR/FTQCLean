/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Overview
import Lean.Util.CollectAxioms

/-!
# Axiom dependencies of the reliability theorems

Check every declaration of each imported module in the two indicated directories.
The check includes intermediate lemmas, whether or not a later theorem uses them.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FTQCLean.FT.Reliability.Overview).isPrefixOf mod ||
        (`FTQCLean.Quantum.Code.Subsystem).isPrefixOf mod then
      modules := modules + 1
      for c in data.constants do
        declarations := declarations + 1
        if let .thmInfo _ := c then
          theorems := theorems + 1
        for a in ← Lean.collectAxioms c.name do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{c.name} in {mod} depends on unexpected axiom {a}"
  unless theorems > 0 do
    throwError "No reliability theorems were checked"
  logInfo m!"Checked {declarations} declarations ({theorems} theorems) in {modules} modules."
