/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

prelude
import Init.Meta
import Init.ByCases
public import Loom.LatticeExt

public section

namespace Lean.Order

universe u

variable {α : Type u} [CompleteLattice α]

/-- Compatibility name for the pointwise Heyting-implication theorem. -/
@[simp] theorem himp_fun_apply
    {σ : Type v} {β : Type u} [CompleteLattice β]
    (a b : σ → β) (s : σ) :
    (a ⇨ b) s = (a s ⇨ b s) :=
  himp_apply a b s

syntax:60 "(" ident " : " term ")" " ⇨ " term : term

macro_rules
  | `(($n:ident : $a) ⇨ $b) => `((withName $(Lean.quote n.getId) $a) ⇨ $b)

end Lean.Order

end -- public section
