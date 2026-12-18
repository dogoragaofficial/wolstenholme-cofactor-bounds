/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Core definitions for the converse of Wolstenholme's theorem

`w n = C(2n - 1, n - 1)`, and condition `(C_r)` for `n` is `w n ≡ 1 (mod n ^ r)`.
With truncated subtraction `w 0 = C(0, 0) = 1` and `w 1 = C(1, 0) = 1`.
Wolstenholme's theorem (1862) says every prime `p ≥ 5` passes `(C_3)`; the converse asks
whether any composite `n` passes `(C_3)` (or `(C_2)`, `(C_1)`).
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- `w n = C(2n - 1, n - 1)`, half the central binomial coefficient `C(2n, n)` for `n ≥ 1`. -/
def w (n : ℕ) : ℕ := Nat.choose (2 * n - 1) (n - 1)

/-- Condition `(C_r)`: `w n ≡ 1 (mod n ^ r)`. -/
def PassesC (n r : ℕ) : Prop := w n ≡ 1 [MOD n ^ r]

end WolstenholmeConversePrimePowers
