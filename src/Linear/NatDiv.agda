{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Division and remainder on ℕ without instance arguments (stdlib's
-- _/_ and _%_ ask for a NonZero instance).  Built on the builtin
-- helpers, so they compile to machine division.  The divisor is given
-- as suc d; zero divisors cannot be written.
------------------------------------------------------------------------

module Linear.NatDiv where

open import Agda.Builtin.Nat using (Nat; suc; div-helper; mod-helper)

-- n / suc d and n % suc d.
divˢ modˢ : Nat → Nat → Nat
divˢ n d = div-helper 0 d n d
modˢ n d = mod-helper 0 d n d

-- With the divisor as given: n %′ m is n % m for m > 0 (and n for m = 0).
_/′_ _%′_ : Nat → Nat → Nat
n /′ 0     = 0
n /′ suc d = divˢ n d
n %′ 0     = n
n %′ suc d = modˢ n d

infixl 7 _/′_ _%′_
