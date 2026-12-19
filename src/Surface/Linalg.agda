{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Surface syntax for tensor programs (Syntax.Term over Linalg).
--
--   softmax g = fun₁ λ x →
--     let′ m ≔ max[ g ] x ⨾
--     let′ e ≔ map₂ id g (λ a b → exp (a - b)) x m ⨾
--     map₂ id g (λ a t → a / t) e (sum[ g ] e)
--
-- Networks use matmul, conv2d, maxPool2d and einsumˢ (sizes generic):
--
--   dense x p = map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c) (matmul x (fst p)) (snd p)
--
-- Scalar bodies (Surface.Body) are terms too, written as Agda lambdas
-- with + * - / exp log sqrt sin cos max and literals.  The tensor
-- operations (Surface.Tensor) are those of any signature containing
-- Linalg, here Linalg itself; Surface.Full has them over the full
-- signature.  Side conditions of reductions are irrelevant implicit
-- arguments, solved automatically for closed index maps.
------------------------------------------------------------------------

module Surface.Linalg where

open import Signature.Linalg using (Linalg)

open import Syntax.Term Linalg public
open import Surface.Body public
open import Surface.Tensor Linalg (λ g → g) (λ f → f) public
