{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The effectful front end is correct: compiling a named program and
-- interpreting it (Semantics.Prog) is evaluating it in an environment,
--
--   ⟦ compileᴾ p ⟧ᴾ ρ x ≋ evalᴾ p ρ x,
--
-- where evalᴾ is the semantics of Pg read off directly: each pure part
-- is evaluated in the environment (Syntax.Term.Sound's eval), each
-- step's result extends it.  The proof is structural, from
-- compile-sound for the pure parts.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Scalar)

module Syntax.Prog.Term.Sound {c ℓ} (Σ : Sig) (R : Scalar → RawSemiring c ℓ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
open import Data.Vec.Base using (Vec; _∷_; lookup; tabulate)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)

open import Linear.Prod using (P; ι; _⊗_)

open import Syntax.Ty using (Obj; scalar; index; i1)
open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; Car; fromℕ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ)
open import Semantics.IO using (IO; pure; impure; _>>=_; _≋_; ≋-refl; ≋-trans; >>=-cong; openF)
open import Semantics.Prog Σ R using (iterIO; iterIO-cong; whileIO; stepIO; module Semantics)
open import Syntax.Term Σ using (Cx; Tm; _▸_; ⟪_⟫)
open import Syntax.Prog.Term Σ using (Pg; retᵖ; callᵖ; forᵖ; ifᵖ; whileᵖ; fileᵖ; shareᵖ; parForᵖ; compileᴾ)

module _ (⟦_⟧ᴳ : Gens) (isTrue : Car i1 → Bool)
         (show : ∀ s → Car s → String) (parse : ∀ s → String → Car s)
         (fuel : ℕ) where

  open Semantics ⟦_⟧ᴳ isTrue show parse fuel using (⟦_⟧ᴾ; ⟦_⟧ᶜ)
  import Syntax.Term.Sound Σ ⟦_⟧ᵀ as TS

  private
    variable
      H : ℕ
      Γ : Cx
      A B X : Obj

    Env : Cx → Set c
    Env Γ = ⟦ ⟪ Γ ⟫ ⟧ₒ

    eval : Tm Γ A → Env Γ → ⟦ A ⟧ₒ
    eval = TS.eval ⟦_⟧ᴳ

    ≡⇒≋ : ∀ {a} {Y : Set a} {m n : IO Y} → m ≡ n → m ≋ n
    ≡⇒≋ {m = m} refl = ≋-refl m

  -- The direct semantics of named programs.
  evalᴾ : Pg H Γ B → Vec String H → Env Γ → IO ⟦ B ⟧ₒ
  evalᴾ (retᵖ t)         ρ x = pure (eval t x)
  evalᴾ (callᵖ c a k)    ρ x = ⟦ c ⟧ᶜ ρ (eval a x) >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (forᵖ n i b k)   ρ x =
    iterIO n 0 (λ j s → evalᴾ b ρ ((x , fromℕ index j) , s)) (eval i x) >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (ifᵖ c t e k)    ρ x =
    (if isTrue (eval c x) then evalᴾ t ρ x else evalᴾ e ρ x) >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (whileᵖ i c b k) ρ x =
    whileIO fuel (λ s → isTrue (eval c (x , s))) (λ s → evalᴾ b ρ (x , s)) (eval i x)
      >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (fileᵖ p m b k)  ρ x = impure (openF p m , λ _ → evalᴾ b (p ∷ ρ) x) >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (shareᵖ e k)     ρ x = pure (eval e x) >>= λ y → evalᴾ k ρ (x , y)
  evalᴾ (parForᵖ n S s b k) ρ x =
    pure (stack (tabulate (λ i → eval b (x , fromℕ index (Fin.toℕ i))))) >>= λ y → evalᴾ k ρ (x , y)
    where
      stack : Vec (P S → Car s) n → P (ι n ⊗ S) → Car s
      stack tbl (i , p) = lookup tbl i p

  private
    if-cong : ∀ {a} {S : Set a} b {m m′ : IO S} {n : IO S} → m ≋ m′ →
              (if b then m else n) ≋ (if b then m′ else n)
    if-cong true  e = e
    if-cong false _ = ≋-refl _

    -- whileIO respects pointwise-equal tests and ≋ bodies.
    mutual
      while-cong : ∀ {a} {S : Set a} n {t t′ : S → Bool} {f g : S → IO S} →
                   (∀ s → t s ≡ t′ s) → (∀ s → f s ≋ g s) →
                   ∀ s → whileIO n t f s ≋ whileIO n t′ g s
      while-cong n {t} {t′} {f} et ef s =
        ≋-trans (≡⇒≋ (cong (λ b → if b then stepIO n t f s else pure s) (et s)))
                (if-cong (t′ s) (step-cong n et ef s))

      step-cong : ∀ {a} {S : Set a} n {t t′ : S → Bool} {f g : S → IO S} →
                  (∀ s → t s ≡ t′ s) → (∀ s → f s ≋ g s) →
                  ∀ s → stepIO n t f s ≋ stepIO n t′ g s
      step-cong zero    et ef s = impure (λ ())
      step-cong (suc n) et ef s = >>=-cong (ef s) (while-cong n et ef)


  compile-soundᴾ : ∀ (p : Pg H Γ B) ρ x → ⟦ compileᴾ p ⟧ᴾ ρ x ≋ evalᴾ p ρ x
  compile-soundᴾ (retᵖ t)         ρ x = pure (TS.compile-sound ⟦_⟧ᴳ t x)
  compile-soundᴾ (callᵖ c a k)    ρ x =
    >>=-cong (≡⇒≋ (cong (⟦ c ⟧ᶜ ρ) (TS.compile-sound ⟦_⟧ᴳ a x)))
             (λ y → compile-soundᴾ k ρ (x , y))
  compile-soundᴾ (forᵖ n i b k)   ρ x =
    >>=-cong (≋-trans (≡⇒≋ (cong (iterIO n 0 _) (TS.compile-sound ⟦_⟧ᴳ i x)))
                      (iterIO-cong n 0 (λ j s → compile-soundᴾ b ρ ((x , fromℕ index j) , s)) (eval i x)))
             (λ y → compile-soundᴾ k ρ (x , y))
  compile-soundᴾ (ifᵖ c t e k)    ρ x =
    >>=-cong (≋-trans (≡⇒≋ (cong (λ v → if isTrue v then ⟦ compileᴾ t ⟧ᴾ ρ x else ⟦ compileᴾ e ⟧ᴾ ρ x)
                                 (TS.compile-sound ⟦_⟧ᴳ c x)))
                      (if-both (isTrue (eval c x)) (compile-soundᴾ t ρ x) (compile-soundᴾ e ρ x)))
             (λ y → compile-soundᴾ k ρ (x , y))
    where
      if-both : ∀ {a} {S : Set a} b {m m′ n n′ : IO S} → m ≋ m′ → n ≋ n′ →
                (if b then m else n) ≋ (if b then m′ else n′)
      if-both true  e _ = e
      if-both false _ e = e
  compile-soundᴾ (whileᵖ i c b k) ρ x =
    >>=-cong (≋-trans (≡⇒≋ (cong (whileIO fuel _ _) (TS.compile-sound ⟦_⟧ᴳ i x)))
                      (while-cong fuel (λ s → cong isTrue (TS.compile-sound ⟦_⟧ᴳ c (x , s)))
                                       (λ s → compile-soundᴾ b ρ (x , s)) (eval i x)))
             (λ y → compile-soundᴾ k ρ (x , y))
  compile-soundᴾ (fileᵖ p m b k)  ρ x =
    >>=-cong (impure (λ _ → compile-soundᴾ b (p ∷ ρ) x)) (λ y → compile-soundᴾ k ρ (x , y))
  compile-soundᴾ (shareᵖ e k)     ρ x =
    >>=-cong (pure (TS.compile-sound ⟦_⟧ᴳ e x)) (λ y → compile-soundᴾ k ρ (x , y))
  compile-soundᴾ (parForᵖ n S s b k) ρ x =
    >>=-cong (pure (cong stack (tab-≡ (λ i → TS.compile-sound ⟦_⟧ᴳ b (x , fromℕ index (Fin.toℕ i))))))
             (λ y → compile-soundᴾ k ρ (x , y))
    where
      stack : Vec (P S → Car s) n → P (ι n ⊗ S) → Car s
      stack tbl (i , p) = lookup tbl i p
      tab-≡ : ∀ {a} {Y : Set a} {m} {f g : Fin m → Y} → (∀ i → f i ≡ g i) → tabulate f ≡ tabulate g
      tab-≡ {m = zero}  _ = refl
      tab-≡ {m = suc m} h = cong₂ _∷_ (h zero) (tab-≡ (λ i → h (suc i)))
