{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The first-order fragment of Prog is the standard library's free
-- monad over an indexed container.
--
-- A Prog is first-order (FirstOrder) when it uses only ret, call and
-- share: no loops, branches or file scopes, whose bodies are programs
-- that return to their operation.  Those programs are exactly the
-- trees of Data.Container.Indexed.FreeMonad at the container Cmds H:
--
--   index        the context Γ (an object)
--   command      an I/O command with its argument computed from Γ
--                (cmd c a), or a pure value bound once (val g)
--   response     one (⊤): the command's result is the context's new
--                last entry, so the continuation is indexed by Γ × Y
--   leaves       Ret B Γ = Γ ⇒ B, the morphism ret returns
--
-- toW and fromW are inverse (fromW∘toW: on the nose; toW∘fromW: up to
-- _≈_, equality of trees, which compares branches pointwise and
-- ignores the leaves' empty continuations; without function
-- extensionality that is the most one can ask).  Kleisli composition
-- agrees with the library's bind: toW (p >=> q) is toW p with each
-- leaf f replaced by the tree of pre f q (>=>-bind), and ret is its
-- return.
--
-- Scoped operations are why Prog is its own family and not
-- C ⋆ X for a larger C: a loop body returns to its loop, where the
-- library's bind would substitute the continuation at the body's
-- leaves too.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Prog.FreeMonad (Σ : Sig) where

open import Data.Container.Indexed using (Container; _◃_/_)
open import Data.Container.Indexed.FreeMonad
  using (_⋆_; rawPMonad; returnP; doP)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.W.Indexed using (sup)
open import Effect.Monad.Predicate using (RawPMonad)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; cong)

open import Syntax.Ty using (Obj; _×_)
open import Syntax.Free Σ using (_⇒_; _∘_; _⁂_; id)
open import Syntax.Prog Σ

private
  variable
    H : ℕ
    Γ Δ B C : Obj

------------------------------------------------------------------------
-- The container

-- The commands at context Γ.
data Op (H : ℕ) (Γ : Obj) : Set where
  cmd : ∀ {X Y} → Cmd H X Y → Γ ⇒ X → Op H Γ
  val : ∀ {X} → Γ ⇒ X → Op H Γ

-- What a command adds to the context.
res : Op H Γ → Obj
res (cmd {Y = Y} _ _) = Y
res (val {X = X} _)   = X

Cmds : ℕ → Container Obj Obj 0ℓ 0ℓ
Cmds H = Op H ◃ (λ _ → ⊤) / λ {Γ} o _ → Γ × res o

-- Leaves: the result, as a morphism from the context.
Ret : Obj → Obj → Set
Ret B Γ = Γ ⇒ B

Tree : ℕ → Obj → Obj → Set
Tree H B = Cmds H ⋆ Ret B

module _ {H : ℕ} where
  open RawPMonad (rawPMonad {C = Cmds H}) public
    using (return?; _=<?_)

------------------------------------------------------------------------
-- The first-order fragment of Prog

data FirstOrder : Prog H Γ B → Set where
  ret   : (f : Γ ⇒ B) → FirstOrder {H} (ret f)
  call  : ∀ {X Y} (c : Cmd H X Y) (a : Γ ⇒ X) {k : Prog H (Γ × Y) B} →
          FirstOrder k → FirstOrder (call c a k)
  share : ∀ {X} (g : Γ ⇒ X) {k : Prog H (Γ × X) B} →
          FirstOrder k → FirstOrder (share g k)

------------------------------------------------------------------------
-- The bijection

toW : {p : Prog H Γ B} → FirstOrder p → Tree H B Γ
toW (ret f)       = return? f
toW (call c a k)  = sup (doP (cmd c a) λ _ → toW k)
toW (share g k)   = sup (doP (val g) λ _ → toW k)

fromW : Tree H B Γ → Prog H Γ B
fromW (sup (returnP f))         = ret f
fromW (sup (doP (cmd c a) k))   = call c a (fromW (k tt))
fromW (sup (doP (val g) k))     = share g (fromW (k tt))

fromW-FO : (w : Tree H B Γ) → FirstOrder (fromW w)
fromW-FO (sup (returnP f))       = ret f
fromW-FO (sup (doP (cmd c a) k)) = call c a (fromW-FO (k tt))
fromW-FO (sup (doP (val g) k))   = share g (fromW-FO (k tt))

fromW∘toW : {p : Prog H Γ B} (fo : FirstOrder p) → fromW (toW fo) ≡ p
fromW∘toW (ret f)      = refl
fromW∘toW (call c a k) = cong (call c a) (fromW∘toW k)
fromW∘toW (share g k)  = cong (share g) (fromW∘toW k)

-- Equality of trees: the same commands and leaves, branches pointwise.
infix 4 _≈_
data _≈_ {H B} : Tree H B Γ → Tree H B Γ → Set where
  leaf : (f : Γ ⇒ B) {k k′ : _} → sup (inj₁ f , k) ≈ sup (inj₁ f , k′)
  node : (o : Op H Γ) {k k′ : ⊤ → Tree H B (Γ × res o)} →
         (∀ r → k r ≈ k′ r) → sup (doP o k) ≈ sup (doP o k′)

≈-refl : (w : Tree H B Γ) → w ≈ w
≈-refl (sup (returnP f)) = leaf f
≈-refl (sup (doP o k))   = node o λ r → ≈-refl (k r)

toW∘fromW : (w : Tree H B Γ) → toW (fromW-FO w) ≈ w
toW∘fromW (sup (returnP f))       = leaf f
toW∘fromW (sup (doP (cmd c a) k)) = node (cmd c a) λ _ → toW∘fromW (k tt)
toW∘fromW (sup (doP (val g) k))   = node (val g) λ _ → toW∘fromW (k tt)

-- fromW respects _≈_, so the two maps are inverse as maps of setoids.
fromW-cong : {w w′ : Tree H B Γ} → w ≈ w′ → fromW w ≡ fromW w′
fromW-cong (leaf f)           = refl
fromW-cong (node (cmd c a) e) = cong (call c a) (fromW-cong (e tt))
fromW-cong (node (val g) e)   = cong (share g) (fromW-cong (e tt))

------------------------------------------------------------------------
-- The monad structure agrees

pre-FO : (f : Γ ⇒ Δ) {q : Prog H Δ B} → FirstOrder q → FirstOrder (pre f q)
pre-FO f (ret g)      = ret (g ∘ f)
pre-FO f (call c a k) = call c (a ∘ f) (pre-FO (f ⁂ id) k)
pre-FO f (share g k)  = share (g ∘ f) (pre-FO (f ⁂ id) k)

>=>-FO : {p : Prog H Γ B} {q : Prog H B C} →
         FirstOrder p → FirstOrder q → FirstOrder (p >=> q)
>=>-FO (ret f)      fq = pre-FO f fq
>=>-FO (call c a k) fq = call c a (>=>-FO k fq)
>=>-FO (share g k)  fq = share g (>=>-FO k fq)

-- ret is the library's return.
ret-return : (f : Γ ⇒ B) → toW {H = H} (ret f) ≡ return? f
ret-return f = refl

-- Kleisli composition is the library's bind, substituting at each
-- leaf f of p the tree of q precomposed with f.
>=>-bind : {p : Prog H Γ B} {q : Prog H B C}
           (fp : FirstOrder p) (fq : FirstOrder q) →
           toW (>=>-FO fp fq) ≈ ((λ f → toW (pre-FO f fq)) =<? toW fp)
>=>-bind (ret f)      fq = ≈-refl (toW (pre-FO f fq))
>=>-bind (call c a k) fq = node (cmd c a) λ _ → >=>-bind k fq
>=>-bind (share g k)  fq = node (val g) λ _ → >=>-bind k fq
