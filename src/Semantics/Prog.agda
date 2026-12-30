{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reference semantics of effectful programs.
--
--   ⟦ p ⟧ᴾ : Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ B ⟧ₒ
--
-- sends a program to a tree of meta-level I/O commands (Semantics.IO),
-- given the paths of the H open files.  Pure steps are interpreted by
-- the universal property of 𝓕 Σ (any Gens); I/O commands become
-- `put`s, with scalars shown by a supplied `show`; branches read an i1
-- with `isTrue`; scf.while runs on `fuel` iterations, after which the
-- tree `diverge`s.
--
-- Tensors print as CSV (csv) and read row-major (toFin).
--
-- Theorems (the Freyd structure is preserved, pointwise up to ≋):
--   pre-sem   ⟦ pre f p ⟧ᴾ ρ x ≋ ⟦ p ⟧ᴾ ρ (⟦ f ⟧ x)
--   seq-sem   ⟦ p >=> q ⟧ᴾ ρ x ≋ ⟦ p ⟧ᴾ ρ x >>= ⟦ q ⟧ᴾ ρ
--   keep-sem  ⟦ keep g p ⟧ᴾ ρ x ≋ (⟦ g ⟧ x ,_) <$> ⟦ p ⟧ᴾ ρ x
--   bind-sem  ⟦ p >>=ᴾ k ⟧ᴾ ρ x ≋ ⟦ p ⟧ᴾ ρ x >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
-- so ⟦_⟧ᴾ is a functor from the syntactic Kleisli category to the
-- Kleisli category of IO, extending ⟦_⟧ along ret (the Freyd
-- embedding); the category laws of _>=>_ follow (>=>-identityˡ/ʳ,
-- >=>-assoc).  Composing with the handler `run` (a monad morphism,
-- Semantics.IO) gives the world semantics `exec`.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Sig using (Sig)
open import Syntax.Ty hiding (lookup)

module Semantics.Prog {c ℓ} (Σ : Sig) (R : Scalar → RawSemiring c ℓ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.String.Base as String using (String)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (_≡ᵇ_)
open import Linear.NatDiv using (_%′_)
open import Linear.Prod using (Prod; P; positions; dimsᴾ; ⌜_⌝; ι; _⊗_)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (toFin)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Data.Vec.Base
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; Car; fromℕ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ; module Interpret)
open import Syntax.Free Σ using (_⇒_; _∘_; _⁂_; id; π₁; ⟨_,_⟩)
open import Syntax.Prog Σ
open import Semantics.IO hiding (Cmd; stdout; stderr; file; Mode; write; append; read; step)
import Semantics.IO as M

private
  variable
    H : ℕ
    Γ Δ X Y B C : Obj
    a : Level.Level
    A : Set a

------------------------------------------------------------------------
-- CSV: elements in row-major order, each followed by "," or, at the
-- end of a row (the last index at its maximum), a newline.

csv : ∀ S → (P S → String) → String
csv S f = String.concat (go (positions S))
  where
    rowLen : ℕ
    rowLen = lastDim (dimsᴾ S)
      where
        lastDim : List ℕ → ℕ
        lastDim []       = 1
        lastDim (n ∷ []) = n
        lastDim (_ ∷ ns) = lastDim ns
    go : List (P S) → List String
    go ps = List.zipWith (λ k p → f p String.++ (if suc k %′ rowLen ≡ᵇ 0 then "\n" else ","))
                         (List.upTo (List.length ps)) ps

------------------------------------------------------------------------
-- Loop combinators on trees

-- n iterations of f, counting from i.
iterIO : ℕ → ℕ → (ℕ → A → IO A) → A → IO A
iterIO zero    i f s = pure s
iterIO (suc n) i f s = f i s >>= iterIO n (suc i) f

-- While t holds, run f; at most `fuel` iterations, then diverge.
mutual
  whileIO : ℕ → (A → Bool) → (A → IO A) → A → IO A
  whileIO fuel t f s = if t s then stepIO fuel t f s else pure s

  stepIO : ℕ → (A → Bool) → (A → IO A) → A → IO A
  stepIO zero       t f s = impure (diverge , λ ())
  stepIO (suc fuel) t f s = f s >>= whileIO fuel t f

iterIO-cong : ∀ n i {f g : ℕ → A → IO A} → (∀ j s → f j s ≋ g j s) →
              ∀ s → iterIO n i f s ≋ iterIO n i g s
iterIO-cong zero    i e s = ≋-refl _
iterIO-cong (suc n) i e s = >>=-cong (e i s) (iterIO-cong n (suc i) e)

mutual
  whileIO-cong : ∀ fuel (t : A → Bool) {f g : A → IO A} → (∀ s → f s ≋ g s) →
                 ∀ s → whileIO fuel t f s ≋ whileIO fuel t g s
  whileIO-cong fuel t e s = if-≋ (t s) (stepIO-cong fuel t e s) (≋-refl _)

  stepIO-cong : ∀ fuel (t : A → Bool) {f g : A → IO A} → (∀ s → f s ≋ g s) →
                ∀ s → stepIO fuel t f s ≋ stepIO fuel t g s
  stepIO-cong zero       t e s = impure (λ ())
  stepIO-cong (suc fuel) t e s = >>=-cong (e s) (whileIO-cong fuel t e)

  if-≋ : ∀ b {m m′ n n′ : IO A} → m ≋ m′ → n ≋ n′ →
         (if b then m else n) ≋ (if b then m′ else n′)
  if-≋ true  e _ = e
  if-≋ false _ e = e

------------------------------------------------------------------------
-- Semantics

module Semantics (⟦_⟧ᴳ : Gens) (isTrue : Car i1 → Bool)
                 (show : ∀ s → Car s → String) (parse : ∀ s → String → Car s)
                 (fuel : ℕ) where

  open Interpret ⟦_⟧ᴳ public using (⟦_⟧)

  target : Vec String H → Out H → Target
  target ρ stdout   = M.stdout
  target ρ stderr   = M.stderr
  target ρ (file j) = M.file (lookup ρ j)

  -- A tensor from its row-major entries, parsed once.  (A named
  -- function, partially applied, so the compiled closure shares the
  -- table; case_of_ is inlined and would not.)
  fromTable : ∀ S {s} → Vec (Car s) (size ⌜ S ⌝) → ⟦ ‵ tensor S s ⟧ₒ
  fromTable S vs p = lookup vs (toFin ⌜ S ⌝ p)

  ⟦_⟧ᶜ : Cmd H X Y → Vec String H → ⟦ X ⟧ₒ → IO ⟦ Y ⟧ₒ
  ⟦ puts o s  ⟧ᶜ ρ _ = impure (put (target ρ o) s , λ _ → pure (lift tt))
  ⟦ print o s ⟧ᶜ ρ v = impure (put (target ρ o) (show s v) , λ _ → pure (lift tt))
  ⟦ printT o S s ⟧ᶜ ρ t = impure (put (target ρ o) (csv S (λ p → show s (t p))) , λ _ → pure (lift tt))
  ⟦ readT j S s ⟧ᶜ ρ _ =
    impure (get (lookup ρ j) (size ⌜ S ⌝) , λ ts → pure (fromTable S (Data.Vec.Base.map (parse s) ts)))
  ⟦ writeBinT j S s ⟧ᶜ ρ t = impure (put (M.file (lookup ρ j)) (csv S (λ p → show s (t p))) , λ _ → pure (lift tt))
  ⟦ readBinT j S s ⟧ᶜ ρ _ =
    impure (get (lookup ρ j) (size ⌜ S ⌝) , λ ts → pure (fromTable S (Data.Vec.Base.map (parse s) ts)))

  -- Each step is a leading computation (named below), then the
  -- continuation in the extended context.
  mutual
    ⟦_⟧ᴾ : Prog H Γ B → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ B ⟧ₒ
    ⟦ ret f            ⟧ᴾ ρ x = pure (⟦ f ⟧ x)
    ⟦ call c a k       ⟧ᴾ ρ x = callM c a ρ x      >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ for n i b k      ⟧ᴾ ρ x = forM n i b ρ x     >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ if c t e k       ⟧ᴾ ρ x = ifM c t e ρ x      >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ while i c b k    ⟧ᴾ ρ x = whileM i c b ρ x   >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ withFile p m b k ⟧ᴾ ρ x = fileM p m b ρ x    >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ share g k        ⟧ᴾ ρ x = shareM g x         >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)
    ⟦ parFor n S s b k ⟧ᴾ ρ x = parForM n S s b x  >>= λ y → ⟦ k ⟧ᴾ ρ (x , y)

    callM : Cmd H X Y → Γ ⇒ X → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ Y ⟧ₒ
    callM c a ρ x = ⟦ c ⟧ᶜ ρ (⟦ a ⟧ x)

    forM : ℕ → Γ ⇒ X → Prog H ((Γ × Index) × X) X → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ X ⟧ₒ
    forM n i b ρ x = iterIO n 0 (λ j s → ⟦ b ⟧ᴾ ρ ((x , fromℕ index j) , s)) (⟦ i ⟧ x)

    ifM : Γ ⇒ Bit → Prog H Γ Y → Prog H Γ Y → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ Y ⟧ₒ
    ifM c t e ρ x = if isTrue (⟦ c ⟧ x) then ⟦ t ⟧ᴾ ρ x else ⟦ e ⟧ᴾ ρ x

    whileM : Γ ⇒ X → (Γ × X) ⇒ Bit → Prog H (Γ × X) X → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ X ⟧ₒ
    whileM i c b ρ x = whileIO fuel (λ s → isTrue (⟦ c ⟧ (x , s))) (λ s → ⟦ b ⟧ᴾ ρ (x , s)) (⟦ i ⟧ x)

    fileM : String → Mode → Prog (suc H) Γ Y → Vec String H → ⟦ Γ ⟧ₒ → IO ⟦ Y ⟧ₒ
    fileM p m b ρ x = impure (openF p m , λ _ → ⟦ b ⟧ᴾ (p ∷ ρ) x)

    shareM : Γ ⇒ X → ⟦ Γ ⟧ₒ → IO ⟦ X ⟧ₒ
    shareM g x = pure (⟦ g ⟧ x)

    parForM : (n : ℕ) (S : Prod) (s : Scalar) → (Γ × Index) ⇒ ‵ tensor S s → ⟦ Γ ⟧ₒ → IO ⟦ ‵ tensor (ι n ⊗ S) s ⟧ₒ
    parForM n S s b x =
      pure (stack (Data.Vec.Base.tabulate (λ i → ⟦ b ⟧ (x , fromℕ index (Fin.toℕ i)))))
      where
        stack : Vec (P S → Car s) n → P (ι n ⊗ S) → Car s
        stack tbl (i , p) = lookup tbl i p

  -- The world a closed program produces, from the empty world.
  exec : Prog 0 𝟙 B → Result ⟦ B ⟧ₒ
  exec p = run (⟦ p ⟧ᴾ [] (lift tt)) empty

  -- From a world that already has files (e.g. inputs on disk).
  execIn : World → Prog 0 𝟙 B → Result ⟦ B ⟧ₒ
  execIn w p = run (⟦ p ⟧ᴾ [] (lift tt)) w

  ----------------------------------------------------------------------
  -- Preservation of the Freyd structure

  pre-sem : (f : Γ ⇒ Δ) (p : Prog H Δ B) (ρ : Vec String H) (x : ⟦ Γ ⟧ₒ) →
            ⟦ pre f p ⟧ᴾ ρ x ≋ ⟦ p ⟧ᴾ ρ (⟦ f ⟧ x)
  pre-sem f (ret g)            ρ x = pure refl
  pre-sem f (call c a k)       ρ x =
    >>=-cong (≋-refl (callM c a ρ (⟦ f ⟧ x))) (λ y → pre-sem (f ⁂ id) k ρ (x , y))
  pre-sem f (for n i b k)      ρ x =
    >>=-cong (iterIO-cong n 0 (λ j s → pre-sem ((f ⁂ id) ⁂ id) b ρ ((x , fromℕ index j) , s)) (⟦ i ⟧ (⟦ f ⟧ x)))
             (λ s → pre-sem (f ⁂ id) k ρ (x , s))
  pre-sem f (if c t e k)       ρ x =
    >>=-cong (if-≋ (isTrue (⟦ c ⟧ (⟦ f ⟧ x))) (pre-sem f t ρ x) (pre-sem f e ρ x))
             (λ y → pre-sem (f ⁂ id) k ρ (x , y))
  pre-sem f (while i c b k)    ρ x =
    >>=-cong (whileIO-cong fuel (λ s → isTrue (⟦ c ⟧ (⟦ f ⟧ x , s))) (λ s → pre-sem (f ⁂ id) b ρ (x , s)) (⟦ i ⟧ (⟦ f ⟧ x)))
             (λ s → pre-sem (f ⁂ id) k ρ (x , s))
  pre-sem f (withFile p m b k) ρ x =
    >>=-cong (impure {c = openF p m} (λ _ → pre-sem f b (p ∷ ρ) x)) (λ y → pre-sem (f ⁂ id) k ρ (x , y))
  pre-sem f (share g k)        ρ x =
    >>=-cong (≋-refl (shareM g (⟦ f ⟧ x))) (λ y → pre-sem (f ⁂ id) k ρ (x , y))
  pre-sem f (parFor n S s b k) ρ x =
    >>=-cong (≋-refl (parForM n S s b (⟦ f ⟧ x))) (λ y → pre-sem (f ⁂ id) k ρ (x , y))

  private
    -- The shape of every inductive case below: a step m, then a
    -- continuation that the induction hypothesis rewrites.
    step : ∀ {Z : Set c} {W : Set c} {V : Set c} (m : IO Z) {k : Z → IO V} (k′ : Z → IO W) (q : W → IO V) →
           (∀ z → k z ≋ (k′ z >>= q)) → (m >>= k) ≋ ((m >>= k′) >>= q)
    step m k′ q e = ≋-trans (>>=-cong (≋-refl m) e) (≋-sym (>>=-assoc m k′ q))

  seq-sem : (p : Prog H Γ B) (q : Prog H B C) (ρ : Vec String H) (x : ⟦ Γ ⟧ₒ) →
            ⟦ p >=> q ⟧ᴾ ρ x ≋ (⟦ p ⟧ᴾ ρ x >>= ⟦ q ⟧ᴾ ρ)
  seq-sem (ret f)            q ρ x = pre-sem f q ρ x
  seq-sem (call c a k)       q ρ x = step (callM c a ρ x)    (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (for n i b k)      q ρ x = step (forM n i b ρ x)   (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (if c t e k)       q ρ x = step (ifM c t e ρ x)    (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (while i c b k)    q ρ x = step (whileM i c b ρ x) (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (withFile p m b k) q ρ x = step (fileM p m b ρ x)  (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (share g k)        q ρ x = step (shareM g x)       (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))
  seq-sem (parFor n S s b k) q ρ x = step (parForM n S s b x) (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (⟦ q ⟧ᴾ ρ) (λ y → seq-sem k q ρ (x , y))

  keep-sem : (g : Δ ⇒ Γ) (p : Prog H Δ B) (ρ : Vec String H) (x : ⟦ Δ ⟧ₒ) →
             ⟦ keep g p ⟧ᴾ ρ x ≋ ((λ b → (⟦ g ⟧ x , b)) <$>ᴹ ⟦ p ⟧ᴾ ρ x)
  keep-sem g (ret f)            ρ x = pure refl
  keep-sem g (call c a k)       ρ x = step (callM c a ρ x)    (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (for n i b k)      ρ x = step (forM n i b ρ x)   (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (if c t e k)       ρ x = step (ifM c t e ρ x)    (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (while i c b k)    ρ x = step (whileM i c b ρ x) (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (withFile p m b k) ρ x = step (fileM p m b ρ x)  (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (share h k)        ρ x = step (shareM h x)       (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem _ k ρ (x , y))
  keep-sem g (parFor n S s b k) ρ x = step (parForM n S s b x) (λ y → ⟦ k ⟧ᴾ ρ (x , y)) (λ b → pure (⟦ g ⟧ x , b)) (λ y → keep-sem (g ∘ π₁) k ρ (x , y))

  bind-sem : (p : Prog H Γ Y) (k : Prog H (Γ × Y) B) (ρ : Vec String H) (x : ⟦ Γ ⟧ₒ) →
             ⟦ p >>=ᴾ k ⟧ᴾ ρ x ≋ (⟦ p ⟧ᴾ ρ x >>= λ y → ⟦ k ⟧ᴾ ρ (x , y))
  bind-sem p k ρ x =
    ≋-trans (seq-sem (keep _ p) k ρ x)
   (≋-trans (>>=-cong (keep-sem _ p ρ x) (λ _ → ≋-refl _))
            (>>=-assoc (⟦ p ⟧ᴾ ρ x) _ (⟦ k ⟧ᴾ ρ)))

  -- Sharing changes cost, not meaning: share g k means the same as
  -- substituting g (pre ⟨ id , g ⟩ k), and as binding ret g.
  share-sem : (g : Γ ⇒ X) (k : Prog H (Γ × X) B) (ρ : Vec String H) (x : ⟦ Γ ⟧ₒ) →
              ⟦ share g k ⟧ᴾ ρ x ≋ ⟦ pre ⟨ id , g ⟩ k ⟧ᴾ ρ x
  share-sem g k ρ x = ≋-sym (pre-sem ⟨ id , g ⟩ k ρ x)

  ----------------------------------------------------------------------
  -- The category laws of _>=>_, semantically

  infix 4 _≈ᴾ_
  _≈ᴾ_ : (p q : Prog H Γ B) → Set c
  p ≈ᴾ q = ∀ ρ x → ⟦ p ⟧ᴾ ρ x ≋ ⟦ q ⟧ᴾ ρ x

  >=>-identityˡ : (q : Prog H Γ B) → (ret id >=> q) ≈ᴾ q
  >=>-identityˡ q ρ x = pre-sem id q ρ x

  >=>-identityʳ : (p : Prog H Γ B) → (p >=> ret id) ≈ᴾ p
  >=>-identityʳ p ρ x = ≋-trans (seq-sem p (ret id) ρ x) (>>=-identityʳ _)

  >=>-assoc : (p : Prog H Γ X) (q : Prog H X Y) (r : Prog H Y B) →
              ((p >=> q) >=> r) ≈ᴾ (p >=> (q >=> r))
  >=>-assoc p q r ρ x =
    ≋-trans (seq-sem (p >=> q) r ρ x)
   (≋-trans (>>=-cong (seq-sem p q ρ x) (λ _ → ≋-refl _))
   (≋-trans (>>=-assoc (⟦ p ⟧ᴾ ρ x) _ _)
   (≋-sym  (≋-trans (seq-sem p (q >=> r) ρ x)
                     (>>=-cong (≋-refl (⟦ p ⟧ᴾ ρ x)) (λ y → seq-sem q r ρ y))))))
