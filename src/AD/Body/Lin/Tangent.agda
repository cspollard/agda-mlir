{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear derivative `Dᴸ σ` of each Body generator (ADPlan.md,
-- Stage 2): a linear term over the generator's own input, from the
-- tangent of its input to the tangent of its output.  This is the
-- generator case of forward mode D⃗; the formulas are those of
-- AD.Forward.Body.Syntax, now as linear terms in a primal context.
--
-- Tangents are AD.Tan's: float types are their own tangent, integer
-- types have none.  A float-only generator carries evidence
-- `True (isFloat s)`, which turns the tangent into the float type
-- (`TanSig-float`) so its term is written at ⌈ s ⌉ and cast; `mul` is
-- defined at every scalar and splits on s; `add`, `const`, `ge` and the
-- integer operations are one term at every s (a sum of the tangents,
-- or 0), whatever the tangent is.
------------------------------------------------------------------------

module AD.Body.Lin.Tangent where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body as F hiding (Δ)
open import AD.Tan
open import AD.Body.Lin
open import Syntax.Lin.Core Body ΛBSig

private
  castLin : ∀ {Γ X X′ Y Y′} → X ≡ X′ → Y ≡ Y′ → Lin Γ X′ Y′ → Lin Γ X Y
  castLin refl refl t = t

  -- The tangent of a float scalar is the float type.
  tanS : ∀ s .(fl : True (isFloat s)) → TanO (S s) ≡ ⌈ scalar s ⌉
  tanS s fl = TanSig-float s (scalar s) fl

  cast₁ : ∀ s .(fl : True (isFloat s)) {Γ} →
          Lin Γ ⌈ scalar s ⌉ ⌈ scalar s ⌉ → Lin Γ (TanO (S s)) (TanO (S s))
  cast₁ s fl = castLin (tanS s fl) (tanS s fl)

  cast₂ : ∀ s .(fl : True (isFloat s)) {Γ} →
          Lin Γ (⌈ scalar s ⌉ ⊕ˡ ⌈ scalar s ⌉) ⌈ scalar s ⌉ →
          Lin Γ (TanO (S s × S s)) (TanO (S s))
  cast₂ s fl = castLin (cong₂ _⊕ˡ_ (tanS s fl) (tanS s fl)) (tanS s fl)

  -- The primal arguments: x and y of a pair, and the generators' values.
  x₂ y₂ : ∀ {s} → S s × S s ⇒ S s
  x₂ = π₁
  y₂ = π₂

  g≥ : ∀ s .{fl : True (isFloat s)} → S s × S s ⇒ S s
  g≥ s {fl} = gen (inj₂ (ge s {fl})) ∘ ⟨ π₁ , π₂ ⟩

  cast₃ : ∀ s .(fl : True (isFloat s)) {Γ} →
          Lin Γ (⌈ scalar s ⌉ ⊕ˡ (⌈ scalar s ⌉ ⊕ˡ ⌈ scalar s ⌉)) ⌈ scalar s ⌉ →
          Lin Γ (TanO (S s × (S s × S s))) (TanO (S s))
  cast₃ s fl =
    castLin (cong₂ _⊕ˡ_ (tanS s fl) (cong₂ _⊕ˡ_ (tanS s fl) (tanS s fl))) (tanS s fl)

  -- select's 0/1 mask of its condition
  maskᶜ : ∀ s .{fl : True (isFloat s)} → S s × (S s × S s) ⇒ S s
  maskᶜ s {fl} =
    gen (inj₂ (select s {fl})) ∘ ⟨ π₁ , ⟨ gen (inj₁ (const s 1)) ∘ ! , gen (inj₁ (const s 0)) ∘ ! ⟩ ⟩

  -- Multiplication: y·v + x·w at a float type, nothing at the others.
  mulD : ∀ s → Lin (S s × S s) (TanO (S s × S s)) (TanO (S s))
  mulD f32    = lgen (mulR f32) y₂ ∘ˡ π₁ˡ +ˡ lgen (mulL f32) x₂ ∘ˡ π₂ˡ
  mulD f64    = lgen (mulR f64) y₂ ∘ˡ π₁ˡ +ˡ lgen (mulL f64) x₂ ∘ˡ π₂ˡ
  mulD i1     = 0ˡ
  mulD i32    = 0ˡ
  mulD i64    = 0ˡ
  mulD index  = 0ˡ

Dᴸ : ∀ {A B} → Body A B → Lin A (TanO A) (TanO B)
Dᴸ (inj₁ (add s))     = π₁ˡ +ˡ π₂ˡ
Dᴸ (inj₁ (mul s))     = mulD s
Dᴸ (inj₁ (const s n)) = 0ˡ
Dᴸ (inj₂ (sub s {fl})) = cast₂ s fl (lgen (subl s {fl}) !)
Dᴸ (inj₂ (div s {fl})) = cast₂ s fl
  (lgen (subl s {fl}) ! ∘ˡ ⟨ lgen (divR s {fl}) y₂ ∘ˡ π₁ˡ
                   , lgen (mulL s) (gen (inj₂ (div s {fl})) ∘ ⟨ x₂ , y₂ ⟩)
                     ∘ˡ (lgen (divR s {fl}) y₂ ∘ˡ π₂ˡ) ⟩ˡ)
Dᴸ (inj₂ (max s {fl})) = cast₂ s fl
  (lgen (mulL s) (g≥ s {fl}) ∘ˡ π₁ˡ
   +ˡ lgen (subl s {fl}) ! ∘ˡ ⟨ π₂ˡ , lgen (mulL s) (g≥ s {fl}) ∘ˡ π₂ˡ ⟩ˡ)
Dᴸ (inj₂ (ge s))       = 0ˡ
Dᴸ (inj₂ (exp s {fl})) = cast₁ s fl (lgen (mulL s) (gen (inj₂ (exp s {fl}))))
Dᴸ (inj₂ (log s {fl})) = cast₁ s fl (lgen (divR s {fl}) id)
Dᴸ (inj₂ (sqrt s {fl})) = cast₁ s fl
  (lgen (divR s {fl}) (gen (inj₁ (add s)) ∘ ⟨ r , r ⟩))
  where r = gen (inj₂ (sqrt s {fl}))
Dᴸ (inj₂ (sin s {fl})) = cast₁ s fl (lgen (mulL s) (gen (inj₂ (cos s {fl}))))
Dᴸ (inj₂ (cos s {fl})) = cast₁ s fl
  (lgen (negl s {fl}) ! ∘ˡ lgen (mulL s) (gen (inj₂ (sin s {fl}))))
Dᴸ (inj₂ (tanh s {fl})) = cast₁ s fl
  (lgen (mulL s) (gen (inj₂ (sub s {fl})) ∘ ⟨ gen (inj₁ (const s 1)) ∘ ! , gen (inj₁ (mul s)) ∘ ⟨ t , t ⟩ ⟩))
  where t = gen (inj₂ (tanh s {fl}))
Dᴸ (inj₂ (log1p s {fl})) = cast₁ s fl
  (lgen (divR s {fl}) (gen (inj₁ (add s)) ∘ ⟨ gen (inj₁ (const s 1)) ∘ ! , id ⟩))
Dᴸ (inj₂ (expm1 s {fl})) = cast₁ s fl (lgen (mulL s) (gen (inj₂ (exp s {fl}))))
Dᴸ (inj₂ (absf s {fl})) = cast₁ s fl
  (lgen (mulL s) (gen (inj₂ (sub s {fl})) ∘ ⟨ gen (inj₁ (add s)) ∘ ⟨ g , g ⟩ , gen (inj₁ (const s 1)) ∘ ! ⟩))
  where g = gen (inj₂ (ge s {fl})) ∘ ⟨ id , gen (inj₁ (const s 0)) ∘ ! ⟩
Dᴸ (inj₂ (erf s {fl})) = cast₁ s fl
  (lgen (mulL s) (gen (inj₁ (mul s)) ∘ ⟨ c2spi , gen (inj₂ (exp s {fl})) ∘ gen (inj₂ (sub s {fl})) ∘ ⟨ gen (inj₁ (const s 0)) ∘ ! , gen (inj₁ (mul s)) ∘ ⟨ id , id ⟩ ⟩ ⟩))
  where
    one   = gen (inj₁ (const s 1)) ∘ !
    pi    = gen (inj₁ (mul s)) ∘ ⟨ gen (inj₁ (const s 4)) ∘ ! , gen (inj₂ (atan2 s {fl})) ∘ ⟨ one , one ⟩ ⟩
    c2spi = gen (inj₂ (div s {fl})) ∘ ⟨ gen (inj₁ (const s 2)) ∘ ! , gen (inj₂ (sqrt s {fl})) ∘ pi ⟩
Dᴸ (inj₂ (floor s)) = 0ˡ
Dᴸ (inj₂ (ceil s))  = 0ˡ
Dᴸ (inj₂ (powf s {fl})) = cast₂ s fl
  ( (lgen (divR s {fl}) x₂ ∘ˡ (lgen (mulL s) (gen (inj₁ (mul s)) ∘ ⟨ p , y₂ ⟩) ∘ˡ π₁ˡ))
    +ˡ (lgen (mulL s) (gen (inj₁ (mul s)) ∘ ⟨ p , gen (inj₂ (log s {fl})) ∘ x₂ ⟩) ∘ˡ π₂ˡ) )
  where p = gen (inj₂ (powf s {fl}))
Dᴸ (inj₂ (atan2 s {fl})) = cast₂ s fl
  (lgen (divR s {fl}) r2 ∘ˡ (lgen (subl s {fl}) ! ∘ˡ ⟨ lgen (mulL s) y₂ ∘ˡ π₁ˡ , lgen (mulL s) x₂ ∘ˡ π₂ˡ ⟩ˡ))
  where r2 = gen (inj₁ (add s)) ∘ ⟨ gen (inj₁ (mul s)) ∘ ⟨ y₂ , y₂ ⟩ , gen (inj₁ (mul s)) ∘ ⟨ x₂ , x₂ ⟩ ⟩
Dᴸ (inj₂ (xori s))     = 0ˡ
Dᴸ (inj₂ (shrui s))    = 0ˡ
Dᴸ (inj₂ (shli s))     = 0ˡ
Dᴸ (inj₂ (remui s))    = 0ˡ
Dᴸ (inj₂ (uitofp s t)) = 0ˡ
Dᴸ (inj₂ (select s {fl})) = cast₃ s fl
  (lgen (mulL s) (maskᶜ s {fl}) ∘ˡ (π₁ˡ ∘ˡ π₂ˡ)
   +ˡ lgen (subl s {fl}) ! ∘ˡ ⟨ π₂ˡ ∘ˡ π₂ˡ , lgen (mulL s) (maskᶜ s {fl}) ∘ˡ (π₂ˡ ∘ˡ π₂ˡ) ⟩ˡ)

-- The linear part of D⃗ f, by recursion on the syntax: the unique
-- cartesian extension of Dᴸ (AD.Lin.Tangent; the first component of D⃗ f
-- is f, AD.Body.Lin.Forward proves that this is what D⃗ computes).
import AD.Lin.Tangent {Body} ΛB as T
open T.Extend Dᴸ public using (tan)
