{-# OPTIONS --safe --without-K #-}

module Family.InteractionSystem (W : Set) where

open import Family.Base W
open import Family.CartesianClosure W

open import PUtil

open import Relation.Binary.PropositionalEquality
  using (_≡_)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans ; subst to ≡-subst ; cong to ≡-cong)
open import Relation.Binary.PropositionalEquality.Properties
  using () renaming (isEquivalence to ≡-equiv)

import Relation.Binary.Reasoning.Setoid as EqReasoning

open import Data.Product using (∃; Σ; _×_; _,_; -,_) renaming (proj₁ to fst; proj₂ to snd)

open import Function using (_∘_)

private
  variable
    w w' w'' v v' v''     : W
    𝒫 𝒫' 𝒬 𝒬' ℛ ℛ' ℛ'' : Psh

-- Interaction Structure
record IntStr : Set₁ where
  field
    ℙ  : W → Set
    ℝ  : {w : W} → ℙ w → Set
    𝕟  : {w : W} (p : ℙ w) → ℝ p → W  

module FreeMonad (ℐ : IntStr) where

  open IntStr ℐ

  data T-Fam (𝒫 : Psh) : W → Set where
    return : 𝒫 ₀ w → T-Fam 𝒫 w
    branch : (p : ℙ w) → ((r : ℝ p) → T-Fam 𝒫 (𝕟 p r)) → T-Fam 𝒫 w

  data _T-≋_ {𝒫 : Psh} {w : W} : (x y : T-Fam 𝒫 w) → Set where
    return : {x y : 𝒫 ₀ w} → x ≋[ 𝒫 ] y → return x T-≋ return y
    branch : (p : ℙ w) {f f' : (r : ℝ p) → T-Fam 𝒫 (𝕟 p r)}
           → ((r : ℝ p) → f r T-≋ f' r)
           → branch p f T-≋ branch p f'

  T-≋[]-syn : (𝒫 : Psh) → (x y : T-Fam 𝒫 w) → Set
  T-≋[]-syn {w = w} 𝒫 = _T-≋_ {𝒫} {w}

  syntax T-≋[]-syn 𝒫 x y = x T-≋[ 𝒫 ] y

  module _ {𝒫 : Psh}  where
    T-≋-refl : {w : W} (x : T-Fam 𝒫 w) → x T-≋ x
    T-≋-refl (return x)   = return ≋[ 𝒫 ]-refl
    T-≋-refl (branch p f) = branch p (T-≋-refl ∘ f)

    T-≋-sym : {w : W} {x y : T-Fam 𝒫 w}
      → x T-≋ y → y T-≋ x
    T-≋-sym (return x)      = return (≋[ 𝒫 ]-sym x)
    T-≋-sym (branch p f≋f') = branch p (T-≋-sym ∘ f≋f')

    T-≋-trans : {w : W} {x y z : T-Fam 𝒫 w}
      → x T-≋ y → y T-≋ z → x T-≋ z
    T-≋-trans (return x) (return x') = return (≋[ 𝒫 ]-trans x x')
    T-≋-trans (branch p f≋f') (branch .p f≋f'') = branch p λ r → T-≋-trans (f≋f' r) (f≋f'' r)
    
  T₀ : Psh → Psh
  T₀ 𝒫 = record
    { Fam     = T-Fam 𝒫
    ; _≋_     = λ x y → x T-≋[ 𝒫 ] y
    ; ≋-equiv = λ w → record
      { refl  = T-≋-refl _
      ; sym   = T-≋-sym
      ; trans = T-≋-trans
      }
    }

  iden : 𝒫 →̇ T₀ 𝒫
  iden = record
    { fun    = return
    ; pres-≋ = return
    }

  trans-fun : ({w : W} → 𝒫 ₀ w → T-Fam 𝒬 w) → T-Fam 𝒫 w → T-Fam 𝒬 w
  trans-fun f (return x)   = f x
  trans-fun f (branch x h) = branch x (trans-fun f ∘ h)

  trans-fun-pres-≋ : {f : {w : W} → 𝒫 ₀ w → T-Fam 𝒬 w}
    → Pres-≋ 𝒫 (T₀ 𝒬) f
    → Pres-≋ (T₀ 𝒫) (T₀ 𝒬) (trans-fun f)
  trans-fun-pres-≋ f-pres-≋ (return x≋y) = f-pres-≋ x≋y
  trans-fun-pres-≋ f-pres-≋ (branch p h) = branch p (trans-fun-pres-≋ f-pres-≋ ∘ h)
  
  trans : 𝒫 →̇ T₀ 𝒬 → T₀ 𝒫 →̇ T₀ 𝒬
  trans f = record
    { fun    = trans-fun (f .apply)
    ; pres-≋ = trans-fun-pres-≋ (f .apply-≋)
    }

  trans-pres-≈ : {f f' : 𝒫 →̇ T₀ 𝒬} → f ≈̇ f' → trans f ≈̇ trans f'
  trans-pres-≈ {𝒫} {𝒬} {f = f} {f'} f≈f' = proof-≈̇ trans-pres-≈'
    where
    trans-pres-≈' : {w : W} (m : T-Fam 𝒫 w)
      → trans-fun (f .apply) m T-≋[ 𝒬 ] trans-fun (f' .apply) m
    trans-pres-≈' (return x)   = apply-≈̇ f≈f' x
    trans-pres-≈' (branch p h) = branch p (trans-pres-≈' ∘ h)

  trans-assoc : {𝒫 𝒬 ℛ : Psh} (f : 𝒬 →̇ T₀ ℛ) (g : 𝒫 →̇ T₀ 𝒬)
    → trans (trans f ∘' g) ≈̇ trans f ∘' trans g
  trans-assoc {𝒫} {𝒬} {ℛ} f g = proof-≈̇ trans-assoc'
    where
    trans-assoc' : {w : W} (m : T-Fam 𝒫 w)
      → trans (trans f ∘' g) .apply m T-≋[ ℛ ] (trans f ∘' trans g) .apply m
    trans-assoc' (return x)   = T-≋-refl _
    trans-assoc' (branch p h) = branch p (trans-assoc' ∘ h)

  trans-unit-right : trans {𝒫} iden ≈̇ id'
  trans-unit-right = proof-≈̇ trans-unit-right'
    where
    trans-unit-right' : {w : W} (m : T₀ 𝒫 ₀ w)
      → (trans iden) .apply m T-≋[ 𝒫 ] m
    trans-unit-right' (return x)   = T-≋-refl _
    trans-unit-right' (branch p h) = branch p (trans-unit-right' ∘ h)

  trans-unit-left : (f : 𝒫 →̇ T₀ 𝒬) → trans f ∘' iden ≈̇ f
  trans-unit-left f = proof-≈̇ (λ p → T-≋-refl (f .apply p))

  open import Family.Monad W
  
  kleisliTriple : KleisliTriple
  kleisliTriple = record
    { T₀               = T₀
    ; iden             = iden
    ; trans            = trans
    ; trans-pres-≈     = trans-pres-≈
    ; trans-assoc      = trans-assoc
    ; trans-unit-right = trans-unit-right
    ; trans-unit-left  = trans-unit-left
    }
