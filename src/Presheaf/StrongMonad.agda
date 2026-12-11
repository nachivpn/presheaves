{-# OPTIONS --safe --without-K #-}

open import Frame.IFrame

open import Relation.Binary.PropositionalEquality
  using (_≡_; subst; cong; cong₂)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)

module Presheaf.StrongMonad
  {W    : Set}
  {_⊑_  : (w w' : W) → Set}
  (IF   : IFrame W _⊑_)
  where

open IFrame IF
open import Presheaf.Base IF
open import Presheaf.CartesianClosure IF

open import Level using (0ℓ)
open import Relation.Binary using (Reflexive; Symmetric; Transitive; IsEquivalence; Setoid)
open import Relation.Binary.PropositionalEquality.Properties using () renaming (isEquivalence to ≡-equiv)
import Relation.Binary.Reasoning.Setoid as EqReasoning

private
  variable
    w w' w'' v v' v''     : W
    𝒫 𝒫' 𝒬 𝒬' ℛ ℛ' ℛ'' 𝒢 : Psh

-- The formulation below is from "What Makes a Strong Monad?" by
-- McDermott and Uustalu (Definition 4.1)
record StrongMonadTriple : Set₁ where
  field
    -- components
    T₀    : Psh → Psh
    point : 𝒫 →̇ T₀ 𝒫
    sbind : 𝒢 ×' 𝒫 →̇ T₀ 𝒬 → 𝒢 ×' T₀ 𝒫 →̇ T₀ 𝒬 

    -- setoid condition
    sbind-pres-≈ : {f f' : 𝒢 ×' 𝒫 →̇ T₀ 𝒬} → f ≈̇ f' → sbind f ≈̇ sbind f'

    -- strong monad laws
    sbind-assoc  : (f : 𝒢 ×' 𝒫 →̇ T₀ 𝒬) (g : 𝒢 ×' 𝒬 →̇ T₀ ℛ)
      → sbind g ∘' ⟨ π₁' , sbind f ⟩' ≈̇ sbind (sbind g ∘' ⟨ π₁' , f ⟩')  
    sbind-unit-left : (f : 𝒢 ×' 𝒫 →̇ T₀ 𝒬) 
      → sbind f ∘' (id' ×'-map point) ≈̇ f  
    sbind-unit-right  :  
        sbind {𝒢} {𝒫} (point ∘' π₂') ≈̇ π₂'

  bind : 𝒢 →̇ T₀ 𝒫 → 𝒢 ×' 𝒫 →̇ T₀ 𝒬 → 𝒢 →̇ T₀ 𝒬
  bind f g = sbind g ∘' ⟨ id' , f ⟩'

  T₁ : 𝒫 →̇ 𝒬 → T₀ 𝒫 →̇ T₀ 𝒬
  T₁ f = bind id' (point ∘' f ∘' π₂')

  point[_] : ∀ 𝒫 → 𝒫 →̇ T₀ 𝒫
  point[ 𝒫 ] = point
  
  join : T₀ (T₀ 𝒫) →̇ T₀ 𝒫
  join = bind id' π₂'

  join[_] : ∀ 𝒫 → T₀ (T₀ 𝒫) →̇ T₀ 𝒫
  join[ 𝒫 ] = join
  
