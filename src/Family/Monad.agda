{-# OPTIONS --safe --without-K #-}

module Family.Monad (W : Set) where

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

open import Algebra.Lib

private
  variable
    w w' w'' v v' v''     : W
    𝒫 𝒫' 𝒬 𝒬' ℛ ℛ' ℛ'' : Psh

record KleisliTriple : Set₁ where
  field
    -- components
    T₀     : Psh → Psh
    iden   : 𝒫 →̇ T₀ 𝒫
    trans  : 𝒫 →̇ T₀ 𝒬 → T₀ 𝒫 →̇ T₀ 𝒬 -- "kleisli extension"

    -- setoid condition
    trans-pres-≈ : {f f' : 𝒫 →̇ T₀ 𝒬} → f ≈̇ f' → trans f ≈̇ trans f'

    -- "kleisli laws"
    trans-assoc      : (f : 𝒬 →̇ T₀ ℛ) (g : 𝒫 →̇ T₀ 𝒬) → trans (trans f ∘' g) ≈̇ trans f ∘' trans g
    trans-unit-right : trans {𝒫} iden ≈̇ id'
    trans-unit-left  : (f : 𝒫 →̇ T₀ 𝒬) → trans f ∘' iden ≈̇ f

  T₁ : 𝒫 →̇ 𝒬 → T₀ 𝒫 →̇ T₀ 𝒬
  T₁ f = trans (iden ∘' f)

  point : 𝒫 →̇ T₀ 𝒫
  point = iden

  point[_] : ∀ 𝒫 → 𝒫 →̇ T₀ 𝒫
  point[ 𝒫 ] = point

  join : T₀ (T₀ 𝒫) →̇ T₀ 𝒫
  join = trans id'

  join[_] : ∀ 𝒫 → T₀ (T₀ 𝒫) →̇ T₀ 𝒫
  join[ 𝒫 ] = join

module KleisliTripleProperties (CS : KleisliTriple) where

  open KleisliTriple CS public

  T₁-pres-≈ : {f f' : 𝒫 →̇ 𝒬} → f ≈̇ f' → T₁ f ≈̇ T₁ f'
  T₁-pres-≈ f≈f' = trans-pres-≈ (∘'-pres-≈̇-right iden f≈f')

  T₁-pres-id : T₁ (id' {𝒫}) ≈̇ id'
  T₁-pres-id {𝒫} = ≈̇-trans (trans-pres-≈ (∘'-unit-right 𝒫 iden)) trans-unit-right

  T₁-pres-∘' : (f : 𝒫 →̇ 𝒬) (g : 𝒬 →̇ ℛ) → T₁ (g ∘' f) ≈̇ T₁ g ∘' T₁ f
  T₁-pres-∘' f g = let open EqReasoning (→̇-setoid _ _) in begin
    T₁ (g ∘' f)
      ≡⟨⟩
    trans (iden ∘' g ∘' f)
      ≈˘⟨ trans-pres-≈ (∘'-assoc iden g f) ⟩
    trans ((iden ∘' g) ∘' f)
      ≈˘⟨ trans-pres-≈ (∘'-pres-≈̇-left (trans-unit-left (iden ∘' g)) f) ⟩
    trans ((trans (iden ∘' g) ∘' iden) ∘' f)
      ≈⟨ trans-pres-≈ (∘'-assoc (trans (iden ∘' g)) iden f) ⟩
    trans (trans (iden ∘' g) ∘' iden ∘' f)
      ≈⟨ trans-assoc (iden ∘' g) (iden ∘' f) ⟩
    trans (iden ∘' g) ∘' trans (iden ∘' f)
      ≡⟨⟩
    T₁ g ∘' T₁ f
      ∎

  trans-natʳ : (f : 𝒬 →̇ 𝒬') (g : 𝒫 →̇ T₀ 𝒬) → T₁ f ∘' trans g ≈̇ trans (T₁ f ∘' g)
  trans-natʳ f g = ≈̇-sym (trans-assoc (iden ∘' f) g)

  trans-natˡ : (f : 𝒫' →̇ 𝒫) (g : 𝒫 →̇ T₀ 𝒬) → trans g ∘' T₁ f ≈̇ trans (g ∘' f)
  trans-natˡ f g = let open EqReasoning (→̇-setoid _ _) in begin
    trans g ∘' T₁ f
      ≡⟨⟩
    trans g ∘' trans (iden ∘' f)
      ≈˘⟨ trans-assoc g (iden ∘' f) ⟩
    trans (trans g ∘' iden ∘' f)
      ≈˘⟨ trans-pres-≈ (∘'-assoc (trans g) iden f) ⟩
    trans ((trans g ∘' iden) ∘' f)
      ≈⟨ trans-pres-≈ (∘'-pres-≈̇-left (trans-unit-left g) f) ⟩
    trans (g ∘' f)
      ∎

  point-natural : (f : 𝒫 →̇ 𝒬) → point[ 𝒬 ] ∘' f ≈̇ T₁ f ∘' point[ 𝒫 ]
  point-natural {𝒫} {𝒬} f = let open EqReasoning (→̇-setoid _ _) in begin
    point ∘' f
     ≈˘⟨ trans-unit-left (point ∘' f) ⟩
    trans (point ∘' f) ∘' point
       ≡⟨⟩
    T₁ f ∘' point
      ∎

  join-natural : (f : 𝒫 →̇ 𝒬) → join[ 𝒬 ] ∘' T₁ (T₁ f) ≈̇ T₁ f ∘' join[ 𝒫 ]
  join-natural {𝒫} {𝒬} f = let open EqReasoning (→̇-setoid _ _) in begin
    join[ 𝒬 ] ∘' (T₁ (T₁ f))
      ≡⟨⟩
    trans id' ∘' (T₁ (T₁ f))
      ≈⟨ trans-natˡ (T₁ f) id' ⟩
    trans (id' ∘' T₁ f)
      ≈⟨ trans-pres-≈ (∘'-unit-left (T₀ 𝒬) (T₁ f)) ⟩
    trans (T₁ f)
      ≈˘⟨ trans-pres-≈ (∘'-unit-right (T₀ 𝒫) (T₁ f)) ⟩
    trans (T₁ f ∘' id')
      ≈˘⟨ trans-natʳ f id' ⟩
    T₁ f ∘' trans id'
      ≡⟨⟩
    T₁ f ∘' join[ 𝒫 ]
      ∎

  join-assoc : join[ 𝒫 ] ∘' T₁ join[ 𝒫 ] ≈̇ join[ 𝒫 ] ∘' join[ T₀ 𝒫 ]
  join-assoc {𝒫} = let open EqReasoning (→̇-setoid _ _) in begin
    join[ 𝒫 ] ∘' T₁ join[ 𝒫 ]
      ≡⟨⟩
    trans id' ∘' T₁ (trans id')
      ≈⟨ trans-natˡ (trans id') id' ⟩
    trans (id' ∘' trans id')
      ≈⟨ trans-pres-≈ (∘'-unit-left (T₀ 𝒫) (trans id')) ⟩
    trans (trans id')
      ≈˘⟨ trans-pres-≈ (∘'-unit-right (T₀ (T₀ 𝒫)) (trans id')) ⟩
    trans (trans id' ∘' id')
      ≈⟨ trans-assoc id' id' ⟩
    trans id' ∘' trans id'
      ≡⟨⟩
    join[ 𝒫 ] ∘' join[ T₀ 𝒫 ]
      ∎

  join-unit-left : join[ 𝒫 ] ∘' point[ T₀ 𝒫 ] ≈̇ id'[ T₀ 𝒫 ]
  join-unit-left {𝒫} = trans-unit-left id'

  join-unit-right : join[ 𝒫 ] ∘' T₁ point[ 𝒫 ] ≈̇ id'[ T₀ 𝒫 ]
  join-unit-right {𝒫} = let open EqReasoning (→̇-setoid _ _) in begin
    join ∘' T₁ point
      ≡⟨⟩
    trans id' ∘' trans (iden ∘' iden)
      ≈˘⟨ ∘'-pres-≈̇-left (trans-pres-≈ trans-unit-right) (trans (iden ∘' iden)) ⟩
    trans (trans iden) ∘' trans (iden ∘' iden)
      ≈˘⟨ trans-assoc (trans iden) (iden ∘' iden) ⟩
    trans (trans (trans iden) ∘' iden ∘' iden)
      ≈˘⟨ trans-pres-≈ (∘'-assoc (trans (trans iden)) iden iden) ⟩
    trans ((trans (trans iden) ∘' iden) ∘' iden)
      ≈⟨ trans-pres-≈ (∘'-pres-≈̇-left (trans-unit-left (trans iden)) iden) ⟩
    trans (trans iden ∘' iden)
      ≈⟨ trans-pres-≈ (trans-unit-left iden) ⟩
    trans iden
      ≈⟨ trans-unit-right ⟩
    id'[ T₀ 𝒫 ]
      ∎

  T : Monad 𝒲̂
  T = record
     { F = record
            { F₀           = T₀
            ; F₁           = T₁
            ; identity     = T₁-pres-id
            ; homomorphism = T₁-pres-∘' _ _
            ; F-resp-≈     = T₁-pres-≈
            }
     ; η = record
       { η           = point[_]
       ; commute     = point-natural
       ; sym-commute = λ f → ≈̇-sym (point-natural f)
       }
     ; μ = record
       { η           = join[_]
       ; commute     = join-natural
       ; sym-commute = λ f → ≈̇-sym (join-natural f)
       }
     ; assoc     = join-assoc
     ; sym-assoc = ≈̇-sym join-assoc
     ; identityˡ = join-unit-right
     ; identityʳ = join-unit-left
     }
