{-# OPTIONS --safe --without-K #-}

open import Frame.IFrame

module Family.Cocartesian (W : Set) where

open import Family.Base W

open import Function using (id)

open import Relation.Binary.PropositionalEquality
  using (_≡_; subst; cong; cong₂)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)

open import Data.Empty using (⊥; ⊥-elim)
--open import Data.Unit.Properties using () renaming (⊤-irrelevant to ⊤-eta)

open import Data.Sum using (_⊎_ ; inj₁ ; inj₂ ; [_,_])

open import Data.Product using (∃; _×_; _,_; -,_) renaming (proj₁ to fst; proj₂ to snd)
open import Data.Product using () renaming (∃ to Σ)

open import Relation.Binary using (Reflexive; Symmetric; Transitive; IsEquivalence; Setoid)
open import Relation.Binary.PropositionalEquality.Properties using () renaming (isEquivalence to ≡-equiv)
import Relation.Binary.Reasoning.Setoid as EqReasoning

open import Algebra.Lib

private
  variable
    w v              : W
    𝒫 𝒫' 𝒬 𝒬' ℛ ℛ' : Psh
    s s' t t' u u'   : 𝒫 →̇ 𝒬

⊥' : Psh
⊥' = record
  { Fam     = λ _ → ⊥
  ; _≋_     = _≡_
  ; ≋-equiv = λ _ → ≡-equiv
  }

abort' : ⊥' →̇ ℛ
abort' = record
  { fun    = ⊥-elim
  ; pres-≋ = λ {w} {}
  }

opaque
  abort'-eta : (f : ⊥' →̇ ℛ) → f ≈̇ abort'
  abort'-eta f = proof-≈̇ (λ p → ⊥-elim p)

module _ (𝒫 𝒬 : Psh) where
  open Psh 𝒫 using () renaming (Fam to P)
  open Psh 𝒬 using () renaming (Fam to Q)

  ⊎-Fam : W → Set
  ⊎-Fam w = P w ⊎ Q w

  data _⊎-≋_ : {w : W} (x y : ⊎-Fam w) → Set where
    inj₁ : {x y : P w} → x ≋[ 𝒫 ] y → inj₁ x ⊎-≋ inj₁ y
    inj₂ : {x y : Q w} → x ≋[ 𝒬 ] y → inj₂ x ⊎-≋ inj₂ y

  ⊎-≋-refl : {x : ⊎-Fam w} → x ⊎-≋ x
  ⊎-≋-refl {x = inj₁ x} = inj₁ ≋[ 𝒫 ]-refl
  ⊎-≋-refl {x = inj₂ y} = inj₂ ≋[ 𝒬 ]-refl

  ⊎-≋-sym : {w : W} {x y : ⊎-Fam w} → x ⊎-≋ y → y ⊎-≋ x
  ⊎-≋-sym (inj₁ p) = inj₁ (≋[ 𝒫 ]-sym p)
  ⊎-≋-sym (inj₂ q) = inj₂ (≋[ 𝒬 ]-sym q)

  ⊎-≋-trans : {w : W} {x y z : ⊎-Fam w} → x ⊎-≋ y → y ⊎-≋ z → x ⊎-≋ z
  ⊎-≋-trans (inj₁ p) (inj₁ p') = inj₁ (≋[ 𝒫 ]-trans p p')
  ⊎-≋-trans (inj₂ q) (inj₂ q') = inj₂ (≋[ 𝒬 ]-trans q q')

  private
    ⊎-≋-equiv : ∀ (w : W) → IsEquivalence (_⊎-≋_ {w})
    ⊎-≋-equiv _w = record
      { refl  = ⊎-≋-refl
      ; sym   = ⊎-≋-sym
      ; trans = ⊎-≋-trans
      }

  _⊎'_ : Psh
  _⊎'_ = record
    { Fam     = ⊎-Fam
    ; _≋_     = _⊎-≋_
    ; ≋-equiv = ⊎-≋-equiv
    }

inj₁' : 𝒫 →̇ (𝒫 ⊎' 𝒬)
inj₁' = record
  { fun    = inj₁
  ; pres-≋ = inj₁
  }

inj₂' : 𝒬 →̇ 𝒫 ⊎' 𝒬
inj₂' = record
  { fun    = inj₂
  ; pres-≋ = inj₂
  }

[_,_]' : 𝒫 →̇ ℛ → 𝒬 →̇ ℛ → 𝒫 ⊎' 𝒬 →̇ ℛ
[ f , g ]' = record
  { fun    = [ f .apply , g .apply ]
  ; pres-≋ = λ
    { (inj₁ x) → f .apply-≋ x
    ; (inj₂ x) → g .apply-≋ x
    }
  }


module _ {𝒫 𝒬 ℛ : Psh} {f : 𝒫 →̇ ℛ} {g : 𝒬 →̇ ℛ} where
  opaque
    ⊎'-beta-left : [ f , g ]' ∘' inj₁' ≈̇ f
    ⊎'-beta-left = proof-≈̇ λ { _ → ≋[ ℛ ]-refl }

    ⊎'-beta-right : [ f , g ]' ∘' inj₂' ≈̇ g
    ⊎'-beta-right = proof-≈̇ λ { _ → ≋[ ℛ ]-refl }

    ⊎'-eta : {h : 𝒫 ⊎' 𝒬 →̇ ℛ}
      → h ∘' inj₁' ≈̇ f
      → h ∘' inj₂' ≈̇ g
      → [ f , g ]' ≈̇ h
    ⊎'-eta p q = proof-≈̇ (λ
      { (inj₁ x) → ≋[ ℛ ]-sym (apply-≈̇ p x)
      ; (inj₂ y) → ≋[ ℛ ]-sym (apply-≈̇ q y) })

𝒲̂-cocartesian : Cocartesian 𝒲̂
𝒲̂-cocartesian = record
  { initial    = record
    { ⊥            = ⊥'
    ; ⊥-is-initial = record
      { ¡        = abort'
      ; ¡-unique = λ f → ≈̇-sym (abort'-eta f)
      }
    }
  ; coproducts = record
    { coproduct = λ {A} {B} → record
      { A+B     = A ⊎' B
      ; i₁      = inj₁'
      ; i₂      = inj₂'
      ; [_,_]   = [_,_]'
      ; inject₁ = ⊎'-beta-left
      ; inject₂ = ⊎'-beta-right
      ; unique  = ⊎'-eta
      }
    }
  }
