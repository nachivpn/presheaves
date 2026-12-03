{-# OPTIONS --safe --without-K #-}

module Algebra.Model (Atom : Set) where

open import Algebra.Lib
import Algebra.Category as AlgCat
import Algebra.Cartesian as AlgCart
import Algebra.ModeratelyCocartesian as AlgCocart

record StrongSTPCModel ℓ : Set (suc ℓ) where
  field
    𝒞             : LCategory ℓ
    𝒞-cartesian   : Cartesian 𝒞
    𝒞-cocartesian : Cocartesian 𝒞

  module 𝒞 = Category 𝒞
  open 𝒞 renaming (assoc to ∘-assoc ; sym-assoc to ∘-assoc˘ ; _≈_ to _≋_ ; _⇒_ to _∼>_) public
  open Equiv renaming (refl to ≋-refl ; sym to ≋-sym ; trans to ≋-trans) public

  field
    Vι : Atom → Obj

record STPCModel ℓ : Set (suc ℓ) where
  field
    𝒞             : LCategory ℓ
    𝒞-cartesian   : Cartesian 𝒞

  module 𝒞 = Category 𝒞
  open 𝒞 renaming (assoc to ∘-assoc ; sym-assoc to ∘-assoc˘ ; _≈_ to _≈'_ ; _⇒_ to _⇒'_) public
  open Equiv renaming (refl to ≈'-refl ; sym to ≈'-sym ; trans to ≈'-trans) public

  open Cartesian 𝒞-cartesian
    renaming (⊤ to 𝟙' ; _×_ to _×'_ ; unique to ×'-unique ; project₁ to red-×1' ; project₂ to red-×2')
    using (! ; !-unique ; ⟨_,_⟩ ; π₁ ; π₂ ; ⟨⟩-cong₂ ; ∘-distribʳ-⟨⟩) public

  field
    𝟘' : Obj
    ¡  : {X : Obj} → 𝟘' ⇒' X

    _+'_  : Obj → Obj → Obj
    i₁     : {X Y : Obj} → X ⇒' X +' Y
    i₂     : {X Y : Obj} → Y ⇒' X +' Y
    [_,_]  : {X Y Z : Obj} → X ⇒' Z → Y ⇒' Z → X +' Y ⇒' Z

    []-cong₂ : {X Y Z : Obj} {f f' : X ⇒' Z} {g g' : Y ⇒' Z }
      → f ≈' f' → g ≈' g' → [ f , g ] ≈' [ f' , g' ]

    -- moderate initial object
    exp-𝟘′    : id {𝟘'} ≈' ¡ {𝟘'}
    per-𝟘-𝟘′  : {Z : Obj} → ¡ ∘ ¡ ≈' ¡ {Z}
    per-𝟘-×1′ : {X Y : Obj} → π₁ ∘ ¡ {X ×' Y} ≈' ¡ {X}
    per-𝟘-×2′ : {X Y : Obj} → π₂ ∘ ¡ {X ×' Y} ≈' ¡ {Y}
    per-𝟘-+′ : {X Y Z : Obj}
      → {f : X ⇒' Z} {g : Y ⇒' Z}
      → [ f , g ] ∘ ¡ {X +' Y} ≈' ¡ {Z}

    -- moderate binary coproduct
    exp-+′   : {X Y : Obj}
      → id {X +' Y} ≈' [ i₁ , i₂ ]
    red-+1′ : {X Y Z : Obj} {f : X ⇒' Z} {g : Y ⇒' Z}
      → [ f , g ] ∘ i₁ ≈' f
    red-+2′ : {X Y Z : Obj} {f : X ⇒' Z} {g : Y ⇒' Z}
      → [ f , g ] ∘ i₂ ≈' g
    per-+-𝟘′  : {X Y Z : Obj}
      → {f : X ⇒' 𝟘'} {g : Y ⇒' 𝟘'}
      → ¡ {Z} ∘ [ f , g ] ≈' [ ¡ ∘ f , ¡ ∘ g ]
    per-+-×1′ : {X Y Z₁ Z₂ : Obj}
      → {f : X ⇒' Z₁ ×' Z₂} {g : Y ⇒' Z₁ ×' Z₂}
      → π₁ ∘ [ f , g ] ≈' [ π₁ ∘ f , π₁ ∘ g ]
    per-+-×2′ : {X Y Z₁ Z₂ : Obj}
      → {f : X ⇒' Z₁ ×' Z₂} {g : Y ⇒' Z₁ ×' Z₂}
      → π₂ ∘ [ f , g ] ≈' [ π₂ ∘ f , π₂ ∘ g ]
    per-+-+′  : {X Y Z₁ Z₂ Z' : Obj}
      → {f : X ⇒' Z₁ +' Z₂} {g : Y ⇒' Z₁ +' Z₂} {f' : Z₁ ⇒' Z'} {g' : Z₂ ⇒' Z'}
      → [ f' , g' ] ∘ [ f , g ] ≈' [ [ f' , g' ] ∘ f , [ f' , g' ] ∘ g ]


  field
      Vι : Atom → Obj

-- "Categorical Cover Model"
record MonadAlgebraModel ℓ : Set (suc ℓ) where

    field
      𝒞            : LCategory ℓ
      T            : Monad 𝒞
      cartesian    : Cartesian 𝒞
      cocartesian  : Cocartesian 𝒞

    open AlgCat T 

    field
      Vι : Atom → Algebra

module _ {ℓ} (ℳ : MonadAlgebraModel ℓ) where

    open MonadAlgebraModel ℳ
    open AlgCat T
    open AlgCart T cartesian
    open AlgCocart T cocartesian

    _∼ : STPCModel ℓ
    _∼ = record
      { 𝒞           = 𝒞̃
      ; 𝒞-cartesian = cartesian∼

      -- denotation of 𝟘
      ; 𝟘'          = ⊥̃
      ; ¡           = ¡̃

      -- denotation of +
      ; _+'_       = _+̃_
      ; i₁          = λ {X} {Y} → ĩ₁ {X} {Y}
      ; i₂          = λ {X} {Y} → ĩ₂ {X} {Y}
      ; [_,_]       = [_,_]∼
      ; []-cong₂    = λ {X} {Y} {Z} f≈f' g≈g'
        → []∼-cong₂ {X} {Y} {Z} f≈f' g≈g'

      -- equations of 𝟘
      ; exp-𝟘′      = η̃₀
      ; per-𝟘-𝟘′    = λ {Z} → π̃₀ᴱ {⊥̃} {Z} ¡̃ (¡̃-isHom {Z})
      ; per-𝟘-×1′   = λ {X} {Y}
        → π̃₀ᴱ {X ×̃ Y} {X} π̃₁ (π̃₁-isHom {X} {Y})
      ; per-𝟘-×2′   = λ {X} {Y}
        → π̃₀ᴱ {X ×̃ Y} {Y} π̃₂ (π̃₂-isHom {X} {Y})
      ; per-𝟘-+′   = λ {X} {Y} {Z} {f} {g}
        → π̃₀ᴱ {X +̃ Y} {Z} [ f , g ]∼ [ f , g ]∼-isHom

      -- equations of +
      ; exp-+′     = λ {X} {Y}
        → η̃₊ {X} {Y}
      ; red-+1′    = λ {X} {Y} {Z} {f} {g}
        → β₊₁ f g
      ; red-+2′    = λ {X} {Y} {Z} {f} {g}
        → β₊₂ f g
      ; per-+-𝟘′   = λ {X} {Y} {Z} {f} {g}
        → π̃₊ᴱ {⊥̃} {Z} ¡̃ (¡̃-isHom {Z}) f g
      ; per-+-×1′  = λ {X} {Y} {Z₁} {Z₂} {f} {g}
        → π̃₊ᴱ {Z₁ ×̃ Z₂} {Z₁} π̃₁ (π̃₁-isHom {Z₁} {Z₂}) f g
      ; per-+-×2′  = λ {X} {Y} {Z₁} {Z₂} {f} {g}
        → π̃₊ᴱ {Z₁ ×̃ Z₂} {Z₂} π̃₂ (π̃₂-isHom {Z₁} {Z₂}) f g
      ; per-+-+′  = λ {X} {Y} {Z₁} {Z₂} {Z'} {f} {g} {f'} {g'}
        → π̃₊ᴱ {Z₁ +̃ Z₂} {Z'} [ f' , g' ]∼ [ f' , g' ]∼-isHom f g

      -- valuation
      ; Vι          = Vι
      }
