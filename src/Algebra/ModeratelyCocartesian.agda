{-# OPTIONS --safe --without-K #-}

open import Algebra.Lib

module Algebra.ModeratelyCocartesian {ℓ} {𝒞 : LCategory ℓ} (T : Monad 𝒞) (cocartesian : Cocartesian 𝒞)  where

open import Algebra.Category T

open 𝒞
open import Categories.Category.BinaryCoproducts public
open import Categories.Object.Initial public

open Cocartesian cocartesian public

-- define +̃
module _ (X Y : Algebra) where
  private
    module X = Algebra X ; ∣X∣ = X.A
    module Y = Algebra Y ; ∣Y∣ = Y.A

  _+̃_ : Algebra
  _+̃_ = 𝒥.₀ (∣X∣ + ∣Y∣)

⊥̃ : Algebra
⊥̃ = 𝒥.₀ ⊥

module _ {X : Algebra} where
  private
    module X = Algebra X ; ∣X∣ = X.A

  ¡̃ : (⊥̃ ⇒̃ X)
  ¡̃ = plain (X.action ∘ T₁ ¡)

  ¡̃-isHom : isHom {⊥̃} {X} ¡̃
  ¡̃-isHom = let open 𝒞.HomReasoning in begin
    (X.action ∘ T₁ ¡) ∘ join ⊥
      ≈⟨ assoc ⟩
    X.action ∘ T₁ ¡ ∘ join ⊥
      ≈⟨ ∘-resp-≈ʳ (join-nat˘ ¡) ⟩
    X.action ∘ join ∣X∣ ∘ T₁ (T₁ ¡)
      ≈⟨ sym-assoc ⟩
    (X.action ∘ join ∣X∣) ∘ T₁ (T₁ ¡)
      ≈˘⟨ ∘-resp-≈ˡ X.commute ⟩
    (X.action ∘ T₁ X.action) ∘ T₁ (T₁ ¡)
      ≈⟨ assoc ⟩
    X.action ∘ (T₁ X.action ∘ T₁ (T₁ ¡))
      ≈˘⟨ ∘-resp-≈ʳ (T₁-pres-∘) ⟩
    X.action ∘ T₁ (X.action ∘ T₁ ¡)
      ∎

-- (weak) eta rule for the empty type
η̃₀ : id∼ {⊥̃} ≈̃ ¡̃ {⊥̃}
η̃₀ = let open 𝒞.HomReasoning in begin
  𝒞.id {T₀ ⊥}
    -- unit law of monad (join ∘ T point ≈ id)
    ≈˘⟨ T.identityˡ ⟩
  join ⊥ ∘ T₁ (point ⊥)
    -- uniqueness of underlying initial obj.
    ≈˘⟨ ∘-resp-≈ʳ (T₁-resp-≈ (¡-unique (point ⊥))) ⟩
  join ⊥ ∘ T₁ ¡
    ∎

module _ {X Y : Algebra} where
  private
    module X = Algebra X
    module Y = Algebra Y
    ∣X∣ = X.A ; ∣Y∣ = Y.A

  ĩ₁ : X ⇒̃ X +̃ Y
  ĩ₁ = plain (point (∣X∣ + ∣Y∣) ∘ i₁)

  ĩ₂ : Y ⇒̃ X +̃ Y
  ĩ₂ = plain (point (∣X∣ + ∣Y∣) ∘ i₂)

  module _ {Z : Algebra} where
    private
      module Z = Algebra Z ; ∣Z∣ = Z.A

    [_,_]∼ : X ⇒̃ Z → Y ⇒̃ Z → X +̃ Y ⇒̃ Z
    [ f , g ]∼ = plain (Z.action ∘ T₁ [ f .arr , g .arr ])

    []∼-cong₂ : {f f' : X ⇒̃ Z} {g g' : Y ⇒̃ Z}
      → f ≈̃ f' → g ≈̃ g'
      → [ f , g ]∼ ≈̃ [ f' , g' ]∼
    []∼-cong₂ f≈f' g≈g' = ∘-resp-≈ʳ (T₁-resp-≈ ([]-cong₂ f≈f' g≈g'))


    module _ (f : X ⇒̃ Z) (g : Y ⇒̃ Z) where

      private
        ∣f∣ = f .arr ; ∣g∣ = g .arr

      β₊₁ : [ f , g ]∼ ∘̃ ĩ₁ ≈̃ f
      β₊₁ = let open 𝒞.HomReasoning in begin
        (Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ]) ∘ point (∣X∣ + ∣Y∣) ∘ i₁
          ≈⟨ assoc ⟩
        Z.action ∘ (T₁ [ ∣f∣ , ∣g∣ ] ∘ point (∣X∣ + ∣Y∣) ∘ i₁)
          ≈⟨ ∘-resp-≈ʳ sym-assoc ⟩
        Z.action ∘ (T₁ [ ∣f∣ , ∣g∣ ] ∘ point (∣X∣ + ∣Y∣)) ∘ i₁
          -- naturality of point
          ≈⟨ ∘-resp-≈ʳ (∘-resp-≈ˡ (point-nat˘ _) ) ⟩
        Z.action ∘ (point ∣Z∣ ∘ [ ∣f∣ , ∣g∣ ]) ∘ i₁
          ≈⟨ ∘-resp-≈ʳ assoc ⟩
        Z.action ∘ point ∣Z∣ ∘ [ ∣f∣ , ∣g∣ ] ∘ i₁
          ≈⟨ sym-assoc ⟩
        (Z.action ∘ point ∣Z∣) ∘ ([ ∣f∣ , ∣g∣ ] ∘ i₁)
          -- the step for reduction
          ≈⟨ ∘-resp-≈ Z.identity inject₁ ⟩
        id ∘ ∣f∣
          ≈⟨ identityˡ ⟩
        ∣f∣
          ∎

      β₊₂ : [ f , g ]∼ ∘̃ ĩ₂ ≈̃ g
      β₊₂ = let open 𝒞.HomReasoning in begin
        (Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ]) ∘ point (∣X∣ + ∣Y∣) ∘ i₂
          ≈⟨ assoc ⟩
        Z.action ∘ (T₁ [ ∣f∣ , ∣g∣ ] ∘ point (∣X∣ + ∣Y∣) ∘ i₂)
          ≈⟨ ∘-resp-≈ʳ sym-assoc ⟩
        Z.action ∘ (T₁ [ ∣f∣ , ∣g∣ ] ∘ point (∣X∣ + ∣Y∣)) ∘ i₂
          -- naturality of point
          ≈⟨ ∘-resp-≈ʳ (∘-resp-≈ˡ (point-nat˘ _) ) ⟩
        Z.action ∘ (point ∣Z∣ ∘ [ ∣f∣ , ∣g∣ ]) ∘ i₂
          ≈⟨ ∘-resp-≈ʳ assoc ⟩
        Z.action ∘ point ∣Z∣ ∘ [ ∣f∣ , ∣g∣ ] ∘ i₂
          ≈⟨ sym-assoc ⟩
        (Z.action ∘ point ∣Z∣) ∘ ([ ∣f∣ , ∣g∣ ] ∘ i₂)
          -- the step for reduction
          ≈⟨ ∘-resp-≈ Z.identity inject₂ ⟩
        id ∘ ∣g∣
          ≈⟨ identityˡ ⟩
        ∣g∣
          ∎

      [_,_]∼-isHom : isHom [ f , g ]∼
      [_,_]∼-isHom = let open 𝒞.HomReasoning in begin
        (Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ]) ∘ join (∣X∣ + ∣Y∣)
          ≈⟨ assoc ⟩
        Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ] ∘ join (∣X∣ + ∣Y∣)
          ≈⟨ ∘-resp-≈ʳ (join-nat˘ [ ∣f∣ , ∣g∣ ]) ⟩
        Z.action ∘ join ∣Z∣ ∘ T₁ (T₁ [ ∣f∣ , ∣g∣ ])
          ≈⟨ sym-assoc ⟩
        (Z.action ∘ join ∣Z∣) ∘ T₁ (T₁ [ ∣f∣ , ∣g∣ ])
          ≈˘⟨ ∘-resp-≈ˡ Z.commute ⟩
        (Z.action ∘ T₁ Z.action) ∘ T₁ (T₁ [ ∣f∣ , ∣g∣ ])
          ≈⟨ assoc ⟩
        Z.action ∘ T₁ Z.action ∘ T₁ (T₁ [ ∣f∣ , ∣g∣ ])
          ≈⟨ ≈.sym (∘-resp-≈ ≈.refl T₁-pres-∘) ⟩
        Z.action ∘ T₁ (Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ])
          ∎

  -- (weak) eta rule for sum types
  η̃₊ : id∼ {X +̃ Y} ≈̃ [ ĩ₁ , ĩ₂ ]∼
  η̃₊ = let open 𝒞.HomReasoning in begin
    𝒞.id {T₀ (∣X∣ + ∣Y∣)}
      -- unit law of the monad (join ∘ T point ≈ id)
      -- obs. identical to η̃₀
      ≈˘⟨ T.identityˡ ⟩
    join _ ∘ T₁ (point (∣X∣ + ∣Y∣))
      -- uniqueness of underlying coproduct
      ≈˘⟨ ∘-resp-≈ʳ (T₁-resp-≈ (+-unique Equiv.refl Equiv.refl)) ⟩
    join _ ∘ T₁ [ point _ ∘ i₁ , point _ ∘ i₂ ]
      ∎


-- permutation conversions
module _ {Z Z' : Algebra} (h : Z ⇒̃ Z') (∣h∣-hom : isHom h) where

  private
    module Z = Algebra Z
    module Z' = Algebra Z'
    ∣Z∣ = Z.A ; ∣Z'∣ = Z'.A
    ∣h∣ = h .arr

  -- permutation conversions for the empty type
  π̃₀ᴱ : h ∘̃ ¡̃ {Z} ≈̃ ¡̃ {Z'}
  π̃₀ᴱ = let open 𝒞.HomReasoning in begin
    ∣h∣ ∘ Z.action ∘ T₁ ¡
      ≈⟨ sym-assoc ⟩
    (∣h∣ ∘ Z.action) ∘ T₁ ¡
      -- algebra homomorphism
      ≈⟨ ∘-resp-≈ˡ ∣h∣-hom ⟩
    (Z'.action ∘ T₁ ∣h∣) ∘ T₁ ¡
      ≈⟨ assoc ⟩
    Z'.action ∘ T₁ ∣h∣ ∘ T₁ ¡
      ≈˘⟨ ∘-resp-≈ʳ T₁-pres-∘ ⟩
    Z'.action ∘ T₁ (∣h∣ ∘ ¡)
      -- uniqueness of initial obj.
      ≈˘⟨ ∘-resp-≈ʳ (T₁-resp-≈ (¡-unique (∣h∣ ∘ ¡))) ⟩
    Z'.action ∘ T₁ ¡
      ∎

  module _ {X Y : Algebra} (f : X ⇒̃ Z) (g : Y ⇒̃ Z) where
    private
      module X = Algebra X ; ∣X∣ = X.A
      module Y = Algebra Y ; ∣Y∣ = Y.A
      ∣f∣ = f .arr  ; ∣g∣ = g .arr

    ∘̃-distribˡ-[]∼ : h ∘̃ [ f , g ]∼ ≈̃ [ h ∘̃ f , h ∘̃ g ]∼
    ∘̃-distribˡ-[]∼ = let open 𝒞.HomReasoning in begin
      ∣h∣ ∘ Z.action ∘ T₁ [ ∣f∣ , ∣g∣ ]
        ≈⟨ sym-assoc ⟩
      (∣h∣ ∘ Z.action) ∘ T₁ [ ∣f∣ , ∣g∣ ]
        -- algebra T₁-pres-∘
        ≈⟨ ∘-resp-≈ˡ ∣h∣-hom ⟩
      (Z'.action ∘ T₁ ∣h∣) ∘ T₁ [ ∣f∣ , ∣g∣ ]
        ≈⟨ assoc ⟩
      Z'.action ∘ T₁ ∣h∣ ∘ T₁ [ ∣f∣ , ∣g∣ ]
        ≈˘⟨ ∘-resp-≈ʳ T₁-pres-∘ ⟩
      Z'.action ∘ T₁ (∣h∣ ∘ [ ∣f∣ , ∣g∣ ])
        -- uniqueness of underlying coproduct
        ≈⟨ ∘-resp-≈ʳ (T₁-resp-≈ ∘-distribˡ-[]) ⟩
      Z'.action ∘ T₁ [ ∣h∣ ∘ ∣f∣ , ∣h∣ ∘ ∣g∣ ]
        ∎

    -- permutation conversions for sum types
    π̃₊ᴱ = ∘̃-distribˡ-[]∼
