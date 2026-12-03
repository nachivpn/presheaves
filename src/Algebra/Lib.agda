{-# OPTIONS --safe --without-K #-}

module Algebra.Lib where

open import Function using () renaming (id to idᶠ ; _∘_ to _∘ᶠ_) public
open import Data.Product using (_,_ ; proj₁ ; proj₂) renaming (_×_ to _‵×_) public

open import Level
  using (Level ; 0ℓ ; suc) renaming (levelOfType to levelOf) public

open import Categories.Category
  hiding (_[_,_] ; _[_∘_] ; _[_≈_])
  renaming (Category to ECategory) public

Category = ECategory 0ℓ 0ℓ 0ℓ
module Category = ECategory

Category₁ = ECategory (suc 0ℓ) 0ℓ 0ℓ
module Category₁ = ECategory

LCategory : (ℓ : Level) →  Set (suc ℓ)
LCategory ℓ = ECategory ℓ 0ℓ 0ℓ

module LCategory = ECategory

open import Categories.Category.Cartesian public
open import Categories.Category.CartesianClosed public
open import Categories.Category.Cocartesian public
open import Categories.Category.Distributive public

open import Categories.Morphism public

open import Categories.Functor using (Functor; Endofunctor; _∘F_) renaming (id to idF) public

open import Categories.NaturalTransformation.Core using (NaturalTransformation) public

open import Categories.Monad hiding (id) public
open import Categories.Monad.Strong public
