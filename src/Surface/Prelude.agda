{-# OPTIONS --without-K --safe #-}

-- Surface syntax for scalar bodies, tensors, linalg, and full programs.
module Surface.Prelude where

import Surface.Body    -- named-variable scalar body DSL
import Surface.Derived -- derived activations (ReLU, sigmoid, tanh, GELU, softplus, ELU)
import Surface.Full    -- surface syntax instantiated over Signature.Full
import Surface.Linalg  -- tensor surface ops (map₁/₂/₃, sum, max, einsum, conv2d, pool)
import Surface.Tensor  -- generic tensor surface interface over a signature
