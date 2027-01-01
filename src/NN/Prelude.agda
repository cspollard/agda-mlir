{-# OPTIONS --without-K --safe #-}

-- Neural-network layers, architectures, losses, optimisers, and loops.
module NN.Prelude where

import NN.Activation               -- pointwise activations as layer functions (actᵗ)
import NN.Adam                     -- AdamW optimiser state and update rule
import NN.Aggregate                -- axis summation & permutation invariance
import NN.Argmax                   -- row-wise argmax over Linalg ⊕ Iota
import NN.Attention                -- multi-head / scaled dot-product attention layers
import NN.Attention.Entry          -- entrywise semantics of attention
import NN.Attention.Equivariance   -- permutation equivariance of attention
import NN.Attention.Masked         -- causal / masked attention
import NN.Attention.Weights        -- attention weight normalisation properties
import NN.CNN                      -- 3×3 conv + bias + ReLU + max-pool + dense CNN
import NN.CNN.Deriv                -- true-gradient theorem for CNN training loss
import NN.CNN.Witness              -- witness-gradient: cnn-gradient hypotheses are satisfiable
import NN.Classify                 -- Classifier Prog: read input/params, write logits/probs/pred
import NN.Graph                    -- message-passing graph neural network layers
import NN.Layer                    -- composable layers (Par, forward, init, _▹_, _⊳_, model)
import NN.LayerNorm                -- layer normalisation over the last axis
import NN.LayerNorm.Entry          -- entrywise law and row equivariance for LayerNorm
import NN.Loop                     -- full training-loop Prog combinator (Task)
import NN.Loss                     -- batch-mean softmax cross-entropy loss
import NN.Loss.Def                 -- domain / well-definedness of cross-entropy loss
import NN.Loss.Deriv               -- true-gradient theorem (loss-gradient) for cross-entropy
import NN.MLP                      -- denseᵗ, relu, and multi-layer perceptron (mlp₂)
import NN.MLP.Caller               -- caller-side MLP helpers and entry laws
import NN.MLP.Deriv                -- true-gradient theorem for MLP training loss
import NN.Positive                 -- positivity invariants for activations/weights
import NN.Random                   -- Philox-style PRNG and Box-Muller normals
import NN.Set                      -- Deep Sets layers and permutation invariance
import NN.Softmax                  -- numerically stable softmax along index-map fibres
import NN.Softmax.Stable           -- proof that max-shifted softmax ≈ naive softmax
import NN.Stack                    -- dense layers and stacks over arbitrary batch shapes
import NN.Train                    -- Optimiser interface, SGD update, and gradient step
import NN.Transformer              -- transformer block (attention + LayerNorm + FFN)
import NN.Transformer.Equivariance -- permutation equivariance of transformer blocks
