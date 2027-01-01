{-# OPTIONS --without-K --safe #-}

-- Universal approximation theorem links to agda-nn.
module UAT.Prelude where

import UAT.Link.ActDeep     -- deep-network UAT link for general activations
import UAT.Link.ActMLP      -- shallow/MLP UAT link for general activations
import UAT.Link.ActRows     -- row-by-row dense-stack link over arbitrary batch shapes
import UAT.Link.Activations -- semantics & UAT links for all compiler activations
import UAT.Link.Deep        -- deep ReLU network link (relu-uat-deep, relu-uat-deep-log)
import UAT.Link.Graph       -- MPNN link (relu-mpnn-nn, graph-relabel)
import UAT.Link.MLP         -- ReLU MLP link (relu-uat-mlp)
import UAT.Link.Set         -- Deep Sets link (relu-deep-sets-nn, relu-deep-setsᵈ-nn)
import UAT.Link.Transformer -- Transformer link (transformer-equivariant-nn, -pos-nn)
