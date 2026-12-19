import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackControls
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback
#eval (Saturation.normalize [0,1,2,3,4] (pulledRows (Saturation.quotient Controls.live (Dyadic.Precision.initial Controls.live)))).map (fun e => (e.vars,e.rhs))
#eval (Dyadic.Precision.initial Controls.live).map (fun e => (e.vars,e.rhs))
#eval (step Controls.live (Dyadic.Precision.initial Controls.live)).map (List.map (fun e => (e.vars,e.rhs)))



