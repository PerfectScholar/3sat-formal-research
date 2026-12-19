import ResidualNAEQuadraticSignedBalancePrivateSpectrumGlobalNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global.Controls

open WidePortObstruction.ParityRow.PrivatePairs.Extract (State)
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def core : Vertices := [(0,true),(1,true),(2,true),(3,true)]
def first : Vertices := core++[(7,true),(7,true),(8,false),(8,false)]
def second : Vertices := core++[(9,true)]
def input : State := ([],[first,second])

theorem common_interface : reduce input=([],[(core,[0,2,4]),(core,[1,2,3])]) := by decide +kernel

def dup : Vertices := [(0,true),(0,true)]

theorem identical_impossible : reduce ([],[dup,dup])=([],[([],[]),([],[])]) := by decide +kernel

theorem affine_preserved : reduce ([⟨[9],true⟩],[second])=([⟨[9],true⟩],[([(9,true)],[0,1])]) := by decide +kernel

#print axioms common_interface
#print axioms identical_impossible
#print axioms affine_preserved

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global.Controls
