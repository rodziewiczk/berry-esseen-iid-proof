module

public import BerryEsseen.Certificates.SignedBinomialMesh

/-! # The lower-index signed binomial mesh

Below 196 summands curvature permits a step of 1/10000. The endpoints
are the even ticks of the same directed price checker. -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

def coarseStrip (n : ℕ) : Bool :=
  (List.range 901).all fun j => endpoint n (2*(3800+j))

end BerryEsseen.BinaryGrid.SignedMesh
