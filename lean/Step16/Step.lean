module

public import Sixteen.SeedRays
public import integration.JumpProjection

/-! Specialize the common projection to 16 summands. -/

@[expose] public section
namespace Sharp.Step16

namespace Seed
export Sharp.Sixteen.Seed (bands covers_rho side_checks
  band00 band01 band02 band03 band04 band05 band06 band07 band08 band09 band10 band11 band12 band13 band14 band15 band16 band17 band18 band19 band20 band21 band22 band23)
end Seed

def step : Jump.Step :=
  ⟨Sharp.Sixteen.Seed.envelope, 858821/2000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem grid : Jump.Grid step Seed.bands :=
  ⟨Seed.covers_rho, by decide +kernel, @Seed.side_checks⟩

abbrev ProjectionRecord := Jump.ProjectionRecord step
abbrev SignedCertificate := Jump.SignedCertificate step
abbrev BandCertificate := Jump.BandCertificate step
abbrev Catalog := Jump.Catalog step Seed.bands

end Sharp.Step16
