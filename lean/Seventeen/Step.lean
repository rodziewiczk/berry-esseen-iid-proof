module

public import Seventeen.SeedRays
public import integration.JumpProjection

/-! Specialize the common projection to 17 summands. -/

@[expose] public section
namespace Sharp.Seventeen

def step : Jump.Step :=
  ⟨Seed.envelope, 2140639/5000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem grid : Jump.Grid step Seed.bands :=
  ⟨Seed.covers_rho, by decide +kernel, @Seed.side_checks⟩

abbrev ProjectionRecord := Jump.ProjectionRecord step
abbrev SignedCertificate := Jump.SignedCertificate step
abbrev BandCertificate := Jump.BandCertificate step
abbrev Catalog := Jump.Catalog step Seed.bands

end Sharp.Seventeen
