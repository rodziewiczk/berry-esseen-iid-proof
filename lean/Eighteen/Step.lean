module

public import Eighteen.SeedRays
public import integration.JumpProjection

/-! Specialize the common projection to 18 summands. -/

@[expose] public section
namespace Sharp.Eighteen

def step : Jump.Step :=
  ⟨Seed.envelope, 4270009/10000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem grid : Jump.Grid step Seed.bands :=
  ⟨Seed.covers_rho, by decide +kernel, @Seed.side_checks⟩

abbrev ProjectionRecord := Jump.ProjectionRecord step
abbrev SignedCertificate := Jump.SignedCertificate step
abbrev BandCertificate := Jump.BandCertificate step
abbrev Catalog := Jump.Catalog step Seed.bands

end Sharp.Eighteen
