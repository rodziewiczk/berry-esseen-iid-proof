module

public import Seventeen.Step
public import integration.JumpRouting

@[expose] public section
namespace Sharp.Seventeen

abbrev ClosedBranch := Jump.ClosedBranch step
abbrev Covered := Jump.Covered step
abbrev StripProof := Jump.StripProof step
abbrev Excludes := Jump.Excludes (idx:=step)

export Jump (Window within stripIndices covered_of_routes covered_groups excludes_of_terminal induction_of_strips)

end Sharp.Seventeen
