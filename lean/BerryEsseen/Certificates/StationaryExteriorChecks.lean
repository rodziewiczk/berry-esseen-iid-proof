module

public import BerryEsseen.Certificates.StationaryExteriorRows

/-! # Finite endpoint evaluations for the exterior rows

Each sample size is reduced separately to bound peak verifier memory. -/

public section
namespace BerryEsseen.BinaryGrid

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked700 : exteriorTwosides 700 = true := by decide +kernel
private theorem checked701 : exteriorTwosides 701 = true := by decide +kernel
private theorem checked702 : exteriorTwosides 702 = true := by decide +kernel
private theorem checked703 : exteriorTwosides 703 = true := by decide +kernel
private theorem checked704 : exteriorTwosides 704 = true := by decide +kernel
private theorem checked705 : exteriorTwosides 705 = true := by decide +kernel
private theorem checked706 : exteriorTwosides 706 = true := by decide +kernel
private theorem checked707 : exteriorTwosides 707 = true := by decide +kernel
private theorem checked708 : exteriorTwosides 708 = true := by decide +kernel
private theorem checked709 : exteriorTwosides 709 = true := by decide +kernel
private theorem checked710 : exteriorTwosides 710 = true := by decide +kernel
private theorem checked711 : exteriorTwosides 711 = true := by decide +kernel
private theorem checked712 : exteriorTwosides 712 = true := by decide +kernel
private theorem checked713 : exteriorTwosides 713 = true := by decide +kernel
private theorem checked714 : exteriorTwosides 714 = true := by decide +kernel
private theorem checked715 : exteriorTwosides 715 = true := by decide +kernel
private theorem checked716 : exteriorTwosides 716 = true := by decide +kernel
private theorem checked717 : exteriorTwosides 717 = true := by decide +kernel
private theorem checked718 : exteriorTwosides 718 = true := by decide +kernel
private theorem checked719 : exteriorTwosides 719 = true := by decide +kernel
private theorem checked720 : exteriorTwosides 720 = true := by decide +kernel
private theorem checked721 : exteriorTwosides 721 = true := by decide +kernel
private theorem checked722 : exteriorTwosides 722 = true := by decide +kernel
private theorem checked723 : exteriorTwosides 723 = true := by decide +kernel
private theorem checked724 : exteriorTwosides 724 = true := by decide +kernel
private theorem checked725 : exteriorTwosides 725 = true := by decide +kernel
private theorem checked726 : exteriorTwosides 726 = true := by decide +kernel
private theorem checked727 : exteriorTwosides 727 = true := by decide +kernel
private theorem checked728 : exteriorTwosides 728 = true := by decide +kernel
private theorem checked729 : exteriorTwosides 729 = true := by decide +kernel
private theorem checked730 : exteriorTwosides 730 = true := by decide +kernel
private theorem checked731 : exteriorTwosides 731 = true := by decide +kernel
private theorem checked732 : exteriorTwosides 732 = true := by decide +kernel
private theorem checked733 : exteriorTwosides 733 = true := by decide +kernel
private theorem checked734 : exteriorTwosides 734 = true := by decide +kernel
private theorem checked735 : exteriorTwosides 735 = true := by decide +kernel
private theorem checked736 : exteriorTwosides 736 = true := by decide +kernel
private theorem checked737 : exteriorTwosides 737 = true := by decide +kernel
private theorem checked738 : exteriorTwosides 738 = true := by decide +kernel
private theorem checked739 : exteriorTwosides 739 = true := by decide +kernel
private theorem checked740 : exteriorTwosides 740 = true := by decide +kernel
private theorem checked741 : exteriorTwosides 741 = true := by decide +kernel
private theorem checked742 : exteriorTwosides 742 = true := by decide +kernel
private theorem checked743 : exteriorTwosides 743 = true := by decide +kernel
private theorem checked744 : exteriorTwosides 744 = true := by decide +kernel
private theorem checked745 : exteriorTwosides 745 = true := by decide +kernel
private theorem checked746 : exteriorTwosides 746 = true := by decide +kernel
private theorem checked747 : exteriorTwosides 747 = true := by decide +kernel
private theorem checked748 : exteriorTwosides 748 = true := by decide +kernel
private theorem checked749 : exteriorTwosides 749 = true := by decide +kernel

theorem exteriorTwosides_checked {n : ℕ} (lo : 700 ≤ n) (hi : n < 750) :
    exteriorTwosides n = true := by
  interval_cases n
  exacts [checked700, checked701, checked702, checked703, checked704,
    checked705, checked706, checked707, checked708, checked709,
    checked710, checked711, checked712, checked713, checked714,
    checked715, checked716, checked717, checked718, checked719,
    checked720, checked721, checked722, checked723, checked724,
    checked725, checked726, checked727, checked728, checked729,
    checked730, checked731, checked732, checked733, checked734,
    checked735, checked736, checked737, checked738, checked739,
    checked740, checked741, checked742, checked743, checked744,
    checked745, checked746, checked747, checked748, checked749]

end BerryEsseen.BinaryGrid
