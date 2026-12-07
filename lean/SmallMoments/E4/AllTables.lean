module

public import Mathlib.Tactic.FinCases
public import SmallMoments.E4.Catalog
public import SmallMoments.E4.Rect001.Bounds
public import SmallMoments.E4.Rect002.Bounds
public import SmallMoments.E4.Rect003.Bounds
public import SmallMoments.E4.Rect004.Bounds
public import SmallMoments.E4.Rect005.Bounds
public import SmallMoments.E4.Rect006.Bounds
public import SmallMoments.E4.Rect007.Bounds
public import SmallMoments.E4.Rect008.Bounds
public import SmallMoments.E4.Rect009.Bounds
public import SmallMoments.E4.Rect010.Bounds
public import SmallMoments.E4.Rect011.Bounds
public import SmallMoments.E4.Rect012.Bounds
public import SmallMoments.E4.Rect013.Bounds
public import SmallMoments.E4.Rect014.Bounds
public import SmallMoments.E4.Rect015.Bounds
public import SmallMoments.E4.Rect016.Bounds
public import SmallMoments.E4.Rect017.Bounds
public import SmallMoments.E4.Rect018.Bounds
public import SmallMoments.E4.Rect019.Bounds
public import SmallMoments.E4.Rect020.Bounds
public import SmallMoments.E4.Rect021.Bounds
public import SmallMoments.E4.Rect022.Bounds
public import SmallMoments.E4.Rect023.Bounds
public import SmallMoments.E4.Rect024.Bounds
public import SmallMoments.E4.Rect025.Bounds
public import SmallMoments.E4.Rect026.Bounds
public import SmallMoments.E4.Rect027.Bounds
public import SmallMoments.E4.Rect028.Bounds
public import SmallMoments.E4.Rect029.Bounds

public section
namespace Sharp.SmallMoments.Compact

theorem certified_tables (i : Fin 29) : TableBounds (Catalog.box i) := by
  fin_cases i
  · exact Rect001.cdf_bounds
  · exact Rect002.cdf_bounds
  · exact Rect003.cdf_bounds
  · exact Rect004.cdf_bounds
  · exact Rect005.cdf_bounds
  · exact Rect006.cdf_bounds
  · exact Rect007.cdf_bounds
  · exact Rect008.cdf_bounds
  · exact Rect009.cdf_bounds
  · exact Rect010.cdf_bounds
  · exact Rect011.cdf_bounds
  · exact Rect012.cdf_bounds
  · exact Rect013.cdf_bounds
  · exact Rect014.cdf_bounds
  · exact Rect015.cdf_bounds
  · exact Rect016.cdf_bounds
  · exact Rect017.cdf_bounds
  · exact Rect018.cdf_bounds
  · exact Rect019.cdf_bounds
  · exact Rect020.cdf_bounds
  · exact Rect021.cdf_bounds
  · exact Rect022.cdf_bounds
  · exact Rect023.cdf_bounds
  · exact Rect024.cdf_bounds
  · exact Rect025.cdf_bounds
  · exact Rect026.cdf_bounds
  · exact Rect027.cdf_bounds
  · exact Rect028.cdf_bounds
  · exact Rect029.cdf_bounds

end Sharp.SmallMoments.Compact
