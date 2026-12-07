module

public import UniformTail.CellCheck
public import Sharp.PhaseFile
public meta import Lean.Elab.Term

/-! Each record has one geometry header followed by the five rows used for
a fixed-index polynomial. Reuse the same phase reader. Elaboration produces
only rational data; the kernel checks the resulting cells in the caller. -/

public meta section
open Lean Elab Term
namespace Sharp.UniformTail

private def intervalExpr (l h : ℚ) : Expr :=
  mkApp2 (mkConst ``RationalRange.mk) (toExpr l) (toExpr h)

private def cellExpr (header : String) (phase : Expr) : TermElabM Expr := do
  let floor :: fields := header.trimAscii.toString.splitOn " "
    | throwError "expected a uniform cell header"
  let some N := floor.toNat? | throwError "expected an integer sample-size floor"
  let some values := fields.mapM Sharp.rational? | throwError "invalid rational in a uniform cell"
  let p₀::p₁::h₀::h₁::noise::c::l::r::nl::nr::moment::u₀::u₁::ratio::contacts := values
    | throwError "missing probability, threshold, noise or phase endpoints"
  let domain := mkAppN (mkConst ``Cell.domainFromBounds)
    (#[toExpr N,intervalExpr p₀ p₁,intervalExpr h₀ h₁] ++ ([noise,c,l,r,nl,nr,moment].map toExpr).toArray)
  return mkAppN (mkConst ``Cell.mk) #[toExpr N,domain,intervalExpr u₀ u₁,toExpr ratio,phase,toExpr contacts]

elab "uniform_cells% " path:str : term => do
  let mut records ← elabTerm (← `(phase_records% $path)) none
  let mut cells := #[]
  while records.isAppOfArity ``List.cons 3 do
    let pair := records.getArg! 1
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected a geometry and phase pair"
    let .lit (.strVal header) := pair.getArg! 2 | throwError "expected a literal geometry header"
    cells := cells.push (← cellExpr header (pair.getArg! 3))
    records := records.getArg! 2
  unless records.isAppOfArity ``List.nil 1 do throwError "expected a literal list of phases"
  let t := Lean.mkConst ``Cell
  return cells.foldr (fun b tail => mkApp3 (mkConst ``List.cons [.zero]) t b tail)
    (mkApp (mkConst ``List.nil [.zero]) t)

end Sharp.UniformTail
