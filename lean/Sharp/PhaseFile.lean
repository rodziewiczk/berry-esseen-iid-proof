module

public import Sharp.Phase
public meta import Lean.Elab.Term
public meta import Lean.ToExpr

/-! Read five rows of rational literals. The elaborator can only supply the
data: the theorem that these numbers pass the inequalities is proved separately. -/

public meta section
namespace Sharp
open Lean Elab Term

def rational? (token : String) : Option ℚ := do
  match token.splitOn "/" with
  | [n] => return (← n.toInt? : ℤ)
  | [n,d] =>
    let m ← n.toInt?
    let k ← d.toNat?
    guard (0 < k)
    return (m : ℚ) / k
  | _ => none

private def parsePhase (lines : List String) : TermElabM Expr := do
  let some rows := lines.mapM (fun row =>
      (row.trimAscii.toString.splitOn " ").mapM rational?)
    | throwError "expected rational literals with positive denominators"
  let [[a,b], [g₀,g₁,g₂,credit], poly, lower, upper] := rows
    | throwError "expected the phase interval, gain, polynomial and two clusters"
  unless poly.length == 5 && lower.length == 7 && upper.length == 7 do
    throwError "expected five polynomial coefficients and seven fields per cluster"
  let quartic := mkAppN (mkApp (mkConst ``Quartic.mk) (mkConst ``Rat)) (poly.map toExpr).toArray
  let cluster (r : List ℚ) := mkAppN (mkConst ``Cluster.mk) (r.map toExpr).toArray
  return mkAppN (mkConst ``Phase.mk) (([a,b,g₀,g₁,g₂,credit].map toExpr).toArray ++
    #[quartic, cluster lower, cluster upper])

elab "phase_file% " path:str : term => do
  let .lit (.strVal text) ← elabTerm (← `(include_str $path)) (some (mkConst ``String))
    | throwError "expected a local text file"
  parsePhase (text.trimAscii.toString.splitOn "\n")

/-- In a strip export each original JSON header is followed by the same five
rational rows. Retain the entire header so a proof can be traced to the box,
count, raw phase and family recorded by the Python traversal. -/
private def recordGroups (fields : List String) : TermElabM Expr := do
  unless fields.length % 6 == 0 do throwError "expected six lines per record"
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Phase)
  let mut records := #[]
  for group in fields.toChunks 6 do
    let header :: rows := group | throwError "missing record header"
    records := records.push (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``String)
      (mkConst ``Phase) (toExpr header) (← parsePhase rows))
  return records.foldr (fun record tail => mkApp3 (mkConst ``List.cons [.zero]) pair record tail)
    (mkApp (mkConst ``List.nil [.zero]) pair)

private def stripLines (path : TSyntax `str) : TermElabM (List String) := do
  let .lit (.strVal text) ← elabTerm (← `(include_str $path)) (some (mkConst ``String))
    | throwError "expected a local strip file"
  return text.trimAscii.toString.splitOn "\n"

elab "phase_records% " path:str : term => do
  recordGroups (← stripLines path)

elab "phase_chunk% " path:str start:num count:num : term => do
  let lines ← stripLines path
  let i := 6*start.getNat
  let n := 6*count.getNat
  unless lines.length % 6 == 0 && i+n ≤ lines.length do
    throwError "invalid slice of the six-line records"
  recordGroups ((lines.drop i).take n)

end Sharp
