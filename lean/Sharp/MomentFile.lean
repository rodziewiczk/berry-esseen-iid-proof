module

public import Sharp.MomentCover
public meta import Sharp.PhaseFile

/-! Read one level of the initial moment grid. Both the enclosure
inequalities and the coverage checks are performed in the kernel. -/

public meta section
namespace Sharp
open Lean Elab Term

elab "moment_band% " path:str index:num : term => do
  let .lit (.strVal text) ← elabTerm (← `(include_str $path)) (some (mkConst ``String))
    | throwError "expected a local moment table"
  let lines := text.trimAscii.toString.splitOn "\n"
  let bands := ((lines.drop (32*index.getNat)).take 32)
  unless lines.length == 768 && bands.length == 32 do throwError "expected 24 times 32 signed bands"
  let mut records := #[]
  let mut rho : Option (Rat × Rat) := none
  let mut radius : Rat := 0
  let range (lo hi : Rat) := mkApp2 (mkConst ``RationalRange.mk) (toExpr lo) (toExpr hi)
  for line in bands do
    let some [lo,hi,b₀,b₁,g₀,g₁,left,right] := (line.trimAscii.toString.splitOn " ").mapM rational?
      | throwError "expected six moment endpoints and two support radii"
    if let some previous := rho then
      unless previous == (lo,hi) do throwError "inconsistent third-moment interval"
    else
      rho := some (lo,hi)
      radius := -b₀
    records := records.push (mkApp4 (mkConst ``SignedBand.mk) (range b₀ b₁) (range g₀ g₁)
      (toExpr left) (toExpr right))
  let some (lo,hi) := rho | throwError "empty third-moment band"
  let ty : Expr := Lean.mkConst ``SignedBand
  let signs := records.foldr (fun r rest => mkApp3 (mkConst ``List.cons [.zero]) ty r rest)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  return mkApp3 (mkConst ``MomentBand.mk) (range lo hi) (toExpr radius) signs

macro "checked_moment_band " name:ident path:str index:num : command =>
  `(noncomputable def $name : {m : MomentBand // m.check = true} :=
     ⟨moment_band% $path $index, by decide +kernel⟩)

end Sharp
