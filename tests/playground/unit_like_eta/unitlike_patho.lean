import Lean
open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
Elaborator-level analogues of `tests/elab_bench/unit_like_eta_{nested,fail}.lean`: worst cases for
deciding unit-likeness without remembering anything.
-/

structure S0 where
  u : Unit

inductive N where
  | O : N
  | S : N → N

/-- `Chain d i` unfolds to `Fin (i + 1)` in `d` steps. -/
noncomputable def Chain (d : N) (i : Nat) : Type :=
  N.rec (motive := fun _ => Nat → Type) (fun i => Fin (i + 1)) (fun _ ih => ih) d i

structure Hom (A B : Type) where
  toFun : A → B

structure Wrap (A B : Type) where
  hom : Hom A B

structure T (d : N) where
  app : ∀ i : Nat, Wrap (Chain d i) (Chain d (i + 1))
  nat : True

def benchTy (label : String) (ty : Expr) (_n : Nat) : MetaM Unit := do
  IO.println s!"LABEL {label}"
  unless (← IO.getEnv "MICRO_CASE") == some label do return
  let n := ((← IO.getEnv "MICRO_N").bind (·.toNat?)).getD 1000
  let fTy ← mkArrow (mkConst ``Nat) ty
  withLocalDeclD `f fTy fun f =>
  withLocalDeclD `g fTy fun g => do
    let mut ok := 0
    for i in [0:n] do
      let a := mkApp f (mkRawNatLit i)
      let b := mkApp g (mkRawNatLit i)
      if (← isDefEq a b) then ok := ok + 1
    IO.println s!"MICRO {label}: ok={ok}/{n}"

run_cmd do
  let n := 14
  for k in [:n] do
    elabCommand (← `(structure $(mkIdent (.mkSimple s!"S{k+1}")) where
      a : $(mkIdent (.mkSimple s!"S{k}"))
      b : $(mkIdent (.mkSimple s!"S{k}"))))
  liftTermElabM do
    -- closed nested unit-like structure: 2^14 leaves
    benchTy "S14 nested unit-like (succeeds*)" (mkConst (.mkSimple s!"S{n}")) 200
    -- deep unfolding needed to refute, closed type
    let depth := 200
    let d := (List.range depth).foldl (fun e _ => mkApp (mkConst ``N.S) e) (mkConst ``N.O)
    benchTy "T d, closed d (deep unfolding)" (mkApp (mkConst ``T) d) 2000
    -- same, but the type mentions a local variable
    withLocalDeclD `d0 (mkConst ``N) fun d0 => do
      let d := (List.range depth).foldl (fun e _ => mkApp (mkConst ``N.S) e) d0
      benchTy "T d, open d (deep unfolding)" (mkApp (mkConst ``T) d) 2000
    -- same, but the type mentions a metavariable
    let d := (List.range depth).foldl (fun e _ => mkApp (mkConst ``N.S) e) (← mkFreshExprMVar (mkConst ``N))
    benchTy "T d, mvar d (deep unfolding)" (mkApp (mkConst ``T) d) 2000
