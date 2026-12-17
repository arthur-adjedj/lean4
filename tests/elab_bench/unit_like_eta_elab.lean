import Lean

/-!
Benchmarks the elaborator's unit-like eta check (`isDefEqUnitLike`) on the two shapes of types for
which the syntactic shortcuts do not apply and the answer is expensive to compute, as in
`unit_like_eta_nested.lean` and `unit_like_eta_fail.lean` for the kernel:

* `Sn` is a binary tree of nested unit-like structures, with `2^n` leaves.
* `T d` is not unit-like, but seeing it takes `d` unfoldings below a binder. `d` is closed, mentions
  a local variable, or mentions a metavariable, which changes how long the answer can be remembered.

Every iteration is a separate `isDefEq` of two distinct opaque terms of that type.
-/

open Lean Elab Command Meta

set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

/-- Compares `f i` and `g i` for fresh `f g : Nat → ty`, and checks the number of successes. -/
def compareAll (ty : Expr) (n expected : Nat) : MetaM Unit := do
  let fTy ← mkArrow (mkConst ``Nat) ty
  withLocalDeclD `f fTy fun f => withLocalDeclD `g fTy fun g => do
    let mut ok := 0
    for i in [0:n] do
      if (← isDefEq (mkApp f (mkRawNatLit i)) (mkApp g (mkRawNatLit i))) then ok := ok + 1
    unless ok == expected do
      throwError "expected {expected} successes, got {ok}"

run_cmd do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let depth := if bench then 18 else 10
  let n := if bench then 1000 else 10
  for k in [:depth] do
    elabCommand (← `(structure $(mkIdent (.mkSimple s!"S{k+1}")) where
      a : $(mkIdent (.mkSimple s!"S{k}"))
      b : $(mkIdent (.mkSimple s!"S{k}"))))
  liftTermElabM do
    compareAll (mkConst (.mkSimple s!"S{depth}")) n n
    let chain (e : Expr) := (List.range 200).foldl (fun e _ => mkApp (mkConst ``N.S) e) e
    compareAll (mkApp (mkConst ``T) (chain (mkConst ``N.O))) n 0
    withLocalDeclD `d (mkConst ``N) fun d =>
      compareAll (mkApp (mkConst ``T) (chain d)) n 0
    compareAll (mkApp (mkConst ``T) (chain (← mkFreshExprMVar (mkConst ``N)))) n 0
