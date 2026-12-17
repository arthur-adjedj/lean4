import Lean
open Lean Meta

/-!
Checks the elaborator's eta rule for unit-like types: two terms are definitionally equal if their
type is a non-recursive structure whose fields are all propositions or have unit-like types, or a pi
type whose codomain is unit-like.

`check` compares two distinct local hypotheses of the given type, so `isDefEq` can only succeed by
this rule. The cases cover the syntactic shortcuts the rule uses to fail fast (sorts, inductive
types, local type variables, structures with data fields, opaque and irreducible heads), types that
must be unfolded, dependent fields, let-bound and metavariable types, and restricted `etaStruct`.
-/

structure Foo (A B : Type) where
  foo : B
  bar : Unit
  baz : True
  barf : A = B

structure Bar : Type where
  bar : True

structure BoolWrap where
  b : Bool

structure Dep where
  u : Unit
  h : u = ()

structure DepData where
  n : Unit
  v : Fin 3 → (if n = () then Unit else Nat)

structure Fn where
  f : Nat → Bool → Unit
  g : (α : Type) → α → PUnit.{1}

class UnitClass (α : Type) where
  u : Unit

structure SortField where
  T : Type

structure PolyBox (α : Sort u) where
  val : α

structure Nest where
  a : Foo Nat Unit
  b : Bar × Unit

def UnitAlias := Unit
abbrev UnitAbbrev := Unit × PUnit.{1}
@[irreducible] def UnitIrred := Unit
opaque OpaqueTy : Type
axiom AxTy : Type

def check (label : String) (ty : Expr) : MetaM Unit := do
  withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y => do
    let r ← isDefEq x y
    let rr ← withReducible <| isDefEq x y
    IO.println s!"{label}: default={r} reducible={rr}"

run_meta do
  let nat := mkConst ``Nat
  let unit := mkConst ``Unit
  check "Foo Nat Unit" (← mkAppM ``Foo #[nat, unit])
  check "Foo Nat Nat" (← mkAppM ``Foo #[nat, nat])
  check "Bar" (mkConst ``Bar)
  check "BoolWrap" (mkConst ``BoolWrap)
  check "Dep" (mkConst ``Dep)
  check "DepData" (mkConst ``DepData)
  check "Fn" (mkConst ``Fn)
  check "UnitClass Nat" (← mkAppM ``UnitClass #[nat])
  check "SortField" (mkConst ``SortField)
  check "PolyBox Unit" (← mkAppM ``PolyBox #[unit])
  check "PolyBox True" (← mkAppM ``PolyBox #[mkConst ``True])
  check "PolyBox Nat" (← mkAppM ``PolyBox #[nat])
  check "Nest" (mkConst ``Nest)
  check "UnitAlias" (mkConst ``UnitAlias)
  check "UnitAbbrev" (mkConst ``UnitAbbrev)
  check "UnitIrred" (mkConst ``UnitIrred)
  check "OpaqueTy" (mkConst ``OpaqueTy)
  check "AxTy" (mkConst ``AxTy)
  check "Nat → Unit" (← mkArrow nat unit)
  check "Nat → Nat" (← mkArrow nat nat)
  check "(α : Type) → α" (mkForall `α .default (mkSort 1) (mkBVar 0))
  check "(α : Type) → α → Unit" (mkForall `α .default (mkSort 1) (mkForall `a .default (mkBVar 0) unit))
  check "id (Nat → id Unit)" (← mkAppM ``id #[← mkArrow nat (← mkAppM ``id #[unit])])
  check "Unit × Unit" (← mkAppM ``Prod #[unit, unit])
  check "Unit × Nat" (← mkAppM ``Prod #[unit, nat])
  check "PUnit × True (PProd)" (← mkAppM ``PProd #[mkConst ``PUnit [1], mkConst ``True])
  check "Subtype (fun _ : Unit => True)" (← mkAppM ``Subtype #[mkLambda `x .default unit (mkConst ``True)])
  check "Sigma (fun _ : Unit => Unit)" (← mkAppM ``Sigma #[mkLambda `x .default unit unit])
  check "Sigma (fun _ : Unit => Nat)" (← mkAppM ``Sigma #[mkLambda `x .default unit nat])
  check "Quot (fun _ _ : Unit => True)" (← mkAppM ``Quot #[mkLambda `x .default unit (mkLambda `y .default unit (mkConst ``True))])
  check "Id Unit" (← mkAppM ``Id #[unit])
  check "StateM Unit Unit" (← mkAppM ``StateM #[unit, unit])
  check "Type" (mkSort 1)
  check "True" (mkConst ``True)
  check "Fin 1" (← mkAppM ``Fin #[mkNatLit 1])
  -- types with free variables
  withLocalDeclD `α (mkSort 1) fun α => withLocalDeclD `p (mkSort 0) fun p => do
    check "α" α
    check "Unit × α" (← mkAppM ``Prod #[unit, α])
    check "α → Unit" (← mkArrow α unit)
    check "PolyBox p" (← mkAppM ``PolyBox #[p])
    check "PLift p" (← mkAppM ``PLift #[p])
    check "Foo α Unit" (← mkAppM ``Foo #[α, unit])
  -- let-bound type variables
  withLetDecl `β (mkSort 1) unit fun β => do
    check "β (let β := Unit)" β
    check "β × β" (← mkAppM ``Prod #[β, β])
  -- types with metavariables (left unassigned)
  let m ← mkFreshExprMVar (mkSort 1)
  check "?m" m
  check "Unit × ?m" (← mkAppM ``Prod #[unit, m])
  check "?m → Unit" (← mkArrow m unit)
  check "Foo ?m Unit" (← mkAppM ``Foo #[m, unit])
  -- restricted struct eta
  withConfig (fun c => { c with etaStruct := .none }) <| check "Unit × Unit (etaStruct := none)" (← mkAppM ``Prod #[unit, unit])
  withConfig (fun c => { c with etaStruct := .notClasses }) <| check "UnitClass Nat (etaStruct := notClasses)" (← mkAppM ``UnitClass #[nat])
  withConfig (fun c => { c with etaStruct := .notClasses }) <| check "Unit × Unit (etaStruct := notClasses)" (← mkAppM ``Prod #[unit, unit])
  -- constructor and literal terms
  let r ← isDefEq (mkNatLit 1) (mkNatLit 2); IO.println s!"lit 1 =?= 2: {r}"
  let r ← isDefEq (mkConst ``Unit.unit) (mkConst ``PUnit.unit [1]); IO.println s!"() =?= PUnit.unit: {r}"
  withLocalDeclD `u unit fun u => do
    let r ← isDefEq u (mkConst ``Unit.unit); IO.println s!"u =?= (): {r}"
    let pair ← mkAppM ``Prod.mk #[u, u]
    withLocalDeclD `q (← mkAppM ``Prod #[unit, unit]) fun q => do
      let r ← isDefEq q pair; IO.println s!"q =?= (u, u): {r}"
      let r ← isDefEq pair q; IO.println s!"(u, u) =?= q: {r}"

example (p q : Foo Nat Unit) : p = q := rfl
example (p q : Nest) : p = q := rfl
example (f g : Nat → Unit × Bar) : f = g := rfl
example (p q : UnitAlias) : p = q := rfl

/--
error: Type mismatch
  rfl
has type
  ?_ = ?_
but is expected to have type
  p = q
-/
#guard_msgs in
set_option pp.mvars false in
example (p q : BoolWrap) : p = q := rfl
