import Lean
open Lean Meta
set_option maxHeartbeats 0

/-!
Micro-benchmark for failing (and a few succeeding) `isDefEq` checks whose last resort is the
unit-like eta rule. Every iteration compares fresh terms `f i =?= g i`, so the defeq cache never hits.
-/

structure Empty0 where
structure TwoNat where
  a : Nat
  b : Nat
structure Wrap (α : Type) where
  val : α
structure Deep where
  x : Wrap (Wrap (Wrap Unit))
  y : Unit × Unit
def MyNat := Nat
abbrev M := StateT Nat (ReaderT String IO)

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

/-- Same, but with a fresh pair of local hypotheses mentioning a metavariable-typed term. -/
def benchMVarTy (label : String) (n : Nat) : MetaM Unit := do
  let ty ← mkFreshExprMVar (mkSort 1)
  benchTy label ty n

run_meta do
  let n := 50000
  let nat := mkConst ``Nat
  benchTy "Nat" nat n
  benchTy "Type (terms are types)" (mkSort 1) n
  benchTy "Nat → Nat" (← mkArrow nat nat) n
  benchTy "String" (mkConst ``String) n
  benchTy "Nat × Nat" (← mkAppM ``Prod #[nat, nat]) n
  benchTy "TwoNat" (mkConst ``TwoNat) n
  benchTy "Fin 5" (← mkAppM ``Fin #[mkNatLit 5]) n
  benchTy "Array Nat" (← mkAppM ``Array #[nat]) n
  benchTy "MyNat (def)" (mkConst ``MyNat) n
  benchTy "M Nat (monad stack)" (← mkAppM ``M #[nat]) n
  benchTy "MetaM Nat" (← mkAppM ``MetaM #[nat]) n
  benchTy "Wrap (Wrap Nat)" (← mkAppM ``Wrap #[← mkAppM ``Wrap #[nat]]) n
  benchMVarTy "?α" n
  benchTy "List ?α" (← mkAppM ``List #[← mkFreshExprMVar (mkSort 1)]) n
  benchTy "?α × Nat" (← mkAppM ``Prod #[← mkFreshExprMVar (mkSort 1), nat]) n
  let mTy ← mkArrow (mkSort 1) (mkSort 1)
  withLocalDeclD `α (mkSort 1) fun α =>
  withLocalDeclD `β (mkSort 1) fun β =>
  withLocalDeclD `m mTy fun m => do
    benchTy "α (fvar)" α n
    benchTy "List α" (← mkAppM ``List #[α]) n
    benchTy "α × β" (← mkAppM ``Prod #[α, β]) n
    benchTy "α → β" (← mkArrow α β) n
    benchTy "Option (α × β)" (← mkAppM ``Option #[← mkAppM ``Prod #[α, β]]) n
    benchTy "Monad m" (← mkAppM ``Monad #[m]) n
    benchTy "m α" (mkApp m α) n
    benchTy "StateT α m β" (← mkAppM ``StateT #[α, m, β]) n
    benchTy "Unit × α" (← mkAppM ``Prod #[mkConst ``Unit, α]) n
  -- succeeding cases
  benchTy "Unit (succeeds)" (mkConst ``Unit) n
  benchTy "Empty0 (succeeds)" (mkConst ``Empty0) n
  benchTy "Unit × Unit (succeeds*)" (← mkAppM ``Prod #[mkConst ``Unit, mkConst ``Unit]) n
  benchTy "Deep (succeeds*)" (mkConst ``Deep) n
  benchTy "Nat → Unit (succeeds*)" (← mkArrow nat (mkConst ``Unit)) n
