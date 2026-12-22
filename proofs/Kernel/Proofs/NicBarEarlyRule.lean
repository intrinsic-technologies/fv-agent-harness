import Lean
import Kernel.Proofs.RegistryPCPaging
import Kernel.Proofs.LoaderBoundaryDirectionGuard
import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.AllocationLayout

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Journal (xs : List (Addr × UInt8)) : Prop :=
  NicExec.SafeJournal xs ∧ ∀ p v, (p,v) ∈ xs → ¬ Window 0x62a988 16 p

theorem Journal.nil : Journal [] := ⟨NicExec.SafeJournal.nil,fun _ _ h => by cases h⟩

def BudgetSep (a : Addr) (k : Nat) : Prop :=
  a.toNat + k ≤ 2^64 ∧ (a.toNat + k ≤ 0x62a988 ∨ 0x62a998 ≤ a.toNat)

theorem Journal.avoid {a : Addr} {n : Nat} {v : BitVec n} (budget : BudgetSep a (n/8)) :
    ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ Window 0x62a988 16 p := by
  unfold BudgetSep at budget
  intro p b mem
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem Journal.store {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (budget : BudgetSep a (n/8)) : Journal (Write.store a v).journal :=
  ⟨NicExec.SafeJournal.store mac flag,Journal.avoid budget⟩

theorem Journal.bitmap {j : Nat} {v : Addr} (hj : j < 0x40000) :
    Journal (Write.store (Allocation.bitmap j) v).journal := by
  refine ⟨NicExec.SafeJournal.bitmap hj,Journal.avoid ?_⟩
  simp only [BudgetSep,Allocation.bitmap_nat hj]
  omega

theorem Journal.pointer {j : Nat} {v : BitVec 32} (hj : j < 2048) :
    Journal (Write.store (Allocation.pointer j) v).journal := by
  refine ⟨NicExec.SafeJournal.pointer hj,Journal.avoid ?_⟩
  simp only [BudgetSep,Allocation.pointer_nat hj]
  omega

theorem Journal.byteIndex {a : Addr} {i : Nat} {v : BitVec 8}
    (lo : a.toNat + i < 0x62a9c6) (budget : BudgetSep (a + bump i) (8/8)) :
    Journal (Write.store (a + bump i) v).journal :=
  ⟨NicExec.SafeJournal.byteIndex lo,Journal.avoid budget⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Nat} {o r : StepObs}

structure Site (S : Addr → Form → Prop) (pc : Addr) (op : Form) : Prop where
  original : S pc op
  skip : pc ≠ KernelLinkMap.pinned.execCloexecPc
  rx : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc

theorem stamp (S : Addr → Form → Prop) (pc : Addr) (op : Form) (site : S pc op)
    (ok : (pc == 0x202310) = false) (fresh : (pc == 0x205b90) = false) : Site S pc op := by
  refine ⟨site,fun eq => ?_,fun eq => ?_⟩
  · change pc = 0x202310 at eq
    rw [eq] at ok
    contradiction
  · change pc = 0x205b90 at eq
    rw [eq] at fresh
    contradiction

inductive Guard : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Guard 0 x Q
  | issue {n x Q pc op} : Site Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Journal (op.eval x sample).write.journal) →
      (∀ sample, Guard n ((op.eval x sample).apply x) Q) → Guard (n+1) x Q

theorem slotTableBudget (s : Fin 16) (k : Nat) (hk : k < 67) :
    BudgetSep (SlotMap.table s k) 4096 := by
  have := SlotInit.bounds s k hk
  unfold BudgetSep
  omega

inductive DirGuard : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → DirGuard 0 x Q
  | issue {n x Q pc op} : Site (LoaderBoundary.Direction.Marked Direct.Site) pc op → x.pc = pc →
      op.guard x → (∀ sample, Journal (op.eval x sample).write.journal) →
      (∀ sample, DirGuard n ((op.eval x sample).apply x) Q) → DirGuard (n+1) x Q

section
variable {n m : Nat} {Q R : View → Prop} {x : View}

theorem Guard.bind (h : Guard n x Q) (next : ∀ y, Q y → Guard m y R) : Guard (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun sample => ih sample next

theorem Guard.weaken (h : Guard n x Q) (f : ∀ y, Q y → R y) : Guard n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem DirGuard.bind (h : DirGuard n x Q) (next : ∀ y, Q y → DirGuard m y R) :
    DirGuard (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun sample => ih sample next

theorem DirGuard.weaken (h : DirGuard n x Q) (f : ∀ y, Q y → R y) : DirGuard n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem DirGuard.direction (h : DirGuard n x Q) :
    Guard n x (LoaderBoundary.KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip g safe _ ih =>
    refine .issue ⟨site.original.1,site.skip,site.rx⟩ ip g safe ?_
    intro sample
    exact (ih sample).weaken fun _ post =>
      ⟨post.1,post.2.trans (site.original.2 _ sample)⟩

end

theorem dirStamp (S : Addr → Form → Prop) (pc : Addr) (op : Form) (site : S pc op)
    (ok : (pc == 0x202310) = false) (df : LoaderBoundary.Direction.Preserves op)
    (fresh : (pc == 0x205b90) = false) : Site (LoaderBoundary.Direction.Marked S) pc op :=
  stamp _ pc op ⟨site,df⟩ ok fresh

theorem dirMark (S : Addr → Form → Prop) (pc : Addr) (op : Form) (site : Site S pc op)
    (df : LoaderBoundary.Direction.Preserves op) : Site (LoaderBoundary.Direction.Marked S) pc op :=
  ⟨⟨site.original,df⟩,site.skip,site.rx⟩

theorem dirOfDirect {op : Form} {pc : Addr}
    (site : Site (LoaderBoundary.Direction.Marked Direct.Site) pc op) :
    Site (LoaderBoundary.Direction.Marked LoaderBoundary.Site) pc op :=
  ⟨⟨_root_.Kernel.Proofs.Direct.LoaderBoundary.Site.ofDirect site.original.1,site.original.2⟩,
    site.skip,site.rx⟩

open Lean Meta Elab Command Term

private def regPC := `Kernel.Proofs.Registry.PC
private def early := `Kernel.Proofs.Direct.NetRun.Early
private def safeJournal := `Kernel.Proofs.Direct.NicExec.SafeJournal
private def separate := `Kernel.Proofs.Direct.Separate
private def offMac := `Kernel.Proofs.Direct.ColdGuard.OffMac

private def dirNs := `Kernel.Proofs.Direct.LoaderBoundary.Direction

private def structural : List Name := [regPC ++ `Site, regPC ++ `Guard, regPC ++ `Cert]

private def overrides : List (Name × Name) :=
  [(dirNs ++ `mark, early ++ `dirMark),
   (dirNs ++ `Checked ++ `LoaderBoundary ++ `Site ++ `ofDirect, early ++ `dirOfDirect)]

private def targets : List Name := safeJournal :: (dirNs ++ `Guard) :: structural

private def skipped : List Name := [regPC ++ `stamp, safeJournal ++ `store, dirNs ++ `stamp]

private def mapName (n : Name) : Name :=
  if let some (_, t) := overrides.find? (·.1 == n) then t
  else if (dirNs ++ `Guard).isPrefixOf n then n.replacePrefix (dirNs ++ `Guard) (early ++ `DirGuard)
  else if (regPC ++ `Checked).isPrefixOf n then n.replacePrefix (regPC ++ `Checked) (early ++ `Checked)
  else if (regPC ++ `Local).isPrefixOf n then n.replacePrefix (regPC ++ `Local) (early ++ `Local)
  else if structural.any (·.isPrefixOf n) then n.replacePrefix regPC early
  else if safeJournal.isPrefixOf n then n.replacePrefix safeJournal (early ++ `Journal)
  else early ++ `Local ++ n

private def boolRefl (b : Name) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst b)

private partial def rename (env : Environment) (e : Expr) : Expr :=
  e.replace fun x =>
    if x.isAppOfArity (dirNs ++ `stamp) 6 then
      some (mkApp (mkAppN (mkConst (early ++ `dirStamp)) (x.getAppArgs.map (rename env)))
        (boolRefl ``Bool.false))
    else if x.isAppOfArity (regPC ++ `stamp) 5 then
      some (mkApp (mkAppN (mkConst (early ++ `stamp)) (x.getAppArgs.map (rename env)))
        (boolRefl ``Bool.false))
    else match x with
      | .const n us => if env.contains (mapName n) then some (.const (mapName n) us) else none
      | .proj s i b =>
        if s == regPC ++ `Site then some (.proj (early ++ `Site) i (rename env b)) else none
      | _ => none

private def isLit (e : Expr) (n : Nat) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]! == mkRawNatLit n

private def companionCore (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars ty).consumeMData
  let budget := Lean.mkConst (early ++ `BudgetSep)
  if ty.isAppOfArity separate 4 && isLit ty.getAppArgs[2]! 0x62a9c6 then
    return some (mkApp2 budget ty.getAppArgs[0]! ty.getAppArgs[1]!)
  if ty.isAppOfArity offMac 2 then
    return some (mkApp2 budget ty.getAppArgs[0]! ty.getAppArgs[1]!)
  return none

private def companion? (ty : Expr) : MetaM (Option Expr) :=
  forallTelescope ty fun xs body => do
    match ← companionCore body with
    | some c => return some (← mkForallFVars xs c)
    | none => return none

structure State where
  seen : NameSet := {}
  fails : Array String := #[]

private def synth (st : IO.Ref State) (ty : Expr) : TermElabM (Option Expr) := do
  let saved ← saveState
  let mvar ← mkFreshExprMVar ty
  let mut g := mvar.mvarId!
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let .const C _ := t.getAppFn | continue
    unless isStructure (← getEnv) C do continue
    unless ← isProp t do continue
    for f in getStructureFields (← getEnv) C do
      try
        let p ← mkProjection d.toExpr f
        let pt ← inferType p
        if ← isProp pt then
          g ← g.assert `field pt p
          (_, g) ← g.intro1P
      catch _ => pure ()
  let tac ← `(tactic| first
    | assumption
    | (intros
       first
       | assumption
       | (apply Kernel.Proofs.Direct.NetRun.Early.slotTableBudget <;> assumption)
       | (unfold Kernel.Proofs.Direct.NetRun.Early.BudgetSep; decide +kernel)
       | ((try simp only [Kernel.Proofs.Direct.NetRun.Early.BudgetSep, Kernel.Proofs.Direct.Separate,
             Kernel.Proofs.Direct.bump, BitVec.reduceToNat, BitVec.toNat_add, BitVec.toNat_sub,
             BitVec.toNat_ofNat, BitVec.toNat_eq] at *)
          omega)
       | solve_by_elim))
  let ok ← try
      let gs ← withoutErrToSorry <| Tactic.run g (Tactic.evalTactic tac)
      pure gs.isEmpty
    catch _ => pure false
  if ok then
    let p ← instantiateMVars mvar
    if !p.hasMVar && !p.hasSyntheticSorry then return some p
  saved.restore
  let goal ← Meta.ppGoal (← mkFreshExprMVar ty).mvarId!
  st.modify fun s => { s with fails := s.fails.push ((toString goal).take 900).toString }
  return none

private def insertsOf (env : Environment) (c : Name) : Array Nat := Id.run do
  unless early.isPrefixOf c do return #[]
  let some info := env.find? c | return #[]
  let mut ty := info.type
  let mut i := 0
  let mut ps := #[]
  while true do
    match ty with
    | .forallE _ d b _ =>
      if d.getForallBody.getAppFn.isConstOf (early ++ `BudgetSep) then ps := ps.push i
      ty := b
      i := i + 1
    | _ => break
  return ps

private def extendCalls (st : IO.Ref State) (e : Expr) : TermElabM Expr :=
  Meta.transform e (post := fun x => do
    let f := x.getAppFn
    let .const c _ := f | return .done x
    let ps := insertsOf (← getEnv) c
    if ps.isEmpty then return .done x
    let args := x.getAppArgs
    let mut acc : Array Expr := #[]
    let mut j := 0
    for i in [0:args.size + ps.size] do
      if ps.contains i then
        let fty ← whnf (← inferType (mkAppN f acc))
        let .forallE _ d _ _ := fty | return .done x
        let some p ← synth st d | return .done x
        acc := acc.push p
      else if h : j < args.size then
        acc := acc.push args[j]
        j := j + 1
      else break
    return .done (mkAppN f acc))

private partial def extendBinders {α : Type} (xs : Array Expr) (i : Nat) (acc : Array Expr) (ps : Array Nat)
    (k : Array Expr → Array Nat → TermElabM α) : TermElabM α := do
  if h : i < xs.size then
    let x := xs[i]
    let acc := acc.push x
    match ← companion? (← inferType x) with
    | some ty => withLocalDeclD `budget ty fun hb =>
        extendBinders xs (i+1) (acc.push hb) (ps.push acc.size) k
    | none => extendBinders xs (i+1) acc ps k
  else k acc ps

private def mentions (t : Expr) : Bool :=
  t.getUsedConstants.any fun c => targets.any (·.isPrefixOf c)

private partial def certify (st : IO.Ref State) (name : Name) : TermElabM Unit := do
  if (← st.get).seen.contains name || skipped.contains name then return
  st.modify fun s => { s with seen := s.seen.insert name }
  let env ← getEnv
  if env.contains (mapName name) then return
  let some (.thmInfo d) := env.find? name | return
  if !mentions d.type then return
  for dep in d.value.getUsedConstants do
    certify st dep
  let env ← getEnv
  let type := rename env d.type
  let value := rename env d.value
  let (t, v) ← forallTelescope type fun xs res =>
    extendBinders xs 0 #[] #[] fun acc _ => do
      let body ← extendCalls st (value.beta xs)
      return (← mkForallFVars acc res, ← mkLambdaFVars acc body)
  let decl : TheoremVal := { name := mapName name, type := t, value := v, levelParams := d.levelParams }
  try
    addDecl (.thmDecl decl)
  catch ex =>
    let msg ← ex.toMessageData.toString
    st.modify fun s => { s with fails := s.fails.push s!"{name}: {(msg.take 900).toString}" }

private def runRoot (root : Name) : TermElabM Unit := do
  let st ← IO.mkRef ({} : State)
  certify st root
  let fs := (← st.get).fails
  unless fs.isEmpty do
    throwError "early_guard {root}: {fs.size} failures\n{String.intercalate "\n---\n" (fs.toList.take 6)}"
  unless (← getEnv).contains (mapName root) do
    throwError "Expected a checked certificate at {root}"

elab "early_guard " id:ident : command => liftTermElabM do
  runRoot (regPC ++ `Checked ++ id.getId)

elab "early_guard_full " id:ident : command => liftTermElabM do
  runRoot id.getId

end Kernel.Proofs.Direct.NetRun.Early
