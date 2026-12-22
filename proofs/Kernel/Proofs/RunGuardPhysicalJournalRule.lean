import Lean
import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.AssemblyClockCuts

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def kept (p : Addr) : Prop :=
  Registry.PC.Journal.kept p ∨ (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0)

theorem input {p : Addr} (hp : kept p) : Inputs p :=
  hp.elim (fun old => Registry.PC.Journal.kept_input old)
    (fun range => SlotModel.Workspace.input (.inl range))

theorem guardBytes {p : Addr} (hp : SlotModel.SysTransition.GuardBytes p) : kept p := by
  right
  rcases hp with cur | ⟨v,role⟩
  · unfold Window at cur
    omega
  · unfold Window at role
    omega

theorem clock {p : Addr} (hp : SlotModel.NanoTime.Sys.clockBytes p) : kept p := by
  right
  unfold SlotModel.NanoTime.Sys.clockBytes Window at hp
  omega

theorem budget {p : Addr} (hp : NetRun.BudgetBytes p) : kept p := by
  right
  unfold NetRun.BudgetBytes Window at hp
  omega

theorem admin {p : Addr} (hp : Window 0x62a9e0 2 p) : kept p := by
  right
  unfold Window at hp
  omega

theorem counter {p : Addr} (hp : Window 0x20d1f4 4 p) : kept p := by
  right
  unfold Window at hp
  omega

structure Mark (pc : Addr) (op : Form) : Prop where
  site : Registry.PC.Site Registry.PC.Mx.Fixed pc op
  rx : pc ≠ FsRun.lm.rxCopyEntryPc

theorem stamp (pc : Addr) (op : Form) (site : Registry.PC.Site Registry.PC.Mx.Fixed pc op)
    (miss : (pc == 0x205b90) = false) : Mark pc op := by
  refine ⟨site,fun eq => ?_⟩
  change pc = 0x205b90 at eq
  rw [eq] at miss
  contradiction

abbrev Cert := AvoidCert kept Mark

theorem empty (_ : Sample) : Avoids kept [] := .nil

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have prev := Registry.PC.Journal.above (v := v) lo hi
  refine ⟨prev.1,?_⟩
  rintro p b mem (old | range)
  · exact prev.2 p b mem old
  obtain ⟨j,lt,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  rw [addr_sum _ _ (by omega)] at range
  omega

theorem stack {a v : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := above lo hi

theorem Cert.silent {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (silent : ∀ s, Avoids kept (op.eval x s).write.journal)
    (site : Mark pc op) (ip : x.pc = pc) (ok : op.guard x)
    (next : ∀ s, Cert n ((op.eval x s).apply x) Q) : Cert (n+1) x Q :=
  .issue site ip ok silent next

theorem Cert.done {x : View} {Q : View → Prop} (h : Q x) : Cert 0 x Q :=
  AvoidCert.done h

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Cert.bind (h : Cert n x Q) (next : ∀ y, Q y → Cert m y R) :
    Cert (n+m) x R := AvoidCert.bind h next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) : Cert n x R :=
  AvoidCert.weaken h f

theorem ofScheduler {x : View} {n : Nat} {Q : View → Prop} (h : Cert n x Q) : Cert n x Q := h

open Lean Elab Command

private def prefixName := `Kernel.Proofs.Direct.RunGuardCold.ScanLog
private def journalName := `Kernel.Proofs.Registry.PC.Journal

private def targetName (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct (prefixName ++ `DirectProof)
  else n.replacePrefix journalName prefixName

private def translated (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Registry.PC.Mx.mark 5 ||
        t.isAppOfArity `Kernel.Proofs.Direct.SlotModel.SysTransition.History.stamp 5 then
      let args := t.getAppArgs
      let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
      some (mkApp4 (mkConst ``stamp) args[0]! args[1]!
        (mkAppN (mkConst ``Registry.PC.Mx.mark) args) ok)
    else if t.isAppOfArity ``Registry.PC.Site 1 && t.appArg!.isConstOf ``Registry.PC.Mx.Fixed then
      some (mkConst ``Mark)
    else match t with
      | .const n us =>
        let dst :=
          if n == `Kernel.Proofs.Direct.SlotModel.Schedule.Journal.Proof then ``Cert
          else if n == `Kernel.Proofs.Direct.SlotModel.Schedule.Journal.records then ``kept
          else if n == `Kernel.Proofs.Direct.SlotModel.Schedule.Journal.stack then ``stack
          else if n == `Kernel.Proofs.Direct.SlotModel.SysTransition.History.Site then ``Mark
          else targetName n
        if dst != n && env.contains dst then some (.const dst us) else none
      | _ => none

private def selected (n : Name) : Bool :=
  (`Kernel.Proofs.Registry.PC.Journal.Checked).isPrefixOf n ||
  (`Kernel.Proofs.Registry.PC.Journal.Local).isPrefixOf n ||
  (`Kernel.Proofs.Direct.SlotModel.Schedule).isPrefixOf n ||
  (`Kernel.Proofs.Direct.SlotModel.FaultDispatch).isPrefixOf n ||
  n == `Kernel.Proofs.Direct.RunGuardCold.parkNoneCert ||
  n == `Kernel.Proofs.Direct.RunGuardCold.parkPopCert

private partial def replay (src : Name) : CoreM Unit := do
  let env ← getEnv
  let dst := targetName src
  if env.contains dst then return
  let some (.thmInfo th) := env.find? src | throwError "Expected journal theorem {src}"
  for dep in th.value.getUsedConstants do
    if selected dep then
      if let some (.thmInfo sub) := env.find? dep then
        if sub.type.getUsedConstants.any (fun n =>
            n == ``Registry.PC.Journal.Cert || n == ``Registry.PC.Mx.Fixed ||
            n == ``Registry.PC.Journal.kept ||
            n == `Kernel.Proofs.Direct.SlotModel.Schedule.Journal.Proof) then replay dep
  let env ← getEnv
  try
    addDecl (.thmDecl {
      name := dst
      type := translated env th.type
      value := translated env th.value
      levelParams := th.levelParams })
  catch ex =>
    throwError "Checking scheduler site or store in {src} failed\n{ex.toMessageData}"

elab "scan_journal " id:ident : command => do
  let src := id.getId
  unless selected src do throwError "Expected scheduler journal, got {src}"
  liftCoreM (replay src)

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
