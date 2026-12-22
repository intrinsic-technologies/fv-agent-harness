import Kernel.Proofs.FlowCertTransportEarlyHighArea

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs
open Lean Meta Elab Command
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem Cold.firstPush {s : Addr} (stack : Inside Workspace s 56)
    (lo : 0x62a9dc ≤ s.toNat) : BudgetSep (s + (48 + -8#64)) (64 / 8) := by
  have hi := stack.1
  change BudgetSep (s + 40) 8
  unfold BudgetSep
  rw [show (s+40).toNat = s.toNat+40 from addr_sum _ 40 (by omega)]
  omega

run_cmd do
  let src := `Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.saveAt
  let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing save sequence"
  liftTermElabM <| forallTelescope d.type fun xs res => do
    let bound := mkApp3 (mkConst ``Cold.firstPush) xs[0]! xs[5]! xs[6]!
    withLocalDeclD `first (← inferType bound) fun first => do
      let args := xs.push first
      let decl : TheoremVal := {
        name := `Kernel.Proofs.Direct.NetRun.Early.Cold.withPush, levelParams := d.levelParams
        type := ← mkForallFVars args res
        value := ← mkLambdaFVars args (d.value.beta xs) }
      addDecl (.thmDecl decl)

early_guard_full Kernel.Proofs.Direct.NetRun.Early.Cold.withPush

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.saveAt
    {s : Addr} {x : View} {entry : Addr}
    (sites : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites entry)
    (pc : x.pc = entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) (lo : 0x62a9dc ≤ s.toNat) :
    DirGuard 7 x (UserCopy.Pushed entry s x) :=
  Local.Kernel.Proofs.Direct.NetRun.Early.Cold.withPush sites pc sp stack lo
    (Cold.firstPush stack lo)

end Kernel.Proofs.Direct.NetRun.Early
