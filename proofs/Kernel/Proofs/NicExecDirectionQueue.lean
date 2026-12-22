import Kernel.Proofs.NicExecDirectionAttribute
import Kernel.Proofs.NicExecPostRx
import Kernel.Proofs.EntryRestoreStringStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.Queue.txCqResult
boundary_direction NicExec.Queue.txSqResult
boundary_direction NicExec.Queue.rxCqResult
boundary_direction NicExec.Queue.rxSqResult
boundary_direction NicExec.Queue.txDepth
boundary_direction NicExec.Queue.rxDepth

end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Nat}

theorem failureString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f91 ∨ b.cpu.RIP = 0x209028 ∨ b.cpu.RIP = 0x20909d ∨
      b.cpu.RIP = 0x209134) (fail : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ Advance w e 0x208ed0 b c) := by
  apply branchString he h
  have zero : (view b).regs[0].setWidth 32 = 0 := fail
  rcases pc with txc | txs | rxc | rxs
  · simpa only [resultPC,ite_eq_left zero] using LoaderBoundary.Direction.Checked.NicExec.Queue.txCqResult (x := view b) txc
  · simpa only [resultPC,ite_eq_left zero] using LoaderBoundary.Direction.Checked.NicExec.Queue.txSqResult (x := view b) txs
  · simpa only [resultPC,ite_eq_left zero] using LoaderBoundary.Direction.Checked.NicExec.Queue.rxCqResult (x := view b) rxc
  · simpa only [resultPC,ite_eq_left zero] using LoaderBoundary.Direction.Checked.NicExec.Queue.rxSqResult (x := view b) rxs

theorem afterTxCqString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f91) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack 0 b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 24 i b
      (fun _ c => StringStep b c ∧ NextCall w e FlowCert.txSqBytes 0x209028 b c) := by
  refine (cqAdvanceString (dest := 0x208fab) he h bp ok reply
    (LoaderBoundary.Direction.Checked.NicExec.Queue.txCqResult (x := view b) pc) LoaderBoundary.Direction.Checked.NicExec.Queue.txDepth).bind (m := 19) ?_
  rintro j a ⟨fields,out⟩
  apply (entryString (txSqProtected he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp) (out.stack reply).index)).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterTxSqString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209028) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 18 i b
      (fun _ c => StringStep b c ∧ NextCall w e FlowCert.rxCqBytes 0x20909d b c) := by
  have cert := LoaderBoundary.Direction.Checked.NicExec.Queue.txSqResult (x := view b) pc
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  rw [resultPC,ite_eq_right nz] at cert
  refine (branchString he h cert).bind (m := 16) ?_
  rintro j a ⟨fields,out⟩
  apply (entryString (rxCqProtected he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp))).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterRxCqString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x20909d) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack 1 b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 24 i b
      (fun _ c => StringStep b c ∧ NextCall w e FlowCert.rxSqBytes 0x209134 b c) := by
  refine (cqAdvanceString (dest := 0x2090b7) he h bp ok reply
    (LoaderBoundary.Direction.Checked.NicExec.Queue.rxCqResult (x := view b) pc) LoaderBoundary.Direction.Checked.NicExec.Queue.rxDepth).bind (m := 19) ?_
  rintro j a ⟨fields,out⟩
  apply (entryString (rxSqProtected he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp) (out.stack reply).index)).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterRxSqString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209134) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ Advance w e 0x20913c b c) := by
  apply branchString he h
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  simpa only [resultPC,ite_eq_right nz] using LoaderBoundary.Direction.Checked.NicExec.Queue.rxSqResult (x := view b) pc

end Kernel.Proofs.Direct.NicExec.Queue
