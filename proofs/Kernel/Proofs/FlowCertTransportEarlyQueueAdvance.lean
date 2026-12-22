import Kernel.Proofs.FlowCertTransportEarlyQueueRoute
import Kernel.Proofs.NicExecDirectionQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxCqResult
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxDepth
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxSqResult
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txCqResult
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txDepth
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txSqResult

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {dest testPC : Addr} {id : BitVec 16}

theorem cqAdvanceStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack id b.cpu.external)
    (check : DirGuard 2 (view b) (NicAdmin.Probe.Branch (resultPC (view b) 0x208ed0 testPC) (view b)))
    (verify : ∀ {y : View}, y.pc = testPC → y.regs[5] = 0x123ffd0 →
      memLoad y.ram 0x123fee2 16 = 256 → DirGuard 3 y (NicExec.Queue.Depth dest y)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 5 i b (fun _ c => StringStep b c ∧ NicExec.Queue.Advance w e dest b c) := by
  apply advanceStringKept he h
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  rw [resultPC,ite_eq_right nz] at check
  refine check.bind (m := 3) ?_
  intro y result
  have base : y.regs[5] = 0x123ffd0 := by rw [result.regs]; exact bp
  have word : memLoad y.ram 0x123fee2 16 = 256 := by rw [result.ram]; exact reply.depth
  apply (verify result.pc base word).weaken
  intro z out
  refine ⟨out.pc,?_,out.ram.trans result.ram⟩
  rw [out.regs]
  have eq : b.cpu.GPR = y.regs := result.regs.symm
  rw [eq]
  exact keepId y 256

theorem failureStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f91 ∨ b.cpu.RIP = 0x209028 ∨ b.cpu.RIP = 0x20909d ∨
      b.cpu.RIP = 0x209134) (fail : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ NicExec.Queue.Advance w e 0x208ed0 b c) := by
  apply branchStringKept he h
  have zero : (view b).regs[0].setWidth 32 = 0 := fail
  rcases pc with txc | txs | rxc | rxs
  · simpa only [resultPC,ite_eq_left zero] using Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txCqResult (x := view b) txc
  · simpa only [resultPC,ite_eq_left zero] using Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txSqResult (x := view b) txs
  · simpa only [resultPC,ite_eq_left zero] using Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxCqResult (x := view b) rxc
  · simpa only [resultPC,ite_eq_left zero] using Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxSqResult (x := view b) rxs

theorem afterTxCqStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f91) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack 0 b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 24 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.NextCall w e FlowCert.txSqBytes 0x209028 b c) := by
  refine (cqAdvanceStringKept (dest := 0x208fab) he h bp ok reply
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txCqResult (x := view b) pc) Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txDepth).bind (m := 19) ?_
  rintro j a ⟨fields,out⟩
  apply (entryStringKept (txSqEntryKept he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp) (out.stack reply).index)).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterTxSqStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209028) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 18 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.NextCall w e FlowCert.rxCqBytes 0x20909d b c) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.txSqResult (x := view b) pc
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  rw [resultPC,ite_eq_right nz] at cert
  refine (branchStringKept he h cert).bind (m := 16) ?_
  rintro j a ⟨fields,out⟩
  apply (entryStringKept (rxCqEntryKept he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp))).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterRxCqStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x20909d) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack 1 b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 24 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.NextCall w e FlowCert.rxSqBytes 0x209134 b c) := by
  refine (cqAdvanceStringKept (dest := 0x2090b7) he h bp ok reply
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxCqResult (x := view b) pc) Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxDepth).bind (m := 19) ?_
  rintro j a ⟨fields,out⟩
  apply (entryStringKept (rxSqEntryKept he out.ready out.pc ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp) (out.stack reply).index)).weaken
  exact fun next => ⟨fields.trans next.1,out.call next.2⟩

theorem afterRxSqStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209134) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ NicExec.Queue.Advance w e 0x20913c b c) := by
  apply branchStringKept he h
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  simpa only [resultPC,ite_eq_right nz] using Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Queue.rxSqResult (x := view b) pc

end Kernel.Proofs.Direct.NetRun.Early
