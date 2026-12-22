import Harness.Proofs.ProcessDisclosureLanding
import Kernel.Proofs.ProcessSwitchExit
import Kernel.Proofs.ProcessBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

structure ReadReady (r : KernelRun) (row : Row) (u : Nat) (sp ret : Addr) : Prop where
  ready : SlotModel.HighCert.Ready r.world r.env (r.state u)
  segments : SlotModel.Trap.Segments (r.state u)
  caller : SysRead.Caller sp ret (view (r.state u))
  stack : SysRead.Stack sp
  ctx : SysRead.Resident (r.state u).cpu.external 1
  arg : (view (r.state u)).regs[7] = Transport.proc ProcessView.link 1
  different : ret ≠ 0x202520
  code : Kernel.Proofs.Direct.SysTransition.kernelCode (r.state u).cpu.CS
  selected : ∃ o, SysRead.Used 1 (view (r.state u)) o ∧
    SysRead.tag (r.state u).cpu.external o = 3 ∧
    (SysRead.object (r.state u).cpu.external o).toNat = row.val

structure ReadRun (r : KernelRun) (row : Row) (u v : Nat) (sp ret : Addr) : Prop where
  order : u < v
  kernel : ∀ t, u ≤ t → t < v → (r.state (t+1)).cpu.CPL = 0
  result : SlotModel.HighCert.TrapResult (fun _ => False) r.world r.env (r.state u)
    (fun y => SysRead.Post 1 sp ret (view (r.state u)) y ∧
      ProcessPipeCall.Response 1 row sp ret (view (r.state u)) y ∧
      ProcessPipeCall.Bounded (r.state u).cpu.GPR[1] y.regs[0]) (r.state v)
  code : Kernel.Proofs.Direct.SysTransition.kernelCode (r.state v).cpu.CS

variable {r : KernelRun} {row : Row} {u v l : Nat} {sp ret : Addr}

structure ReadEntry (r : KernelRun) (row : Row) (e : Event) (u : Nat) (sp ret : Addr) : Prop where
  issue : e.issue < u
  bound : u < e.resume
  ready : ReadReady r row u sp ret
  args : ProcessPipeCall.Arguments r.state e.issue (view (r.state u))

def Delivered (r : KernelRun) (e : Event) (v : Nat) : Prop :=
  Frame (UserState.Reads 1) (r.state v).cpu.external (r.state e.resume).cpu.external ∧
    (r.state e.resume).cpu.GPR[0] = (r.state v).cpu.GPR[0] ∧
    (r.state v).cpu.GPR[0] ≠ Kernel.Proofs.KernelObjects.Dispatch.kBlock

variable {k n : Nat} {e : Event}

theorem ReadEntry.land (entry : ReadEntry r row e u sp ret)
    (_boot : Booted pin r.world r.env r.initial) (_cov : r.Covered e.resume)
    (_visit : Visit r k n e) (run : ReadRun r row u v sp ret)
    (upper : v < e.resume) (delivery : Delivered r e v) :
    ReadLanding r row e u v sp ret := by
  exact ⟨entry.issue,run.order,Nat.le_of_lt upper,entry.args,entry.ready.ctx.tree,
    entry.ready.stack,run.result,delivery.1,delivery.2.1,delivery.2.2⟩

end Harness.Proofs.ProcessDisclosure.Capture
