import Kernel.Proofs.SysCallAdminXBellPlan
import Kernel.Proofs.CertificateLift
import Kernel.Proofs.NicBarLive
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.SlotModelMxcsr
import Kernel.Proofs.AssemblyAdminBell

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k : Nat} {o : StepObs}

theorem AqBellTick.frame (s : AqBellTick w e sig i a c o) (hw : valid w) :
    Frame Direct.Inputs a.cpu.external c.cpu.external := by
  cases s with
  | issue _ done =>
    exact done.frame.mono fun p hp => NicBar.regionOutside hw p (.inl (.inr (.inr hp)))
  | enter _ p =>
    exact (KernelInterruption.enter p).stable.mono fun _ => Inputs.stable hw
  | leave _ p =>
    exact (KernelInterruption.leave p).stable.mono fun _ => Inputs.stable hw

theorem AqBellTick.mxcsr (s : AqBellTick w e sig i a c o) : c.cpu.MXCSR = a.cpu.MXCSR := by
  rcases s.kernel with irq | ⟨_,_,_,done⟩
  · exact irq.mxcsr
  let x := raiseSignal (sig i) a
  letI : Bindings := bindAt e x
  have ready := done.before.raise (sig i)
  obtain ⟨_,r,site,ip,reg⟩ := done.site
  obtain ⟨v,hv,bk,_⟩ := site.raw (ready.live.cpuInput done.clear) ready.maps.mapping ready.mem
    ((raised_fields (sig i) a).2.2.2.2.2.1.trans ip) (by
      change (view (raiseSignal (sig i) a)).reg r = _
      rw [view_raise]
      exact reg)
  obtain ⟨t,issue,rfl,_⟩ := done.bus
  have eq := RunSecurity.bus_unique issue.step (show BusStep e x v from hv)
  subst v
  exact Eq.trans (congrArg (·.MXCSR) bk) ((record_mxcsr _ _ _ _).trans (raised_mxcsr a (sig i)))

theorem AqBellTick.source (s : AqBellTick w e sig i a c o) :
    a.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc ∧
      a.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
  cases s with
  | issue ip _ | enter ip _ => rw [ip]; exact ⟨by decide,by decide⟩
  | leave _ p => rw [p.trip.delivery.rip]; exact ⟨by decide,by decide⟩

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunService (Active Held Reading)
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x : PlatformState} {k h : Nat} {live : List RxCompletion} {cmd : DestroyCommand}

theorem Idle.adminKernelPlanXCertified (pre : Idle (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (cover : CoveredPrefix e sig b k)
    (a : Active e sig b h live k x) (ready : NicBar.SlotReady w e x)
    (handler : SlotModel.KernelHandler w e sig) (high : SlotModel.HighCert.Ready w e x)
    (state : SlotModel.KernelState x)
    (ip : x.cpu.RIP = 0x209e14) (reg : (view x).reg 1 = NicBar.ptr Reg.aqDb)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index + 1))
    (down : ramReadU32 x.cpu.external 0x62a9d8 = 0)
    (pending : Pending cmd (post x.nic.dev cmd)) (data : NetRun.Destroy.Bytes cmd x.cpu.external) :
    Resume.PlanCost e sig (fun t u v o => SlotModel.NetRow.AqBellTick w e sig t u v o ∧
      RunService.Preserves e sig t u v o) 1 k x (fun j y =>
      NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 k x j y ∧
      Bell w e sig 0x209e16 Reg.aqDb 0 k x j y ∧
      (∃ l, k ≤ l ∧ j = l+1 ∧
        Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) l cmd.index) ∧
      History (traceWith e sig b) (obsWith e sig b) j ∧
      NoUserReply (traceWith e sig b) (obsWith e sig b) j ∧
      x.nic.dev.adminHead ≤ y.nic.dev.adminHead ∧ Active e sig b h live j y ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external) := by
  apply (pre.aqBellPlan hb cover a ready handler high state ip reg tail pending data).weaken
  intro j y result
  have run := kernelBell result
  have start := a.scheduled.actual
  obtain ⟨issued,after,prior,head⟩ := pre.destroy_result hb start cover ip tail down pending data
    run.result (run.logs start cover)
    (.idle (by rw [← start]; exact pre.empty) a.programmed a.rxReady.toProgrammed a.rxReady.cqId)
  exact ⟨result,run,issued,after,prior,head,run.teardown a pre hb cover tail pending data⟩

end Kernel.Proofs.Direct.DmaRun
