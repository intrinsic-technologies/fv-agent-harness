import Kernel.Proofs.ProcessFileBytesNetPayload
import Kernel.Proofs.ProcessFileBytesNetInodes
import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessOutsideDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall OutsideS)
open SlotModel.NetRow (serviceSlot RxResident rxCallCutOfEntry RxCallTick rxApart)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1050000

namespace Net
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n t : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem combine {a c : PlatformState}
    (left : Frame ProcessOutside.Send.Inodes a.cpu.external c.cpu.external)
    (right : PoolFrame a c) (u : ProcessView.Files.Inode) :
    Frame (Region u) a.cpu.external c.cpu.external := by
  intro p hp
  rcases hp with header | blocks | data
  · apply left
    unfold ProcessOutside.Send.Inodes Window
    unfold Window at header
    omega
  · apply left
    unfold ProcessOutside.Send.Inodes Window
    unfold Window at blocks
    omega
  exact right p data

theorem transmit (resume : ResumeAnswer) (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 34)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (cov : CoveredPrefix e sig b t) (adj : Adjacent (traceWith e sig b) j t) :
    Backward (traceWith e sig b) (j+1) t := by
  obtain ⟨l,jl,lt,first,inodes⟩ := txInodes entry call nr svc adj
  obtain ⟨r,jr,rt,second,pool⟩ := txPool entry call nr svc adj
  rcases Nat.le_total l r with before | after
  · refine fromAnswer resume entry cov adj jl lt rfl first ?_
    exact fun u _ k lo hi =>
      combine (inodes k lo hi) (pool k lo (Nat.lt_of_lt_of_le hi before)) u
  refine fromAnswer resume entry cov adj jr rt rfl second ?_
  exact fun u _ k lo hi =>
    combine (inodes k lo (Nat.lt_of_lt_of_le hi after)) (pool k lo hi) u

theorem receive (resume : ResumeAnswer) (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (cov : CoveredPrefix e sig b t) (adj : Adjacent (traceWith e sig b) j t) :
    Backward (traceWith e sig b) (j+1) t := by
  have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have resident : RxResident e sig b j (traceWith e sig b j) := by
    intro online
    obtain ⟨_,h,_,managed⟩ := queue.1 online
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ :=
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.rxAnswerPlanGuard
      (ProcessSwitch.handlerEntry entry) call svc nr (rxCallCutOfEntry start call resident)
  obtain ⟨r,c,lo,hi,path,atC,out,stop⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1.1.1.priv) rfl entry.here.covered adj.order adj.later
  subst c
  obtain ⟨_,_,ticks⟩ := path.traced rfl entry.here.covered
  refine fromAnswer resume entry cov adj (by omega) hi rfl ⟨stop,?_⟩ ?_
  · exact fun _ ne => (OutsideS.held rxApart out.frame ne).mono fun _ hp => hp.held
  intro u _ k low high
  have step := ticks k low high
  exact Region.ofFrames step.2 (rxPool entry.here.boot.1 (RxCallTick.site step.1.1.1.tick)) u

end Net

theorem networkRow (resume : ResumeAnswer) : NonWriteRow (fun n => n = 34 ∨ n = 35) := by
  intro w e sig b j i n ip t entry call num cov adj
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  · obtain rfl := serviceSlot entry.src svc
    rcases num with tx | rx
    · exact Net.transmit resume entry call (BitVec.eq_of_toNat_eq tx) svc cov adj
    exact Net.receive resume entry call (BitVec.eq_of_toNat_eq rx) svc cov adj
  exact filePlan resume entry cov adj (ProcessOutside.refusedWithPeers entry call (.inr ⟨.inl num,svc⟩))

end Kernel.Proofs.Direct.ProcessFileBytes
