import Harness.Proofs.ProcessDisclosureArrivals
import Harness.Proofs.ProcessDisclosureDispatch
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.RunGuardFreshReadEntry
import Kernel.Proofs.ProcessPipeCallArgs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution (traceWith)
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {e : Event} {row : Row} {k n u scan first idx : Nat} {ip ret sp : Addr}
  {a x : PlatformState} {owner : Option (Fin 16)} {idle flag : Bool}

private theorem workerAt (cov : r.Covered e.resume) (read : PipeRead r row e)
    (lo : e.issue < u) (hi : u < e.resume)
    (same : BlockFrame.Same r.state 1 e.issue u)
    (atU : traceWith r.env r.signals r.initial u = a)
    (args : ProcessPipeCall.Arguments (traceWith r.env r.signals r.initial) e.issue (view a))
    (rd : SlotModel.HighCert.Ready r.world r.env a)
    (seg : SlotModel.Trap.Segments a) (caller : SlotModel.SysRead.Caller sp ret (view a))
    (stack : SlotModel.SysRead.Stack sp) (ctx : SlotModel.SysRead.Resident a.cpu.external 1)
    (files : SlotModel.SysRead.Files r.world a.cpu.external)
    (proc : (view a).regs[7] = Transport.proc ProcessView.link 1)
    (diff : ret ≠ 0x202520) (code : Kernel.Proofs.Direct.SysTransition.kernelCode a.cpu.CS) :
    ReadEntry r row e u sp ret ∧ SlotModel.SysRead.Files r.world (r.state u).cpu.external := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have actual : r.state u = a := (sim.state (cov.mono (Nat.le_of_lt hi))).trans atU
  have issue : r.state e.issue = traceWith r.env r.signals r.initial e.issue :=
    sim.state (cov.mono (Nat.le_of_lt (Nat.lt_trans lo hi)))
  have params : ProcessPipeCall.Arguments r.state e.issue (view (r.state u)) := by
    rw [actual]
    constructor <;> rw [issue]
    · exact args.fd
    · exact args.ptr
    exact args.len
  have selected := selectedAt (u := u) read params same.index same.fields
  refine ⟨⟨lo,hi,?_,params⟩,?_⟩
  · rw [← actual] at rd seg caller ctx proc code
    exact ⟨rd,seg,caller,stack,ctx,proc,diff,code,selected⟩
  rw [actual]
  exact files

theorem workerFresh (cov : r.Covered e.resume) (visit : Visit r k n e)
    (read : PipeRead r row e) :
    PhysicalEntry LiveQueueVisits r.world r.env r.signals r.initial e.issue 1 ∧
    ∃ len ip u, IssuedCall r.world r.env r.signals r.initial e.issue 1 len ip ∧
      ProcessFiles.Arrived r.world r.env r.signals r.initial e.issue 1 ip 0 u
        (traceWith r.env r.signals r.initial u) ∧
      (∀ z, e.issue < z → z < u → (r.state z).cpu.RIP ≠ 0x200cae) ∧
      ReadEntry r row e u 0x123fee0 0x200cae ∧ SlotModel.SysRead.Files r.world (r.state u).cpu.external := by
  have next := visit.2.2.1
  obtain ⟨ent,len,pc,t,call,lo,hi,prior,same,arrived⟩ :=
    atArrivalPrior (r := r) (num := 0) cov visit.2.1 read.1 (by decide) next.order next.stop.1
  refine ⟨ent,len,pc,t,call,arrived,prior,?_⟩
  have args := arrived.scalar
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,caller,stack,ctx,files,proc,code,_⟩ :=
    RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd mt
  exact workerAt (r := r) (u := t) cov read lo hi same rfl
    ⟨args.fd,args.buf,args.len⟩ ready seg caller stack ctx files proc (by decide) code

theorem workerRetry (cov : r.Covered e.resume) (read : PipeRead r row e)
    (saved : ProcessSwitch.SavedIssue r.world r.env r.signals r.initial e.issue
      (roundSlot first idx) ip (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] 2 x)
    (handler : RunGuardCold.ParkHandler r.world r.env r.signals r.initial owner ret idle
      first idx flag scan x u a)
    (slot : roundSlot first idx = 1) (before : e.issue < scan) (hi : u < e.resume)
    (same : BlockFrame.Same r.state 1 e.issue u) :
    ReadEntry r row e u (retrySp idle - 56) 0x20858a ∧
      SlotModel.SysRead.Files r.world (r.state u).cpu.external := by
  have elapsed := handler.elapsed
  have lo : e.issue < u := by omega
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have nr : (r.state e.issue).cpu.GPR[0].toNat = 0 := read.1
  have issue : r.state e.issue = traceWith r.env r.signals r.initial e.issue :=
    sim.state (cov.mono (Nat.le_of_lt (Nat.lt_trans lo hi)))
  rw [issue] at nr
  obtain ⟨_,num,args,_,_⟩ := ProcessPipeCall.retryArguments saved handler
  have zero : (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] = 0 :=
    BitVec.eq_of_toNat_eq nr
  obtain ⟨ready,caller,stack,ctx,files,proc⟩ :=
    SlotModel.SysTransition.ParkHandler.readEntry handler (num.trans zero)
  rw [slot] at ctx proc
  exact workerAt (r := r) cov read lo hi same handler.facts.actual args ready
    handler.facts.segments caller stack ctx files proc (by decide)
    (SlotModel.SysTransition.parkCode handler.facts)

end Harness.Proofs.ProcessDisclosure.Capture
