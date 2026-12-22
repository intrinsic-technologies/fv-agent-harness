import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.VisitRandomCallAnswer
import Kernel.Proofs.VisitReadFreshQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkedCaller AnswerReady)
open RunGuardCold.Fresh (FreshKeep Replied)
open Assembly.Slice (UserResources RetryNumber)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (HeldBytes)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant PhysicalTick)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j n cost : Nat} {i v : Fin 16} {ip : Addr}

def ReplyCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t c m a, j < t ∧ t < m ∧ m ≤ l ∧ s t = c ∧ Replied w e sig b j i ip t c ∧
    (∀ v, v ≠ i → Frame (HeldBytes v) (s j).cpu.external a.cpu.external) ∧
    ((c.cpu.GPR[0] = kBlock ∧ ParkedCaller w e sig b i m a ∧
      SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 a) ∨
     (c.cpu.GPR[0] ≠ kBlock ∧ AnswerReady w e sig b (UserResources w) i c.cpu.GPR[0] m a ∧
      SavedIssue w e sig b j i ip c.cpu.GPR[0] 1 a))

theorem repliedCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (eligible : RetryNumber (regRax (traceWith e sig b j).cpu))
    (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (Replied w e sig b j i ip))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ReplyCut w e sig b j i ip l := by
  obtain ⟨t,c,long,hi,path,actual,rp⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
  have atC := (path.traced (b₀ := b) rfl entry.here.covered).1
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call pos long eligible block
    have frame : Frame (FreshKeep i) (traceWith e sig b j).cpu.external c.cpu.external :=
      (ent.frame.mono fun _ hp => hp.1).trans keep
    obtain ⟨m,d,lo,upper,_,_,park,saved,fr⟩ := byUser (blockTrace call.start rp ready)
      (fun s => s.raw.kernel.priv.1) actual atC hi user
    exact ⟨t,c,m,d,by omega,by omega,upper,actual,rp,
      fun _ ne => (FreshKeep.held frame ne).trans (fr.peer _ ne),.inl ⟨block,park,saved⟩⟩
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp long block
  obtain ⟨m,d,lo,upper,_,_,pick,res,fr⟩ :=
    byUser ans (fun s => (s.guarded entry.here.boot.1).priv) actual atC hi user
  exact ⟨t,c,m,d,by omega,by omega,upper,actual,rp,fun _ ne => FreshKeep.held fr ne,
    .inr ⟨block,pick.ready pos res,SavedIssue.pick pick⟩⟩

theorem scalarCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0 ∨ regRax (traceWith e sig b j).cpu = 1)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ReplyCut w e sig b j i ip l := by
  have physical : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  rcases nr with rd | wr
  · obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitRead.readRepliedLocal physical call rd
    exact repliedCut entry call (by rw [rd]; unfold RetryNumber; decide) pos
      (plan.weaken fun out => out.2.1) lt user
  obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VisitWrite.repliedLocal physical call wr
  exact repliedCut entry call (by rw [wr]; unfold RetryNumber; decide) pos
    (plan.weaken fun out => out.2.1) lt user

end Kernel.Proofs.Direct.ProcessSwitch
