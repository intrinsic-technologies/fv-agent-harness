import Kernel.Proofs.NicExecQueueCaller
import Kernel.Proofs.NicExecTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Attributes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

def QueueRoute (w : InitialWorld) (e : PlatformEnv) (x y : PlatformState) : Prop :=
  (Exit w e x y ∧ y.cpu.RIP = 0x208ed0) ∨
  ∃ z, Exit w e x z ∧ z.cpu.RIP = 0x208f24 ∧ x.cpu.GPR[0].setWidth 32 ≠ 0 ∧
    Queue.AdminCall w e FlowCert.txCqBytes 0x208f91 z y

theorem QueueRoute.frame (route : QueueRoute w e x y) :
    Frame (Queue.callerKept w) x.cpu.external y.cpu.external := by
  have kept : ∀ p, Queue.callerKept w p →
      Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p := by
    intro p hp
    refine ⟨hp.1,?_⟩
    have off := hp.2
    unfold Window at off ⊢
    omega
  rcases route with ⟨failed,_⟩ | ⟨_,first,_,_,call⟩
  · exact failed.frame.mono kept
  · exact (first.frame.mono kept).trans (call.frame.mono fun _ hp => Queue.callerOutside hp)

theorem QueueRoute.ready (route : QueueRoute w e x y) : NicBar.Ready w e y := by
  rcases route with ⟨failed,_⟩ | ⟨_,_,_,_,call⟩
  · exact failed.ready
  · obtain ⟨_,_,entry⟩ := call.entry
    exact entry.ready

theorem QueueRoute.call (route : QueueRoute w e x y) (pc : y.cpu.RIP ≠ 0x208ed0) :
    x.cpu.GPR[0].setWidth 32 ≠ 0 ∧
      ∃ a, FlowCert.SubmitStart w e FlowCert.txCqBytes 0x208f91 a y ∧
        a.cpu.GPR[5] = 0x123ffd0 ∧ a.cpu.GPR[14] = x.cpu.GPR[14] := by
  obtain ⟨_,first,_,ok,call⟩ := route.resolve_left fun down => pc down.2
  obtain ⟨a,entry,bp,base⟩ := call.savedBase
  exact ⟨ok,a,entry,bp,base.trans (first.regs 14 (by decide) (by decide))⟩

theorem queueRoute (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x208e96) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (mac : x.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal x.cpu.external) :
    ∃ n, n ≤ 92 ∧ Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i x
      (fun _ y => StringStep x y ∧ QueueRoute w e x y) := by
  obtain ⟨n,le,test⟩ := stringPlan (sig := sig) (i := i) he h pc sp bp mac
  by_cases fail : destination (view x) = 0x208ed0
  · refine ⟨n,by omega,test.weaken ?_⟩
    rintro _ _ ⟨fields,out⟩
    exact ⟨fields,.inl ⟨out,out.pc.trans fail⟩⟩
  · refine ⟨n+26,by omega,test.bind (m := 26) ?_⟩
    rintro k z ⟨fields,out⟩
    obtain ⟨ip,ok⟩ := out.route.resolve_left fun hit => fail (out.pc.symm.trans hit)
    apply (Queue.firstAdminString (sig := sig) (i := k) he out ip).weaken
    rintro _ _ ⟨after,call⟩
    exact ⟨fields.trans after,.inr ⟨z,out,ip,ok,call⟩⟩

theorem enterQueues (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x208e96) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (mac : x.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal x.cpu.external) :
    ∃ n, n ≤ 92 ∧ Resume.PlanCost e sig (Assembly.Tick w e sig b) n i x
      (fun j y => i+n ≤ j ∧ Queue.CallerSpan w e sig i x j y ∧ QueueRoute w e x y) := by
  obtain ⟨n,le,plan⟩ := queueRoute (sig := sig) (i := i) he h pc sp bp mac
  refine ⟨n,le,(plan.history.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ q => .nicGuarded q.1)).weaken ?_⟩
  rintro j y ⟨path,lo,fields,route⟩
  exact ⟨lo,⟨fields,path,route.frame⟩,route⟩

end Kernel.Proofs.Direct.NicExec.Attributes
