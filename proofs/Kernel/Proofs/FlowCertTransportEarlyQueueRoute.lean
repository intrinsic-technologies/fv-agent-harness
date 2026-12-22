import Kernel.Proofs.FlowCertTransportEarlyNestedSubmit
import Kernel.Proofs.NicExecQueueLaunch
import Kernel.Proofs.FlowCertTransportEarlyAttrReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open NicExec.Attributes (destination QueueRoute)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Attributes.run

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {ret prior base value : Addr} {cmd : ByteArray} {m : Ram}

theorem enterAdminStringKept (he : EnvValid c6iMetalLayout e)
    (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.NextCall w e cmd ret b c)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) (n+10) i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.AdminCall w e cmd ret b c) := by
  refine plan.bind ?_
  rintro k a ⟨fields,next⟩
  obtain ⟨_,entry⟩ := next.called
  apply (submitEnterKept he entry).weaken
  exact fun start => ⟨fields.trans start.1,a,next,start.2⟩

theorem firstAdminStringKept (he : EnvValid c6iMetalLayout e) (out : Attributes.Exit w e a b)
    (pc : b.cpu.RIP = 0x208f24) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 26 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.AdminCall w e FlowCert.txCqBytes 0x208f91 b c) := by
  apply enterAdminStringKept (n := 16) he
  apply (firstCallStringKept he out.ready pc out.sp out.bp).weaken
  rintro _ _ ⟨fields,entry⟩
  exact ⟨fields,⟨b,entry⟩,entry.regs,entry.frame⟩

theorem stringPlanKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208e96) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (mac : b.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal b.cpu.external) :
    ∃ n, n ≤ 66 ∧
      Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b (fun _ c => StringStep b c ∧ Attributes.Exit w e b c) := by
  obtain ⟨n,le,cert⟩ := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.Attributes.run (x := view b) pc sp bp mac
  refine ⟨n,le,(pcHistory (guarded (i := i) (sig := sig) he h.toReady cert.direction)).weaken ?_⟩
  rintro j c ⟨path,_,step,live,y,out,hc,stable⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p)
      b.cpu.external c.cpu.external :=
    Frame.trans (out.frame.mono fun _ hp => hp.2) (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  exact ⟨step,readyAfter h quiet live tables,hc.pc.trans out.pc,by rw [regs]; exact out.sp,
    by rw [regs]; exact out.bp,by rw [regs]; exact out.keep,frame⟩

theorem queueRouteKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x208e96) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (mac : x.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal x.cpu.external) :
    ∃ n, n ≤ 92 ∧ Resume.PlanCost e sig (Kept (Guarded w e sig)) n i x
      (fun _ y => StringStep x y ∧ QueueRoute w e x y) := by
  obtain ⟨n,le,test⟩ := stringPlanKept (sig := sig) (i := i) he h pc sp bp mac
  by_cases fail : destination (view x) = 0x208ed0
  · refine ⟨n,by omega,test.weaken ?_⟩
    rintro _ _ ⟨fields,out⟩
    exact ⟨fields,.inl ⟨out,out.pc.trans fail⟩⟩
  · refine ⟨n+26,by omega,test.bind (m := 26) ?_⟩
    rintro k z ⟨fields,out⟩
    obtain ⟨ip,ok⟩ := out.route.resolve_left fun hit => fail (out.pc.symm.trans hit)
    apply (firstAdminStringKept (sig := sig) (i := k) he out ip).weaken
    rintro _ _ ⟨after,call⟩
    exact ⟨fields.trans after,.inr ⟨z,out,ip,ok,call⟩⟩

theorem enterQueuesKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x208e96) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (mac : x.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal x.cpu.external) :
    ∃ n, n ≤ 92 ∧ Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) n i x
      (fun j y => i+n ≤ j ∧ Queue.CallerSpan w e sig i x j y ∧ QueueRoute w e x y) := by
  obtain ⟨n,le,plan⟩ := queueRouteKept (sig := sig) (i := i) he h pc sp bp mac
  refine ⟨n,le,((pcHistory plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => q.relabel (.nicGuarded q.logged.1))).weaken ?_⟩
  rintro j y ⟨path,lo,fields,route⟩
  exact ⟨lo,⟨fields,path,route.frame⟩,route⟩

end Kernel.Proofs.Direct.NetRun.Early
