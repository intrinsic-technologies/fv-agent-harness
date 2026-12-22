import Kernel.Proofs.FlowCertTransportEarlyAdminJoin
import Kernel.Proofs.FlowCertTransportEarlyArmed
import Kernel.Proofs.FlowCertTransportEarlyOffline
import Kernel.Proofs.BootContinuationBeforeScrub
import Kernel.Proofs.KeyWipeBridgeLoader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open BootPair KeyHandoff RunGuardCold
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {model : PlatformState}

theorem resetTickKept (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig model)) 0 model (ResetAt w e sig model) := by
  have hist := planPairedWith (w := w)
    (H := Span e sig (PortCodec.KernelEarly w e sig) 0 model)
    (bootResetKept hb sig) (.zero _ _)
    (fun edge step past => ⟨step.logged.1.2.2,past.snoc edge step.logged.1⟩)
  apply (hist.map (Q := Kept (Assembly.Tick w e sig model))
    (fun _ _ _ _ _ step => step.1.relabel step.1.logged.1.tick)).weaken
  rintro k c ⟨post,path⟩
  obtain ⟨cov,state,_⟩ := path.traced (b₀ := model) rfl covered_zero
  obtain ⟨_,_,_,_,_,_,_,reset,_⟩ := post.1
  exact ⟨path,state,cov,post,post.mac.1.tables hb,(FlowCert.resetCases reset).1⟩

theorem bootReportKept (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) 0 b (Assembly.Slice.AtAdminReport w e sig b) := by
  apply (resetTickKept hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨p,l,a,_,_,_,ret,_,post,_,report,dev⟩
  · apply ((armedHostKept reset hb start).plan.map (Q := Kept (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ step => step.relabel (.nicRead step.logged.1))).bind
    exact fun armed => adminPathKept hb sig armed
  obtain ⟨t,lo,hi,pre⟩ := post.report
  obtain ⟨_,_,files,back,cur,before,strings,_⟩ := reset.post
  exact .here ⟨false,⟨⟨p,l,a,t,ret,lo,hi,pre,_,_,report⟩,files,back,strings,before,reset.tables,
    .offline cur dev,cur.fresh.hist,DmaRun.BootDevice.reset hb reset.early report dev⟩,
    resetCpu hb reset,resetStage hb reset⟩

end Kernel.Proofs.Direct.NetRun.Early
