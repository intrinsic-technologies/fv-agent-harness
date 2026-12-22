import Kernel.Proofs.FlowCertTransportEarlyConsoleStart
import Kernel.Proofs.EntryRestoreAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open EntryRestore EntryRestore.Rep NicExec Kernel.Proofs.Registry
open EntryRestore.Handoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i : Nat} {x y : View} {o r : StepObs}

theorem callRoles (he : EnvValid c6iMetalLayout e)
    (ready : HighCert.Ready w e b)
    (strings : StringReady b) (call : RoleLoader.Handoff x y)
    (service : ServiceInput y.ram) (metadata : Metadata.Backed y.ram)
    (mt : Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.PlanCost e sig (Kept (EntryCheck w e sig)) 516 i b
      (fun j c => Entered w e sig i b j c ∧ ServiceInput c.cpu.external ∧
        c.cpu.GPR[5] = x.regs[5]) := by
  have srv := service.stable ready.cpu.world fr
  have backing := Metadata.frame metadata (fr.mono fun _ hp => Wipe.stable hp ready.cpu.world)
  have actual := strings.mapped ready srv backing
  have regs (k : Fin 32) : b.cpu.GPR[k] = y.regs[k] :=
    congrArg (fun t : X86.Runtime.Array 32 Addr => t[k]) mt.regs
  apply (Install.start (i := i) (sig := sig) he ready.toReady actual (mt.pc.trans call.pc)
    ((regs 4).trans call.sp) ((regs 7).trans call.arg)).weaken
  exact fun post => ⟨post,post.service srv,post.bp.trans ((regs 5).trans call.bp)⟩

theorem callJoined (he : EnvValid c6iMetalLayout e)
    (strings : StringReady b)
    (arr : LoaderBoundary.Joined w e a (fun y => RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
      Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) b) :
    Resume.PlanCost e sig (Kept (EntryCheck w e sig)) 516 i b
      (fun j c => Entered w e sig i b j c ∧ ServiceInput c.cpu.external ∧
        c.cpu.GPR[5] = x.regs[5]) := by
  obtain ⟨links,_,_,⟨call,srv,_,metadata⟩,mt,fr⟩ := arr
  exact callRoles he links.toHigh strings call srv metadata mt.direct fr

theorem entryPlan {k : Nat} {start : PlatformState} (hb : Booted pin w e b)
    (arr : LoaderBoundary.Arrival w e start (fun y =>
      RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
        Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) a) :
    Resume.PlanCost e sig (Kept (EntryCheck w e sig)) 516 k a (fun j d =>
      Span e sig (FramedEntry w e sig) k a j d ∧ Entered w e sig k a j d ∧
        ServiceInput d.cpu.external ∧ d.cpu.GPR[5] = x.regs[5]) := by
  have path := callJoined (sig := sig) (i := k) hb.2.1 arr.2 arr.1
  apply path.history.weaken
  rintro j d ⟨steps,_,post⟩
  refine ⟨?_,post⟩
  exact steps.map fun _ _ _ _ _ h =>
    ⟨⟨⟨h.logged.1,h.logged.1.tables⟩,h.logged.2⟩,h.logged.1.beforeStore⟩

end Kernel.Proofs.Direct.NetRun.Early.Install
