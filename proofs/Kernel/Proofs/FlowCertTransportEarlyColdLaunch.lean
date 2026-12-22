import Kernel.Proofs.FlowCertTransportEarlyColdPlan
import Kernel.Proofs.LoaderBoundaryColdLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.launch

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

variable {r : Regs}

theorem launchCold (hb : Booted pin w e a) (start : Registry.LoaderStart w a b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r b.cpu.external) (bp : r[5] = 0x123fff0)
    (strings : EntryRestore.Handoff.StringReady b) :
    Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) 11 i b
      (fun _ c => Arrival w e b (Launch w a (view b)) c) :=
  low hb.2.1 ⟨h,start.present hb h.cpu.present⟩ strings
    (LowGuard.ofDirect (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.launch (x := view b) start pc sp saved bp))
    (.refl _) (.refl _)

end Kernel.Proofs.Direct.NetRun.Early.Cold
