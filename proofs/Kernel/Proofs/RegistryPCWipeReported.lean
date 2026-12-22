import Kernel.Proofs.RegistryPCWipeWindow
import Kernel.Proofs.LoaderBoundaryColdInstallLogged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a b : PlatformState} {j : Nat}

theorem reportedLogged {r : Regs} {k n : Nat}
    (hb : Booted pin w e model) (exit : BootPair.Reported w e sig model r up k n a j b)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady b)
    (before : PC.Before (traceWith e sig model) j) (prior : UserRun.TableFrame model b)
    (stage : Frame Console.Staging model.cpu.external b.cpu.external)
    (pre : NicAdmin.Mac.Continuing w e sig model j) (hist : MacLog.At w e sig model j)
    (seg : UserInstr.Segments b.cpu) (logs : Journals e sig model j) (sys : UserState.System b.cpu)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up j b) :
    Resume.PrefixPlan e sig (fun t x y o =>
      Assembly.Tick w e sig model t x y o ∧ MacLog.Checks w e sig model t) j b
      (ReportLaunch w e sig model up j b) := by
  have pos := exit.done.pos
  apply (exit.scrubLogged hb bp strings before prior stage pre hist).bind
  rintro i d ⟨s,z,hand,mode,atS,input,_,_⟩
  have fields := hand.fields
  have plan := logged hb input (hand.segments seg) (hand.preUser pos.atIndex pos.prior)
    (hand.journals logs pos.atIndex) (fields.1 sys) (by rw [fields.2.debugctl,dbg])
    (hand.device hb dev) mode atS
  apply plan.weaken
  rintro m c ⟨lo,entry,next,atM⟩
  exact ⟨next,atM,s,z,i,d,hand,input,lo,entry⟩

end Kernel.Proofs.Registry.Wipe
