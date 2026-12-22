import Kernel.Proofs.HighCertPresent
import Kernel.Proofs.SlotModelService

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop}
  {o : StepObs} {t : BusCpu} {eff : Effect}

theorem stableMatch (hw : valid w) (mt : Matches x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external) :
    Direct.HighCert.Matches (fun _ => False) x (view a) :=
  ⟨mt.pc,mt.regs,mt.flags,
    fr.mono fun _ hp => Direct.HighCert.Support.stable hw hp (fun _ h => h)⟩

theorem stableIssue (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (issue : Issued e (raiseSignal (sig k) b) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) b) t c o) :
    Frame (Resume.StableByte w) (eff.apply x).ram c.cpu.external := by
  have written : Frame (Resume.StableByte w) (eff.write.ram x.ram) (eff.write.ram b.cpu.external) := by
    cases eff.write with
    | none => exact fr
    | store a v => exact fr.storeBoth a v
  have actual : t.external.ram = eff.write.ram b.cpu.external := by
    rw [issue.ram,(raised_fields (sig k) b).2.2.2.2.1]
  rw [← actual] at written
  exact written.trans (svc.frame.mono fun _ hp => hp.2)

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
