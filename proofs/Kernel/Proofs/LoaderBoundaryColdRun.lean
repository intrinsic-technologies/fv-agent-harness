import Kernel.Proofs.LoaderBoundaryColdThree
import Kernel.Proofs.LoaderBoundaryColdPrefix
import Kernel.Proofs.BootContinuationReportPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {model a b : PlatformState} {i k n : Nat} {r : Regs} {up : Bool}

namespace LoaderBoundary

theorem launchImage (hb : Booted pin w e model) (start : LoaderStart w model b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r b.cpu.external) (bp : r[5] = 0x123fff0)
    (mem : BootMemory b.cpu.external) (fs : FsRun.BootState w b.cpu.external)
    (dir : FsRun.WorkDir b.cpu.external) (strings : StringReady b) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (ServiceImage w model (view b)) c) := by
  refine ColdEvidence.append (launchValidateCold hb start h pc sp saved bp mem fs strings).plan ?_
  rintro j c y linked ready ⟨x,launch,validation,data⟩ mt fr
  exact ColdEvidence.throughRoles hb.2.1 linked ready launch dir ⟨validation,data⟩ mt fr

theorem launchHandoff (hb : Booted pin w e model) (start : LoaderStart w model b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r b.cpu.external) (bp : r[5] = 0x123fff0)
    (mem : BootMemory b.cpu.external) (fs : FsRun.BootState w b.cpu.external)
    (dir : FsRun.WorkDir b.cpu.external) (strings : StringReady b)
    (hm : restricted w b.cpu.external) (metadata : Metadata.Backed b.cpu.external)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (before : PC.Before (traceWith e sig model) i) (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (AtHandoff w e sig model i b) :=
  ColdEvidence.service hb.1 (launchImage hb start h pc sp saved bp mem fs dir strings)
    hm metadata atI cov before prior

end LoaderBoundary

namespace BootPair.Reported
open LoaderBoundary

variable (exit : Reported w e sig model r up k n a i b)
include exit

theorem handoff (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (AtHandoff w e sig model i b) :=
  launchHandoff hb exit.kept.roles.loader exit.ready exit.done.restored.pc
    exit.done.restored.sp exit.saved bp exit.kept.roles.memory exit.kept.fs exit.kept.dir strings
    exit.kept.roles.domain exit.kept.staging exit.done.pos.atIndex exit.done.pos.covered before prior

theorem scrub (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b)
    (stage : Frame Console.Staging model.cpu.external b.cpu.external)
    (pre : NicAdmin.Mac.Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b
      (fun l d => ∃ j c, AtHandoff w e sig model i b j c ∧ ScrubInput w e sig model j c up l d) := by
  apply (exit.handoff hb bp strings before prior).bind
  intro j c h
  apply (h.install hb stage exit.ready exit.done.pos.atIndex exit.done.pos.covered
    exit.done.status pre hist).plan.weaken
  exact fun post => ⟨j,c,h,post⟩

end BootPair.Reported
end Kernel.Proofs.Direct
