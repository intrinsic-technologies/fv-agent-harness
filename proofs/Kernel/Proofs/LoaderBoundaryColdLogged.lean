import Kernel.Proofs.LoaderBoundaryColdRun
import Kernel.Proofs.NicAdminMacDuring

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry LoaderBoundary
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {model a b c : PlatformState} {i j k n : Nat} {r : Regs} {up : Bool}

theorem LoaderBoundary.AtHandoff.ofSpan
    (arr : Arrival w e b (ServiceImage w model (view b)) c)
    (hm : restricted w c.cpu.external) (metadata : Metadata.Backed b.cpu.external)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (before : PC.Before (traceWith e sig model) i) (prior : UserRun.TableFrame model b)
    (span : Span e sig (ColdEvidence w e sig) i b j c) :
    AtHandoff w e sig model i b j c := by
  have hw := arr.1.1.cpu.world
  have full := span.map (Q := ColdStep w e sig) (fun _ _ _ _ _ s => s.step hw)
  have frames := full.map (Q := LoaderStep w e sig) (fun _ _ _ _ _ s => s.1)
  obtain ⟨cover,state,_⟩ := span.traced atI cov
  exact ⟨arr,coldHandoff full metadata (arr.weaken fun _ p => p.console.handoff),hm,span,
    cover,state,before.through atI cov frames,
    frames.fold (fun _ u => UserRun.TableFrame model u) prior
      (fun _ _ _ _ old _ s => old.trans s.1.2)⟩

theorem BootPair.Reported.handoffLogged (exit : BootPair.Reported w e sig model r up k n a i b)
    (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b)
    (pre : NicAdmin.Mac.Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    Resume.PrefixPlan e sig
      (fun k x y o => Assembly.Tick w e sig model k x y o ∧ MacLog.Checks w e sig model k)
      i b (fun j c => AtHandoff w e sig model i b j c ∧ NicAdmin.Mac.Continuing w e sig model j ∧
        MacLog.At w e sig model j) := by
  have run := launchImage (i := i) (sig := sig) hb exit.kept.roles.loader exit.ready
    exit.done.restored.pc exit.done.restored.sp exit.saved bp exit.kept.roles.memory exit.kept.fs
    exit.kept.dir strings
  have pair := BootPair.planPairedWith (w := w)
    (H := fun _ d => restricted w d.cpu.external) run exit.kept.roles.domain
    (fun _ s mem => Mixed.replay s.1.1.1.1.1.1 mem)
  have logged := pre.prefix hb.1 hist exit.done.pos.covered exit.done.pos.atIndex pair.toPrefix
    (fun s => (s.1.1.step hb.1).quiet)
  apply (logged.history.map (Q := fun k x y o =>
    Assembly.Tick w e sig model k x y o ∧ MacLog.Checks w e sig model k)
    (fun _ _ _ _ _ s => ⟨coldTick ⟨⟨s.1.1.1.step hb.1,s.1.1.2⟩,s.1.2⟩,s.2⟩)).weaken
  rintro j c ⟨path,⟨arr,mem⟩,continuing,atJ⟩
  exact ⟨.ofSpan arr mem exit.kept.staging exit.done.pos.atIndex exit.done.pos.covered
    before prior (path.map fun _ _ _ _ _ s => s.1.1.1),continuing,atJ⟩

end Kernel.Proofs.Direct
