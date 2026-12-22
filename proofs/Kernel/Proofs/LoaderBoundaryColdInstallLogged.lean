import Kernel.Proofs.LoaderBoundaryColdLogged
import Kernel.Proofs.ConsoleRunCheckedCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry LoaderBoundary
open EntryRestore.Handoff (StringReady)
open NicAdmin.Mac (Continuing)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 290000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {model a b c : PlatformState} {i j k n : Nat} {r : Regs} {up : Bool}

theorem LoaderBoundary.AtHandoff.toScrubLogged (h : AtHandoff w e sig model i b j c)
    (hb : Booted pin w e model)
    (online : Console.OnlineStatus (traceWith e sig model) (obsWith e sig model) j up)
    (pre : Continuing w e sig model j) (hist : MacLog.At w e sig model j) :
    Resume.PrefixPlan e sig
      (fun k x y o => Assembly.Tick w e sig model k x y o ∧ MacLog.Checks w e sig model k)
      j c (fun l d => ScrubInput w e sig model j c up l d ∧ Continuing w e sig model l ∧
        MacLog.At w e sig model l) := by
  obtain ⟨x,_,bp,arr⟩ := h.handoff.parent h.console
  obtain ⟨init,_,files⟩ := h.console.consoleInitial
  have run := Console.Payload.checkedCall hb arr h.state h.covered
    online hist h.domain
  have path := pre.prefix hb.1 hist h.covered h.state run.toPrefix (fun step => step.mac)
  apply (path.map (Q := fun k x y o =>
    Assembly.Tick w e sig model k x y o ∧ MacLog.Checks w e sig model k)
    (fun _ _ _ _ _ step => ⟨step.1.tick,step.2⟩)).weaken
  rintro l d ⟨⟨s,u,scrub,service,reg⟩,mode,cursor⟩
  have fr := installedFrame scrub
  exact ⟨⟨⟨s,u,scrub⟩,service,reg.trans bp,installedParent scrub,fr,
    init.console hb.1 fr,handoffTables files hb.1 fr,scrub.before h.before,scrub.tables h.tables⟩,
    mode,cursor⟩

theorem BootPair.Reported.scrubLogged (exit : BootPair.Reported w e sig model r up k n a i b)
    (hb : Booted pin w e model) (bp : r[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b)
    (_stage : Frame Console.Staging model.cpu.external b.cpu.external)
    (pre : Continuing w e sig model i) (hist : MacLog.At w e sig model i) :
    Resume.PrefixPlan e sig
      (fun k x y o => Assembly.Tick w e sig model k x y o ∧ MacLog.Checks w e sig model k)
      i b (fun l d => ∃ j c, AtHandoff w e sig model i b j c ∧
        Continuing w e sig model j ∧ MacLog.At w e sig model j ∧
        ScrubInput w e sig model j c up l d ∧ Continuing w e sig model l ∧
        MacLog.At w e sig model l) := by
  apply (exit.handoffLogged hb bp strings before prior pre hist).bind
  rintro j c ⟨h,mode,cursor⟩
  have online := h.online exit.ready exit.done.pos.atIndex exit.done.pos.covered exit.done.status
  exact (h.toScrubLogged hb online mode cursor).weaken fun post =>
    ⟨j,c,h,mode,cursor,post⟩

end Kernel.Proofs.Direct
