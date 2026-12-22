import Kernel.Proofs.FlowCertTransportEarlyConsoleChecks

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
  {a b c : PlatformState} {i k n : Nat} {Q : View → Prop} {o : StepObs}

theorem start (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b) (mb : Mapped b)
    (pc : b.cpu.RIP = 0x208158) (sp : b.cpu.GPR[4] = 0x123ffd0)
    (di : b.cpu.GPR[7] = Wipe.page.linear) :
    Resume.PlanCost e sig (Kept (EntryCheck w e sig)) 516 i b (Entered w e sig i b) := by
  have cert := Early.Checked.EntryRestore.Handoff.prepare (x := view b) pc sp
  apply ((timed (i := i) (sig := sig) he h cert).map (Q := Kept (EntryCheck w e sig))
    (fun _ _ _ _ _ g => g.relabel (.inl g.logged.1))).bind (m := 513)
  intro k a ha
  have pre := before ha mb di
  apply ((Wipe.plan (k := k) (sig := sig) he pre.ready pre.cur).map
    (Q := Kept (EntryCheck w e sig)) (fun _ _ _ _ _ g => (repBudget g).relabel (.inr g))).bind (m := 1)
  intro l d wipe
  have tail := Early.Checked.Borrow.page_base (x := view d) wipe.1.ip
  exact ((timed he wipe.1.ready tail).map (Q := Kept (EntryCheck w e sig))
    (fun _ _ _ _ _ g => g.relabel (.inl g.logged.1))).weaken (fun last => rewind pre wipe last)

end Kernel.Proofs.Direct.NetRun.Early.Install
