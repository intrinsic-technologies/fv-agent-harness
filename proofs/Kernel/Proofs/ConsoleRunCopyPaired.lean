import Kernel.Proofs.ConsoleRunEffects
import Kernel.Proofs.ConsoleRunStoreFrame
import Kernel.Proofs.EntryRestoreHandoffJournal
import Kernel.Proofs.BootContinuationPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n : Nat} {o : StepObs} {R : Resume.Post}

theorem PageStore.Checked.ring (h : PageStore.Checked w e sig k a c o) : a.cpu.CPL = 0 := by
  cases h with
  | issue _ wit => exact wit.ready.cpu.core.priv
  | enter ready _ => exact ready.cpu.core.priv
  | leave _ t => exact NicExec.Quiet.ring (.leave t)

theorem PageStore.Checked.control (h : PageStore.Checked w e sig k a c o) : RunControl a := by
  cases h with
  | issue op wit =>
    refine ⟨?_,wit.ready.cpu.masked⟩
    intro _
    change inText (view a).pc
    rw [wit.same.pc,wit.ip]
    exact op.site.bytes.1
  | enter ready t => exact ⟨fun _ => t.paused.restore.text,ready.cpu.masked⟩
  | leave _ t =>
    refine ⟨?_,t.paused.masked⟩
    intro _
    have ip : a.cpu.RIP = 0x207290 := t.paused.rip
    rw [ip]
    unfold inText
    decide

namespace Payload.CopyCheck
variable (h : CopyCheck w e sig k a c o)
include h

theorem ring : a.cpu.CPL = 0 :=
  h.elim (fun rd => Handoff.EntryCheck.ring (.inl rd)) PageStore.Checked.ring

theorem control : RunControl a :=
  h.elim (fun rd => Handoff.EntryCheck.control (.inl rd)) PageStore.Checked.control

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  h.elim RunMac.BeforeStore.ordinary PageStore.Checked.beforeStore

theorem tables : UserRun.TableFrame a c :=
  h.elim (fun g => Gdt.quiet g.1) PageStore.Checked.tables

theorem runEdge : RunEdge w e sig k a c o := .live h.tracked

theorem modelReplay (hm : restricted w a.cpu.external) : BootPair.ModelReplay w e sig k a :=
  h.elim (fun rd => Handoff.EntryCheck.modelReplay (.inl rd)) (fun wr => wr.trace.modelReplay hm)

end Payload.CopyCheck
end Kernel.Proofs.Direct.Console
