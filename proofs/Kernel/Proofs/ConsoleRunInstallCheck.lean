import Kernel.Proofs.ConsoleRunCopyPaired

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c b₀ : PlatformState} {k : Nat} {o : StepObs}

theorem PageStore.Checked.barFrame (h : PageStore.Checked w e sig k a c o) :
    BarFrame e sig k a := by
  cases h with
  | issue _ wit =>
    obtain ⟨_,hit,_⟩ := wit.bus
    have fr := hit.frame
    rw [(raised_fields _ _).2.2.2.2.1] at fr
    refine ⟨wit.ready.precise.ready.events,_,hit.uniform.1.ram,fr.mono ?_⟩
    intro p hp target
    unfold Ena.Config.bar0Range at hp
    rw [wit.ready.bar] at hp
    exact HighCert.Footprint.off_mmio wit.ready.cpu.world p target.footprint (.inl hp)
  | enter h t => exact quiet_bar (.enter h.toReady t)
  | leave _ t => exact quiet_bar (.leave t)

namespace Payload

def InstallCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => CopyCheck w e sig k a c o ∨ Wipe.Checked w e sig .boot k a c o

namespace InstallCheck
variable (h : InstallCheck w e sig k a c o)
include h

theorem tracked : Live.Tracked w e sig k a c o :=
  h.elim CopyCheck.tracked Wipe.Checked.tracked

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  h.elim CopyCheck.beforeStore Wipe.Checked.beforeStore

theorem mac : RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] :=
  ⟨h.beforeStore,h.tracked.quiet.2.2⟩

theorem tables : UserRun.TableFrame a c :=
  h.elim CopyCheck.tables Gdt.erase

theorem barFrame : BarFrame e sig k a := by
  rcases h with (rd | wr) | boot
  · exact Handoff.EntryCheck.barFrame (.inl rd)
  · exact wr.barFrame
  · exact boot.barFrame

theorem ring : a.cpu.CPL = 0 := h.elim CopyCheck.ring Wipe.Checked.ring

theorem control : RunControl a := h.elim CopyCheck.control Wipe.Checked.control

theorem modelReplay (hm : restricted w a.cpu.external) : BootPair.ModelReplay w e sig k a := by
  rcases h with copy | wipe
  · exact copy.modelReplay hm
  · exact wipe.modelReplay

theorem retain (hm : restricted w a.cpu.external) : restricted w c.cpu.external :=
  hm.frame (h.tracked.frame.mono fun _ hp => .inr (.inr hp))

end InstallCheck
end Payload
end Kernel.Proofs.Direct.Console
