import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.RegistryPCBoundary
import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.RegistryGdtTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i k : Nat} {o : StepObs} {x : View}

theorem Rep.Wipe.Checked.beforeStore {job : Wipe} (h : Wipe.Checked w e sig job k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) := by
  apply RunMac.BeforeStore.high h.replays
  intro p v mem
  cases h with
  | ordinary hit =>
    rw [(hit.cur.raise _).journal hit.raised hit.clear] at mem
    obtain ⟨u,hu,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
    have := Wipe.bounds (Wipe.byte hit.cur.left u hu)
    omega
  | enter _ _ t =>
    have loc := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) t.trip.delivery.stores p v mem
    rw [InterruptFrame.inside] at loc
    omega
  | leave _ _ t => rw [t.trip.restore.stores] at mem; cases mem

namespace Handoff

theorem EntryCheck.beforeStore (h : EntryCheck w e sig k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  h.elim RunMac.BeforeStore.ordinary
    Wipe.Checked.beforeStore

theorem EntryCheck.tables (h : EntryCheck w e sig k a c o) : UserRun.TableFrame a c :=
  h.elim (fun g => Gdt.quiet g.1) Gdt.erase

def FramedEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => PC.framed (EntryCheck w e sig) k a c o ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a)

theorem FramedEntry.mac (h : FramedEntry w e sig k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] :=
  ⟨h.2,h.1.1.1.tracked.quiet.2.2⟩

theorem enterFramed (he : EnvValid c6iMetalLayout e)
    (strings : StringReady b)
    (arr : LoaderBoundary.Joined w e a (fun y => RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
      Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) b) :
    Resume.PlanCost e sig (FramedEntry w e sig) 516 i b
      (fun j c => Entered w e sig i b j c ∧ ServiceInput c.cpu.external ∧
        c.cpu.GPR[5] = x.regs[5]) :=
  (enterJoined (sig := sig) (i := i) he strings arr).map
    (fun _ _ _ _ _ step => ⟨⟨⟨step.1,step.1.tables⟩,step.2⟩,step.1.beforeStore⟩)

end Handoff
end Kernel.Proofs.Direct.EntryRestore
