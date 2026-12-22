import Kernel.Proofs.RunGuardAnswerBranches
import Kernel.Proofs.ScheduleRunParkCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerFrame PeerImage UserResources)
open Schedule (Logged StartDetail ChangeDetail)
open SlotModel (Selected KernelState KernelChecked)
open SlotModel.Schedule (SameSlot PeerChanged LoadSite ScanFrame ChangeBytes StartupBytes
  InstallBytes IdleChosen keep_owner peer_from_pick load_unowned install_slot_logged carry_prior
  stateWord current slot_different)
open SlotModel.SysTransition (slotNum slotWord)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 410000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {v i : Fin 16} {ret : Addr}

theorem ParkFacts.selectedAt (p : ParkFacts w e sig b (some i) ret false k x)
    (kernel : KernelState x)
    (guard : SlotModel.Schedule.owner x.cpu.external = slotWord (some i)) :
    Selected w e i x ∧ SlotModel.Schedule.owner x.cpu.external = (slotNum i).setWidth 32 ∧
    current x.cpu.external = (slotNum i).setWidth 32 := by
  have word := (by decide +kernel : ∀ j : Fin 16,
    (slotNum j).setWidth 32 = slotWord (some j)) i
  exact ⟨⟨p.ready,kernel,p.system,p.image,p.cr3,p.common.memory,p.off⟩,
    guard.trans word.symm,p.root.cur.trans word.symm⟩

theorem ParkFacts.clearSource (p : ParkFacts w e sig b none ret false k x)
    (kernel : KernelState x) : RetrySource w e sig b (UserResources w) k x :=
  ⟨p.boot,p.edges,p.seen,p.ready,kernel,p.system,p.off,p.data,p.prior,p.cr3,p.root,p.clearOwner,
    p.image,p.peers,p.common,p.registered,p.covered,p.actual,p.available,p.resources⟩

end Kernel.Proofs.Direct.RunGuardCold
