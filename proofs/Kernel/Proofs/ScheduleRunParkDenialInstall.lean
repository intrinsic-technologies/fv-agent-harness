import Kernel.Proofs.ScheduleRunParkDenialCarry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop)
open NetRun.DenialVisit (Waiting Answer AnswerFrom Transfer)
open BootPair (VisitAt)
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
  {b x : PlatformState} {u : Option (Fin 16)} {k : Nat} {v i : Fin 16} {ret : Addr}

def InstalledWaiting (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (v : Fin 16) (ret : Addr) : Resume.Post :=
  fun l y => ParkLanding w e sig b v ret l y ∧ alive y ≤ alive x ∧ KeepsWaiting x y

omit [Kernel.Proofs.NetworkConfig] in
theorem KeepsWaiting.peers {y : PlatformState} (keep : ∀ t, PeerFrame t x.cpu.external y.cpu.external) :
    KeepsWaiting x y :=
  fun t old => ⟨(keep t).state.trans old.1,old.2.peer (keep t)⟩

end Kernel.Proofs.Direct.RunGuardCold
