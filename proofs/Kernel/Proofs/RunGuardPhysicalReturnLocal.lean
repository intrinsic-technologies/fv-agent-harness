import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.RunGuardPhysicalRankVisit

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (UserResources PeerFrame LaterUser)
open SlotModel.SysTransition (ExitRecord procWord)
open SlotModel.Schedule (FreshStep FreshVisit RestartVisit)
open NetRun.DenialVisit (Answer using_of_user)
open Schedule (Logged)
open Registry.PC.ReturnJournal (Extra)
open SlotModel.SysTransition (SavedFrame CanResume)
open ReturnLog (TransferFrame savedPlan freshPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b x : PlatformState} {ret ip sp : Addr} {i : Fin 16}

structure RankedKeep (x y : PlatformState) : Prop where
  endpoint : ParkEndpoint x y
  saved : Frame (SavedFrame 0) x.cpu.external y.cpu.external

theorem RankedKeep.trans {y z : PlatformState} (h : RankedKeep x y) (next : RankedKeep y z) :
    RankedKeep x z := ⟨h.endpoint.trans next.endpoint,h.saved.trans next.saved⟩

theorem serviceSavedImage {m n : Ram}
    (fr : Frame (fun q => RoleLoader.SavedRegion i q ∨ FxState.Save.region i q) m n) :
    Frame (SavedFrame i) m n := by
  apply fr.mono
  intro q hp
  left
  left
  unfold SavedFrame Window at hp
  rw [Schedule.procTF_nat] at hp
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

end Kernel.Proofs.Direct.RunGuardCold
