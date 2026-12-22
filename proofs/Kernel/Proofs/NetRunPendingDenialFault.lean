import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.ProcessRunPendingKept
import Kernel.Proofs.AssemblySliceFaultPeer
import Kernel.Proofs.UserFaultSurvivorRestorePoint
import Kernel.Proofs.RoleLoaderFaultFreshPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord InstallBytes)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (SurvivorBytes RestorePoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z f : PlatformState} {v : Fin 16} {m n : Ram} {q l : Nat} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem survivor_state (fr : Frame (SurvivorBytes v) m n) : stateWord n v = stateWord m v :=
  ProcessRun.Orphan.identity_state (t := v) (fr.mono fun _ hp => .inr hp)

theorem PendingAll.restorePoint (p : RestorePoint w e sig b q z v ret l f) :
    PendingAll z.cpu.external f.cpu.external :=
  fun _ _ h => h.held (p.reached.loaded.frame.mono fun _ hp => InstallBytes.held hp)

theorem restorePoint_state (p : RestorePoint w e sig b q z v ret l f) (u : Fin 16) :
    stateWord f.cpu.external u = stateWord z.cpu.external u :=
  p.reached.loaded.frame.load (n := 32) (InstallBytes.field u (off := 688) (len := 4) (by decide))

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (stateWord)
open SlotModel.NetRun.Denial (Pending PendingKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k cost t : Nat} {i v : Fin 16}

theorem FaultDecision.waitingKept (h : FaultDecision w e sig b k x y i cost t c)
    (ne : v ≠ i) (run : stateWord x.cpu.external v = 1) (p : Pending v x.cpu.external) :
    stateWord c.cpu.external v = 1 ∧ Pending v c.cpu.external := by
  have live : Transport.live ProcessRun.lm x v :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) v).mpr (.inl run)
  have fr := h.survivorFrame ne live
  exact ⟨(SlotModel.NetRun.Denial.survivor_state fr).trans run,p.survivor fr⟩

theorem FreshTrapVisit.pendingKept {ret entry sp : Addr} {l t : Nat} {f z : PlatformState}
    (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    PendingKept v f.cpu.external z.cpu.external :=
  PendingKept.ofPeer fun _ ne => out.peerFrame (Ne.symm ne)

theorem FreshTrapVisit.stateKept {ret entry sp : Addr} {l t : Nat} {f z : PlatformState}
    (out : FreshTrapVisit w e sig v ret entry sp l f t z) (ne : i ≠ v)
    (run : stateWord f.cpu.external i = 1) : stateWord z.cpu.external i = 1 :=
  (out.peerFrame (Ne.symm ne)).state.trans run

end Kernel.Proofs.Direct.RunGuardCold
