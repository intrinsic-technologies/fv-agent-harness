import Kernel.Proofs.RunGuardFaultReapRound
import Kernel.Proofs.ScheduleRunParkIdle

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (Context idle_scan)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open SlotModel.Schedule (stateWord ScanReturn IdleOutside)
open SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g d c y : PlatformState} {i : Fin 16} {ret : Addr} {l m q k : Nat}

theorem TrapFailure.scan (h : TrapFailure w e sig b x i ret l f m g)
    (s : TrapReaped w e sig i m g q d) : WaitingScan w e sig b q d none 0x2071d0 := by
  have a := h.after s
  obtain ⟨cov,act,_⟩ := a.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨data,prior⟩ := h.dataPrior s
  exact ⟨a.boot,cov,act,a.edges,a.seen,s.ctx.ready,.inr ⟨rfl,.inr rfl,s.ctx⟩,s.cr3,s.root,
    h.unowned s,(fun _ no => nomatch no),s.ctx.system,s.ctx.image,s.ctx.busOff,data,prior,
    (fun _ no => nomatch no),a.registered,a.common,a.resources,a.peers⟩

def RejectDecisionTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b g : PlatformState) (i : Fin 16) : Check := fun t a z o =>
  ReapTick w e sig b g i t a z o ∨ RootRich w e sig (some 0) t a z o

omit [Kernel.Proofs.NetworkConfig] in
theorem rejectedFrameBound (fr : Frame IdleOutside c.cpu.external y.cpu.external) :
    alive y ≤ alive c :=
  ParkOutside.alive (fr.mono fun _ hp => ParkOutside.idle hp)

end Kernel.Proofs.Direct.RunGuardCold
