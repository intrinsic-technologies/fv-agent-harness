import Kernel.Proofs.RunGuardPhysicalTrapReap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (Context IdleControl idle_scan)
open SlotModel.Schedule (AtPop ScanReturn slot_low stateWord IdleOutside)
open SlotModel.SysTransition (slotNum)
open NetRun.DenialVisit (Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g c : PlatformState} {i v : Fin 16} {ret : Addr} {k l m : Nat}

theorem trapPopTrace (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e c)
    (pick : AtPop false 0 0x2071d0 (slotNum v) (view c)) :
    Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) 9 k c (fun t y =>
      Span e sig (IdleControl w e sig) k c t y ∧ k + 9 ≤ t ∧ Context w e y ∧
      SlotModel.Kept c y ∧ SlotModel.DataKept c y ∧ SlotModel.Trap.Caches c y ∧
      Frame Inputs c.cpu.external y.cpu.external ∧ ScanReturn false 0x2071d0 (slotNum v) (view y)) := by
  have cert := ScanLog.Checked.SlotModel.Schedule.scan_pop pick (slot_low v)
  have plan := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler he)
    ctx.ready ctx.back ctx.segments (fun _ hp => Inputs.stable hw (ScanLog.input hp)) cert (.refl _)
  apply plan.history.weaken
  rintro t y ⟨raw,len,ready,back,_,keep,data,caches,_,_,⟨out,mem⟩,mt⟩
  have frame := mt.mem
  rw [mem] at frame
  have next := ctx.transfer ready back keep data (caches.cs ctx.cs) (caches.stack ctx.ss)
    (frame.mono fun _ hp => Inputs.tables hp)
  exact ⟨raw.map (fun _ _ _ _ _ hit => ⟨hit.small,hit.control.2⟩),len,next,keep,data,caches,
    frame,out.matched mt⟩

end Kernel.Proofs.Direct.RunGuardCold
