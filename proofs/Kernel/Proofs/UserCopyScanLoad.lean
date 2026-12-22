import Kernel.Proofs.ScheduleRunParkLoadTrace
import Kernel.Proofs.UserCopyScanPlan
import Kernel.Proofs.UserCopyScanJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold
open Assembly.Slice (CheckedTick)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open SlotModel.Schedule (stateWord IdleOutside OutsideScan AtCall call_scan_frame load_site scan_outer)
open SlotModel.FaultDispatch (Context IdleControl dispatchCheckedTick idle_scan boot_outside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k cost : Nat} {ret : Addr} {v : Fin 16}

theorem toFaultLoadTrace (h : WaitingScan w e sig b k x none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e x)
    (run : stateWord x.cpu.external v = 1)
    (outer : memLoad x.cpu.external 0x123ff48 64 = ret)
    (cert : ScanCert cost (view x)
      (AtCall v x.cpu.external 0x2074c0 0x201f90 (Schedule.procAddr v))) :
    Resume.PlanCost e sig (WithNoEntry (ScanLog.TrapTick ScanLog.kept w e sig)) cost k x (WaitingLoadAt w e sig b ret v cost k x) := by
  have plan := CopyGuard.followTrap (k := k) (SlotModel.Trap.handler (sig := sig) h.boot.2.1)
    ctx.ready ctx.back ctx.segments (fun _ hp => Inputs.stable h.boot.1 (ScanLog.input hp)) cert (.refl _)
  apply plan.history.weaken
  rintro l y ⟨steps,len,ready,back,_,keep,data,cache,_,z,call,mt⟩
  have path := steps.map (Q := IdleControl w e sig) fun _ _ _ _ _ s => ⟨s.1.small,s.1.control.2⟩
  have checked := path.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1.1 hit.1.2
  have out : Frame OutsideScan x.cpu.external y.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external y.cpu.external :=
    out.mono fun _ hp => boot_outside hp
  have post := ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss) tables
  have fr : Frame IdleOutside x.cpu.external y.cpu.external := out.mono fun _ hp => idle_scan hp
  have scan := h.trapAt rfl allowed path post keep data fr
  have now := (stateWord.outside out v).trans run
  exact ⟨⟨checked,len,scan,fr,.inr ⟨path,post,keep,data,cache⟩⟩,post,load_site call mt,
    (out.load (n := 64) scan_outer).trans outer,now,(scan.runnablePeer now).2,scan.loadTarget now⟩

theorem loadTrace (h : WaitingScan w e sig b k x none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    ∃ d, (d = 13 ∨ d = 10) ∧ Resume.PlanCost e sig (WithNoEntry (ScanLog.TrapTick ScanLog.kept w e sig))
      d k x (WaitingLoadAt w e sig b ret v d k x) := by
  rcases pick with scan | idle
  · exact ⟨13,.inl rfl,toFaultLoadTrace h allowed ctx run scan.outer
      (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.owner_empty scan h.owner)⟩
  exact ⟨10,.inr rfl,toFaultLoadTrace h allowed ctx run idle.outer
    (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.IdleChosen.owner_empty idle h.owner)⟩

end Kernel.Proofs.Direct.CopyGuard
