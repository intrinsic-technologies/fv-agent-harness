import Kernel.Proofs.ScheduleRunIdleTrap
import Kernel.Proofs.ScheduleRunRoundSelf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

theorem checkedLoadUnowned {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base b : PlatformState} {k : Nat} {ret : Addr} {v : Fin 16}
    (he : EnvValid c6iMetalLayout e) (hw : valid w) (ctx : Context w e b)
    (p : ScanReturn false ret (SysTransition.slotNum v) (view b))
    (empty : owner b.cpu.external = 0xffffffff) :
    Resume.PlanCost e sig (Assembly.Slice.CheckedTick w e sig base) 13 k b
      (fun l c =>
        Span e sig (SysTransition.ControlStep Registry.PC.Journal.kept w e sig) k b l c ∧
        k + 13 ≤ l ∧ Context w e c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Frame OutsideScan b.cpu.external c.cpu.external ∧ LoadSite v c ∧
        memLoad c.cpu.external 0x123ff48 64 = ret) := by
  have cert := journalAvoid (Registry.PC.Journal.Checked.SlotModel.Schedule.owner_empty p empty)
  have plan := SysTransition.followControl (k := k) (Trap.handler (sig := sig) he) ctx.ready
    ctx.back ctx.segments (fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input hp))
    cert (.refl _)
  apply (plan.history.map (Q := Assembly.Slice.CheckedTick w e sig base)
    fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1 hit.2).weaken
  rintro l c ⟨path,lo,ready,back,_,keep,data,cache,y,call,mt⟩
  have fr : Frame OutsideScan b.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => boot_outside hp
  exact ⟨path,lo,ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss) tables,
    keep,data,cache,fr,load_site call mt,(fr.load (n := 64) scan_outer).trans p.outer⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
