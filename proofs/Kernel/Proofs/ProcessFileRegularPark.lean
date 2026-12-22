import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.VisitWriteFreshStore
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ScheduleRunParkWakeFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (stateCell raxCell state_field rax_field procWord)
open RunGuardCold
open RunGuardCold.Fresh.VisitWrite (blockPlan)
open Assembly.Slice (RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem blocked [Kernel.Proofs.NetworkConfig] {P : Ram → Prop} (frame : WakeFrame P) (schedule : AfterPark P) :
    BlockedRow P := by
  intro w e sig b j i n ip l t ent call cov next le rp eligible bl long old
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have p := rp.blocked (cost := 1) ent.here ent.src chk call (by decide) long eligible bl
  have run : memLoad (traceWith e sig b t).cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have np : procWord i (traceWith e sig b t).cpu.external 14 ≠ 6 := by
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold RetryNumber
    decide
  have nr : memLoad (traceWith e sig b t).cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    exact np
  have ticks := blockPlan (sig := sig) (l := t) call.env p.selected p.reply p.ret run p.block nr
  obtain ⟨m,d,span,bound,_,elapsed,sel,kept,data,out⟩ :=
    KeyHandoff.before_user ticks.history.toPrefix rfl (cov.mono le)
      (fun s => s.raw.kernel.priv.1) le next.user
  have raw := span.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx : d.cpu.MXCSR = (traceWith e sig b t).cpu.MXCSR :=
    raw.fold (fun _ z => z.cpu.MXCSR = (traceWith e sig b t).cpu.MXCSR) rfl
      fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have park := Blocked.scanBlocked p.waitingScan raw sel kept data mx out p.runnable p.saved p.retry
  exact schedule ent park cov next (by omega) bound (frame (Blocked.blockOutside out.stored) old)

theorem wakeReads {m n : Ram} {i : Fin 16}
    (fr : Frame (SlotModel.Schedule.WakeOutside i) m n) :
    Frame SlotModel.SysSeek.ReadByte m n := by
  rintro p (hp | hp)
  · exact ParkWake.tables fr p hp
  apply fr
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
  have := SlotModel.SysTransition.rax_nat i
  have := ProcessRun.field_nat i (off := 688) (by decide)
  unfold Window
  omega

theorem Tables.wakeFrame : WakeFrame Tables := by
  intro i m n fr old
  exact old.frame (wakeReads fr)

end Kernel.Proofs.Direct.ProcessFiles.Regular
