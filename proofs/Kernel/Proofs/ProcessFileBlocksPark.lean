import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.ProcessSwitchStored

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (stateCell raxCell state_field rax_field procWord)
open SlotModel.Schedule (WakeOutside stateWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

theorem parkReady {P : Ram → Prop}
    (store : ∀ {i m n}, Frame (WakeOutside i) m n →
      stateWord m i = 1 → stateWord n i = 2 → P m → P n)
    (schedule : AfterPark P) {w e sig b j i l t c}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (p : Blocked.Ready w e sig b i j t c)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (lo : j < t) (hi : t ≤ l) (old : P c.cpu.external) :
    P (traceWith e sig b l).cpu.external := by
  have run : memLoad c.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad c.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i c.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have plan := Fresh.VisitWrite.blockPlan (sig := sig) (l := t) p.boot.2.1 p.selected p.reply
    p.ret run p.block nr
  obtain ⟨m,d,tm,ml,path,_,sel,kept,data,out⟩ := ProcessSwitch.byUser plan
    (fun s => s.raw.kernel.priv.1) p.actual p.covered hi next.user
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have park := Blocked.scanBlocked p.waitingScan raw sel kept data mx out p.runnable p.saved p.retry
  exact schedule entry park cov next (by omega) ml
    (store (Blocked.blockOutside out.stored) p.runnable park.blocked old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
