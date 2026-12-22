import Kernel.Proofs.NetRunBudget
import Kernel.Proofs.SysTransitionService
import Kernel.Proofs.NetRunSaved
import Kernel.Proofs.NanoTimePickDriver
import Kernel.Proofs.ScheduleRunFxSelected
import Kernel.Proofs.RunServiceTrapExit
import Kernel.Proofs.ScheduleRunFxKeep

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j l n : Nat} {o : StepObs} {s : Fin 16}
  {ip r ret f p : Addr} {slot : Option (Fin 16)} {x : View}

theorem silent (mmio : o.mmioWrites = []) : EgressRun.QuietTx k a c o := by
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rw [mmio]
  rfl

theorem BudgetBytes.call (hp : BudgetBytes p) (s : Fin 16) : Inputs p ∧ OutsideCall s p := by
  refine ⟨BudgetBytes.input hp,?_⟩
  unfold OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  unfold BudgetBytes Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Uncharged.queue (h : Uncharged e sig b (j+1) (traceWith e sig b (j+1)))
    (hb : Booted pin w e b) (call : IssuedCall w e sig b j s n ip)
    (path : Span e sig (DispatchStep w e sig) (j+1) (traceWith e sig b (j+1)) l c)
    (q : Queued w e (traceWith e sig b) j s r c) : Uncharged e sig b l c :=
  h.advance hb (path.map fun _ _ _ _ _ step => silent step.quiet)
    ((q.afterCall call).mono fun _ hp => BudgetBytes.call hp s)

theorem Uncharged.scan (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k a l c)
    (fr : Frame SlotModel.Schedule.OutsideScan a.cpu.external c.cpu.external) :
    Uncharged e sig b l c := by
  apply h.advance hb (path.map fun _ _ _ _ _ step => silent step.live.quiet.2.2)
  apply fr.mono
  intro p hp
  refine ⟨BudgetBytes.input hp,?_⟩
  unfold BudgetBytes Window at hp
  unfold Window
  omega

theorem Uncharged.save (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (path : Span e sig (Schedule.SaveCheck w e sig s) k a l c)
    (fr : Frame (Schedule.OutsideSave s) a.cpu.external c.cpu.external) :
    Uncharged e sig b l c := by
  apply h.advance hb (path.map fun _ _ _ _ _ step => silent step.live.quiet.2.2)
  apply fr.mono
  intro p hp
  refine ⟨BudgetBytes.input hp,?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  unfold BudgetBytes Window at hp
  omega

end Kernel.Proofs.Direct.NetRun
