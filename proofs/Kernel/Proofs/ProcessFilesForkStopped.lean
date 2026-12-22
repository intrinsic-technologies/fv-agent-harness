import Kernel.Proofs.ProcessFilesForkValue
import Kernel.Proofs.ProcessFilesRefusal
import Kernel.Proofs.FamilyForkExhausted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun (forkStack fork_stack_frame ForkReturn)
open SlotModel.ProcessRun.Family (ForkWithTrapWords)
open SlotModel.SysTransition (AtDispatchEntry Fresh Rejected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {ip v : Addr}
  {b a x d : PlatformState} {p : Fin 16} {j k : Nat} {y z : View}

theorem forkRefusalValue (src : AtDispatchEntry w e sig b j p ip k a)
    (fresh : Fresh p (view a) y) (rej : Rejected y 0x200cae v z)
    (mt : Matches z (view d)) (negative : v.toInt < 0) :
    ForkValue p (traceWith e sig b j) d := by
  refine ⟨surviveTables ?_,.inl ?_⟩
  · intro q hp
    have inp := hp.records.input
    have last := mt.mem q inp
    rw [rej.mem] at last
    exact last.trans ((fresh.afterPush.frame q (hp.call p)).trans (src.frame q inp))
  · change (view d).regs[0].toInt < 0
    rw [mt.regs,rej.value]
    exact negative

theorem forkScanValue (fa : ForkWithTrapWords w e sig b j p k x)
    (ret : ForkReturn (view x).regs (forkStack (view x).regs x.cpu.external)
      0xfffffffffffffff5 z) (mt : Matches z (view d)) :
    ForkValue p (traceWith e sig b j) d := by
  refine ⟨surviveTables ?_,.inl ?_⟩
  · intro q hp
    have inp := hp.records.input
    have last := mt.mem q inp
    rw [ret.ram] at last
    have small := hp.records.2
    have outside : ¬ Window 0x123fef0 40 q := by unfold Window; omega
    exact last.trans ((fork_stack_frame _ _ q outside).trans (fa.frame q ⟨hp.call p,inp⟩))
  · change (view d).regs[0].toInt < 0
    rw [mt.regs,ret.ax]
    decide

end Kernel.Proofs.Direct.ProcessFiles
