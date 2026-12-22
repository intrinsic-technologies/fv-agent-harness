import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildRowConsume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.ProcessPipeCall (row storeWitness singleStore headOp countOp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {t : Nat} {p q : Fin 16} {s : TraceStates} {o : StepObs} {x : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Consume.boot {i : ProcessView.Rings.Pipe} (h : Consume w e sig b t (row i)) :
    ProcessPipeCall.Consume w e sig b t i := by
  cases h with
  | @head n r step future => exact .head (n := n) (o := r) step future
  | @lower n u r v head path step =>
    exact .lower (n := n) (u := u) (r := r) (o := v) head path step

theorem storeOther (reg : x.regs[12] = Pipe.countAddr p)
    (step : SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o x 0x20265b headOp ∨
      SlotModel.HighCert.TrapWitness D J w e sig t (s t) (s (t+1)) o x 0x202660 countOp)
    (ne : q ≠ p) : Quiet s q t := by
  have head := Pipe.head_nat p
  have count := Pipe.count_nat p
  have data := Pipe.data_nat p
  rcases step with h | h
  · obtain ⟨_,_,_,pre,post⟩ := storeWitness h
    have store : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.headAddr p) (x.regs[0].setWidth 32) := by
      tame_regs [headOp,reg,Pipe.head_back]
    rw [store] at post
    exact other (singleStore pre post (by omega)) (by omega) (by omega) ne
  · obtain ⟨_,_,_,pre,post⟩ := storeWitness h
    have store : ((countOp.eval x (reading e sig countOp t (s t))).apply x).ram =
        memStore x.ram (Pipe.countAddr p) (Pipe.count x.ram p - x.regs[3].setWidth 32) := by
      tame_regs [countOp,subMem32,reg,Pipe.count]
      all_goals rfl
    rw [store] at post
    exact other (singleStore pre post (by omega)) (by omega) (by omega) ne

end Kernel.Proofs.Direct.ChildRow
