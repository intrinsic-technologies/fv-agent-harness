import Kernel.Proofs.PrepCopyPipeTrace
import Kernel.Proofs.PrepCopyPipeSites

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ConsumePost (p : Fin 16) (n : Nat) (x y : View) : Prop where
  pc : y.pc = 0x2026fb
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = consumeRam p n x.ram
  frame : Frame (fun q => ¬ Window (headAddr p).toNat 8 q) x.ram y.ram
  present : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome

theorem and_value (af : Bool) (a b : BitVec 32) : (andSpec af a b).1 = a &&& b := rfl

theorem consumeTrace (p : Fin 16) (n : Nat) {x : View} (pc : x.pc = 0x20264f)
    (len : x.regs[3] = bump n) (count : x.regs[12] = countAddr p) :
    Trace p 6 x (ConsumePost p n x) := by
  apply Trace.atPc pc
  pipe_step ip20264f with [RandomRun.load32X,count,head_back]
  · exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  pipe_step ip202654 with [PrepMap.add32,len,narrow,low32]
  pipe_step ip202656 with [PrepPci.andEax,and_value,low32]
  pipe_step ip20265b with [count,head_back,low32]
  · exact head_inside p
  · exact FixedRows.headStore _
  pipe_step ip202660 with [subMem32,count,len,narrow]
  · exact count_inside p
  · exact FixedRows.countStore _
  refine Trace.jump ip202664 (by decide +kernel) 0x2026fb (by decide +kernel) (by decide) rfl (.done ?_)
  have sep := headerSep p
  have rd (v : BitVec 32) := read_past x.ram (headAddr p) v (countAddr p) 32 sep
  rw [rd]
  refine ⟨rfl,?_,rfl,consume_frame _ _ _,fun q hq =>
    memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)⟩
  intro j hj keep
  have ne : 0 ≠ j := fun h => keep (by simp [h])
  simp [ne]

theorem consume (p : Fin 16) (n : Nat) {x : View} (pc : x.pc = 0x20264f)
    (len : x.regs[3] = bump n) (count : x.regs[12] = countAddr p) :
    SlotModel.Cert 6 x (ConsumePost p n x) :=
  (consumeTrace p n pc len count).cert

end Kernel.Proofs.Direct.PrepCopy.Pipe
