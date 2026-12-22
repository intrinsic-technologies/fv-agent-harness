import Kernel.Proofs.PrepNmiIdtStore
import Kernel.Proofs.PrepNmiIdtModel

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x : View}

structure Result (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x2002df
  gates : Complete y.ram
  frame : Frame (fun p => ¬ written p) m y.ram

theorem last (ip : x.pc = 0x2002d7) (fill : Filled 32 x.ram) : Chain x (Result x.ram) := by
  apply (patch_ist ip).map
  rintro y ⟨p,h⟩
  refine ⟨p,h.symm ▸ fill.complete,?_⟩
  rw [h]
  apply (finish_frame x.ram).mono
  rintro _ outside rfl
  exact outside (by unfold written; decide)

theorem loop {x : View} {v : Fin 32} (ip : x.pc = 0x20026d) (i : x.reg 1 = index v) (fill : Filled v.val x.ram) :
    Chain x (Result x.ram) := by
  apply (iteration ip i).bind
  rintro y ⟨pc,j,mem⟩
  have updated : Filled (v.val + 1) y.ram := by
    rw [mem]
    exact fill.next
  have outside : Frame (fun p => ¬ written p) x.ram y.ram := by
    rw [mem]
    exact put_frame v x.ram
  suffices tail : Chain y (Result y.ram) from
    tail.map fun _ r => ⟨r.pc,r.gates,outside.trans r.frame⟩
  unfold nextPc at pc
  split at pc
  · rename_i eq
    rw [eq] at updated
    exact last pc updated
  · rename_i ne
    exact loop (x := y) (v := ⟨v.val + 1,by omega⟩) pc j updated
termination_by 32 - v.val
decreasing_by omega

theorem build (ip : x.pc = 0x20026b) (zero : Bytes x.ram 0x1201000 4096 (fun _ => 0)) :
    Chain x (Result x.ram) := by
  refine clear_index.issue ip ?_
  intro flags
  rw [BitVec.xor_self]
  exact loop (v := 0) (x := wrote x 0x20026d 1 0 flags) rfl
    (by rw [wrote_reg,ite_eq_left rfl] <;> rfl) (initial zero)

end Kernel.Proofs.Direct.PrepNmi.Idt
