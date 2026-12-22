import Kernel.Proofs.UserImageRunSlotPage
import Kernel.Proofs.UserImageRunSlotBegin
import Kernel.Proofs.UserImageRunSlotTest

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (SmallRegs ChunkRegs Invoked small large subpage mask_small)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

variable {j : Nat}

theorem SmallRegs.call (r : SmallRegs s d i x) (hi : i < 16384)
    (pc : x.pc = 0x20bc86) (word : x.regs[6] = small s i ||| 0x67#64) :
    Cert 4 x (Invoked 0x20bc9b (small d i) (small s i) x) := by
  apply Cert.atPc pc
  slot_step ip20bc86 with [word]
  slot_step ip20bc90 with [UserMap.and64,UserMap.and_value,word,mask_small s hi]
  slot_step ip20bc93 with []
  refine Cert.call ip20bc96 0x206f90 0x20bc9b (by decide +kernel) (by decide) (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [r.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp [r.base]
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

theorem ChunkRegs.call (r : ChunkRegs s d i j y) (pc : y.pc = 0x20bd40) :
    Cert 3 y (Invoked 0x20bd4d (subpage d i j) (subpage s i j) y) := by
  have dst : bump (4096*j) + large d i = subpage d i j := BitVec.add_comm _ _
  apply Cert.atPc pc
  slot_step ip20bd40 with [r.src,r.dst,r.off,dst]
  slot_step ip20bd44 with [r.src,r.dst,r.off,dst]
  refine Cert.call ip20bd48 0x206f90 0x20bd4d (by decide +kernel) (by decide) (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [r.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp
  · simp [subpage]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

end UserImage

slot_rule UserImage.SmallRegs.publish
slot_rule UserImage.SmallRegs.copy
slot_rule UserImage.SmallLoop.tail
slot_rule UserImage.SmallLoop.hole
slot_rule UserImage.SmallLoop.mapped
slot_rule UserImage.small_loop
slot_rule UserImage.ChunkRegs.tail
slot_rule UserImage.Chunks.cycle
slot_rule UserImage.copy_chunks

end Kernel.Proofs.Direct.SlotModel
