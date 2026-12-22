import Kernel.Proofs.UserImageRunCapacity
import Kernel.Proofs.UserImageRunSourceSites
import Kernel.Proofs.SlotEntry
import Kernel.Proofs.SlotLocate

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

def stored (x : View) := memStore (memStore (memStore (memStore (memStore (memStore
  x.ram 0x123feb0 x.regs[5]) 0x123fea8 x.regs[15]) 0x123fea0 x.regs[14])
  0x123fe98 x.regs[13]) 0x123fe90 x.regs[12]) 0x123fe88 x.regs[3]

structure Saved (x y : View) : Prop where
  pc : y.pc = 0x20bb83
  sp : y.regs[4] = 0x123fe60
  bp : y.regs[5] = 0x123feb0
  regs : KeepsRegs [4,5] x.regs y.regs
  mem : y.ram = stored x

variable {x y z : View} {s : Fin 16}

theorem stored_frame (x : View) : Frame (fun p => ¬Window 0x123fe88 48 p) x.ram (stored x) := by
  direct_frame [stored]

theorem save (pc : x.pc = 0x20bb72) (sp : x.regs[4] = 0x123feb8#64) : Cert 8 x (Saved x) := by
  apply Cert.atPc pc
  image_save [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · rfl

structure SourceLimit (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20bbb7
  index : y.regs[2] = bump s.val
  limit : y.regs[14] = bump (hugePages s)
  keep : KeepsRegs [2,6,14] x.regs y.regs
  mem : y.ram = x.ram

theorem source_limit (pc : x.pc = 0x20bb83)
    (arg : x.regs[6].setWidth 32 = BitVec.ofNat 32 s.val)
    (size : WordAt x.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val))
      (bump (c6iMetalLayout.slotSize s))) : Cert 9 x (SourceLimit s x) := by
  have input := size_input s
  have low : (x.regs[6].setWidth 32).setWidth 64 = bump s.val := by rw [arg,slot_cast]
  apply Cert.atPc pc
  image_src_enter [low,size_address,size.read]
  simp only [slot_nonempty, ↓reduceIte]
  image_src_limit [size.read]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
    exact clamp s
  · intro j hj keep
    simp at keep
    obtain ⟨h2,h6,h14⟩ := keep
    simp [Ne.symm h2,Ne.symm h6,Ne.symm h14]

structure Located (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20bbe4
  src : y.regs[6] = table s 35
  high : y.regs[7] = 0xffff800000003000
  root : y.regs[12] = c6iMetalLayout.slotPml4 s
  keep : KeepsRegs [2,6,7,12] x.regs y.regs
  mem : y.ram = x.ram

theorem locate (pc : x.pc = 0x20bbb7) (idx : x.regs[2] = bump s.val)
    (root : WordAt x.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val))
      (c6iMetalLayout.slotPml4 s)) : Cert 7 x (Located s x) := by
  have input := SlotInit.slot_input s
  have low := SlotInit.high s (p := 35) (by decide)
  simp [table] at low
  apply Cert.atPc pc
  image_src_huge [idx,SlotInit.slot_add,root.read,low,SlotInit.shr_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [table]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨h2,h6,h7,h12⟩ := keep
    simp [Ne.symm h2,Ne.symm h6,Ne.symm h7,Ne.symm h12]

end Kernel.Proofs.Direct.UserImage
