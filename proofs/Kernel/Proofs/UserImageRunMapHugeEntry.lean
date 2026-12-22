import Kernel.Proofs.UserImageRunMapped
import Kernel.Proofs.UserImageRunMapHugeSites
import Kernel.Proofs.UserAllocRunHugeGuard

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def hugeSaved (x : View) :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore
    x.ram 0x123feb0 x.regs[5]) 0x123fea8 x.regs[15]) 0x123fea0 x.regs[14])
    0x123fe98 x.regs[13]) 0x123fe90 x.regs[12]) 0x123fe88 x.regs[3])
    0x123fe80 0xffffffffffffffea#64

structure HugeSaved (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = 0x207960
  sp : y.regs[4] = 0x123fe80
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned s
  va : y.regs[6] = cursor2M i
  regs : KeepsRegs [0,1,4,5] x.regs y.regs
  mem : y.ram = hugeSaved x

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y : View}

theorem hugeSaved_frame (x : View) :
    Frame (fun p => ¬Window 0x123fe80 56 p) x.ram (hugeSaved x) := by
  direct_frame [hugeSaved]

theorem huge_aligned (hi : i < 16384) (af : Bool) :
    condHolds 5#4 (andSpec af ((cursor2M i).setWidth 32) 0x1fffff#32).2 = false := by
  have align : (cursor2M i).toNat % 0x200000 = 0 := by
    rw [cursor2M_nat (by omega)]
    omega
  change (!( (cursor2M i).setWidth 32 &&& 0x1fffff#32 == 0)) = false
  rw [(Direct.UserAlloc.Unmap.huge_mask _).mpr align]
  rfl

theorem huge_save (h : MappedCall s ret x) (ip : x.pc = 0x207930)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s) : Cert 15 x (HugeSaved s i x) := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  have fall (old : StatusFlags) (of af : Bool) :
      condHolds 4#4 (shrSpec old of af 33 (cursor2M i)).2 = false := arena_test lim
  have sp : x.regs[4] = 0x123feb8#64 := h.sp
  apply Cert.atPc ip
  slot_step ip207930 with [va]
  slot_step ip207933 with [va]
  slot_step ip207937 with []
  refine Cert.jcc32 ip20793e 0x207a66 0x207944 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [fall,Bool.false_eq_true,↓reduceIte]
  slot_step ip207944 with [va]
  slot_step ip207946 with [Direct.PrepMemory.andImm32,Direct.UserAlloc.and_value,va]
  refine Cert.jcc32 ip20794c 0x207a66 0x207952 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [huge_aligned lim,Bool.false_eq_true,↓reduceIte]
  slot_step ip207952 with [sp]
  · slot_guard []
  slot_step ip207953 with [sp]
  slot_step ip207956 with []
  · slot_guard []
  slot_step ip207958 with []
  · slot_guard []
  slot_step ip20795a with []
  · slot_guard []
  slot_step ip20795c with []
  · slot_guard []
  slot_step ip20795e with []
  · slot_guard []
  slot_step ip20795f with []
  · slot_guard []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp [h.proc]
  · simp [va]
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [hugeSaved]

end Kernel.Proofs.Direct.SlotModel.UserImage
