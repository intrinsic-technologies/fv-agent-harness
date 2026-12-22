import Kernel.Proofs.UserImageRunMappedSites
import Kernel.Proofs.UserAllocRunTest
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap
open Kernel.Proofs.Direct.UserImage (flat flat_cell flat_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure MappedCall (s : Fin 16) (ret : Addr) (x : View) : Prop where
  sp : x.regs[4] = 0x123feb8
  retWord : memLoad x.ram 0x123feb8 64 = ret
  low : ret.toNat < 2^30
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s
  layout : Direct.UserMap.LayoutWords x.ram

structure MappedPost (s : Fin 16) (p i : Nat) (ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fec0
  ax : y.regs[0] = (if UserAlloc.emptyAt x.ram s p i then 0 else 1)
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123feb0 x.regs[5]
  frame : Frame (fun q => ¬Window 0x123feb0 8 q) x.ram y.ram

structure Lookup (s : Fin 16) (p i : Nat) (ip : Addr) (x y : View) : Prop where
  pc : y.pc = ip
  sp : y.regs[4] = 0x123feb0
  base : y.regs[7] = table s p
  index : y.regs[6] = bump i
  regs : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123feb0 x.regs[5]

variable {s : Fin 16} {p i : Nat} {ip ret : Addr} {x y : View}

theorem low_bit (m : Ram) (a : Addr) :
    (memLoad m a 32 &&& 1#32).setWidth 64 =
      (if memLoad m a 8 &&& 1#8 == 0#8 then 0#64 else 1#64) := by
  have byte : (memLoad m a 32).extractLsb' 0 8 = memLoad m a 8 := by
    have eq := storedByte_memLoad (n := 32) m a 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at eq
    rw [memLoad_8]
    exact congrArg UInt8.toBitVec eq
  rw [← byte]
  generalize memLoad m a 32 = w
  bv_kernel

theorem MappedCall.savedLayout (h : MappedCall s ret x) :
    Direct.UserMap.LayoutWords (memStore x.ram 0x123feb0 x.regs[5]) := by
  apply h.layout.frame
  direct_frame [Direct.UserMap.layoutArea]

theorem Lookup.read (l : Lookup s p i ip x y) (hp : p = 3 ∨ p = 35) (hi : i < 16384) :
    memLoad y.ram (flat s p i) 32 = memLoad x.ram (flat s p i) 32 := by
  have inside := flat_inside s hp hi
  have start : SlotInit.pages s (flat s p i) :=
    inside.2.2 _ (Nat.le_refl _) (by omega)
  have area := UserState.pages_area s _ start
  rw [l.mem,read_past _ _ _ _ _ ?_]
  unfold BootPT.area at area
  unfold Separate
  have := inside.1
  simp only [BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.SlotModel.UserImage
