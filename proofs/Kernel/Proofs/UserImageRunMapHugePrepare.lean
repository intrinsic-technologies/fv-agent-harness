import Kernel.Proofs.UserImageRunMapHugeLookup
import Kernel.Proofs.HighCertHuge

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open Kernel.Proofs.Direct.UserImage (large large_base large_fit col hugePages hugePages_bound flat_cell)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure HugeZeroCall (s : Fin 16) (i : Nat) (x y : View) : Prop where
  pc : y.pc = 0x207a20
  sp : y.regs[4] = 0x123fe80
  proc : y.regs[15] = Transport.proc KernelLinkMap.pinned s
  base : y.regs[12] = base2M s (i/512) (col i)
  count : y.regs[13] = 0xfffffffffffff000
  index : y.regs[3] = bump i
  ptr : y.regs[14] = table s 35
  regs : KeepsRegs [0,1,2,3,4,5,6,7,8,12,13,14,15] x.regs y.regs
  mem : y.ram = hugeSaved x

variable {s : Fin 16} {i : Nat} {ret : Addr} {x y z : View}
variable {w : InitialWorld} {D : Addr → Prop}

theorem huge_base_addr (s : Fin 16) (i : Nat) :
    c6iMetalLayout.slotBase s + bump (i * 0x200000) + 0x4000000#64 =
      base2M s (i/512) (col i) := by
  rw [← large_base,large,BitVec.add_assoc,BitVec.add_comm (bump _)]
  exact congrArg (c6iMetalLayout.slotBase s + ·) (bump_add userWindowSize (i*hugePageSize))

theorem HugeTested.prepare (a : HugeTested s i x y) (h : MappedCall s ret x)
    (hole : UserAlloc.emptyAt x.ram s 35 i = true) : Cert 6 y (HugeZeroCall s i x) := by
  have pc := a.pc.trans (ite_eq_left hole)
  have base : memLoad y.ram (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotBase s := by rw [a.mem]; exact (h.hugeLayout.base s).read
  apply Cert.atPc pc
  slot_step ip2079f7 with [a.proc]
  slot_step ip2079fa with [a.slot,UserMap.base_address,base]
  · exact UserMap.field_inputs s (by decide) (by decide)
  slot_step ip207a02 with [base,a.off]
  slot_step ip207a06 with [huge_base_addr]
  slot_step ip207a0d with []
  slot_step ip207a14 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,a.mem⟩
  · simp [a.sp]
  · simp
  · simp
  · simp
  · simp [a.index]
  · simp [a.ptr]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact a.regs _ hj (by simp; omega)

abbrev hugeBase (s : Fin 16) (i : Nat) := base2M s (i/512) (col i)

theorem HugeZeroCall.install (a : HugeZeroCall s i x y) (hi : i < hugePages s)
    (b : Direct.HighCopy.HugePost 0x123fe70 s (hugeBase s i) y z) :
    Cert 3 z (UserAlloc.WritePost s (35+i/512) (col i) (hugeBase s i ||| 0xe7)
      UserAlloc.install2M 12 0x207a56 z) := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  refine UserAlloc.map2M b.pc ((b.regs 15 (by decide) (by decide)).trans a.proc)
    (by omega) ?_ b.base ((large_fit s i).mpr hi)
  rw [b.regs 14 (by decide) (by decide),b.regs 3 (by decide) (by decide),a.ptr,a.index,scaled]
  exact flat_cell s 35 i

end Kernel.Proofs.Direct.SlotModel.UserImage
