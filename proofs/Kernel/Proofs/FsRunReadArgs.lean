import Kernel.Proofs.FsRunReadLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def physical (x : View) (i k : Nat) : Addr :=
  blockPa (block x i k) + bump (pos x k%4096)

def virtual (x : View) (i k : Nat) : Addr :=
  kva (blockPa (block x i k)) + bump (pos x k%4096)

structure Prepared (x : View) (i k : Nat) (y : View) (pc src : Addr) (z : View) : Prop where
  pc_eq : z.pc = pc
  srcReg : z.regs[6] = src
  dstReg : z.regs[7] = x.regs[2] + bump k
  nReg : z.regs[2] = bump (part x i k)
  regs : KeepsRegs [1,2,6] y.regs z.regs
  ram : z.ram = y.ram

variable {x y z : View} {i k : Nat} {s ret d : Addr}

theorem pool_word (h : Located x i s ret d k y) (st : Stack s) (dst : Destination x i s d)
    (base : poolBase x.ram = 0x100000000) : memLoad y.ram 0x20d000 64 = 0x100000000 := by
  have lo := st.lo
  have above := dst.above
  refine Eq.trans (h.data.frame.load ?_) base
  refine ⟨by decide,by decide,?_⟩
  intro p a b
  change 0x20d000 ≤ p.toNat at a
  change p.toNat < 0x20d000+8 at b
  unfold outside Window
  omega

theorem allocated (h : Located x i s ret d k y) (st : Stack s) (dst : Destination x i s d)
    (base : poolBase x.ram = 0x100000000) (nz : block x i k ≠ 0) :
    Cert 11 y (Prepared x i k y 0x2033fe (virtual x i k)) := by
  have rd : memLoad y.ram 0x20d000#64 64 = 0x100000000#64 := pool_word h st dst base
  have shift (f : StatusFlags) (of af : Bool) (v : Addr) :
      (shlSpec f of af 12 v).1 = v <<< 12 := rfl
  have test (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
    Direct.Form.test_equal _ _
  have cut : (y.regs[1].setWidth 32) = block x i k := by rw [h.number]; simp
  apply Cert.atPc (h.pc.trans (ite_eq_right nz))
  slot_step ip2033d0 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,cut]
  slot_step ip2033d2 with [shift]
  slot_step ip2033d6 with [Direct.Form.addLoad64,rd]
  · refine ⟨by decide,by decide,fun p a b => .inr (.inr (.inl ?_))⟩
    change 0x20d000 ≤ p.toNat at a
    change p.toNat < 0x20d000+8 at b
    unfold inData
    omega
  slot_step ip2033dd with []
  slot_step ip2033e0 with []
  slot_step ip2033e4 with []
  slot_step ip2033ee with []
  slot_step ip2033f1 with []
  slot_step ip2033f4 with [test]
  slot_step ip2033f8 with [h.offset]
  slot_step ip2033fb with [h.bytes]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [virtual,kva,blockPa]
    first | rfl | (split <;> first | rfl | (split <;> first | rfl | contradiction))
  · simpa using h.dst
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem hole (h : Located x i s ret d k y) (empty : block x i k = 0) :
    Cert 2 y (Prepared x i k y 0x203448 0) := by
  apply Cert.atPc (h.pc.trans (ite_eq_left empty))
  slot_step ip203443 with []
  slot_step ip203445 with [h.bytes]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simpa using h.dst
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
