import Kernel.Proofs.ProcRecoveryLoadMemcpy
import Kernel.Proofs.FsRunReadSource
import Kernel.Proofs.FsRunReadPublicCopy

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure InodeCall (i : Fin 16) (s done d start count : Addr) (n : Nat) (z t : View) : Prop where
  pc : t.pc = 0x203380
  sp : t.regs[4] = s-120
  arg : t.regs[7].setWidth 32 = BitVec.ofNat 32 n
  ptr : t.regs[2] = HighCopy.kva d
  offset : t.regs[6] = start
  len : t.regs[1] = count
  bytes : t.regs[3] = count
  bp : t.regs[5] = s
  proc : t.regs[12] = Transport.proc .pinned i
  progress : t.regs[15] = done
  mem : t.ram = pushed s 0x20644b z.ram

variable {i : Fin 16} {s src info done start d count : Addr} {n : Nat}
  {x y z t u : View}

theorem inodeCall (h : Caller i s src info x) (a : Fragment i s done d start count 0x20643c y z)
    (source : memLoad y.ram (s-56) 64 = src)
    (ino : memLoad y.ram (src+4) 32 = BitVec.ofNat 32 n) :
    Cert 4 z (InodeCall i s done d start count n z) := by
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have saved : memLoad z.ram (s-56#64) 64 = src :=
    (a.frame.load (n := 64) (h.offLookup 56 (by decide))).trans source
  have desc : Inside (Window src.toNat 24) src 24 :=
    ⟨h.srcRange.1,h.srcRange.2.1,fun _ l u => ⟨l,u⟩⟩
  have inoZ : memLoad z.ram (src+4#64) 32 = BitVec.ofNat 32 n :=
    ((h.srcFrame a.frame).load (n := 32) (desc.sub 4 4 (by decide))).trans ino
  have ret := a.toBase.returnSlot
  apply Cert.atPc a.ip
  read_step ip20643c with [a.bp,spill,saved]
  · exact h.stackInput 56 (by decide)
  reg_step ip206440 with [Form.load32,inoZ]
  · exact h.srcRange.sub 4 4 (by decide)
  direct_step ip206443
  direct_call ip206446 to 0x203380 return 0x20644b
  · rw [ret]; exact h.stackArea 120 8 (by decide) (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [ret]
  · simp
  · simpa using a.ptr
  · simpa using a.offset
  · simpa using a.bytes
  · simpa using a.bytes
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · simp [ret,pushed]

end Kernel.Proofs.Direct.ProcRecovery.Load
