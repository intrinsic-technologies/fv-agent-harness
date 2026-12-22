import Kernel.Proofs.EntryRestoreNicLinkTailSites
import Kernel.Proofs.EntryRestoreNicSites
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Link
open X86 X86.Helpers X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def counter (op : UInt8) : Fin 32 := gprIndex (gprNumber 0 0 (modrmRm op))
def increment (op : UInt8) (r : Regs) :=
  Vector.set r (counter op) (((r[counter op]).setWidth 32 + 1).setWidth 64)
def accepted (op : UInt8) (r : Regs) :=
  Vector.set (Vector.set (increment op r) 2 0) 6 1

def slot (r : Regs) := r[5] + (0xd4#8).signExtend 64
def bit (r : Regs) := (r[2].setWidth 32) &&& 1
def masked (r : Regs) := Vector.set r 2 ((bit r).setWidth 64)

structure Tail (store join test more stop : Addr) (op : UInt8) (d : BitVec 8) : Prop where
  mask : Site store (PrepMap.and32Imm8 0xe2 1)
  save : Site (store+3) (Form.store32 2 (.base 5 (.d8 0xd4)))
  next : store+3+3 = join
  bump : Site join (Form.inc32 op)
  distinct : (counter op).val ≠ 6
  clear : Site (join+2) (Form.xor32 0xd2)
  set : Site (join+2+2) (PrepCert.Form.immByteX 0x40 0xb6 1)
  jump : Site (join+2+2+3) (Form.jmp8 0xa8)
  target : join+2+2+3+2+(0xa8#8).signExtend 64 = test
  low : test.toNat < 2^30
  check : Site test (PrepCert.Form.testBytesX 0x40 0xf6)
  branch : Site (test+3) (Form.jcc 4 d)
  taken : test+3+2+d.signExtend 64 = stop
  fall : test+3+2 = more
  finalLow : stop.toNat < 2^30

theorem firstTail : Tail 0x20925b 0x209261 0x209212 0x209217 0x20926f 0xc3 0x58 :=
  ⟨ip20925b,ip20925e,by decide,ip209261,by decide,ip209263,ip209265,ip209268,by decide,
    by decide,ip209212,ip209215,by decide,by decide,by decide⟩

theorem secondTail : Tail 0x2093a3 0x2093a9 0x20935a 0x20935f 0x2093c6 0xc0 0x67 :=
  ⟨ip2093a3,ip2093a6,by decide,ip2093a9,by decide,ip2093ab,ip2093ad,ip2093b0,by decide,
    by decide,ip20935a,ip20935d,by decide,by decide,by decide⟩

variable {store join test more stop : Addr} {op : UInt8} {d : BitVec 8} {x : View}

def Output (pc : Addr) (regs : Regs) (ram : Ram) (y : View) : Prop :=
  y.pc = pc ∧ y.regs = regs ∧ y.ram = ram

theorem Tail.accept (h : Tail store join test more stop op d) (pc : x.pc = join)
    (si : x.regs[6] = 0) : Cert 4 x (Output test (accepted op x.regs) x.ram) := by
  apply Cert.atPc pc
  refine .issue h.bump rfl trivial fun _ => ?_
  let f := (incSpec (StatusFlags.ofRFLAGS x.flags) (x.regs[counter op].setWidth 32)).2.store x.flags
  change Cert 3 ⟨join+2,increment op x.regs,f,x.ram⟩ _
  refine .issue h.clear rfl trivial fun q => ?_
  let old := (increment op x.regs)[2].setWidth 32
  let g := (xorSpec (oracleBit q.oracle) old old).2.store f
  change Cert 2 ⟨join+2+2,Vector.set (increment op x.regs) 2
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),g,x.ram⟩ _
  rw [Form.xor_self]
  let r := Vector.set (increment op x.regs) 2 0
  change Cert 2 ⟨join+2+2,r,g,x.ram⟩ _
  refine .issue h.set rfl trivial fun _ => ?_
  change Cert 1 ⟨join+2+2+3,Vector.set r 6 (mergeGPR 8 1 r[6]),g,x.ram⟩ _
  have zero : r[6] = 0 := by simp [r,increment,h.distinct,si]
  rw [zero,show mergeGPR 8 1 0 = 1 by decide]
  exact Cert.jump (len := 2) (bs := 0xeb :: immBytes 8 0xa8) (delta := (0xa8#8).signExtend 64)
    h.jump test h.target h.low rfl (.done ⟨rfl,rfl,rfl⟩)

end Kernel.Proofs.Direct.EntryRestore.Nic.Link
