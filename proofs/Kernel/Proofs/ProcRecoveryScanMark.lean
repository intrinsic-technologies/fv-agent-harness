import Kernel.Proofs.ProcRecoveryScanAcc
import Kernel.Proofs.ProcRecoveryScanReload

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def marked (s : Addr) (a : Acc) (m : Ram) := memStore m (s+88) (flag a.found)

structure Marked (s last : Addr) (a : Acc) (x y : View) : Prop where
  pc : y.pc = 0x206105
  top : y.regs[1] = last
  regs : KeepsRegs [1,2,6,7,8] x.regs y.regs
  mem : y.ram = marked s a x.ram

variable {s src info entry : Addr} {x y : View} {i : Nat} {n : BitVec 16} {a : Acc}

theorem mark (stack : Inside Workspace s 160) (c : Loaded s src info i x y)
    (l : Fixed s src entry n y.ram) (v : Values s a y.ram) :
    Cert 10 y (Marked s (Check.endVal x.ram (phAt i)) (a.update entry x.ram i) y) := by
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  have top : memLoad y.ram (s+48#64) 64 = Check.endVal x.ram (phAt i) := c.last
  have point : memLoad y.ram (s+72#64) 64 = entry := l.point
  have seen : memLoad y.ram (s+88#64) 64 = flag a.found := v.found
  apply Cert.atPc c.pc
  wide_step ip2060e0
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 48 8 (by decide)
  wide_step ip2060e4
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 72 8 (by decide)
  byte_step ip2060e8 with [c.bp,BitVec.add_assoc,top,point]
  wide_step ip2060eb
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 88 8 (by decide)
  reg_step ip2060ef with [c.bp,BitVec.add_assoc,seen]
  extra_step ip2060f1 with []
  reg_step ip2060f7 with [PrepMap.cmov32X]
  byte_step ip2060fb with [c.va]
  reg_step ip2060fe with [PrepMap.cmov32]
  wide_step ip206101
  · simp [c.bp,BitVec.add_assoc]; exact stack.sub 88 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨b,d,e,f,g⟩ := keep
    simp [Ne.symm b,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]
  · have eq := cover_value a.found entry (phVa x.ram (phAt i)) (Check.endVal x.ram (phAt i))
    simp [cmovSpec] at eq
    simp [marked,Acc.update,c.bp,BitVec.add_assoc,eq]

end Kernel.Proofs.Direct.ProcRecovery.Scan
