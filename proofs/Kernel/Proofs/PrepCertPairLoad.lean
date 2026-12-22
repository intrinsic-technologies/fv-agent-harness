import Kernel.Proofs.PrepCertPairState
import Kernel.Proofs.PrepCertPairSites
import Kernel.Proofs.PrepCertEntryGuards

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {i : Nat} {x : View}

theorem init (d : Data w l e x.ram) (ip : x.pc = 0x20aaea)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (count : memLoad x.ram 0x123ffb0 64 = bump l.sources.length) :
    Cert w l 6 x (Outer l x.ram 0 0x20ab0a) := by
  have value : memLoad x.ram (0x123ffb0#64) 64 = bump l.sources.length := count
  apply Cert.atPc ip
  prep_step ip20aaea with [bp,value]
  · exact PrepRam.stack_read d.bank (by decide) (by decide)
  prep_step ip20aaee with [limit]
  prep_step ip20aaf2 with [d.limit32]
  prep_step ip20aaf4 with [Form.immByteX,PrepParams.byteWrite]
  prep_step ip20aaf7
  prep_jmp8 ip20aaf9 to 0x20ab0a
  refine .done ?_
  constructor <;> first | rfl | prep_regs [bp,sp,value,limit,d.limit32]
  rfl

theorem first (h : Outer l m 0 0x20ab0a x) :
    Cert w l 2 x (Outer l m 0 0x20aafb) := by
  apply Cert.atPc h.ip
  prep_step ip20ab0a with [h.dx]
  prep_jcc ip20ab0d to 0x20aafb else 0x20ab0f
  exact .done ⟨rfl,h.sp,h.bp,h.ax,h.cx,h.dx,h.ram⟩

theorem load (d : Data w l e m) (hi : i < total l) (pos : 0 < i)
    (h : Outer l m i 0x20ab0a x) : Cert w l 6 x (Inner w l m i 0 0x20ab2b) := by
  have small := d.size
  have ne : bump i ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [bump,addr_nat (by omega)] at z
    exact (Nat.ne_of_gt pos) z
  have pair := d.scan.spans i hi
  have top : memLoad m (spanAddr i + 4#64) 32 = spanHi (stackSpan l w i) := pair.hi
  apply Cert.atPc h.ip
  prep_step ip20ab0a with [h.dx]
  prep_jcc ip20ab0d to 0x20aafb else 0x20ab0f
  erw [PrepParams.test_je, beq_eq_false_iff_ne.mpr ne]
  prep_step ip20ab0f with [h.dx,h.bp,h.ram,ea,pair.lo]
  · exact d.lo hi
  prep_step ip20ab16 with [h.dx,h.bp,endEA,top]
  · exact d.hi hi
  prep_step ip20ab1e
  prep_jmp8 ip20ab21 to 0x20ab2b
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals first | rfl | prep_regs [h.sp,h.bp,h.ax,h.cx,h.dx,h.ram,Entry.narrow,pair.lo,top]
  all_goals rfl

end Kernel.Proofs.Direct.PrepCert.Pairs
