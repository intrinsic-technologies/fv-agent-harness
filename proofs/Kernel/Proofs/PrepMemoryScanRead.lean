import Kernel.Proofs.PrepMemoryScanState
import Kernel.Proofs.PrepMemoryScanSites

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y : View} {r : PhysRange}
variable {i : Nat} {a : Addr} {b : ByteArray} {m : Ram}

structure Endpoints (r : PhysRange) (x : View) : Prop where
  lo : x.regs[3].setWidth 32 = spanLo r
  hi : x.regs[13].setWidth 32 = spanHi r

theorem scan_read (ip : x.pc = 0x20a9f1) (regs : ScanRegs l i x)
    (src : Module l w x.ram i a b) :
    PrepCert.Cert w l 2 x (fun y => y.pc = 0x20a9fa ∧ y.ram = x.ram ∧
      ScanRegs l i y ∧ Endpoints ⟨a,b.size⟩ y) := by
  have rd := PrepRam.span_read src.descriptor_safe src.descriptor_backed
  have first : PrepCert.Read x.ram (descriptor l i) 4 := by
    simpa using PrepRam.read_sub rd 0 4 (by decide)
  have second : PrepCert.Read x.ram (descriptor l i + 4) 4 := PrepRam.read_sub rd 4 4 (by decide)
  have pair := descriptor_pair src
  apply PrepCert.Cert.atPc ip
  prep_step ip20a9f1 with [regs.cx,regs.offset,descriptor_ea]
  · exact first
  prep_step ip20a9f5 with [regs.cx,regs.offset,descriptor_ea]
  · exact second
  refine .done ⟨rfl,rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa using regs.sp
  · simpa using regs.bp
  · simpa using regs.cx
  · simpa using regs.dx
  · simpa using regs.offset
  · simpa using regs.index
  · simpa using regs.si
  · simpa using pair.lo
  · simpa using pair.hi

theorem scan_select (ip : x.pc = 0x20a9fa) (regs : ScanRegs l i x)
    (fields : Endpoints ⟨a,b.size⟩ x) (src : Module l w m i a b) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = (if b.size = 0 then 0x20a9ff else 0x20aa21) ∧
      y.ram = x.ram ∧ ScanRegs l i y ∧ Endpoints ⟨a,b.size⟩ y) := by
  have flag := descriptor_nonempty src
  apply PrepCert.Cert.atPc ip
  prep_step ip20a9fa with [cmpReg32X,fields.lo,fields.hi]
  prep_jcc ip20a9fd to 0x20aa21 else 0x20a9ff
  refine .done ⟨?_,rfl,⟨regs.sp,regs.bp,regs.cx,regs.dx,regs.offset,regs.index,regs.si⟩,
    fields.lo,fields.hi⟩
  change (if condHolds 5 (cmpSpec (spanHi ⟨a,b.size⟩) (spanLo ⟨a,b.size⟩)) then
      (0x20aa21 : Addr) else 0x20a9ff) = _
  by_cases zero : b.size = 0
  · rw [ite_eq_right (mt flag.mp (not_not_intro zero))]
    simp [show b = ByteArray.empty by simpa using zero]
  · rw [ite_eq_left (flag.mpr zero)]
    simp [show b ≠ ByteArray.empty by simpa using zero]

end Kernel.Proofs.Direct.PrepMemory
