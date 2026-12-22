import Kernel.Proofs.PrepMemoryScanRead
import Kernel.Proofs.PrepMapNear

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m : Ram}
variable {i : Nat} {a : Addr} {b : ByteArray}

theorem empty_index (ip : x.pc = 0x20a9ff) (regs : ScanRegs l i x)
    (idx : i = 2) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = 0x20aa0b ∧ y.ram = x.ram ∧ ScanRegs l i y) := by
  apply PrepCert.Cert.atPc ip
  subst i
  map_flag ip20a9ff ip20aa03 true to 0x20aa0b
  · change condHolds 4 (cmpSpec (x.regs[15].setWidth 32) 2) = true
    rw [regs.index]
    rfl
  exact .done ⟨rfl,rfl,regs.sp,regs.bp,regs.cx,regs.dx,regs.offset,regs.index,regs.si⟩

theorem empty_ea (i : Nat) :
    0x123fff0#64 + bump (8*i) + 0xffffffffffffff60#64 = spanAddr (4+i) := by
  rw [BitVec.add_assoc,BitVec.add_comm (bump (8*i)),← BitVec.add_assoc]
  exact module_ea i

theorem empty_store (ip : x.pc = 0x20aa0b) (regs : ScanRegs l i x)
    (hi : i < 4) (bank : Bank x.ram) :
    PrepCert.Cert w l 3 x (fun y =>
      y.pc = 0x20aac0 ∧ y.ram = memStore x.ram (spanAddr (4+i)) (0#64) ∧
      y.regs[7] = 7 ∧ ScanRegs l i y) := by
  obtain ⟨lo,up⟩ := span_slot hi
  apply PrepCert.Cert.atPc ip
  prep_step ip20aa0b with [regs.bp,regs.offset,empty_ea]
  · exact PrepRam.stack_store bank (by omega) (by omega)
  · exact PrepRam.stack_permit _ (by omega) (by omega)
  prep_step ip20aa17
  prep_jmp_near ip20aa1c to 0x20aac0
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simpa using regs.sp
  · simpa using regs.bp
  · simpa using regs.cx
  · simpa using regs.dx
  · simpa using regs.offset
  · simpa using regs.index
  · simpa using regs.si

theorem empty_return (ip : x.pc = 0x20aac0) (regs : ScanRegs l i x) (status : x.regs[7] = 7) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = 0x20a9e1 ∧ y.ram = x.ram ∧ ScanRegs l i y) := by
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20aac0 ip20aac3 true to 0x20a9e1
  · change condHolds 4 (cmpSpec (x.regs[7].setWidth 32) 7) = true
    rw [status]
    rfl
  exact .done ⟨rfl,rfl,regs.sp,regs.bp,regs.cx,regs.dx,regs.offset,regs.index,regs.si⟩

structure ScannedOne (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram)
    (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x20a9e1
  regs : ScanRegs l i y
  state : ScanState w l e m (i+1) y.ram

theorem scan_empty (hw : valid w) (hi : i < 4)
    (ip : x.pc = 0x20a9ff) (regs : ScanRegs l i x) (s : ScanState w l e m i x.ram)
    (src : Module l w x.ram i a b) (zero : b.size = 0) :
    PrepCert.Cert w l (2 + (3+2)) x (ScannedOne w l e m i) := by
  refine (empty_index ip regs ((limits hw src).2 zero)).bind fun _ idx => ?_
  refine (empty_store idx.1 idx.2.2 hi (idx.2.1.symm ▸ s.bank)).bind fun _ put => ?_
  apply (empty_return put.1 put.2.2.2 put.2.2.1).weaken
  rintro y ⟨pc,eq,h⟩
  refine ⟨pc,h,?_⟩
  rw [eq,put.2.1,idx.2.1]
  exact s.zero hi src zero

end Kernel.Proofs.Direct.PrepMemory
