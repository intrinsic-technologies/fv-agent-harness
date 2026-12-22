import Kernel.Proofs.PrepMemoryScanReload

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x : View} {r : PhysRange} {i : Nat}

theorem scan_store (hi : i < 4) (bank : Bank x.ram) (ip : x.pc = 0x20aa8e)
    (h : Reloaded l i r x) :
    PrepCert.Cert w l 4 x (fun y =>
      y.pc = 0x20aac0 ∧ y.ram = memStore x.ram (sizeAddr i) (spanLen r) ∧
      y.regs[7] = 0 ∧ ScanRegs l i y) := by
  have bound := size_nat hi
  have ea : 0x123fff0#64 + (bump i <<< 2) + 0xffffffffffffff90#64 = sizeAddr i := size_ea i
  apply PrepCert.Cert.atPc ip
  prep_jmp8 ip20aa8e to 0x20aaa5
  prep_step ip20aaa5 with [h.regs.bp,h.regs.index,h.len]
  all_goals rw [ea]
  · exact PrepRam.stack_store bank (by omega) (by omega)
  · exact PrepRam.stack_permit _ (by omega) (by omega)
  prep_step ip20aaaa
  prep_jmp8 ip20aaac to 0x20aac0
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simpa using h.regs.sp
  · simpa using h.regs.bp
  · simpa using h.regs.cx
  · simpa using h.regs.dx
  · simpa using h.regs.offset
  · simpa using h.regs.index
  · simpa using h.regs.si

theorem scan_return (ip : x.pc = 0x20aac0) (regs : ScanRegs l i x) (status : x.regs[7] = 0) :
    PrepCert.Cert w l 4 x (fun y => y.pc = 0x20a9e1 ∧ y.ram = x.ram ∧ ScanRegs l i y) := by
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20aac0 ip20aac3 false to 0x20aac9
  · change condHolds 4 (cmpSpec (x.regs[7].setWidth 32) 7) = false
    rw [status]
    rfl
  map_flag_near ip20aac9 ip20aacb true to 0x20a9e1
  · prep_regs [status]
    rfl
  exact .done ⟨rfl,rfl,regs.sp,regs.bp,regs.cx,regs.dx,regs.offset,regs.index,regs.si⟩

def reloadCost (r : PhysRange) := 8 + (stageTests r + (4 + 4))

theorem scan_resume (hi : i < 4) (ok : Checks i r) (h : SpanBack i r x)
    (slots : ScanSlots l x.ram) (bank : Bank x.ram) :
    PrepCert.Cert w l (reloadCost r) x (fun y =>
      y.pc = 0x20a9e1 ∧ y.ram = memStore x.ram (sizeAddr i) (spanLen r) ∧ ScanRegs l i y) := by
  unfold reloadCost
  refine (scan_reload h slots bank).bind fun _ reload => ?_
  refine (scan_stage ok reload.1 reload.2.2).bind fun _ stage => ?_
  have eq := stage.2.1.trans reload.2.1
  refine (scan_store hi (eq.symm ▸ bank) stage.1 stage.2.2).bind fun _ put => ?_
  apply (scan_return put.1 put.2.2.2 put.2.2.1).weaken
  rintro y ⟨pc,ram,regs⟩
  exact ⟨pc,by rw [ram,put.2.1,eq],regs⟩

end Kernel.Proofs.Direct.PrepMemory
