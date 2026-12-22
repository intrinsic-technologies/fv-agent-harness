import Kernel.Proofs.PrepMemoryGapState

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x : View} {m : Ram}
variable {u v : Addr}

theorem image_args (ip : x.pc = 0x20aca3) (h : GapState w e m u v x) :
    PrepCert.Cert w l 5 x (GapArgs w e m u v 0x20acb7 0x20d210 0x803000) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20aca3
  prep_step ip20aca8
  prep_step ip20acad with [UserMap.sub64]
  prep_step ip20acb0
  prep_step ip20acb5
  obtain ⟨sp,bp,service,tools,len,top,slot,saved⟩ := h
  refine .done ⟨⟨?_,?_,?_,?_,?_,?_,slot,saved⟩,rfl,?_,?_,?_⟩
  all_goals simp <;> first | assumption | rfl

theorem stage_args (ip : x.pc = 0x20acbc) (h : GapState w e m u v x) :
    PrepCert.Cert w l 3 x (GapArgs w e m u v 0x20acc8 0x804000 0x900000) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20acbc
  prep_step ip20acc1
  prep_step ip20acc6
  obtain ⟨sp,bp,service,tools,len,top,slot,saved⟩ := h
  refine .done ⟨⟨?_,?_,?_,?_,?_,?_,slot,saved⟩,rfl,?_,?_,?_⟩
  all_goals simp <;> first | assumption | rfl

theorem service_args (hw : valid w) (ip : x.pc = 0x20accd)
    (h : GapState w e m u (bump w.elfService.size) x) :
    PrepCert.Cert w l 5 x (fun y =>
      GapArgs w e m u (bump w.elfService.size) 0x20ace0
        (0x900000+w.elfService.size) 0xb00000 y ∧ y.regs[12] = 0x200000) := by
  have sz : w.elfService.size ≤ 0x200000 := Nat.le_trans hw.1.serviceElfValid.2.1 (by decide)
  apply PrepCert.Cert.atPc ip
  prep_step ip20accd
  prep_step ip20acd3
  prep_step ip20acd8 with [PrepMap.sub32X,h.top]
  prep_step ip20acdb with [h.service]
  prep_step ip20acde
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_,?_,h.slot,h.saved⟩,rfl,?_,?_,?_⟩,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len
  · simpa using h.top
  · simp
  · simp
  · simpa using remaining_len 0x900000 0x200000 _ sz (by decide)
  · simp

theorem tools_args (hw : valid w) (ip : x.pc = 0x20ace5)
    (h : GapState w e m (bump w.elfTools.size) v x) (limit : x.regs[12] = 0x200000) :
    PrepCert.Cert w l 5 x (GapArgs w e m (bump (0xb00000+w.elfTools.size)) v
      0x20acf4 (0xb00000+w.elfTools.size) 0xd00000) := by
  have sz : w.elfTools.size ≤ 0x200000 := Nat.le_trans hw.1.toolsElfValid.2.1 (by decide)
  apply PrepCert.Cert.atPc ip
  prep_step ip20ace5 with [PrepMap.sub32X,h.tools,limit]
  prep_step ip20ace8 with [h.bp,h.slot]
  · exact PrepRam.stack_read h.saved.bank (by decide) (by decide)
  prep_step ip20acec with [h.slot]
  prep_step ip20acef
  prep_step ip20acf1
  refine .done ⟨⟨?_,?_,?_,?_,?_,?_,h.slot,h.saved⟩,rfl,?_,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.slot
  · simpa using h.len
  · simpa using h.top
  · simpa using h.slot
  · simp
  · simpa using remaining_len 0xb00000 0x200000 _ sz (by decide)

theorem controller_args (hw : valid w) (ip : x.pc = 0x20acf9) (h : GapState w e m u v x) :
    PrepCert.Cert w l 5 x (GapArgs w e m u (bump (0xd00000+w.elfController.size))
      0x20ad0d (0xd00000+w.elfController.size) 0x1200000) := by
  have sz : w.elfController.size ≤ 0x500000 := Nat.le_trans hw.1.controllerElfValid.2.1 (by decide)
  apply PrepCert.Cert.atPc ip
  prep_step ip20acf9 with [PrepMap.lea32X,h.len]
  prep_step ip20ad00
  prep_step ip20ad05 with [PrepMap.sub32X,h.len]
  prep_step ip20ad08
  prep_step ip20ad0b
  refine .done ⟨⟨?_,?_,?_,?_,?_,?_,h.slot,h.saved⟩,rfl,?_,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len
  · simpa [leaSpec] using controller_end _ sz
  · simpa [leaSpec] using controller_end _ sz
  · simp
  · simpa using remaining_len 0xd00000 0x500000 _ sz (by decide)

end Kernel.Proofs.Direct.PrepMemory
