import Kernel.Proofs.UserImageRunSlotSmall

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (SmallLoop LargeRegs savedLarge small_words large)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem SmallLoop.setup (h : SmallLoop s d x 16384 y) :
    Cert 15 y (fun z => z.pc = 0x20bd03 ∧ LargeRegs s d 0 z ∧ z.ram = savedLarge s d y.ram) := by
  have pc : y.pc = 0x20bca9 := h.pc
  have bp : y.regs[5] = 0x123feb0#64 := h.bp
  obtain ⟨root,base,src⟩ := small_words h.progress.stack
  have low := SlotInit.high d (p := 35) (by decide)
  simp [table] at low
  have start : c6iMetalLayout.slotBase d + 0x4000000#64 = large d 0 := rfl
  have rd : memLoad (memStore y.ram 0x123fe78#64 (large d 0)) 0x123fe70#64 64 = table s 35 := by
    rw [read_past _ _ _ _ _ (by decide),src]
  apply Cert.atPc pc
  slot_step ip20bca9 with [bp,root,low,SlotInit.shr_z]
  · slot_guard []
  slot_step ip20bcad with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bcb4 with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bcb7 with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bcbb with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bcc5 with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bccd with [bp,root,low,SlotInit.shr_z]
  slot_step ip20bcd1 with [bp,base,start]
  · slot_guard []
  slot_step ip20bcd5 with [bp,base,start]
  slot_step ip20bcdc with [bp,base,start]
  · slot_guard []
  slot_step ip20bce0 with [bp,base,start]
  slot_step ip20bce2 with [bp,rd,h.limit]
  · slot_guard []
  slot_step ip20bce6 with [bp,rd,h.limit]
  · slot_guard []
  slot_step ip20bcea with [bp,rd,h.limit]
  · slot_guard []
  refine Cert.jump ip20bcee 0x20bd03 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [bp,h.sp,h.limit,bump,savedLarge,table]

end UserImage

slot_rule UserImage.SmallLoop.finish
slot_rule UserImage.LargeRegs.prepare
slot_rule UserImage.ChunkRegs.publish
slot_rule UserImage.LargeRegs.copy
slot_rule UserImage.LargeLoop.tail
slot_rule UserImage.LargeLoop.hole
slot_rule UserImage.LargeLoop.mapped
slot_rule UserImage.large_loop
slot_rule UserImage.LargeLoop.finish
slot_rule UserImage.scan_uniform
slot_rule UserImage.copy_leaves_uniform

end Kernel.Proofs.Direct.SlotModel
