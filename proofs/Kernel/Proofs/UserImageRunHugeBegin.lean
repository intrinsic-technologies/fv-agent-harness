import Kernel.Proofs.UserImageRunLocals
import Kernel.Proofs.UserImageRunSmall
import Kernel.Proofs.UserImageRunHugeSites

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

structure LargeLoop (s d : Fin 16) (x : View) (i : Nat) (y : View) : Prop
    extends LargeRegs s d i y where
  pc : y.pc = largePc i
  current : ∃ m, LargeWords s d m ∧ Progress s d x m (16384+i) y.ram

variable {s d : Fin 16} {x y : View}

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
  image_large_dest [bp,root,low,SlotInit.shr_z]
  image_large_base [bp,base,start]
  image_large_init [bp,rd,h.limit]
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [bp,h.sp,h.limit,Form.xor_self,bump,savedLarge,table]

theorem SmallLoop.finish (h : SmallLoop s d x 16384 y) : Cert 15 y (LargeLoop s d x 0) := by
  refine h.setup.weaken ?_
  rintro z ⟨pc,r,mem⟩
  refine ⟨r,pc,savedLarge s d y.ram,saved_large_words d (small_words h.progress.stack).2.2,?_⟩
  rw [mem]
  exact h.progress.restack (saved_large_frame s d y.ram)

end Kernel.Proofs.Direct.UserImage
