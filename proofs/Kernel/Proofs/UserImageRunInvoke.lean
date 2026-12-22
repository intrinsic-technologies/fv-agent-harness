import Kernel.Proofs.UserImageRunCount
import Kernel.Proofs.UserImageRunUniform

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open ProcessRun (entryAddr)
open UserRun (SlotBacked)
open HighCert (Track)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def nested (x : View) := memStore (savedArgs x) 0x123feb8 0x2057c4#64

def savedCall (s d : Fin 16) (x : View) (m : Ram) := memStore (memStore (memStore
  (memStore (memStore (memStore m 0x123feb0 0x123fee0#64) 0x123fea8 (entryAddr s))
  0x123fea0 (entryAddr d)) 0x123fe98 x.regs[13]) 0x123fe90 x.regs[12]) 0x123fe88 noMem

structure Passing (s d : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20bb40
  sp : y.regs[4] = 0x123feb8
  bp : y.regs[5] = 0x123fee0
  bx : y.regs[3] = noMem
  dst : y.regs[7] = bump d.val
  src : y.regs[6] = bump s.val
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = entryAddr d
  r15 : y.regs[15] = entryAddr s
  mem : y.ram = nested x

variable {s d : Fin 16} {x y : View} {m : Ram}

theorem Counted.invoke (h : Counted s d x y) (ok : tooMany x.ram s d = false) :
    Cert 7 y (Passing s d x) := by
  have pc : y.pc = 0x2057a9 := h.pc.trans (by simp [ok])
  have cx : y.regs[1] = 0x20d210#64 := h.cx
  have sp : y.regs[4] = 0x123fec0#64 := h.sp
  apply Cert.atPc pc
  image_wrapper_args []
  reg_step ip2057b2 with [UserMap.sub64,UserMap.sub_value,h.src,cx,h.ax]
  image_wrapper_shr [h.src]
  reg_step ip2057b9 with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  image_wrapper_call [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,h.bp,h.bx,h.dst,h.r12,h.r13,h.mem,nested,entryAddr,ProcessRun.lm]

theorem Passing.saved (h : Passing s d x y) : stored y = savedCall s d x (nested x) := by
  unfold stored
  rw [h.mem,h.bp,h.r15,h.r14,h.r13,h.r12,h.bx]
  rfl

theorem nested_frame (x : View) :
    Frame (fun p => ¬Window 0x123feb8 48 p) x.ram (nested x) := by
  direct_frame [nested,savedArgs]

theorem nested_pages (x : View) (s : Fin 16) : Frame (SlotInit.pages s) x.ram (nested x) := by
  apply (nested_frame x).mono
  intro p hp
  have h := UserState.pages_area s p hp
  unfold BootPT.area at h
  unfold Window
  omega

theorem nested_slot (x : View) (s : Fin 16) :
    Frame (c6iMetalLayout.slotRange s).contains x.ram (nested x) := by
  apply (nested_frame x).mono
  intro p hp
  have hi := UserState.slot_high hp
  unfold Window
  omega

theorem savedCall_frame (s d : Fin 16) (x : View) (m : Ram) :
    Frame (fun p => ¬Window 0x123fe88 48 p) m (savedCall s d x m) := by
  direct_frame [savedCall]

theorem Passing.input (p : Passing s d x y) (h : Caller s d x) : CopyInput s d y := by
  refine ⟨⟨p.pc,p.sp,?_,?_,?_,?_⟩,h.ne,?_,?_,?_⟩
  · rw [p.dst,bump,BitVec.setWidth_ofNat_of_le (by decide)]
  · rw [p.src,bump,BitVec.setWidth_ofNat_of_le (by decide)]
  · rw [p.mem]
    apply h.layout.frame ((nested_frame x).mono ?_)
    intro a ha
    unfold UserMap.layoutArea Window at ha
    unfold Window
    omega
  · rw [p.mem]; exact h.tree.frame (nested_pages x s)
  · rw [p.mem]; exact h.parent.frame (nested_slot x s)
  · rw [p.mem]; exact h.child.frame (nested_slot x d)
  · rw [p.mem]; exact h.target.frame (nested_pages x d)

theorem Caller.run (h : Caller s d x) :
    ∃ n, ∀ y, Passing s d x y → Track (fun _ => False) (journal d) n y (LeavesPost s d y) := by
  have tree := h.tree.frame (nested_pages x s)
  have other : UserState.Tree (savedCall s d x (nested x)) s := by
    apply tree.frame ((savedCall_frame s d x _).mono ?_)
    intro a ha
    have area := UserState.pages_area s a ha
    unfold BootPT.area at area
    unfold Window
    omega
  have ret : memLoad (nested x) 0x123feb8 64 = 0x2057c4 := word64_at _ _ _
  obtain ⟨n,run⟩ := copy_leaves_uniform tree other h.ne (h.parent.frame (nested_slot x s)) ret
  exact ⟨n,fun y p => run y p.mem p.saved (p.input h)⟩

end Kernel.Proofs.Direct.UserImage
