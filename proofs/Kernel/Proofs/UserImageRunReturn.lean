import Kernel.Proofs.UserImageRunEntry
import Kernel.Proofs.UserImageRunReturnSites
import Kernel.Proofs.UserCopyRunStack

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def noMem : Addr := 0xfffffffffffffff4

structure LeavesReturned (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x2057c4
  sp : y.regs[4] = 0x123fec0
  ax : y.regs[0] = v
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

structure Unwind (m : Ram) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x20bd8c
  sp : y.regs[4] = 0x123fe88
  ax : y.regs[0] = v
  mem : y.ram = m

variable {s d : Fin 16} {x y : View} {m : Ram} {v : Addr}

theorem pop_sites : UserCopy.PopSites 0x20bd8c := by
  constructor <;> decide +kernel

theorem unwind_error (pc : y.pc = 0x20bd81) (sp : y.regs[4] = 0x123fe60#64) :
    Cert 2 y (Unwind y.ram noMem) := by
  apply Cert.atPc pc
  image_reject [sp]
  image_unwind []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [sp,Form.add_value]
  · simp [noMem]

theorem unwind_ok (pc : y.pc = 0x20bd7d) (sp : y.regs[4] = 0x123fe60#64) :
    Cert 3 y (Unwind y.ram 0) := by
  apply Cert.atPc pc
  image_accept []
  image_unwind []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [sp,Form.add_value]
  · simp [Form.xor_self]

theorem unwind (ret : memLoad x.ram 0x123feb8 64 = 0x2057c4)
    (h : Unwind m v y) (stack : Frame (Window 0x123fe88 56) (stored x) m) :
    Cert 7 y (fun z => LeavesReturned x v z ∧ z.ram = m) := by
  have safe : Inside Workspace 0x123fe88 56 := by direct_bounds
  have words : UserCopy.Words 0x123fe88 0x2057c4 x y.ram := by
    rw [h.mem]
    have before : UserCopy.Words 0x123fe88 0x2057c4 x (stored x) :=
      UserCopy.saved_words safe ret
    exact before.frame safe stack
  refine (UserCopy.restoreAt pop_sites h.pc h.sp safe (by decide) words).weaken fun z r => ?_
  exact ⟨⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans h.ax,r.bx,r.bp,
    r.r12,r.r13,r.r14,r.r15⟩,r.mem.trans h.mem⟩

theorem success_return (ret : memLoad x.ram 0x123feb8 64 = 0x2057c4)
    (pc : y.pc = 0x20bd7d) (sp : y.regs[4] = 0x123fe60)
    (stack : Frame (Window 0x123fe88 56) (stored x) y.ram) :
    Cert 10 y (fun z => LeavesReturned x 0 z ∧ z.ram = y.ram) :=
  (unwind_ok pc sp).bind (m := 7) fun _ u => unwind ret u stack

theorem error_return (ret : memLoad x.ram 0x123feb8 64 = 0x2057c4)
    (pc : y.pc = 0x20bd81) (sp : y.regs[4] = 0x123fe60)
    (mem : y.ram = stored x) :
    Cert 9 y (fun z => LeavesReturned x noMem z ∧ z.ram = stored x) := by
  refine (unwind_error pc sp).bind (m := 7) fun z u => ?_
  rw [mem] at u
  exact unwind ret u (Frame.refl _)

theorem stored_pages (x : View) (s : Fin 16) : Frame (SlotInit.pages s) x.ram (stored x) := by
  apply (stored_frame x).mono
  intro p hp
  have h := UserState.pages_area s p hp
  unfold BootPT.area at h
  unfold Window
  omega

theorem Scanned.pass (h : Scanned s d x y) (fit : Fits x.ram s d) : y.pc = 0x20bc02 := by
  rcases h.result with ok | ⟨_,i,lo,hi,present⟩
  · exact ok.1
  · exact False.elim (present.ne (fit.frame (stored_pages x s) i lo hi))

theorem Scanned.reject (h : Scanned s d x y) (tooLarge : ¬Fits x.ram s d) :
    y.pc = 0x20bd81 := by
  rcases h.result with ⟨_,ok⟩ | bad
  · exact False.elim (tooLarge (ok.frame fun p hp => (stored_pages x s p hp).symm))
  · exact bad.1

end Kernel.Proofs.Direct.UserImage
