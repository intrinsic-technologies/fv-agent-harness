import Kernel.Proofs.UserImageRunMapHugeEntry

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure HugeReturned (ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fec0
  ax : y.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs y.regs

variable {s : Fin 16} {ret : Addr} {x y : View}

theorem huge_pop_sites : Direct.UserCopy.PopSites 0x207a5c :=
  ⟨ip207a5c.bytes,ip207a5d.bytes,ip207a5f.bytes,ip207a61.bytes,ip207a63.bytes,
    ip207a65.bytes,ip207a66.bytes⟩

theorem MappedCall.hugeWords (h : MappedCall s ret x) :
    Direct.UserCopy.Words 0x123fe88 ret x (hugeSaved x) := by
  have safe : Inside Workspace 0x123fe88 56 := by slot_guard []
  have before : Direct.UserCopy.Words 0x123fe88 ret x (Direct.UserCopy.saved 0x123fe88 x) :=
    UserCopy.saved_words safe h.retWord
  apply UserCopy.Words.frame before safe
  refine Frame.afterWrite _ 0x123fe80#64 0xffffffffffffffea#64 (Frame.refl _) (by decide) ?_
  intro p hp _ hi
  exact Nat.not_lt_of_ge hp.1 hi

theorem huge_discard (pc : y.pc = 0x207a56) (sp : y.regs[4] = 0x123fe80) :
    Cert 2 y (fun z => z.pc = 0x207a5c ∧ z.regs[4] = 0x123fe88 ∧ z.regs[0] = 0 ∧
      KeepsRegs [0,4] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip207a56 with []
  slot_step ip207a58 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [sp]
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem huge_return (h : MappedCall s ret x) (pc : y.pc = 0x207a56)
    (sp : y.regs[4] = 0x123fe80)
    (regs : KeepsRegs [0,1,2,3,4,5,6,7,8,12,13,14,15] x.regs y.regs)
    (stack : Frame (Window 0x123fe88 56) (hugeSaved x) y.ram) :
    Cert 9 y (fun z => HugeReturned ret x z ∧ z.ram = y.ram) := by
  refine (huge_discard pc sp).bind (m := 7) ?_
  rintro z ⟨ip,rsp,ax,keep,mem⟩
  have safe : Inside Workspace 0x123fe88 56 := by slot_guard []
  have words : Direct.UserCopy.Words 0x123fe88 ret x z.ram := by
    rw [mem]
    exact UserCopy.Words.frame h.hugeWords safe stack
  refine (UserCopy.restoreAt huge_pop_sites ip rsp safe h.low words).weaken fun _ r =>
    ⟨⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans ax,?_⟩,r.mem.trans mem⟩
  intro j hj free
  by_cases bx : j = 3
  · subst j; exact r.bx
  by_cases bp : j = 5
  · subst j; exact r.bp
  by_cases r12 : j = 12
  · subst j; exact r.r12
  by_cases r13 : j = 13
  · subst j; exact r.r13
  by_cases r14 : j = 14
  · subst j; exact r.r14
  by_cases r15 : j = 15
  · subst j; exact r.r15
  simp at free
  exact (r.regs j hj (by simp; omega)).trans ((keep j hj (by simp; omega)).trans
    (regs j hj (by simp; omega)))

end Kernel.Proofs.Direct.SlotModel.UserImage
