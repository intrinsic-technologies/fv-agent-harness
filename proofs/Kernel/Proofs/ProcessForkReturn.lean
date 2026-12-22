import Kernel.Proofs.ProcessRunImage
import Kernel.Proofs.ProcessRunSuccess
import Kernel.Proofs.FamilyForkTameCuts

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (Post noMem acceptable)
set_option autoImplicit false

variable {rs : Regs} {p c : Fin 16} {x t : View}

theorem ForkStages.returned {y z : View} {bp : Addr} (h : ForkStages rs p c x y z bp t) :
    t.pc = 0x200cae ∧ t.regs[4] = 0x123ff20 ∧
      t.regs[0] = (memLoad x.ram 0x20d1f4 32).setWidth 64 :=
  ⟨h.done.pc,h.done.sp,h.done.ax⟩

theorem ForkImageResult.returned (h : ForkImageResult rs p c x t) :
    t.pc = 0x200cae ∧ t.regs[4] = 0x123ff20 ∧
      ((acceptable x.ram p c ∧ ∃ y, Post p c x y ∧
          t.regs[0] = (memLoad y.ram 0x20d1f4 32).setWidth 64) ∨
        (¬ acceptable x.ram p c ∧ t.regs[0] = noMem)) := by
  obtain ⟨y,post,(⟨ok,_,u,v,bp,stages⟩ | ⟨bad,_,ret⟩)⟩ := h
  · obtain ⟨pc,sp,ax⟩ := stages.returned
    exact ⟨pc,sp,.inl ⟨ok,y,post,ax⟩⟩
  · exact ⟨ret.pc,ret.sp,.inr ⟨bad,ret.ax⟩⟩

theorem Family.ForkReply.returned (h : Family.ForkReply rs p c x t) :
    t.pc = 0x200cae ∧ t.regs[4] = 0x123ff20 :=
  let ⟨_,_,r⟩ := h
  ⟨r.returned.1,r.returned.2.1⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
