import Kernel.Proofs.NicBarNetTxStopLeaf

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.NetRun.Destroy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem finishEioK {x : View} {bp : Addr} (pc : x.pc = 0x20a122) (sp : x.regs[4] = 0x123fe50)
    (saved : memLoad x.ram 0x123fed0 64 = bp)
    (target : memLoad x.ram 0x123fed8 64 = 0x209667)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Kernel.Proofs.Registry.PC.TxStopJournal.Cert (3+10) x (fun z => ∃ y, TxComplete.Epi y z ∧
      y.regs[3] = 0xfffffffffffffffb ∧ y.ram = x.ram) := by
  have h1 : (0x123fed0 : Addr).toNat = 0x123fed0 := rfl
  have h2 : (0x123fed8 : Addr).toNat = 0x123fed8 := rfl
  have slot : Inside SlotModel.Workspace (0x123fed0 : Addr) 8 :=
    ⟨by omega,by omega,fun _ l r => .inr (.inl ⟨by omega,by omega⟩)⟩
  have stack : Inside SlotModel.Workspace (0x123fed8 : Addr) 8 :=
    ⟨by omega,by omega,fun _ l r => .inr (.inl ⟨by omega,by omega⟩)⟩
  refine (Kernel.Proofs.Registry.PC.TxStopJournal.Checked.SlotModel.NetRun.Destroy.finish_call (a := 0x123fe90) pc sp
    (slot.mono fun _ => SlotModel.Workspace.input) (stack.mono fun _ => SlotModel.Workspace.input)
    saved target (by decide)).bind (m := 10) fun y r => ?_
  refine AvoidCert.weaken (eioK r.pc r.sp (by rw [r.ram]; exact ret)) ?_
  rintro z ⟨u,e,bx,ram⟩
  exact ⟨u,e,bx,ram.trans r.ram⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf
