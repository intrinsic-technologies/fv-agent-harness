import Kernel.Proofs.FlowCertAdminLoops
import Kernel.Proofs.NicBarControlPath
import Kernel.Proofs.SlotModelDma

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions FlowCert
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y : View} {i : Nat}

theorem rssStore (hi : i < 128) (m : Ram) (v : BitVec 32) :
    Frame NicBar.ControlMem m (memStore m (dword 0x1609000 i) v) := by
  have atWord : (dword 0x1609000 i).toNat = 0x1609000 + 4*i :=
    addr_sum (0x1609000 : Addr) (4*i) (by simp; omega)
  refine Frame.afterWrite m _ v (.refl _) (by omega) ?_
  intro p hp lo top
  unfold NicBar.ControlMem NicBar.ConfigBytes NicBar.EventPage Window at hp
  omega

theorem rssTail (pc : x.pc = 0x209fb7) (idx : x.regs[1] = bump i) (hi : i < 128) :
    GuardCert 3 x (CountedTail 1 (i+1) 128 0x209fb0 0x209fc3 x) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip209fb7 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [idx,bump_next]
  refine GuardCert.issue ip209fba rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [idx,bump_next]
  refine GuardCert.jcc ip209fc1 0x209fb0 0x209fc3 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply GuardCert.done
  refine ⟨bump_branch (limit := 128) (i+1) hi (by decide) _ _,?_,?_,rfl,rfl⟩
  · intro j hj keep
    have ne : 1 ≠ j := fun eq => keep (by simp [eq])
    simp [ne]
  · simp

theorem rssCycle (ax : x.regs[0] = 0) (hi : i < 128) (h : QueueLoop x i y) :
    NicBar.ControlPath 4 y (QueueLoop x (i+1)) := by
  have pc : y.pc = 0x209fb0 := h.pc.trans (by simp [Nat.ne_of_lt hi])
  have eax := (h.regs 0 (by decide) (by decide)).trans ax
  have valid : Inside Dma (dword 0x1609000 i) 4 := queueInside.sub (4*i) 4 (by omega)
  apply NicBar.ControlPath.atPc pc
  refine NicBar.ControlPath.issue (.inr ⟨dma209fb0,?_⟩) rfl ?_ fun _ => ?_
  · intro _ m
    change Frame NicBar.ControlMem m (memStore m
      (y.ea (.abs (some 1) 2 0x1609000) 7) (y.regs[0].setWidth 32))
    simpa [View.ea,View.reg,h.index,scaled4,queueAddr] using rssStore hi m (y.regs[0].setWidth 32)
  · simpa [dma32,View.ea,View.reg,h.index,scaled4,queueAddr] using valid
  simp only [dma32]
  direct_normalize
  simp only [eax,h.index,scaled4,queueAddr]
  apply NicBar.ControlPath.ofGuard
  refine GuardCert.weaken (rssTail rfl h.index hi) ?_
  intro z t
  obtain ⟨f,hf⟩ := h.flags
  refine ⟨t.pc,t.index,h.regs.trans t.keep,?_,?_⟩
  · rw [t.flags]
    change ∃ f, (cmpSpec (bump (i+1)) (bump 128)).store y.flags = StatusFlags.store f x.flags
    rw [hf,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [t.ram]
    exact h.mem.store hi queueInside

theorem rssClear (pc : x.pc = 0x209fb0) (ax : x.regs[0] = 0) (cx : x.regs[1] = 0) :
    NicBar.ControlPath (4*128) x (QueueLoop x 128) :=
  NicBar.ControlPath.iterate (QueueLoop x) (fun lt => rssCycle ax lt) 128 (j := 0) rfl
    ⟨pc,cx,KeepsRegs.refl _ _,
      ⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,.start⟩

end Kernel.Proofs.Direct.NicExec.Queue
