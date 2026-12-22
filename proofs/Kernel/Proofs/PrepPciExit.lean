import Kernel.Proofs.PrepPciReady
import Kernel.Proofs.Loop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Exit (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (m : Ram) (s t : GrubBoot.State) : Prop where
  ready : Ready w e l h m t
  sp : t.cpu.GPR[4] = 0x123fef0
  ret : memLoad t.cpu.external 0x123fff8 64 = 0x20034b
  kept : Kept 0x123fef0 s.cpu.external t.cpu.external
  out : (t.cpu.RIP = 0x20aad8 ∧ t.cpu.GPR[0] = bump (w.payload 3).size ∧
         t.pci = commandState 6 ∧ h.Supported) ∨
        (t.cpu.RIP = 0x20ae4e ∧ PrepPlan.Reset t ∧ ¬ h.Supported)

structure Result (g : Setup) (m : Ram) (x : View) (p : Pci) : Prop where
  sp : x.sp = 0x123fef0
  kept : Kept 0x123fef0 m x.ram
  out : (x.pc = 0x20aad8 ∧ x.regs[0] = bump (g.w.payload 3).size ∧
         p = commandState 6 ∧ g.h.Supported) ∨
        (x.pc = 0x20ae4e ∧ p.command = 0 ∧ p.bars = resetBars ∧ ¬ g.h.Supported)

variable {s t : GrubBoot.State} {g : Setup}

theorem Exit.of_finished (ret : memLoad s.cpu.external 0x123fff8 64 = 0x20034b)
    (post : Finished g (Result g s.cpu.external) t) :
    Exit g.w g.e g.l g.h g.m s t := by
  obtain ⟨x,p,result,cur⟩ := post
  have kept : Kept 0x123fef0 s.cpu.external t.cpu.external :=
    result.kept.afterMatch cur.matchView.mem cur.ready.ctx.backed
  have regs : t.cpu.GPR = x.regs := cur.matchView.regs
  refine ⟨cur.ready,?_,kept.ret.trans ret,kept,?_⟩
  · rw [regs]
    exact result.sp
  rcases result.out with ⟨ip,ax,cfg,ok⟩ | ⟨ip,cmd,bars,bad⟩
  · exact .inl ⟨cur.matchView.pc.trans ip,by rw [regs,ax],cur.pci.trans cfg,ok⟩
  · exact .inr ⟨cur.matchView.pc.trans ip,by unfold PrepPlan.Reset; rw [cur.pci]; exact ⟨cmd,bars⟩,bad⟩

theorem Block.exit (ready : Ready g.w g.e g.l g.h g.m s)
    (ret : memLoad s.cpu.external 0x123fff8 64 = 0x20034b) (pci : s.pci = {})
    (run : Block g (PrepCert.project s.cpu) {} (Result g s.cpu.external)) :
    PrepJoin.Stage g.e g.h (PrepPlan.Safe g.w g.l g.m) s (Exit g.w g.e g.l g.h g.m s) :=
  (run (s := s) ⟨ready,.refl _,pci⟩).weaken fun out => Exit.of_finished ret out

end Kernel.Proofs.Direct.PrepPci
