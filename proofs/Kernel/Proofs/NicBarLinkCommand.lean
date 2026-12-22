import Kernel.Proofs.NicBarLinkDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start h i j : Nat} {up : Bool} {r : Regs}

theorem commandFrame (ret : LinkDisable.Returned w e sig b start h up i x j y) :
    Segment w e sig i x j y ∧ Frame (Window 0x123ffa8 56) x.cpu.external y.cpu.external := by
  have hw := ret.out.ready.cpu.world
  have fr : Frame (fun p => nicFixed w p ∨ Window 0x123ffa8 56 p)
      x.cpu.external y.cpu.external := by
    apply ret.out.frame.mono
    intro p hp
    have protected' : NicAdmin.Protected w p := hp.elim
      (fun a => ⟨a.1,a.2.1⟩) (fun a => NicExec.protectedOfWorkspace hw
        (BootPair.ResetWords.workspace (.inl a)))
    change NicAdmin.Protected w p ∧ ¬ Window 0x123fe28 96 p ∧
      (¬ Window 0x123ff60 2 p ∧ p ≠ 0x123ff63) ∧
      ¬ Window 0x123fed8 64 p ∧ ¬ Window 0x62a9e0 2 p
    unfold nicFixed Window at hp
    have skip : p ≠ 0x123ff63 := by
      intro hit
      have address : p.toNat = 0x123ff63 := congrArg BitVec.toNat hit
      omega
    refine ⟨protected',?_,⟨?_,skip⟩,?_,?_⟩
    all_goals unfold Window
    all_goals omega
  exact ⟨⟨ret.path.map (fun _ _ _ _ _ q => ⟨.read q.1,q.2⟩),ret.out.strings,
    fr.mono fun _ => Or.inl⟩,fr.mono fun _ => Or.inr⟩

theorem command (hb : Booted pin w e b) (pre : LinkDisable.Start w e sig b start h up i x)
    (req : LinkDisable.Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (saved : NicExec.Saved r x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x (End w e sig b r i x) := by
  apply (LinkDisable.enter hb pre).plan.bind
  intro k a cmd
  apply (cmd.run hb (req.keep cmd.control.same) (cmd.control.admin admin)
    (cmd.control.aenq events) (clear.frame (LinkDisable.acq cmd.control.mem))).bind
  intro l c ret
  apply (ret.branch cmd hb).plan.bind
  intro n z next
  obtain ⟨body,stack⟩ := commandFrame ret
  have full := ((Segment.caller cmd.caller).trans body).trans (Segment.part next.part next.path)
  have saved' := saved.frame ((cmd.caller.controls hb.1).mono fun _ => Or.inl)
  have keep : Frame (Window 0x123ffa8 56) c.cpu.external z.cpu.external := by
    apply next.part.frame.mono
    intro p hp
    refine ⟨(NicExec.reportKept hb.1 (.inl hp)).1.1,?_⟩
    unfold Window at hp ⊢
    omega
  have freq : NanoTime.mhz z.cpu.external ≠ 0 := by
    have eq := NanoTime.freq_frame (body.fixed.mono (fun p hp => nic_fixed_below hb.1
      (by unfold inData at hp; omega)))
    rw [next.part.frequency,eq]
    exact cmd.nz
  have bound : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by
    have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
    have tail : memLoad z.cpu.external 0x62a9e0 16 = memLoad c.cpu.external 0x62a9e0 16 := by
      apply next.part.frame.load
      refine ⟨area.1,area.2.1,?_⟩
      intro p lo hi
      refine ⟨Inputs.stable hb.1 (.inl (area.2.2 p lo hi)),?_⟩
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega
    rw [tail,ret.out.tail]
    decide
  have caller := saved'.frame (stack.trans keep)
  rcases next.outcome with ⟨failed,_⟩ | ⟨d,entry,queues,regs,markers⟩
  · apply (offline hb next.part.ready next.rx next.history.tx next.zero failed next.sp
      freq caller bound).weaken
    exact fun done => End.prepend full done
  apply (finish hb entry next.history.tx queues next.history.mac next.zero next.sp caller bound
    freq regs markers).weaken
  exact fun done => End.prepend full done

end Kernel.Proofs.Direct.NicBar.LinkRoute
