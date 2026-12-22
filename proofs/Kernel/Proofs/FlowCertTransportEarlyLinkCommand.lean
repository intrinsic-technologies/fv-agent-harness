import Kernel.Proofs.FlowCertTransportEarlyLinkFinish
import Kernel.Proofs.NicBarLinkCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkRoute
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r : Regs} {start dis : Nat} {up : Bool}

theorem linkCommandKept (hb : Booted pin w e b) (pre : LinkDisable.Start w e sig b start h up i x)
    (req : LinkDisable.Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (saved : NicExec.Saved r x.cpu.external) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (LinkRoute.End w e sig b r i x) := by
  apply (disableEnterKept hb pre).plan.bind
  intro k a cmd
  apply (disableRunKept cmd hb (req.keep cmd.control.same) (cmd.control.admin admin)
    (cmd.control.aenq events) (clear.frame (LinkDisable.acq cmd.control.mem))).bind
  intro l c ret
  apply (disableBranchKept ret cmd hb).plan.bind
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
  · apply (linkOfflineKept hb next.part.ready next.rx next.history.tx next.zero failed next.sp
      freq caller bound).weaken
    exact fun done => LinkRoute.End.prepend full done
  apply (linkFinishKept hb entry next.history.tx queues next.history.mac next.zero next.sp caller bound
    freq regs markers).weaken
  exact fun done => LinkRoute.End.prepend full done

end Kernel.Proofs.Direct.NetRun.Early
