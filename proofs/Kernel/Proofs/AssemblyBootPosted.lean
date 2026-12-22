import Kernel.Proofs.AssemblyRxSeed
import Kernel.Proofs.EgressRunAddress
import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.NicBarDisableRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open SlotModel.EgressRun.Filter (Template)
open RunService (PostedRing Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z : PlatformState} {start i k j h : Nat} {r : Regs} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem RunService.PostedRing.preserveSpan (rx : PostedRing e sig b i x)
    (path : Span e sig (Preserves e sig) i x j y) : PostedRing e sig b j y :=
  rx.through (path.map fun _ _ _ _ edge step => ⟨edge,.inl step⟩)

theorem RunService.PostedRing.quietSpan (rx : PostedRing e sig b i x)
    (path : Span e sig (NicExec.Quiet w e sig) i x j y) : PostedRing e sig b j y :=
  rx.preserveSpan (path.map fun _ _ _ _ _ q => (DmaRun.quiet_dma q).preserves q.tracked.quiet.2.2
    (DmaRun.register_step (Console.quiet_bar q) q.tracked.quiet.2.2))

theorem NicExec.Queue.PostedRss.postedTemplate (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (src : Template x.cpu.external) : PostedRing e sig b k z ∧ Template z.cpu.external := by
  obtain ⟨_,_,_,done,link⟩ := post.cut
  obtain ⟨_,_,_,bell⟩ := link.posted
  have fr : Frame (NicBar.Rx.Outside w) x.cpu.external z.cpu.external :=
    (done.frame.mono fun _ hp => hp.1).trans link.frame
  refine ⟨PostedRing.start bell,src.frame (fr.mono ?_)⟩
  intro p hp
  have hw := done.ready.cpu.world
  have input : Inputs p := by unfold Window at hp; unfold Inputs Workspace; omega
  refine ⟨Inputs.stable hw input,NicBar.regionOutside hw p (.inl (.inr (.inr input))),?_⟩
  unfold Window at *
  omega

namespace NicBar

theorem LinkPoll.Pass.filterFrame (out : LinkPoll.Pass w e sig b i x j y) :
    Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  have hw := out.ready.cpu.world
  have input : Inputs p := by unfold Window at hp; unfold Inputs Workspace; omega
  refine ⟨⟨Inputs.stable hw input,?_⟩,regionOutside hw p (.inl (.inr (.inr input)))⟩
  unfold Window at *
  omega

theorem LinkDisable.Entered.postedTemplate
    (cmd : LinkDisable.Entered w e sig b start h up i a k x)
    (rx : PostedRing e sig b i a) (src : Template a.cpu.external) :
    PostedRing e sig b k x ∧ Template x.cpu.external := by
  refine ⟨rx.quietSpan (cmd.caller.path.map fun _ _ _ _ _ step => step.1.1),
    src.frame (cmd.caller.frame.mono ?_)⟩
  intro p hp
  have input : Inputs p := by unfold Window at hp; unfold Inputs Workspace; omega
  refine ⟨Inputs.stable cmd.call.ready.cpu.world input,?_⟩
  unfold Window at *
  omega

theorem LinkDisable.Returned.filterFrame
    (ret : LinkDisable.Returned w e sig b start h up i x j y) :
    Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external := by
  apply ret.out.frame.mono
  intro p hp
  have protected' := NicExec.protectedOfWorkspace (p := p) ret.out.ready.cpu.world
    (by unfold Window at hp; unfold Workspace; omega)
  change NicAdmin.Protected w p ∧ ¬ Window 0x123fe28 96 p ∧
    (¬ Window 0x123ff60 2 p ∧ p ≠ 0x123ff63) ∧
    ¬ Window 0x123fed8 64 p ∧ ¬ Window 0x62a9e0 2 p
  refine ⟨protected',?_,⟨?_,?_⟩,?_,?_⟩
  · unfold Window at *; omega
  · unfold Window at *; omega
  · intro hit
    have addr : p.toNat = 0x123ff63 := congrArg BitVec.toNat hit
    unfold Window at hp
    omega
  all_goals unfold Window at *; omega

end NicBar

end Kernel.Proofs.Direct
