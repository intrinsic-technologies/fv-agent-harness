import Harness.Proofs.IrqCsScan

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
open Prefix

private theorem byteRead (b : InitializedBits 8) :
    PartialStable (ε := X86.Exception) (b.read) := by
  unfold InitializedBits.read
  apply PartialStable.bind (PartialStable.check _)
  intro
  split
  · exact PartialStable.ret _
  · exact PartialStable.fail _

theorem Checked.X86.Helpers.Decode_Legacy_Prefixes (L : LayoutConfig)
    (sb : StaticPlatformBindings) (tsc : BitVec 64)
    (valid : IrqBindings L sb) (ip : Bits 64) :
    letI := mkStepBindings sb tsc
    PartialStable (Decode_Legacy_Prefixes ip) := by
  letI := mkStepBindings sb tsc
  unfold _root_.X86.Helpers.Decode_Legacy_Prefixes
  refine Prefix.start fun c hc => ?_
  refine PartialStable.bind (Prefix.loop _ _ hc ?body) (fun _ => ?_)
  case body =>
    rintro ⟨ctx,byte,offset,last⟩ hm
    dsimp only at hm
    dsimp only
    repeat' first
      | (with_reducible apply Scanned.rex) <;> first | assumption | intros
      | (with_reducible apply Scanned.clear) <;> first | assumption | intros
      | (with_reducible apply Scanned.legacyBind) <;> first | assumption | intros
      | with_reducible apply Scanned.branch
      | with_reducible apply Scanned.bind <;> intros
      | with_reducible apply PartialStable.bind <;> intros
      | with_reducible exact PartialStable.lift (Checked.X86.Helpers.Mem_Fetch L sb tsc valid _ _)
      | with_reducible exact byteRead _
      | with_reducible exact PartialStable.fromEmpty _
      | with_reducible exact PartialStable.fromExcept _
      | with_reducible exact PartialStable.ret _
      | (refine Scanned.ret _ ?_; first | exact trivial | assumption | exact hm)
      | split
  · dsimp only
    repeat' first
      | with_reducible apply PartialStable.bind <;> intros
      | with_reducible exact byteRead _
      | with_reducible exact PartialStable.fromEmpty _
      | with_reducible exact PartialStable.fromExcept _
      | with_reducible exact PartialStable.ret _

irq_cs_refresh_actions Decode_Prefixes

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
