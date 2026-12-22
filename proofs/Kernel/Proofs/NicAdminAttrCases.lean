import Kernel.Proofs.NicAdminAttrDecision
import Kernel.Proofs.RunGuardHostAttributes

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d a c y z f g : PlatformState} {i j k l u t v : Nat}

structure AttrRejected (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (u : Nat) (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  path : Span e sig (PC.protect (NicExec.Guarded w e sig)) u a j c
  caller : AdminCaller w e sig b j c
  watch : AttributeWatch w e sig b j c
  recovering : Mac.Recovering c
  prior : NicExec.BeforePost e sig b j c
  clear : RunService.ClearCq c.cpu.external
  pc : c.cpu.RIP = 0x209c19
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  zero : c.cpu.GPR[14] = 0
  saved : Attr.Saved x.cpu.GPR c.cpu.external
  tail : memLoad c.cpu.external 0x62a9e0 16 = 2
  frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external
  strings : StringStep a c

theorem AttrReply.rejected (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) u a j c)
    (verdict : Attr.Validate.Verdict w e a c) (pc : c.cpu.RIP = 0x209c19) :
    AttrRejected w e sig b x u a j c := by
  have polls := path.map (Q := PC.protect (PollEdge w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  have watch := h.watch.through hb.1 polls
  have armed := h.armed.through (w := w) (polls.map fun _ _ _ _ _ s => s.1)
  have read := polls.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨s.1.pre.read,s.2⟩
  have caller := h.caller.read read verdict.ready verdict.strings
    (verdict.frame.mono fun _ hp => (hp.bounds hb.1).1.1)
  obtain ⟨prior,cq⟩ := h.prior.guarded (w := w) (path.map fun _ _ _ _ _ s => s.1)
  obtain ⟨_,sp,_,zero,bp,_,tail⟩ := h.fields
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (verdict.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  have saved := h.saved.frame (verdict.frame.mono fun _ hp => (attrKept hb.1 (.inr hp)).1.1)
  refine ⟨path,caller,watch,.inr ⟨watch.poll,?_⟩,prior,h.clear.frame cq,pc,
    (verdict.keep 4 (by decide) (by decide)).trans sp,
    (verdict.keep 5 (by decide) (by decide)).trans bp,
    (verdict.keep 14 (by decide) (by decide)).trans zero,saved,now,verdict.frame,verdict.strings⟩
  rcases armed.polling.poll with ⟨head,_,_⟩ | ⟨_,ans⟩
  · exact ⟨by omega,.inl (by omega)⟩
  · exact ⟨by rw [ans.head]; decide,.inr ans.tail⟩

theorem AttrReply.validate (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b) :
    Resume.Plan e sig (PC.protect (NicExec.Quiet w e sig)) u a (fun j c =>
      Attr.Validate.Verdict w e a c ∧ Span e sig (PC.protect (NicExec.Guarded w e sig)) u a j c) := by
  obtain ⟨pc,_,bx,zero,_⟩ := h.fields
  have plan := Attr.Validate.plan (sig := sig) (i := u) hb.2.1 h.caller.ready pc bx zero
    (fun ok => (h.accepted ok).2.2.2.2)
  have logged := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.Guarded w e sig)) u a) plan (.zero _ _)
    (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  exact logged.map fun _ _ _ _ _ s => ⟨s.1.1.1,s.1.2⟩

end Kernel.Proofs.Direct.RunGuardCold
