import Harness.Proofs.ProcessResultsClose
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1e7f body1e7fFound body2000 body2000Found)
open _root_.JobChannel.Harness (literal)

variable {s t : CPU} {xs : Bytes}

inductive ClosePath (s t : CPU) : Prop
  | data : ToolsTrace.LocalPath body1e7f s t → ClosePath s t
  | empty {p a b} : ToolsTrace.LocalPath body1e7f s p → ToolsTrace.Step p a →
      ToolsTrace.LocalPath ToolsElf.strCode a b → ToolsTrace.LocalPath body1e7f b t → ClosePath s t

structure FileComplete (s t : CPU) (xs : Bytes) : Prop where
  trace : ClosePath s t
  site : Binary.Site body2000 t 0x2085
  buf : PartialReply t xs
  frame : Changed s.external t.external (putFootprint s)
  positive : 0 < xs.length
  success : gpr t 15 = 1
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5

theorem nonemptyFile (site : Binary.Site body1e7f s 0x1eea) (buf : PartialReply s xs)
    (pos : 0 < xs.length) (total : gpr s 8 ≠ 0) :
    ∃ t, FileComplete s t xs := by
  obtain ⟨t,pt,et⟩ := closeBranch site
  rw [ite_eq_right total] at pt
  have out := buf.same pt.mem
  refine ⟨t,.data pt.route,⟨pt.ready,pt.rip,wide,out.image.code body2000Found⟩,
    out,by rw [pt.mem]; exact .refl,pos,by rw [et]; rfl,?_,by rw [et]; rfl⟩
  change gpr t 4 = gpr s 4
  rw [et]; rfl

theorem emptyFile (site : Binary.Site body1e7f s 0x1eea) (buf : PartialReply s [])
    (room : ToolsShared.Room s) (total : gpr s 8 = 0) :
    ∃ t, FileComplete s t (literal "(empty file)") := by
  obtain ⟨u,pu,eu⟩ := closeBranch site
  rw [ite_eq_left total] at pu
  obtain ⟨p,pp,ep⟩ := emptyArg pu.toSite
  have ps : stackPtr p = stackPtr s := by
    change gpr p 4 = gpr s 4
    rw [ep,eu]; rfl
  have pr : ToolsShared.Room p := by rw [ToolsShared.Room,ps]; exact room
  have mem := pp.mem.trans pu.mem
  have before := buf.same mem
  obtain ⟨a,call⟩ := emptyCall pp.toSite (before.image.write (.inr (by
    have low := pr.push
    unfold ToolsShared.Room at pr
    omega)))
  obtain ⟨b,out⟩ := Message.emptyFile.invoke before pr (by rw [ep]; rfl) (by rw [ep]; rfl)
    (by decide) (by decide) call (by decide)
  obtain ⟨t,pt,et⟩ := emptyDone ⟨out.ready,out.rip,wide,out.buf.image.code body1e7fFound⟩
  have reply := out.buf.same pt.mem
  refine ⟨t,.empty (pu.route.join pp.route) call.trace out.path pt.route,
    ⟨pt.ready,pt.rip,wide,reply.image.code body2000Found⟩,reply,?_,by decide,?_,?_,?_⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame ⊢
    rw [mem,ps] at frame
    rw [pt.mem]; exact frame
  · rw [et,out.keep 15 (by decide),ep,eu]; rfl
  · change gpr t 4 = gpr s 4
    rw [et,out.keep 4 (by decide),ep,eu]; rfl
  · rw [et,out.keep 5 (by decide),ep,eu]; rfl

end JobChannel.HTTPS.Agent.ProcessResults
