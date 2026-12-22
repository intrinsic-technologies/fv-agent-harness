import Harness.Proofs.ProcessResultsRoute
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsElf (dispatchCode dispatchFound)
open ToolsEffects (body2000 body2000Found)
open _root_.JobChannel.Harness (literal)

theorem call19a9 (h : Binary.Site dispatchCode s 0x19a9)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x19ae) :=
  ToolsTrace.direct h room 0x1190 0x19ae 0xfffff7e2 rfl rfl rfl rfl (by decide)

private theorem at19ae (h : ToolsTrace.Cursor dispatchCode origin s 0x19ae) :
    ∃ t, ToolsTrace.Cursor dispatchCode origin t 0x2082 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2082
    (jmp_rel32_effect_step_data 0x1000019ae 0x6cf (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000019ae 0x6cf (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2082 (h : ToolsTrace.Cursor body2000 origin s 0x2082) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2085 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2085
    (xor_r32_r32_rex_effect_step 0x100002082 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002082 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

variable {src : Word} {bs : Bytes}

structure Denied (s t : CPU) (bs : Bytes) : Prop where
  route : Route s t
  site : Binary.Site body2000 t 0x2085
  buf : PartialReply t bs
  frame : Changed s.external t.external (putFootprint s)
  flag : gpr t 15 = 0
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5

theorem failureStatus (p : Binary.Site body2000 s 0x2082) :
    ∃ t, ToolsTrace.Cursor body2000 s t 0x2085 ∧ gpr t = setReg (gpr s) 15 0 := by
  obtain ⟨t,pt,et⟩ := at2082 p.tracked
  rw [BitVec.xor_self] at et
  exact ⟨t,pt,et⟩

theorem rejection (p : Binary.Site dispatchCode s 0x19a9) (buf : PartialReply s [])
    (room : ToolsShared.Room s) (dst : gpr s 7 = 0x10000c000) (read : gpr s 6 = src)
    (msg : Message src bs) (fits : bs.length ≤ 16384) :
    ∃ t, Denied s t bs := by
  obtain ⟨a,call⟩ := call19a9 p (buf.image.write (.inr (by
    have low := room.push
    unfold ToolsShared.Room at room
    omega)))
  obtain ⟨b,out⟩ := msg.invoke buf room dst read (by decide)
    (by simpa using fits) call (by decide)
  have site : Binary.Site dispatchCode b 0x19ae :=
    ⟨out.ready,out.rip,wide,out.buf.image.code dispatchFound⟩
  obtain ⟨c,pc,ec⟩ := at19ae site.tracked
  have reply := out.buf.same pc.mem
  obtain ⟨t,pt,et⟩ := failureStatus ⟨pc.ready,pc.rip,wide,reply.image.code body2000Found⟩
  refine ⟨t,.cons call.trace (((Route.ofLocal out.path).append pc.route).append pt.route),
    pt.toSite,reply.same pt.mem,?_,by rw [et]; rfl,?_,?_⟩
  · rw [pt.mem,pc.mem]; exact out.frame
  · change gpr t 4 = _
    rw [et,ec]; exact out.keep 4 (by decide)
  · rw [et,ec]; exact out.keep 5 (by decide)

end JobChannel.HTTPS.Agent.ProcessResults
