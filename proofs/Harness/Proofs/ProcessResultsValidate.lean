import Harness.Proofs.ProcessResultsEncode
import Harness.Proofs.ProcessResultsTextTrail
import Harness.Proofs.ProcessResultsPut
import Harness.Proofs.ProcessResultsPayload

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
open _root_.JobChannel.Harness (text)
open ToolsElf (utfCode utfFound)

open _root_.JobChannel.Harness (Frame)
open ToolsElf (outputCode outputFound headerAddr)

private theorem at1be (h : ToolsTrace.Cursor outputCode origin s 0x1be)
    (read : DataReadable s 0x10000c018 4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1c5 ∧
      gpr t = gpr s ∧
      cond t 4 = (memLoad s.external 0x10000c018 32 == 0x0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c5
    (cmp_m32_imm8_effect_step_data 0x1000001be (.rip 0xbe53) (by decide) (by decide) (by decide) 0x0)
    (cmp_m32_imm8_effect_exact_data 0x1000001be (.rip 0xbe53) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external 0x10000c018 32) 0x0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at1c5 (h : ToolsTrace.Cursor outputCode origin s 0x1c5) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 4 then 0x2f5 else 0x1cb) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x2f5 else 0x1cb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001c5) (jcc_rel32_effect_step 0x1000001c5 4 0x12a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001c5) (jcc_rel32_effect_exact 0x1000001c5 4 0x12a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x2f5 else pcAt 0x1cb) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem checkFlag (p : Binary.Site outputCode s 0x1be)
    (read : DataReadable s 0x10000c018 4) :
    ∃ t, ToolsTrace.Cursor outputCode s t
      (if memLoad s.external 0x10000c018 32 = 0 then 0x2f5 else 0x1cb) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,test⟩ := at1be p.tracked read
  obtain ⟨t,pt,et⟩ := at1c5 pa
  simp only [test,beq_iff_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

variable {f : Frame}

theorem validate (p : Binary.Site outputCode s 0x1be) (buf : PartialReply s f.body)
    (pos : 0 < f.body.length) (valid : text f.body = true)
    (tag : ToolsElf.resultTag (dword s 0 != 0) = f.tag) (cap : gpr s 13 = 4096)
    (stack : 0x103ef0000 ≤ (headerAddr s).toNat ∧ (headerAddr s).toNat + 5 ≤ 0x103ff0000) :
    ∃ a t, ToolsTrace.LocalPath outputCode s a ∧ ToolsTrace.LocalPath utfCode a t ∧
      Validated t f ∧ Saved s t ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨a,go,ea⟩ := checkFlag p (buf.image.read (by unfold Area; decide))
  rw [ite_eq_left buf.clear] at go
  have h := (buf.complete pos).same go.mem
  have small := h.bound
  have area : Area replyBufferAddr f.body.length := by
    have addr : replyBufferAddr.toNat = 0x10002c200 := rfl
    exact Or.inl ⟨by omega,by omega⟩
  obtain ⟨t,last,ret,bp,limit,sp,flag,args⟩ :=
    validateText ⟨go.ready,go.rip,wide,h.image.code utfFound⟩ h.image
      h.pointer h.length area h.data (by omega) valid
  have reply := h.same last.mem
  refine ⟨a,t,go.route,last.route,⟨⟨last.ready,last.rip,wide,reply.image.code outputFound⟩,
    ?_,reply,?_,?_⟩,⟨?_,?_,?_,?_,last.mem.trans go.mem⟩,?_⟩
  · rw [headerAddr,bp,ea]; exact stack
  · rw [dword,ret,ea]; exact tag
  · rw [limit,ea]; exact cap
  · rw [sp,ea]
  · rw [bp,ea]
  · rw [limit,ea]
  · rw [args,ea]
  · rw [flag,ea]

end JobChannel.HTTPS.Agent.ProcessResults
