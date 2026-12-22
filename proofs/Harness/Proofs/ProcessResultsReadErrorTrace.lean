import Harness.Proofs.ProcessResultsFileLoop
import Harness.Proofs.ProcessResultsReadGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound body2000 body2000Found)
variable {s t : CPU} {bs : Bytes}

theorem callReset (p : Binary.Site body1d87 s 0x1dd4) (room : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1010 (pcAt 0x1dd9) :=
  ToolsTrace.direct p room 0x1010 0x1dd9 0xfffff237 rfl rfl rfl rfl (by decide)

theorem callReadError (p : Binary.Site body1d87 s 0x1de3) (room : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x2270 (pcAt 0x1de8) :=
  ToolsTrace.direct p room 0x2270 0x1de8 0x488 rfl rfl rfl rfl (by decide)

theorem callOpenError (p : Binary.Site body1e7f s 0x1ecc) (room : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x2270 (pcAt 0x1ed1) :=
  ToolsTrace.direct p room 0x2270 0x1ed1 0x39f rfl rfl rfl rfl (by decide)

theorem finishOpenError (p : Binary.Site body1e7f s 0x1ed1)
    (buf : Assembled s bs) (zero : gpr s 15 = 0) :
    ∃ t, Guard s t ∧ Output s t (false,bs) := by
  have h := p.tracked
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2085
    (jmp_rel32_effect_step_data 0x100001ed1 0x1af (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001ed1 0x1af (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = gpr s :=
    funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have out := buf.same go.mem
  refine ⟨t,guardLocal go.route,.same ?_ go.mem,
    ⟨go.ready,go.rip,wide,out.descriptor.image.code body2000Found⟩,out,?_⟩
  · change gpr t 4 = _
    rw [regs]; rfl
  · rw [dword,regs,zero]; rfl

theorem finishReadError (p : Binary.Site body1d87 s 0x1de8)
    (buf : Assembled s bs) :
    ∃ t, Guard s t ∧ Output s t (false,bs) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec p.tracked 0x1deb
    (mov_r64_r64_effect_step 0x100001de8 0x49 0xd8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001de8 0x49 0xd8 (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have sp : gpr a 4 = gpr s 4 :=
    ea.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x1df1
    (mov_r32_imm32_rex_effect_step 0x100001deb 0x41 0xbf (by decide) (by decide) 0x1)
    (mov_r32_imm32_rex_effect_exact 0x100001deb 0x41 0xbf (by decide) (by decide) 0x1)
    pa.rip rfl rfl rfl rfl
  have regs : gpr b = setReg (gpr a) 15 1 := written (t := b) (s := a) (d := 15) eb.writes (fun j ne =>
    eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
  obtain ⟨c,⟨_,l,r⟩,pos,mem,same⟩ := readFailureBranch pb.toSite
    (buf.same pb.mem).descriptor.image (by rw [dword,regs]; rfl)
  have before := buf.same (mem.trans pb.mem)
  obtain ⟨t,pt,et⟩ := failureStatus
    ⟨pos.ready,pos.rip,wide,before.descriptor.image.code body2000Found⟩
  refine ⟨t,(((guardLocal pb.route).join (guardLocal l)).join (guardLocal r)).join (guardLocal pt.route),
    .same ?_ (pt.mem.trans (mem.trans pb.mem)),pt.toSite,before.same pt.mem,by rw [dword,et]; rfl⟩
  change gpr t 4 = _
  rw [et,same,regs]
  exact sp

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
