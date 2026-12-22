import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsEffectsOps
import X86Proofs.Lift.Generated.Footprints.Movsxd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1c35 body1c35Found body209a body209aFound)

variable {s t u : CPU}

structure ForkReturn (s : CPU) : Prop where
  ready : ReadyToStep s
  code : Loaded s.external
  ip : s.RIP = pcAt 0x1c58
  child : gpr s 0 = 0
  stack : Area (gpr s 5 + (-0x30#64)) 4
  reader : memLoad s.external (gpr s 5 + (-0x30#64)) 32 = 2

theorem ForkReturn.branch (start : ForkReturn s) :
    ∃ t, ToolsTrace.Cursor body1c35 s t 0x209a ∧ gpr t = gpr s := by
  have entry : Binary.Site body1c35 s 0x1c58 :=
    ⟨start.ready,start.ip,wide,start.code.code body1c35Found⟩
  obtain ⟨a,test,st⟩ := ToolsTrace.exec entry.tracked 0x1c5b
    (test_r64_r64_effect_step 0x100001c58 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c58 0x48 0xc0 (by decide) (by decide))
    entry.rip rfl rfl rfl rfl
  have flags : (JobChannel.CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := st.flags.2.2.2.1
  have taken : cond a 4 = true := by
    rw [JobChannel.CoreTransfer.cond,condHolds_4,flags,BitVec.and_self,start.child]
    rfl
  obtain ⟨t,jump,br⟩ := ToolsTrace.exec test 0x209a
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c5b)
      (jcc_rel32_effect_step 0x100001c5b 4 0x439)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c5b)
      (jcc_rel32_effect_exact 0x100001c5b 4 0x439)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    test.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x209a else pcAt 0x1c61) = _
      rw [taken]; rfl)
  refine ⟨t,jump,funext fun j => ?_⟩
  have same : gpr t j = gpr a j :=
    br.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  exact same.trans (st.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl)

theorem ForkReturn.closeResult (start : ForkReturn s) :
    ∃ t u, ToolsTrace.Cursor body1c35 s t 0x209a ∧
      ToolsTrace.Cursor body209a t u 0x20a3 ∧ gpr u = setReg (setReg (gpr s) 7 2) 0 5 := by
  obtain ⟨t,branch,same⟩ := start.branch
  have loaded : Loaded t.external := branch.mem.symm ▸ start.code
  have next : Binary.Site body209a t 0x209a :=
    ⟨branch.ready,branch.rip,wide,loaded.code body209aFound⟩
  have read : DataReadable t (gpr t 5 + (-0x30#64)) 4 :=
    loaded.read (by rw [same]; exact start.stack)
  obtain ⟨a,mov,load⟩ := ToolsTrace.exec next.tracked 0x209e
    (movsxd_r64_m32_effect_step_data 0x10000209a 0x48 (by decide) 7
      (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    (movsxd_r64_m32_effect_exact_data 0x10000209a 0x48 (by decide) 7
      (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
    ⟨next.rip,read⟩ rfl rfl rfl rfl
  have value : gpr a = setReg (gpr t) 7
      ((memLoad t.external (gpr t 5 + (-0x30#64)) 32).signExtend 64) :=
    written (t := a) (s := t) (d := 7) load.writes (fun j ne =>
      load.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨u,path,num⟩ := ToolsTrace.exec mov 0x20a3
    (mov_r32_imm32_effect_step 0x10000209e 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x10000209e 0xb8 (by decide) 0x5)
    mov.rip rfl rfl rfl rfl
  have args : gpr u = setReg (gpr a) 0 5 :=
    written (t := u) (s := a) (d := 0) num.writes (fun j ne =>
      num.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,u,branch,path,?_⟩
  rw [args,value,branch.mem,same,start.reader]
  rfl

end Harness.Proofs.ProcessDisclosure.Capture
