import Harness.Proofs.ProcessToolsParser

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs ToolsShared
open ToolsElf (dispatchCode dispatchFound)
open Harness.Spec.Headline

namespace Dispatch
variable {s t : CPU} {i j : Nat}

structure Single (s t : CPU) (j : Nat) : Prop extends Binary.Site dispatchCode t j where
  trace : ToolsTrace.Step s t
  mem : t.external = s.external

theorem single {bs : Bytes} {op : CPU → Effect} {pre : CPU → Prop}
    (h : Binary.Site dispatchCode s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt dispatchCode.base + BitVec.ofNat 64 (i-dispatchCode.base) = pcAt i)
    (bytes : (dispatchCode.bytes.drop (i-dispatchCode.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by
      unfold ToolsTrace.Flows ToolsTrace.Enough
      first | split <;> kernel_rfl | kernel_rfl)
    (access : ∀ q : CPU, pre q → JobChannel.HTTPS.Agent.ToolsTrace.Access i q := by
      intro q hp
      first
      | exact True.intro
      | exact JobChannel.HTTPS.Agent.ToolsTrace.readAccess hp.2
      | exact JobChannel.HTTPS.Agent.ToolsTrace.writeAccess hp.2) :
    ∃ t, Single s t j ∧ (op s).Holds s t := by
  have code := h.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have cert := ToolsTrace.record h run exactly ok base bytes step raw (access s ok) (by rw [e.rip,dest]; exact flow)
  exact ⟨t,⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,cert,eq⟩,e⟩

theorem call18d4 (h : Binary.Site dispatchCode s 0x18d4)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x440 (pcAt 0x18d9) :=
  ToolsTrace.direct h room 0x440 0x18d9 0xffffeb67 rfl rfl rfl rfl (by decide)

private theorem at18d9 (h : Binary.Site dispatchCode s 0x18d9) :
    ∃ t, Single s t 0x18db ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := single h 0x18db
    (test_r32_r32_effect_step 0x1000018d9 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000018d9 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at18db (h : Binary.Site dispatchCode s 0x18db) :
    ∃ t, Single s t (if cond s 4 then 0x199b else 0x18e1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := single h (if cond s 4 then 0x199b else 0x18e1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018db) (jcc_rel32_effect_step 0x1000018db 4 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018db) (jcc_rel32_effect_exact 0x1000018db 4 0xba) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x199b else pcAt 0x18e1) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem testBranch (p : Binary.Site dispatchCode s 0x18d9) :
    ∃ a t, Single s a 0x18db ∧ Single a t (if dword s 0 = 0 then 0x199b else 0x18e1) ∧
      gpr a = gpr s ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,z⟩ := at18d9 p
  obtain ⟨t,pt,et⟩ := at18db pa.toSite
  simp only [z,beq_iff_eq] at pt
  exact ⟨a,t,pa,pt,ea,et.trans ea⟩

end Dispatch
end JobChannel.HTTPS.Agent.ProcessTools
