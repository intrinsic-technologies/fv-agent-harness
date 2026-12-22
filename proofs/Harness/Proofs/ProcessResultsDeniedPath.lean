import Harness.Proofs.ProcessResultsDeny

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

open ToolsTrace (EncodingAt Flows)
variable {c : Region} {i : Nat}

theorem execStep {bs : Bytes} {op : CPU → X86Proofs.Effect} {pre : CPU → Prop}
    (h : ToolsTrace.Cursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : EncodingAt i bs := by unfold JobChannel.HTTPS.Agent.ToolsTrace.EncodingAt; kernel_rfl)
    (flow : Flows i j := by unfold JobChannel.HTTPS.Agent.ToolsTrace.Flows JobChannel.HTTPS.Agent.ToolsTrace.Enough; first | split <;> kernel_rfl | kernel_rfl)
    (access : ∀ q : CPU, pre q → JobChannel.HTTPS.Agent.ToolsTrace.Access i q := by
      intro q hp
      first
      | exact True.intro
      | exact JobChannel.HTTPS.Agent.ToolsTrace.readAccess hp.2
      | exact JobChannel.HTTPS.Agent.ToolsTrace.writeAccess hp.2) :
    ∃ t, ToolsTrace.Cursor c origin t j ∧ ToolsTrace.Step s t ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have cert := ToolsTrace.record h.toSite run exactly ok base bytes step raw (access s ok) (by rw [e.rip,dest]; exact flow)
  refine ⟨t,⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; exact range) cert (.nil _)),eq.trans h.mem⟩,cert,e⟩

private theorem firstAddress (h : ToolsTrace.Cursor dispatchCode origin s 0x199b) :
    ∃ t, ToolsTrace.Cursor dispatchCode origin t 0x19a2 ∧
      ToolsTrace.Step s t ∧ gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,step,e⟩ := execStep h 0x19a2
    (lea_r64_effect_step 0x10000199b 0x48 (by decide) 7 (.rip 0xa65e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000199b 0x48 (by decide) 7 (.rip 0xa65e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,step,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem secondAddress (h : ToolsTrace.Cursor dispatchCode origin s 0x19a2) :
    ∃ t, ToolsTrace.Cursor dispatchCode origin t 0x19a9 ∧
      ToolsTrace.Step s t ∧ gpr t = setReg (gpr s) 6 (0x100003243) := by
  obtain ⟨t,go,step,e⟩ := execStep h 0x19a9
    (lea_r64_effect_step 0x1000019a2 0x48 (by decide) 6 (.rip 0x189a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019a2 0x48 (by decide) 6 (.rip 0x189a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,step,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem deniedPath (p : Binary.Site dispatchCode s 0x199b) :
    ∃ t, ToolsTrace.Cursor dispatchCode s t 0x19a9 ∧
      gpr t = setReg (setReg (gpr s) 7 0x10000c000) 6 0x100003243 ∧
      ∃ a, ToolsTrace.Step s a ∧ a.RIP = pcAt 0x19a2 ∧ ToolsTrace.Step a t := by
  obtain ⟨a,pa,left,ea⟩ := firstAddress p.tracked
  obtain ⟨t,pt,right,et⟩ := secondAddress pa
  exact ⟨t,pt,by rw [et,ea],a,left,pa.rip,right⟩

end JobChannel.HTTPS.Agent.ProcessResults
