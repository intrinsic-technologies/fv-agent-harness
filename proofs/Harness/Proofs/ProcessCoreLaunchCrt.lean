import Harness.Proofs.ProcessCoreLaunchSequence
import Harness.Proofs.ProcessCoreStack
import Harness.Proofs.Startup.Entry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.Controller.Compiled
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s a b c d t : X86.State σ} {i : Nat}

private def crt : Region := ⟨0,Startup.bytes⟩

private theorem crtRead {bs : Bytes} {op : X86.State σ → Effect}
    {pre : X86.State σ → Prop} (h : Site crt s i) (step : stepTo s t) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt crt.base + BitVec.ofNat 64 (i-crt.base) = pcAt i)
    (bytes : (crt.bytes.drop (i-crt.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (access : Access i s := by apply JobChannel.Controller.Compiled.Access.empty; rfl)
    (nonreturn : bs ≠ [0xc3] := by decide)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    Step s t ∧ Site crt t j ∧ t.external = s.external ∧ (op s).Holds s t := by
  have code := h.part _ base bytes
  obtain ⟨u,actual,ready,effect⟩ := run s h.ready code ok
  obtain rfl := CoreTransfer.deterministic actual step
  have same := (exactly s h.ready code ok _ step).trans mem
  have ip := effect.rip.trans dest
  exact ⟨record h run exactly ok base bytes step raw access (by rw [ip]; exact flow)
    (fun ret => (nonreturn ret).elim),
    ⟨ready,ip,h.wide,CodeIn.of_external_eq same h.text⟩,same,effect⟩

variable [DataModel σ] [StackModel σ]

theorem crtSequence (ready : ReadyToStep s) (ip : s.RIP = Startup.entry)
    (wide : 0x100100000 ≤ memoryLimit σ) (code : CodeIn (codeRange Startup.entry Startup.bytes) s)
    (readable : DataReadable s (stackPtr s) 8)
    (writable : DataWritable s (Startup.align (stackPtr s) - 8) 8)
    (one : stepTo s a) (two : stepTo a b) (three : stepTo b c)
    (four : stepTo c d) (five : stepTo d t) (dest : t.RIP = mainPc) :
    Sequence s t := by
  have at0 : Site crt s 0 := ⟨ready,ip,wide,code⟩
  obtain ⟨h1,pa,ma,ea⟩ := crtRead at0 one 1
    (cld_effect_step 0x100000000) (cld_effect_exact 0x100000000) ip rfl rfl rfl rfl
  have spa : stackPtr a = stackPtr s := ea.agrees.agree (.reg 4) (by simp) rfl
  have read : DataReadable a (argcMode.addr a (pcAt 5)) 8 := by
    change DataReadable a (stackPtr a + 0#64) 8
    rw [BitVec.add_zero,spa]
    exact readable.of_external_eq ma
  obtain ⟨h2,pb,mb,eb⟩ := crtRead pa two 5
    (mov_r64_m64_effect_step_data 0x100000001 0x48 (by decide) 7 argcMode (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x100000001 0x48 (by decide) 7 argcMode (by decide) rfl rfl)
    ⟨pa.rip,read⟩ rfl rfl rfl rfl (Access.read read (by kernel_rfl))
  have spb : stackPtr b = stackPtr a :=
    eb.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
  obtain ⟨h3,pc,mc,ec⟩ := crtRead pb three 10
    (lea_r64_effect_step 0x100000005 0x48 (by decide) 6 argvMode (by decide) rfl rfl)
    (lea_r64_effect_exact 0x100000005 0x48 (by decide) 6 argvMode (by decide) rfl rfl)
    pb.rip rfl rfl rfl rfl
  have spc : stackPtr c = stackPtr b := ec.agrees.agree (.reg 4) (by simp; decide) rfl
  obtain ⟨h4,pd,md,ed⟩ := crtRead pc four 14
    (and_r64_imm8_effect_step 0x10000000a 0x48 0xe4 0xf0 (by decide) rfl rfl)
    (and_r64_imm8_effect_exact 0x10000000a 0x48 0xe4 0xf0 (by decide) rfl rfl)
    pc.rip rfl rfl rfl rfl
  have spd : stackPtr d = Startup.align (stackPtr c) := ed.writes
  have room : DataWritable d (pushAddr d) 8 := by
    rw [pushAddr,spd,spc,spb,spa]
    exact writable.of_external_eq (md.trans (mc.trans (mb.trans ma)))
  have target : mainPc.toNat < memoryLimit σ := Nat.lt_of_lt_of_le (by decide) wide
  have h5 : Step d t := record pd
    (call_rel32_effect_step_data (pcAt 14) 13 target)
    (call_rel32_effect_exact_data (pcAt 14) 13 target)
    ⟨pd.rip,room⟩ rfl rfl five (by unfold Encoding; kernel_rfl)
    (Access.write room (by kernel_rfl)) (by rw [dest]; unfold Covers; kernel_rfl)
  exact .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.nil _)))))

end JobChannel.Controller.Compiled
