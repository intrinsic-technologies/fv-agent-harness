import Harness.Proofs.ProcessToolsEntry
import Harness.Proofs.ProcessToolsTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (crtCode crtFound preludeCode preludeFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU}

theorem start_main (mem : Loaded s.external) (ready : ReadyToStep s) (ip : s.RIP = Startup.entry)
    (sp : stackPtr s = 0x103feffc0) :
    ∃ t, ToolsTrace.LocalPath crtCode s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x20 ∧
      stackPtr t = 0x103feffb8 ∧ stackTop t = pcAt 0x13 ∧ Loaded t.external ∧
      Changed s.external t.external (SpanAt 0x103feffb8 8) := by
  have at0 : Binary.Site crtCode s 0 := ⟨ready,ip,wide,mem.code crtFound⟩
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec at0.tracked 1
    (cld_effect_step 0x100000000) (cld_effect_exact 0x100000000) ip rfl rfl rfl rfl
  have spa : stackPtr a = stackPtr s := ea.agrees.agree (.reg 4) (by simp) rfl
  have read : DataReadable a (argcMode.addr a (pcAt 5)) 8 := by
    change DataReadable a (stackPtr a + 0#64) 8
    rw [BitVec.add_zero,spa,sp]
    exact (mem.read (t := s) (by unfold Area; decide)).of_external_eq pa.mem
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 5
    (mov_r64_m64_effect_step_data 0x100000001 0x48 (by decide) 7 argcMode (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x100000001 0x48 (by decide) 7 argcMode (by decide) rfl rfl)
    ⟨pa.rip,read⟩ rfl rfl rfl rfl
  have spb : stackPtr b = stackPtr a :=
    eb.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
  obtain ⟨c,pc,ec⟩ := ToolsTrace.exec pb 10
    (lea_r64_effect_step 0x100000005 0x48 (by decide) 6 argvMode (by decide) rfl rfl)
    (lea_r64_effect_exact 0x100000005 0x48 (by decide) 6 argvMode (by decide) rfl rfl)
    pb.rip rfl rfl rfl rfl
  have spc : stackPtr c = stackPtr b := ec.agrees.agree (.reg 4) (by simp; decide) rfl
  obtain ⟨d,pd,ed⟩ := ToolsTrace.exec pc 14
    (and_r64_imm8_effect_step 0x10000000a 0x48 0xe4 0xf0 (by decide) rfl rfl)
    (and_r64_imm8_effect_exact 0x10000000a 0x48 0xe4 0xf0 (by decide) rfl rfl)
    pc.rip rfl rfl rfl rfl
  have spd : stackPtr d = Startup.align (stackPtr c) := ed.writes
  have addr : pushAddr d = 0x103feffb8 := by
    rw [pushAddr,spd,spc,spb,spa,sp]
    rfl
  have room : DataWritable d (pushAddr d) 8 := by
    rw [addr]
    exact (mem.write (t := s) (by unfold Area; decide)).of_external_eq pd.mem
  obtain ⟨t,push⟩ := ToolsTrace.direct pd.toSite room 0x20 0x13 13 rfl rfl rfl rfl (by decide)
  have path := pd.route.join (.cons (by rw [Member,pd.rip]; decide) push.trace (.nil _))
  have diff : Changed s.external t.external (SpanAt 0x103feffb8 8) := by
    rw [push.mem,pd.mem,addr]
    exact change _ _ _ (by decide)
  refine ⟨t,path,push.ready,push.rip,push.sp.trans addr,?_,diff.live mem,diff⟩
  change memLoad t.external (stackPtr t) 64 = _
  rw [push.sp,push.slot]

end JobChannel.HTTPS.Agent.ProcessTools
