import Harness.Proofs.ProcessToolsBuffers
import Harness.Spec.Tools.Observable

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

variable {s t a : CPU} {f : Frame} {m : Mem} {r : KernelRun} {k j i : Nat}

structure Verdict (s : CPU) (f : Frame) : Prop where
  mem : Loaded s.external
  tag : (gpr s 3).toNat = f.tag.toNat
  len : f.body.length ≤ argsMax
  input : Resident s.external 0x10001c0d0 f.body
  decision : gpr s 0 = if (prepare f).isSome then 1 else 0
  result : ∀ action, prepare f = some action →
    Resident s.external 0x10002c0d0 (ToolsArgs.outputs action).first ∧
    Resident s.external 0x100040220 (ToolsArgs.outputs action).second ∧
    Resident s.external 0x100030210 (ToolsArgs.outputs action).value

theorem observed (v : Verdict s f) (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (current : ToolIO.Current r k j i f) : ToolIO.Decoded r k j := by
  have len : f.body.length ≤ 65536 := v.len
  refine ⟨i,f,current,?_,?_,?_,?_⟩
  · rw [here.regs]
    exact v.tag
  · exact (buffer_iff here maps (a := 0x10001c0d0) (bs := f.body)
      (.inl (by change 0x100003000 ≤ 0x10001c0d0 ∧ 0x10001c0d0+_ ≤ 0x100047000; omega))).mp v.input
  · rw [here.regs]
    exact v.decision
  · intro action ok
    have decoded := (toolArgs_model_matches_prepare f).trans ok
    obtain ⟨fst,snd,empty⟩ := toolArgs_model_work_confined decoded
    obtain ⟨path,eq,bound,_⟩ := fst.layout
    have len1 : (ToolsArgs.outputs action).first.length ≤ 256 := by
      rw [eq,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
    have len2 : (ToolsArgs.outputs action).second.length ≤ 256 := by
      by_cases ren : f.tag = 5
      · obtain ⟨_,he,lt,_⟩ := (snd ren).layout
        rw [he,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
      rw [empty ren]; decide
    have len3 : (ToolsArgs.outputs action).value.length ≤ 65537 := (toolArgs_value_safe decoded).2.2.2
    obtain ⟨first,second,value⟩ := v.result action ok
    refine ⟨prepare_safe ok,(buffer_iff here maps (a := 0x10002c0d0)
      (bs := (ToolsArgs.outputs action).first) ?_).mp first,(buffer_iff here maps (a := 0x100040220)
      (bs := (ToolsArgs.outputs action).second) ?_).mp second,(buffer_iff here maps (a := 0x100030210)
      (bs := (ToolsArgs.outputs action).value) ?_).mp value⟩
    · left
      change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ ≤ 0x100047000
      omega
    · left
      change 0x100003000 ≤ 0x100040220 ∧ 0x100040220 + _ ≤ 0x100047000
      omega
    · left
      change 0x100003000 ≤ 0x100030210 ∧ 0x100030210 + _ ≤ 0x100047000
      omega

end JobChannel.HTTPS.Agent.ProcessTools
