import Harness.Proofs.Controller.BadRows
import Harness.Proofs.Controller.ControllerCode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

omit [Bindings] in
theorem countOut (small : cnt < 256) (bad : ¬ (0 < cnt ∧ cnt ≤ 8)) :
    decide (((((word cnt + -9#64).setWidth 32).setWidth 64).setWidth 8).toNat < 0xf8) =
      true := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_add,natWord (by omega)]
  have d : (-9#64).toNat = 2^64 - 9 := by decide
  rw [d]; exact decide_eq_true (by omega)

variable [StackModel σ]

theorem invalidCount (p : FrameAt img s 0x4c0 32 [pcAt 0x1c6]) (f : parseCode.found img)
    (space : Storage s) (sp : stackPtr s = entrySP) (small : cnt < 256)
    (bad : ¬ (0 < cnt ∧ cnt ≤ 8)) (src : Suffix s 0 size (cnt.toUInt8 :: rest)) :
    ∃ t, Dispatch.Rejected img s t := by
  obtain ⟨a,pa,ea⟩ := at4c0 (Compiled.start (p.site f)) (space.read _ _)
  have first := src.first
  rw [bump_zero] at first
  rw [first,widenByte small] at ea
  obtain ⟨b,pb,eb⟩ := at4c8 pa
  obtain ⟨c,pc,ec⟩ := at4cc pb
  obtain ⟨d,pd,ed,fd⟩ := at4d1 pc
  obtain ⟨g,pg,eg⟩ := at4d4 pd
  have check : cond d 2 = true := by rw [fd,octet,ec,eb,ea]; exact countOut small bad
  rw [check] at pg
  have same : stackPtr g = stackPtr s := by change gpr g 4 = _; rw [eg,ed,ec,eb,ea]; rfl
  have top := p.move pg same
  obtain ⟨t,wt,ret⟩ := return831 f top (Nat.lt_of_lt_of_le (by decide) top.wide)
  have path : CheckedRun s t :=
    (CheckedRun.parser pg.encoded).join (.single top.rip (wt.checked (by rw [ret]; kernel_rfl)))
  have out : stackPtr t = driveSP := by rw [wt.rsp,same,sp]; rfl
  refine ⟨t,path,⟨top.toPlaced.same wt.mem wt.ready ret,out,?_,?_,?_,?_,?_,?_,?_⟩,
    .still (wt.mem.trans pg.mem)⟩
  · rw [wt.keep 0 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 3 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 12 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 13 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 14 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 15 (by decide),eg,ed,ec,eb,ea]; rfl
  · rw [wt.keep 5 (by decide),eg,ed,ec,eb,ea]; rfl

end Parsing

end JobChannel.Controller
