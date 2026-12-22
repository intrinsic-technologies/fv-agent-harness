import Harness.Proofs.Controller.ParseStartSites
import Harness.Proofs.Controller.ParseLayout
import Harness.Proofs.Controller.ParseSuffix
import Harness.Proofs.Controller.ParseStack
import Harness.Proofs.Controller.ParseKeys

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

def saved (s : X86.State σ) : List Word :=
  [gpr s 3,gpr s 12,gpr s 13,gpr s 14,gpr s 15,gpr s 5,pcAt 0x1c6]

omit [Bindings] in
theorem countCheck (fit : 0 < cnt ∧ cnt ≤ 8) :
    decide (((((word cnt + -9#64).setWidth 32).setWidth 64).setWidth 8).toNat < 0xf8) =
      false := by
  have check : ∀ n : Fin 9, 0 < n.val →
      decide (((((word n.val + -9#64).setWidth 32).setWidth 64).setWidth 8).toNat < 0xf8) =
        false := by decide +kernel
  exact check ⟨cnt,by omega⟩ fit.1

theorem header (p : FrameAt img s 0x4c0 32 [pcAt 0x1c6]) (f : parseCode.found img)
    (space : Storage s) (arg : gpr s 7 = word size) (fit : 0 < cnt ∧ cnt ≤ 8)
    (src : Suffix s 0 size (cnt.toUInt8 :: rest)) :
    ∃ t, Compiled.Cursor parseCode s t 0x4da ∧ FrameAt img t 0x4da 32 [pcAt 0x1c6] ∧
      stackPtr t = stackPtr s ∧ gpr t 7 = word size ∧ gpr t 9 = word cnt ∧ saved t = saved s := by
  obtain ⟨a,pa,ea⟩ := at4c0 (Compiled.start (p.site f)) (space.read _ _)
  have first := src.first
  rw [bump_zero] at first
  rw [first,widenByte (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := at4c8 pa
  obtain ⟨c,pc,ec⟩ := at4cc pb
  obtain ⟨d,pd,ed,fd⟩ := at4d1 pc
  obtain ⟨t,pt,et⟩ := at4d4 pd
  have check : cond d 2 = false := by rw [fd,octet,ec,eb,ea]; exact countCheck fit
  rw [check] at pt
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [et,ed,ec,eb,ea]; rfl
  refine ⟨t,pt,p.move pt sp,sp,?_,?_,?_⟩
  · rw [et,ed,ec,eb,ea]; exact arg
  · rw [et,ed,ec,eb,ea]; rfl
  · rw [saved,saved,et,ed,ec,eb,ea]; rfl

end Parsing

end JobChannel.Controller
