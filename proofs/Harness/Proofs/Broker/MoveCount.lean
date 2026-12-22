import Harness.Proofs.Broker.MoveBank
import Harness.Proofs.Broker.TransferArg

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary.Mover

open _root_.JobChannel.Harness
variable [DataModel σ] {origin a b : X86.State σ} {i j k n : Nat} {x v : Word}
  {img : ByteArray} {vs : List Word} {d left raw : Bytes} {signals : List Signal}
variable {q : Args} {xs : List Attempt} {z : End σ} {fd : Word32}

omit [Bindings] in
theorem limited (small : left.length < 2^32) :
    (if !decide ((sizeWord left.length).toNat < (4096 : Word32).toNat) then
      (4096 : Word32) else sizeWord left.length).setWidth 64 =
    BitVec.ofNat 64 (count left) := by
  rw [nat_size small]
  change (if !decide (left.length < 4096) then (4096 : Word32) else sizeWord left.length).setWidth 64 =
    BitVec.ofNat 64 (min left.length 4096)
  by_cases short : left.length < 4096
  · rw [Nat.min_eq_left (by omega),show (!decide (left.length < 4096)) = false by simp [short]]
    exact wide32 small
  rw [Nat.min_eq_right (by omega),show (!decide (left.length < 4096)) = true by simp [short]]
  rfl

theorem countBlock (e : Input img q origin) (start : Head img q origin s d left) :
    ∃ t, March s t 0x158 ∧ Edits s t [2] ∧ gpr t 2 = BitVec.ofNat 64 (count left) := by
  obtain ⟨a,ha,ea⟩ := at14d (start.frame.pos.site e.code).march
  obtain ⟨b,hb,eb⟩ := at150 ha
  obtain ⟨c,hc,ec,flag⟩ := at153 hb
  obtain ⟨t,ht,et⟩ := at155 hc
  have change := ((((Edits.start s [2]).write ea).write eb).same ec).write et
  have small := e.small
  have length : q.data.length = d.length + left.length := by rw [start.available.partition,List.length_append]
  have amt : dword a 2 = sizeWord q.data.length := by
    rw [dword,ea]; exact (low32 _).trans start.regs.total
  have off : dword a 14 = sizeWord d.length := by rw [dword,ea]; exact start.regs.offset
  have rem : dword b 2 = sizeWord left.length := by
    rw [dword,eb,amt,off,minus_size (by omega) (by omega),show q.data.length-d.length = left.length by omega]
    exact low32 _
  have cap : dword b 5 = 4096 := by rw [dword,eb,ea]; exact start.regs.cap
  have phi : dword c 5 = 4096 := by rw [dword,ec]; exact cap
  have cnt : dword c 2 = sizeWord left.length := by rw [dword,ec]; exact rem
  refine ⟨t,ht,change,?_⟩
  rw [et,flag,rem,cap,phi,cnt]
  exact limited (by omega)

end Binary.Mover

end JobChannel.Broker.Linked
