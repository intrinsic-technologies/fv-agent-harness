import Harness.Proofs.Broker.MoveCount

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

theorem direction (h : March origin s 0x161) (cmp : cond s 5 = q.writing) :
    ∃ t, March origin t q.gate ∧ Edits s t [0] ∧ gpr t 0 = q.number := by
  obtain ⟨a,ha,ea⟩ := at161 h
  rw [cmp] at ha
  cases mode : q.writing with
  | false =>
    rw [mode] at ha
    obtain ⟨t,ht,et⟩ := at163 ha
    rw [Args.gate,Args.number,mode]
    exact ⟨t,ht,((Edits.start s [0]).same ea).write et,by rw [et,BitVec.xor_self]; rfl⟩
  | true =>
    rw [mode] at ha
    obtain ⟨t,ht,et⟩ := at169 ha
    rw [Args.gate,Args.number,mode]
    exact ⟨t,ht,((Edits.start s [0]).same ea).write et,by rw [et]; rfl⟩

theorem query (e : Input img q origin) (start : Head img q origin s d left) :
    ∃ t, Leg s t ∧ Asking img q origin t d left := by
  obtain ⟨a,ha,ea,n⟩ := countBlock e start
  obtain ⟨b,hb,eb⟩ := at158 ha
  obtain ⟨c,hc,ec⟩ := at15b hb
  obtain ⟨g,hg,eg,cmp⟩ := at15e hc
  have keep := (((ea.grow (show ([2] : List Reg) ⊆ [2,6] by decide)).write eb).write ec).same eg
  have regs := start.regs.retain ea
  have mask : dword c 9 = q.dir := by rw [dword,ec,eb]; exact regs.dir
  have small := e.small
  rw [start.available.partition,List.length_append] at small
  have ptr : gpr g 6 = q.off d.length := by
    rw [eg,ec,eb]
    change (dword a 14).setWidth 64 + gpr a 3 = _
    rw [regs.offset,regs.base,BitVec.add_comm,Args.off,bump]
    exact congrArg (q.ptr + ·) (wide32 (by omega))
  rw [mask] at cmp
  obtain ⟨t,ht,et,num⟩ := direction (q := q) hg cmp
  have shift : Edits s t [0,2,6] := by
    have l := keep.grow (show ([2,6] : List Reg) ⊆ [0,2,6] by decide)
    have r := et.grow (show ([0] : List Reg) ⊆ [0,2,6] by decide)
    exact fun j ok => (r j ok).trans (l j ok)
  have amount : gpr g 2 = BitVec.ofNat 64 (count left) := by rw [eg,ec,eb]; exact n
  exact ⟨t,ht.leg,start.frame.forward ht shift,start.available.same ht.mem,
    start.regs.retain shift,start.live,num,(et 6 (by decide)).trans ptr,
    (et 2 (by decide)).trans amount⟩

end Binary.Mover

end JobChannel.Broker.Linked
