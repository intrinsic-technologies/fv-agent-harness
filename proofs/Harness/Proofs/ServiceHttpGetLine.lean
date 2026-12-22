import Harness.Proofs.ServiceHttpLineStack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Point Delta Mixed Environment globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word}
    {i n k hi : Nat} {xs ys : Bytes} {env : Environment σ}
    {ans : Option Bytes}

theorem inputDeltaTLS (h : Delta s t hi) (flags : Secure.SameFlags s t) : InputDelta s t inBuf.toNat hi :=
  ⟨h.change,fun a l r => h.keep a (.inl ⟨l,r⟩),.tls h,flags⟩

theorem InputDelta.ahead (h : InputDelta s t inBuf.toNat hi) (a : ReadAhead s xs) :
    ReadAhead t xs := by
  have cur : current t = current s := h.load (by decide) (by decide)
  have fin : blockEnd t = blockEnd s := h.load (by decide) (by decide)
  have size := a.size
  have bound := a.bound
  have addr : (bump inBuf (current s).toNat).toNat = inBuf.toNat + (current s).toNat := by
    rw [bump,BitVec.toNat_add_of_lt] <;>
      simp only [BitVec.toNat_ofNat,show inBuf.toNat = 0x10016067c by rfl] <;> omega
  have fit : inBuf.toNat + 16384 ≤ 0x1013e7db0 := by decide
  rw [ReadAhead,cur]
  exact ⟨by rw [fin]; exact size,by rw [fin]; exact bound,
    ⟨fun j lt => h.change.read (a.src.read j lt),h.resident a.src.data
      (by rw [addr]; exact Nat.le_add_right _ _)
      (by rw [addr,Nat.add_assoc,size]; exact Nat.le_trans (Nat.add_le_add_left bound _) fit)⟩⟩

theorem LineData.same (q : LineData s xs ys k) (m : t.external = s.external) :
    LineData t xs ys k := by
  have cur : current t = current s := by rw [current,m]; rfl
  exact ⟨Ulib.cMove q.src m,q.room,by rw [ReadAhead,cur]; exact q.ahead.same m,
    by rw [metaCount,m]; exact q.count,q.limit⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
