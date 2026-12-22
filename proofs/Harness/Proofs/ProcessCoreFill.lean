import Harness.Proofs.ProcessCoreStack
import Harness.Proofs.Broker.Fill

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller.Compiled
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  [DataModel σ] {origin s a t : X86.State σ} {code : Region} {x : Word} {i j n : Nat}

structure ByteStep (code : Region) (s t : X86.State σ) (addr : Word) (v : UInt8) : Prop
    extends Binary.ByteStep code s t addr v where
  encoded : Route code s t

theorem PutByte.pass [Separate σ] {v : BitVec 8} {p : UInt8}
    (h : Cursor code origin s i) (w : PutByte s a j x v) (tail : Cursor code a t n)
    (eq : UInt8.ofBitVec v = p) (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    ByteStep code origin t x p :=
  ⟨w.toPutByte.between h.forget tail.forget eq range,(w.recorded h range).join tail.encoded⟩

theorem fillAt (code : Region) (data : Bytes) (P : Nat → X86.State σ → Prop)
    (space : x.toNat + data.length ≤ 2^64) (initial : P 0 s)
    (step : ∀ i, ∀ h : i < data.length, ∀ a : X86.State σ,
      P i a → Binary.Change s a x.toNat (x.toNat+i) →
      ∃ t, ByteStep code a t (bump x i) data[i] ∧ P (i+1) t) :
    ∃ t, Route code s t ∧ P data.length t ∧ Binary.Change s t x.toNat (x.toNat+data.length) ∧
      Resident t.external x data := by
  have work := Binary.fillAt code data (fun i a => P i a ∧ Route code s a) space
    ⟨initial,.nil _⟩ (by
      intro i h a prior delta
      obtain ⟨t,b,next⟩ := step i h a prior.1 delta
      exact ⟨t,b.toByteStep,next,prior.2.join b.encoded⟩)
  obtain ⟨t,_,⟨post,path⟩,delta,bytes⟩ := work
  exact ⟨t,path,post,delta,bytes⟩

end JobChannel.Controller.Compiled
