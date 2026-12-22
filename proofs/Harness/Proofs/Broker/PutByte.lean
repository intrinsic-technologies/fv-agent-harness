import Harness.Proofs.Broker.WriteFrame
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple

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
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n : Nat}
  {origin last : X86.State σ} {fd : Word32} {raw body : Bytes}
  {rs : List Harness.Outcome} {log : List Offer} {ra : Word}
variable {x : Word} {v : BitVec 8}

structure PutByte (s t : X86.State σ) (j : Nat) (x : Word) (v : BitVec 8) : Prop where
  next : stepTo s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt j
  regs : gpr t = gpr s
  mem : t.external = memStore s.external x v
  access : DataWritable s x 1

theorem PutByte.change [Separate σ] (w : PutByte s t j x v) :
    Change s t x.toNat (x.toNat+1) :=
  store w.mem (Nat.le_trans w.access.low MemoryLayout.limit_le)

theorem PutByte.read (w : PutByte s t j x v) :
    PhysicalMemory.read t.external x = some (UInt8.ofBitVec v) := by
  rw [w.mem]
  have m := memStore_read_self s.external x v (by decide) w.access.mem w.access.low 0 (by decide)
  rw [show x + BitVec.ofNat 64 0 = x by simp] at m
  exact m.trans (congrArg some ((show ∀ b : BitVec 8, storedByte b 0 = UInt8.ofBitVec b by decide) v))

theorem PutByte.path (w : PutByte s t j x v) (h : Cursor code origin s i)
    (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    LocalPath code origin t :=
  h.route.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _))

theorem put {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) {x : Word} (w : DataWritable s x 1) (v : BitVec 8)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r) :
    ∃ t, PutByte s t j x v := by
  have text := h.part _ base bytes
  obtain ⟨t,next,ready,e⟩ := run s h.ready text ok
  exact ⟨t,next,ready,e.rip.trans dest,funext (keep t e),
    (check s h.ready text ok t next).trans mem,w⟩

end Binary

end JobChannel.Broker.Linked
