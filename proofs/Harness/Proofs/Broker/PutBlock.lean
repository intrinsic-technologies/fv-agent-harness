import Harness.Proofs.Broker.Fill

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

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}

variable {v : BitVec n}

structure PutBlock (s t : X86.State σ) (j : Nat) (x : Word) {n : Nat} (v : BitVec n) : Prop where
  next : stepTo s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt j
  regs : gpr t = gpr s
  mem : t.external = memStore s.external x v
  access : DataWritable s x (n/8)

theorem PutBlock.change [Separate σ] (w : PutBlock s t j x v) :
    Change s t x.toNat (x.toNat+n/8) :=
  store w.mem (Nat.le_trans w.access.low MemoryLayout.limit_le)

theorem PutBlock.bytes (w : PutBlock s t j x v) (small : n ≤ 128)
    (size : raw.length = n/8) (byte : ∀ i, ∀ hi : i < raw.length, storedByte v i = raw[i]) :
    Resident t.external x raw := by
  intro i hi
  rw [w.mem,← byte i hi]
  exact memStore_read_self _ _ _ small w.access.mem w.access.low i (by omega)

theorem PutBlock.path (w : PutBlock s t j x v) (h : Cursor code origin s i)
    (range : (pcAt code.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt code.base).toNat + code.bytes.length := by decide) :
    LocalPath code origin t :=
  h.route.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _))

theorem putBlock {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r) :
    ∃ t, PutBlock s t j x v := by
  have text := h.part _ base bytes
  obtain ⟨t,next,ready,e⟩ := run s h.ready text ok
  exact ⟨t,next,ready,e.rip.trans dest,funext (keep t e),
    (check s h.ready text ok t next).trans mem,w⟩

end Binary

end JobChannel.Broker.Linked
