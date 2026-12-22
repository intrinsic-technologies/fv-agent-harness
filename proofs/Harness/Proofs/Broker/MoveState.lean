import Harness.Proofs.Broker.MoveExecution
import Harness.Proofs.Broker.SizeValues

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

def Patch (origin t : X86.State σ) (q : Args) (copied : Nat) :=
  ∃ a, Change origin a floor (stackPtr origin).toNat ∧
    Change a t q.ptr.toNat (q.ptr.toNat + (if q.writing then 0 else copied))

structure Supply (origin s : X86.State σ) (q : Args) (d left : Bytes) : Prop where
  partition : q.data = d ++ left
  content : Resident s.external q.ptr (if q.writing then q.data else d)
  patch : Patch origin s q d.length

def slots (origin : X86.State σ) :=
  [gpr origin 3,gpr origin 14,gpr origin 5,stackTop origin]

structure Saved (img : ByteArray) (origin s : X86.State σ) (i : Nat) : Prop where
  pos : Position img s i 0 (slots origin)
  stack : stackPtr s + 24 = stackPtr origin
  distance : (stackPtr s).toNat+24 = (stackPtr origin).toNat
  rest : Keep origin s [0,1,2,3,4,5,6,7,8,9,10,11,14]

structure Index (q : Args) (s : X86.State σ) (i : Nat) : Prop where
  base : gpr s 3 = q.ptr
  cap : dword s 5 = 4096
  port : gpr s 7 = q.port.setWidth 64
  good : dword s 8 = 1
  dir : dword s 9 = q.dir
  total : dword s 10 = sizeWord q.data.length
  offset : dword s 14 = sizeWord i

structure Head (img : ByteArray) (q : Args) (origin s : X86.State σ)
    (d left : Bytes) : Prop where
  frame : Saved img origin s 0x14d
  available : Supply origin s q d left
  regs : Index q s d.length
  live : left ≠ []

structure Asking (img : ByteArray) (q : Args) (origin s : X86.State σ)
    (d left : Bytes) : Prop where
  frame : Saved img origin s q.gate
  available : Supply origin s q d left
  regs : Index q s d.length
  live : left ≠ []
  op : gpr s 0 = q.number
  ptr : gpr s 6 = q.off d.length
  len : gpr s 2 = BitVec.ofNat 64 (count left)

theorem Supply.same (h : Supply origin s q d left) (mem : t.external = s.external) :
    Supply origin t q d left := by
  obtain ⟨a,p,r⟩ := h.patch
  exact ⟨h.partition,by rw [mem]; exact h.content,a,p,r.then (.still mem)⟩

theorem Saved.same (h : Saved img origin s i) (path : March s t j)
    (e : Stable s t) : Saved img origin t j :=
  ⟨h.pos.readOnly path.toCursor e.stack,by rw [e.stack,h.stack],
    by rw [e.stack,h.distance],fun r keep => (e r (fun m => keep
      ((show Scratch ⊆ ([0,1,2,3,4,5,6,7,8,9,10,11,14] : List Reg) by decide) m))).trans (h.rest r keep)⟩

end Binary.Mover

end JobChannel.Broker.Linked
