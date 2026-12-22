import Harness.Proofs.ServiceMainHistory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}

open History.Machine (Routine)
variable {v : History.State × Bytes} {wire : Bytes}

structure Flight (s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) : Prop where
  credit : loop.remaining + (dword s 12).toNat = (budget s).toNat
  limit : (budget s).toNat ≤ allowance
  time : (began s).toNat = loop.began
  turn : ((turns s).setWidth 32).toNat + 1 = loop.turn
  bound : loop.turn + loop.remaining ≤ allowance
  unavailable : flag s = flagByte (blocked key loop.began)
  query : gpr s 15 = 0x100de7db0
  cap : dword s 14 = 4096
  status : gpr s 13 = 1

theorem Flight.move (h : Flight s key loop) (c : Context root s key book)
    (same : Above s t) (bp : gpr t 5 = gpr s 5) (balance : dword t 12 = dword s 12)
    (query : gpr t 15 = gpr s 15) (cap : dword t 14 = dword s 14)
    (status : gpr t 13 = gpr s 13) : Flight t key loop := by
  have eq : budget t = budget s := c.keepLocal bp same 32 52 (by decide)
  exact ⟨by rw [eq,balance,h.credit],by rw [eq]; exact h.limit,
    by rw [began,c.keepLocal bp same 64 64 (by decide)]; exact h.time,
    by rw [turns,c.keepLocal bp same 64 72 (by decide)]; exact h.turn,
    h.bound,by rw [flag,c.keepLocal bp same 8 41 (by decide)]; exact h.unavailable,
    query.trans h.query,cap.trans h.cap,status.trans h.status⟩

theorem Flight.kept (h : Flight s key loop) (c : Context root s key book)
    (same : Above s t) (saved : Kept s t) : Flight t key loop :=
  h.move c same (saved _ (by decide)) (saved.d _ (by decide)) (saved _ (by decide))
    (saved.d _ (by decide)) (saved _ (by decide))

structure Provider (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop)
    (wire : Bytes) : Prop where
  ctx : Context root s key loop.history
  saved : Flight s key loop
  here : At s 0x4ad1
  valid : key.isSome = true
  ptr : gpr s 0 = Routine.send.output
  length : (dword s 12).toNat = wire.length
  size : 0 < wire.length ∧ wire.length ≤ 0x400000
  data : Resident s.external Routine.send.output wire

def Rejected (root s : X86.State σ) (key : Option Bytes) :=
  ∃ book, Context root s key book ∧ At s 0x4bf6 ∧ gpr s 13 = 1

end JobChannel.HTTPS.Agent.ServiceElf.Code
