import Harness.Proofs.ServiceMainResponse
import Harness.Proofs.ServiceDecodeMemory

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

open History.Machine (Routine batchPtr)
variable {raw batch : Bytes} {p : Port} {lo hi : Nat} {v : History.State × Bytes}

theorem HistoryCall.loaded {r : Routine} (h : HistoryCall r root s a i j key book xs)
    (decode : Decode.Loaded root.external) : Decode.Loaded a.external := by
  have ch := h.ctx.staticData.change
  have store := h.invoked.delta
  refine ⟨h.args.start.layout.text,?_,?_⟩
  · intro t eq x n range
    exact (store.read (ch.read (decode.read range))).of_external_eq eq
  · intro t eq x n range
    exact (store.write (ch.write (decode.write range))).of_external_eq eq

structure Output (root s : X86.State σ) (key : Option Bytes) (loop : Main.Loop) : Prop where
  ctx : Context root s key loop.history
  credit : (dword s 12).toNat = loop.remaining
  limit : loop.remaining ≤ allowance
  time : (began s).toNat = loop.began
  turn : ((turns s).setWidth 32).toNat + 1 = loop.turn
  bound : loop.turn + loop.remaining ≤ allowance
  unavailable : flag s = flagByte (blocked key loop.began)
  query : gpr s 15 = 0x100de7db0
  cap : dword s 14 = 4096
  status : gpr s 13 = 1

theorem Output.move (h : Output root s key loop) (ctx : Context root t key loop.history)
    (bp : gpr t 5 = gpr s 5) (saved : Kept s t) (same : Above s t) :
    Output root t key loop :=
  ⟨ctx,by rw [saved.d _ (by decide),h.credit],h.limit,
    by rw [began,h.ctx.keepLocal bp same 64 64 (by decide)]; exact h.time,
    by rw [turns,h.ctx.keepLocal bp same 64 72 (by decide)]; exact h.turn,
    h.bound,by rw [flag,h.ctx.keepLocal bp same 8 41 (by decide)]; exact h.unavailable,
    (saved _ (by decide)).trans h.query,(saved.d _ (by decide)).trans h.cap,
    (saved _ (by decide)).trans h.status⟩

def updated (loop : Main.Loop) (book : History.State) : Main.Loop := {loop with history := book}

end JobChannel.HTTPS.Agent.ServiceElf.Code
