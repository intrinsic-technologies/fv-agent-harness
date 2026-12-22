import Harness.Proofs.ServiceMainOutput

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

open History.Machine (Space)

structure Cleaning (root s : X86.State σ) (rc : Nat) : Prop where
  frame : Base root s
  here : At s 0x4bd3
  writable : WritableRange s access accessSize
  page : Launch.Machine.Contains s.external srcAddr 4096 (fun _ => 0)
  value : gpr s 13 = BitVec.ofNat 64 rc
  arena : Secure.ZeroArena s.external

theorem Context.cleanup (h : Context root s key book) (here : At s 0x4bd3)
    (v : gpr s 13 = BitVec.ofNat 64 n) : Cleaning root s n :=
  ⟨h.base,here,h.erase,h.keyHeld.page,v,h.staticData.arena h.cold⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
