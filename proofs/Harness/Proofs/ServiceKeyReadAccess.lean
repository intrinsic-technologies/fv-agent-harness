import Harness.Proofs.ServiceKeyMonitor
import Harness.Proofs.ServiceHistoryInterface
import Harness.Proofs.ServiceDecodeResult
import Harness.Proofs.ServiceDecodeReply

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Slot (CPU Mem)
open History.Machine

namespace Ordinary
abbrev Ready (s : CPU) := ReadyToStep s
abbrev Here (c : Region) (s : CPU) (i : Nat) := Binary.Site c s i
abbrev Read (s : CPU) (x : Word) (n : Nat) := DataReadable s x n
abbrev Write (s : CPU) (x : Word) (n : Nat) := DataWritable s x n
abbrev Hist (s : CPU) := Decode.HistoryArgs s
abbrev Reply (s : CPU) := Decode.ReplyArgs s
abbrev Data (m : Mem) := Decode.Loaded m
abbrev Strings (m : Mem) := Decode.Constants m
end Ordinary

namespace Monitor
variable {s t : CPU} {m : Mem} {i n : Nat} {x : Word} {c : Region}
  {r : Routine} {state : History.State} {bs : Bytes}

theorem ready (h : Ordinary.Ready s) : ReadyToStep s := by
  rcases h with ⟨cpu,ok,f,m⟩
  exact ⟨cpu,ok,f,m⟩

theorem read (h : Ordinary.Read s x n) (publicBytes : Public x n) : DataReadable s x n := by
  rcases h with ⟨lo,mem⟩
  exact ⟨lo,mem,decide_eq_true publicBytes⟩

theorem write (h : Ordinary.Write s x n) : DataWritable s x n := by
  rcases h with ⟨lo,mem,safe⟩
  exact ⟨lo,⟨mem,rfl⟩,safe⟩

end Monitor
end JobChannel.HTTPS.Agent.ServiceElf
