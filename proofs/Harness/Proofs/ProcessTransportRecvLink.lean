import Harness.Proofs.ProcessTransportRecvStep
import Harness.Proofs.ProcessTransportCursorPrefix
import Harness.Proofs.ProcessTransportCursorDead
import Harness.Proofs.ProcessTransportPollResult

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s u a b root : Slot.CPU} {z z' : Socket} {p : Peer} {vs : List Word}
    {env : Secure.Environment Slot.Mem}

structure Updated (s u : Slot.CPU) (vs : List Word) (cfg : FilterConfig)
    (z z' : Socket) (p : Peer) : Prop where
  frame : Fr u 0xed6 0 vs
  sp : stackPtr u = stackPtr s + 8
  saved : Kept s u
  writes : Poll.Writes s u (stackPtr s).toNat 152
  model : z' = z ∨ z' = xportRecv cfg z p.rcvNxt p.window
  access : ∃ q, NetworkAt u cfg z' q
  dead : Dead s → Dead u

structure NetworkCalls (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop where
  poll : ∀ {n : Nat} {s : Slot.CPU} {z : Socket} {p : Peer} {vs : List Word},
    Linked r k n t cfg z s → Fr s 0x75d 35 (pcAt 0xe31 :: vs) →
    NetworkAt s cfg z p → z.phase = .online → ¬ Dead s →
    WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
      Poll.Online s u 0xe31 vs cfg z z' ∧ NoSend r (k+n) (k+m)
  update : ∀ {n : Nat} {s : Slot.CPU} {z : Socket} {p : Peer} {vs : List Word},
    Linked r k n t cfg z s → Fr s 0x3f4 35 (pcAt 0xed6 :: vs) →
    NetworkAt s cfg z p → z.phase = .online →
    SendArgs s (updateStamp z p) [] → StampAt s (updateStamp z p) →
    Segment cfg z (.update p.rcvNxt p.window) (JobChannel.Network.TCP.packet cfg (updateStamp z p) []) →
    WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧ Updated s u vs cfg z z' p ∧ NoSend r (k+n) (k+m)

structure Calls (env : Secure.Environment Slot.Mem) (r : KernelRun) (k t : Nat)
    (cfg : FilterConfig) : Prop extends NetworkCalls r k t cfg where
  clock : ∀ {n j : Nat} {s u a : Slot.CPU} {z : Socket},
    CertClockCall s u a j → Linked r k n t cfg z a →
    WireFromTls r t ∨ ∃ m b v, n < m ∧ Linked r k m t cfg z b ∧
      env.syscall a b ∧ Clock.Response a b v ∧ NoSend r (k+n) (k+m)

structure Returned (root u : Slot.CPU) (vs : List Word) (cfg : FilterConfig)
    (z z' : Socket) : Prop where
  frame : Fr u 0x16e4 0 vs
  sp : stackPtr u = stackPtr root + 8
  saved : Kept root u
  same : Poll.Preserved z z'
  online : z'.phase = .online
  access : ∃ p, NetworkAt u cfg z' p

def Result (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (root s : Slot.CPU) (vs : List Word) : Prop :=
  WireFromTls r t ∨ ∃ m u z', n ≤ m ∧ Linked r k m t cfg z' u ∧
    Returned root u vs cfg z z' ∧ (Dead s → Dead u) ∧ NoSend r (k+n) (k+m) ∧ Output root s u

theorem Result.prepend {m : Nat} (h : Result r k m t cfg z' root u vs)
    (le : n ≤ m) (same : Poll.Preserved z z') (dead : Dead s → Dead u)
    (quiet : NoSend r (k+n) (k+m)) (writes : Output root s u) :
    Result r k n t cfg z root s vs := by
  rcases h with done | ⟨l,w,y,ml,link,ret,hdead,rest,full⟩
  · exact .inl done
  · exact .inr ⟨l,w,y,Nat.le_trans le ml,link,⟨ret.frame,ret.sp,ret.saved,
      same.trans ret.same,ret.online,ret.access⟩,fun d => hdead (dead d),quiet.join rest,writes.join full⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
