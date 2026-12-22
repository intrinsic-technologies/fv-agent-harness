import Harness.Proofs.ProcessTransportBioCall
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u : X86.State σ} {cfg : FilterConfig} {z z' : Socket} {peer peer' : Peer}
    {bs rest : Bytes} {used n k cut i j retPc depth : Nat} {vs : List Word} {ptr : Word}

theorem Source.resume (h : Source s cut ptr bs)
    (ch : Binary.Change s t Secure.dataStart (stackPtr s).toNat)
    (below : (stackPtr s).toNat ≤ cut) (high : floor ≤ (stackPtr s).toNat)
    (small : depth ≤ 280)
    (gap : ∀ x : Word, 0x100060128 ≤ x.toNat → x.toNat + depth < (stackPtr s).toNat →
       PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) :
    Source t cut ptr bs := by
  refine ⟨?_,h.low,h.size,h.side⟩
  rcases h.side with arena|stack
  · refine ⟨fun i lt => ch.read (h.data.read i lt),?_⟩
    intro i lt
    have size := h.size
    have eq : (bump ptr i).toNat = ptr.toNat + i := by
      rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    have under : 0x100060128 ≤ ptr.toNat := Nat.le_trans (by decide) h.low
    have above : Secure.connectedAddr.toNat + 280 ≤ floor := by decide
    exact (gap _ (by rw [eq]; omega) (by rw [eq]; omega)).trans (h.data.data i lt)
  · exact h.data.higher ch (Nat.le_trans below stack) (Nat.le_of_lt h.size)

structure Resumed (s u : X86.State σ) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (cut : Nat) (ptr : Word) (bs rest : Bytes) (used retPc : Nat) : Prop where
  state : Sending u cfg z peer cut ptr bs rest used
  pos : At u retPc
  stack : stackPtr u = stackPtr s
  saved : Kept s u
  writes : SendWrites s u (stackPtr s).toNat 288
  failed : (dword u 0).msb = true → memLoad u.external Global.state 32 = 4

theorem Called.resume (h : Called s t cfg z peer cut ptr bs rest used k j retPc)
    (pos : At u retPc) (sp : stackPtr u = stackPtr t + 8) (kept : Kept t u)
    (writes : SendWrites t u (stackPtr t).toNat depth) (small : depth ≤ 280)
    (route : SendRoute u cfg) (sock : SocketAt u z') (link : PeerAt u peer')
    (online : z'.phase = .online) (reach : Reach cfg z') (same : z'.q.pending = z.q.pending)
    (failed : (dword u 0).msb = true → memLoad u.external Global.state 32 = 4) :
    Resumed s u cfg z' peer' cut ptr bs rest used retPc := by
  have high := h.frame.bank.free.low
  have dist := h.depth
  have below := h.below
  have code : 0x100060128 ≤ floor := by decide
  have ch := writes.toChange
  have source := h.state.source.resume ch (by omega) high small
    (fun x le lt => writes.gap x le (by omega))
  have pending := h.state.pending.resume reach online reach.tracked.valid.1 same
  refine ⟨⟨pending,h.state.access.keep ch,sock,link,route,source⟩,pos,
    by rw [sp,h.call.sp,pushAddr,BitVec.sub_add_cancel],?_,
    ?_,failed⟩
  · intro r ok
    have clear : ∀ r ∈ preserved, r ∉ ([4] : List Reg) := by decide
    exact (kept r ok).trans (h.call.keep r (clear r ok))
  have spill : SendWrites s t (stackPtr s).toNat 288 :=
    .stack h.spill (by omega) (by omega) (Nat.le_refl _)
  exact spill.join (writes.expand (by omega) (by omega))

variable [StackModel σ]

theorem BeforePush.resume (h : BeforePush root s cfg z peer cut ptr bs rest used n k vs)
    (back : Resumed s t cfg z' peer' cut ptr bs rest (used+n) 0xc9f) :
    ∃ u, CertWalk t u ∧ (Ended root u cfg z' peer' cut ptr bs rest (used+n) ∨
      Checking root u cfg z' peer' cut ptr bs rest (used+n) k vs 0xca6) :=
  afterPush (h.work.next back.pos back.stack back.writes) back.state h.below
    (h.regs.keep back.saved) ((back.saved 12 (by decide)).trans h.size) back.failed

theorem Checking.resume (h : Checking root s cfg z peer cut ptr bs rest used k vs 0xcb6)
    (back : Resumed s t cfg z' peer' cut ptr bs rest used 0xcbb) :
    ∃ u, CertWalk t u ∧ (Ended root u cfg z' peer' cut ptr bs rest used ∨
      Checking root u cfg z' peer' cut ptr bs rest used k vs 0xca6) :=
  Checking.afterPoll ⟨h.work.next back.pos back.stack back.writes,back.state,h.below,
    h.regs.keep back.saved⟩ back.failed

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
