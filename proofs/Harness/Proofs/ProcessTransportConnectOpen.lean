import Harness.Proofs.ProcessTransportConnectRandom
import Harness.Proofs.ProcessTransportConnectModel
import Harness.Proofs.ProcessTransportConnectAccess
import Harness.Proofs.ProcessTransportConnectCalls
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s t a b u : Slot.CPU} {env : Environment Slot.Mem}
    {n : Nat} {vs : List Word} {cfg : FilterConfig} {sock : Socket}

private theorem stackReadPart {v : Word} (h : DataReadable t v 8) {off len : Nat}
    (fits : off+len ≤ 8) : DataReadable t (bump v off) len := by
  have usable : Virtual.Usable t.external v 8 := h.mem
  have pos := Window.advanced usable.1 (k := off) (by omega)
  refine ⟨by rw [pos]; have := h.low; omega,?_,?_⟩
  · rw [pos]; exact Window.subspan usable.1 fits
  · intro j lt
    change (PhysicalMemory.read t.external (bump (bump v off) j)).isSome
    rw [← bump_add]
    exact usable.2 _ (by omega)

theorem RandomBack.initialize (r : RandomBack env s a b t n vs)
    (full : gpr b 0 = 6) (access : GlobalAccess s)
    (atS : SocketAt s sock) (idle : sock.phase = .idle)
    (ok : Reach cfg sock) :
    ∃ u seed pad, SeedResult t u ∧ Reach cfg (netConnect sock seed) ∧
      SocketAt u (netConnect sock seed) ∧ (netConnect sock seed).streams = sock.streams ++ [[]] ∧
      Fr u 0x352 n (pad :: gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) ∧
      GlobalAccess u ∧ stackPtr u = stackPtr t ∧ gpr u 3 = gpr s 7 ∧ gpr u 14 = 0 := by
  obtain ⟨pad,q⟩ := r.frame
  rw [full] at q
  have high : 0x100300000 ≤ (stackPtr t).toNat := q.bank.free.low
  have reads := q.bank.used.1
  have slot : Window.Span Slot.pages (stackPtr t).toNat 8 := reads.mem.1
  have off : 0x10002f29a ≤ (gpr t 5 + (-28#64)).toNat := by
    rw [r.seq]
    change 0x10002f29a ≤ (bump (stackPtr t) 4).toNat
    rw [Window.advanced slot (by decide)]; omega
  have atT : SocketAt t sock := by
    have tx := (loadBefore r.delta Global.net_stats 64
      (Nat.le_trans (by decide) high) (Nat.le_of_lt (stackPtr t).isLt)).trans atS.tx
    have state := atS.state
    rw [idle] at state
    refine ⟨tx,?_,?_,?_,?_,?_⟩
    · rw [idle]
      exact (loadBefore r.delta Global.state 32 (Nat.le_trans (by decide) high) (Nat.le_of_lt (stackPtr t).isLt)).trans state
    all_goals simp [idle]
  have atGlobal := access.keep r.delta
  have p : At t 0x2cf := ⟨q.mapped,q.ready,q.wide,q.rip⟩
  obtain ⟨u,h⟩ := initConnection p atGlobal.reset r.resend (atGlobal.write (by decide))
    (by rw [r.port]; exact stackReadPart reads (off := 2) (by decide))
    (by rw [r.seq]; exact stackReadPart reads (off := 4) (by decide)) off
  obtain ⟨seed,reached,atU,streams⟩ := h.openSocket atT idle ok
  obtain ⟨x,y,dx,dy,du⟩ := h.stores
  have all : Binary.Change t u 0x10002e008 0x10002f2d8 :=
    ((dx.expand (by decide) (by decide)).then (dy.expand (by decide) (by decide))).then
      (du.expand (by decide) (by decide))
  have sp : stackPtr u = stackPtr t := h.regs 4 (by decide)
  refine ⟨u,seed,pad,h,reached,atU,streams,
    ⟨h.here.mapped,p.wide,h.here.ready,h.here.ip,q.bank.next sp all (by omega)⟩,
    atGlobal.keep all,sp,(h.regs 3 (by decide)).trans r.timeout,
    (h.regs 14 (by decide)).trans r.resend⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
