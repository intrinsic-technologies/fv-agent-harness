import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceSeed
import Harness.Proofs.ProcessTransportConnectTraceOutcome
import Harness.Proofs.ProcessTransportConnectRoute
import Harness.Proofs.ProcessTransportConnectReject

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
open Secure JobChannel.Network.Fixture JobChannel.Network.TCP

variable {s t u a b : Slot.CPU} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

variable {env : Environment Slot.Mem}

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

theorem initializeFrom (r : RandomBack env s a b t n vs)
    (full : gpr b 0 = 6) (access : GlobalAccess s)
    (atS : SocketAt s sock) (idle : sock.phase = .idle)
    (ok : Reach cfg sock) :
    ∃ u seed pad, ProtectedWalk t u ∧ SeedResult t u ∧ Reach cfg (netConnect sock seed) ∧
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
  obtain ⟨u,path,h⟩ := protectedInitConnection p atGlobal.reset r.resend (atGlobal.write (by decide))
    (by rw [r.port]; exact stackReadPart reads (off := 2) (by decide))
    (by rw [r.seq]; exact stackReadPart reads (off := 4) (by decide)) off
  obtain ⟨seed,reached,atU,streams⟩ := h.openSocket atT idle ok
  obtain ⟨x,y,dx,dy,du⟩ := h.stores
  have all : Binary.Change t u 0x10002e008 0x10002f2d8 :=
    ((dx.expand (by decide) (by decide)).then (dy.expand (by decide) (by decide))).then
      (du.expand (by decide) (by decide))
  have sp : stackPtr u = stackPtr t := h.regs 4 (by decide)
  refine ⟨u,seed,pad,path,h,reached,atU,streams,
    ⟨h.here.mapped,p.wide,h.here.ready,h.here.ip,q.bank.next sp all (by omega)⟩,
    atGlobal.keep all,sp,(h.regs 3 (by decide)).trans r.timeout,
    (h.regs 14 (by decide)).trans r.resend⟩

theorem openingFrom (r : RandomBack env s a b t n vs)
    (after : ProtectedWalk b t) (full : gpr b 0 = 6)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (atS : SocketAt s sock) (idle : sock.phase = .idle) (ok : Reach cfg sock) :
    ∃ u seed pad, ProtectedWalk b u ∧ SeedResult t u ∧ ConnectWait u cfg (netConnect sock seed) ∧
      (netConnect sock seed).streams = sock.streams ++ [[]] ∧
      Fr u 0x352 n (pad :: gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) ∧
      stackPtr u = stackPtr t ∧ gpr u 3 = gpr s 7 ∧ gpr u 14 = 0 := by
  obtain ⟨u,seed,pad,path,h,reached,atU,streams,frame,rights,sp,timeout,resend⟩ :=
    initializeFrom r full access atS idle ok
  have low : floor ≤ (stackPtr t).toNat := by rw [← sp]; exact frame.bank.free.low
  have rt := h.route (route.keep r.delta (Nat.le_trans (by decide) low))
  have size : (memLoad u.external Global.rcv_len 64).toNat ≤ 65536 := by
    change (memLoad u.external 0x10002f2a8 64).toNat ≤ 65536
    rw [h.reset.rcvLen]
    decide
  exact ⟨u,seed,pad,after.join path,h,
    ⟨⟨rights,rt,atU,reached⟩,size,.inl rfl,fun _ => resend⟩,streams,frame,sp,timeout,resend⟩

theorem reject (r : RandomBack env s a b t n (pcAt 0x1568 :: vs))
    (after : ProtectedWalk b t) (short : gpr b 0 ≠ 6) (access : GlobalAccess s)
    (idle : sock.phase = .idle) (ok : Reach cfg sock) :
    ∃ u, ProtectedWalk b u ∧ ReadyToStep u ∧ u.RIP = pcAt 0x1568 ∧
      stackPtr u = stackPtr s + 8 ∧ Kept s u ∧ gpr u 0 = 0xffffffff ∧
      memLoad u.external Global.state 32 = 4 ∧
      Binary.Change t u 0x10002e000 0x10002f2c8 ∧
      (globalEnd + 40 ≤ (stackPtr s).toNat → ConnectWrites s u (stackPtr s).toNat) ∧
      ∀ seed : Seed, Reach cfg (netConnect sock seed) ∧
        (netConnect sock seed).streams = sock.streams ++ [[]] ∧
        (netConnect sock seed).frames = sock.frames := by
  obtain ⟨pad,p⟩ := r.frame
  rw [beq_eq_false_iff_ne.mpr short] at p
  have atT := access.keep r.delta
  obtain ⟨v,path,h⟩ := protectedFailConnect false p (atT.write (by decide)) (atT.write (by decide))
  obtain ⟨u,up,cert,ready,ip,fail,rbx,r14,r15,rbp,kept⟩ :=
    protectedExitFailure h.frame (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨x,dx,dv⟩ := h.writes
  have sp : stackPtr v = stackPtr t := h.keep 4 (by decide)
  have dep := r.depth
  have room := (stackPtr s).isLt
  have top : stackPtr t + 40 = stackPtr s := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  refine ⟨u,after.join (path.join (cert rfl)),ready,ip,?_,?_,fail,
    by rw [up.mem]; exact h.dead,
    ((dx.expand (by decide) (by decide)).then (dv.expand (by decide) (by decide))).then
      (.still up.mem),?_,?_⟩
  · rw [up.rsp,sp,← top,BitVec.add_assoc]; rfl
  · intro j mem
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · rw [kept 12 (by decide),h.keep 12 (by decide),
        r.saved 12 (by decide) (by decide) (by decide) (by decide)]
    · rw [kept 13 (by decide),h.keep 13 (by decide),
        r.saved 13 (by decide) (by decide) (by decide) (by decide)]
    · exact r14
    · exact r15
  · intro high
    exact (ConnectWrites.stack r.delta (by omega) (Nat.le_refl _)).join
      ((h.protect (by omega : globalEnd ≤ (stackPtr s).toNat)).join (.same up.mem))
  · intro seed
    exact ⟨Reach.next (.connect seed) ok idle,by simp [Socket.streams,netConnect,idle],rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
