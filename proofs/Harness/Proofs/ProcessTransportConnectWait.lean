import Harness.Proofs.ProcessTransportConnectCalls
import Harness.Proofs.ProcessTransportConnectLoop
import Harness.Proofs.ProcessTransportConnectGuards
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorPeer
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.Headline.TransportTracked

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
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t a b u : X86.State σ} {i j n lo hi : Nat} {vs : List Word}
    {env : Environment σ} {value : Clock.Reading}
    {cfg : FilterConfig} {z : Socket}

structure ConnectionData (s : X86.State σ) (cfg : FilterConfig) (z : Socket) : Prop where
  access : GlobalAccess s
  route : SendRoute s cfg
  socket : SocketAt s z
  reach : Reach cfg z

structure ConnectWait (s : X86.State σ) (cfg : FilterConfig) (z : Socket) : Prop
    extends ConnectionData s cfg z where
  size : (memLoad s.external Global.rcv_len 64).toNat ≤ 65536
  phase : z.phase = .opening ∨ z.phase = .sentSyn
  first : z.phase = .opening → gpr s 14 = 0

structure CloseWait (s : X86.State σ) (cfg : FilterConfig) (z : Socket) : Prop
    extends ConnectionData s cfg z where
  phase : z.phase = .online
  peer : ∃ p, PeerAt s p

theorem ConnectionData.stack (h : ConnectionData s cfg z) (d : Binary.Change s t lo hi)
    (low : floor ≤ lo) : ConnectionData t cfg z :=
  ⟨h.access.keep d,h.route.keep d (Nat.le_trans (by decide) low),
    h.socket.keep h.reach.tracked.valid.1 d (.above (Nat.le_trans (by decide) low)),h.reach⟩

theorem ConnectWait.stack (h : ConnectWait s cfg z) (d : Binary.Change s t lo hi)
    (low : floor ≤ lo) (reg : gpr t 14 = gpr s 14) : ConnectWait t cfg z := by
  refine ⟨h.toConnectionData.stack d low,?_,h.phase,fun hz => reg.trans (h.first hz)⟩
  rw [loadBefore (d.expand low (Nat.le_refl _)) _ _ (by decide) (by decide)]
  exact h.size

theorem CloseWait.stack (h : CloseWait s cfg z) (d : Binary.Change s t lo hi)
    (low : floor ≤ lo) : CloseWait t cfg z := by
  obtain ⟨p,atP⟩ := h.peer
  exact ⟨h.toConnectionData.stack d low,h.phase,p,atP.keep (d.expand low (Nat.le_refl _))
    ⟨.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide)⟩⟩

theorem ConnectWait.same (h : ConnectWait s cfg z) (eq : t.external = s.external)
    (reg : gpr t 14 = gpr s 14) : ConnectWait t cfg z :=
  h.stack (.still (lo := floor) (hi := floor) eq) (Nat.le_refl _) reg

theorem CloseWait.same (h : CloseWait s cfg z) (eq : t.external = s.external) :
    CloseWait t cfg z :=
  h.stack (.still (lo := floor) (hi := floor) eq) (Nat.le_refl _)

theorem ConnectWait.clock (h : ConnectWait s cfg z) (call : CertClockCall s t a j)
    (r : CertClockBack env s a b u j n vs value) : ConnectWait u cfg z :=
  h.stack r.delta call.room (r.saved 14 (by decide))

theorem CloseWait.clock (h : CloseWait s cfg z) (call : CertClockCall s t a j)
    (r : CertClockBack env s a b u j n vs value) : CloseWait u cfg z :=
  h.stack r.delta call.room

theorem ConnectWait.check (h : ConnectWait s cfg z) (p : Fr s 0x361 n vs) :
    ∃ t, CertPath s t 0x36c ∧ Fr t 0x36c n vs ∧ ConnectWait t cfg z ∧
      gpr t 15 = gpr s 15 ∧ gpr t 14 = gpr s 14 ∧ stackPtr t = stackPtr s ∧ Keep s t [1] := by
  obtain ⟨t,pt,gt,_⟩ := connectCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (h.access.read (by decide))
  have st : memLoad s.external 0x10002f2c4 32 = 1 := by
    have r := h.socket.state
    rcases h.phase with hz|hz <;> rw [hz] at r <;> exact r
  rw [st] at pt
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt]; rfl
  have reg : gpr t 14 = gpr s 14 := by rw [gt]; rfl
  refine ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same sp pt.mem⟩,
    h.same pt.mem reg,by rw [gt]; rfl,reg,sp,?_⟩
  intro j free
  rw [gt,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]

theorem ConnectWait.timer (h : ConnectWait s cfg z) (p : Fr s 0x357 n vs) :
    ∃ t, CertPath s t 0x36c ∧ Fr t 0x36c n vs ∧ ConnectWait t cfg z ∧
      gpr t 15 = gpr s 3 * 1000000 + gpr s 0 ∧ gpr t 14 = gpr s 14 ∧
      stackPtr t = stackPtr s ∧ Keep s t [1,15] := by
  obtain ⟨u,pu,gu⟩ := connectTimer ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  have reg : gpr u 14 = gpr s 14 := by rw [gu]; rfl
  obtain ⟨t,pt,q,r,deadline,retry,st,k⟩ := (h.same pu.mem reg).check
    ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩
  refine ⟨t,pu.join pt,q,r,by rw [deadline,gu]; rfl,retry.trans reg,st.trans sp,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.1),gu,setReg,ite_eq_right free.2]

theorem ConnectWait.decideNext (h : ConnectWait s cfg z) (p : Fr s 0x371 n vs) :
    ∃ t, ConnectWait t cfg z ∧ gpr t 15 = gpr s 15 ∧ gpr t 14 = gpr s 14 ∧
      stackPtr t = stackPtr s ∧ Keep s t [3] ∧
      (((gpr s 15).toNat ≤ (gpr s 0).toNat ∧ CertPath s t 0x3cc ∧ Fr t 0x3cc n vs) ∨
      ((gpr s 0).toNat < (gpr s 15).toNat ∧ gpr t 3 = gpr s 0 ∧
       (((gpr s 14).toNat ≤ (gpr s 0).toNat ∧ CertPath s t 0x37e ∧ Fr t 0x37e n vs) ∨
        (z.phase = .sentSyn ∧ (gpr s 0).toNat < (gpr s 14).toNat ∧
         CertPath s t 0x3ac ∧ Fr t 0x3ac n vs)))) := by
  obtain ⟨u,pu,gu⟩ := synDeadline ⟨p.mapped,p.ready,p.wide,p.rip⟩
  by_cases before : (gpr s 0).toNat < (gpr s 15).toNat
  · rw [decide_eq_true before] at pu
    obtain ⟨t,pt,gt⟩ := synDispatch pu.toAt
    rw [gu] at pt gt
    have reg : gpr t 14 = gpr s 14 := by rw [gt]; rfl
    have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt]; rfl
    have path := pu.join pt
    refine ⟨t,h.same path.mem reg,by rw [gt]; rfl,reg,sp,?_,.inr ⟨before,by rw [gt]; rfl,?_⟩⟩
    · intro j free
      rw [gt,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]
    by_cases wait : (gpr s 0).toNat < (gpr s 14).toNat
    · rw [ite_eq_left wait] at path
      have sent : z.phase = .sentSyn := by
        rcases h.phase with hz|hz
        · rw [h.first hz] at wait
          exact absurd wait (Nat.not_lt_zero _)
        · exact hz
      exact .inr ⟨sent,wait,path,⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same sp path.mem⟩⟩
    · rw [ite_eq_right wait] at path
      exact .inl ⟨Nat.le_of_not_lt wait,path,
        ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same sp path.mem⟩⟩
  · rw [decide_eq_false before] at pu
    have sp : stackPtr u = stackPtr s := congrFun gu 4
    exact ⟨u,h.same pu.mem (congrFun gu 14),congrFun gu 15,congrFun gu 14,sp,fun j _ => congrFun gu j,
      .inl ⟨Nat.le_of_not_lt before,pu,⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
