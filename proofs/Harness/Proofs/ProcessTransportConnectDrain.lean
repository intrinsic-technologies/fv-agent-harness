import Harness.Proofs.ProcessTransportConnectShutdown
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n i j : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

theorem drainDecision (p : Fr s 0xbc9 n vs) (a : GlobalAccess s)
    (atS : SocketAt s sock) (online : sock.phase = .online) :
    let next := if sock.q.una.toBitVec == sock.q.nxt.toBitVec then 0xbea else 0xbd7
    ∃ t, CertPath s t next ∧ Fr t next n vs ∧ Keep s t [0] := by
  obtain ⟨t,pt,gt⟩ := closeDrained ⟨p.mapped,p.ready,p.wide,p.rip⟩
    (a.read (by decide)) (a.read (by decide))
  have q := atS.queue online
  have x : memLoad s.external 0x10002f2c0 32 = sock.q.una.toBitVec := q.una
  have y : memLoad s.external 0x10002f2bc 32 = sock.q.nxt.toBitVec := q.nxt
  rw [x,y] at pt
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt]; rfl
  refine ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same sp pt.mem⟩,?_⟩
  intro r free
  rw [gt,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]

def CanFinish (s : X86.State σ) (sock : Socket) : Prop :=
  memLoad s.external Global.state 32 ≠ 4 ∧ sock.q.buf = []

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
private theorem emptyTest (ok : Reach cfg sock) (atS : SocketAt s sock)
    (online : sock.phase = .online) :
    memLoad s.external 0x10002f2a0 64 = 0 ↔ sock.q.buf = [] := by
  have cap : sock.q.buf.length ≤ 131072 := ok.tracked.valid.1
  have len : memLoad s.external 0x10002f2a0 64 = BitVec.ofNat 64 sock.q.buf.length :=
    (atS.queue online).len
  rw [len]
  constructor
  · intro h
    have z := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    exact List.length_eq_zero_iff.mp z
  · intro h; rw [h]; rfl

theorem finishDecision (p : Fr s 0xbea n vs) (a : GlobalAccess s)
    (atS : SocketAt s sock) (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, gpr t = gpr s ∧
      ((CanFinish s sock ∧ CertPath s t 0xbfd ∧ Fr t 0xbfd n vs) ∨
       (¬ CanFinish s sock ∧ CertPath s t 0xc11 ∧ Fr t 0xc11 n vs)) := by
  obtain ⟨b,pb,gb⟩ := closeDead ⟨p.mapped,p.ready,p.wide,p.rip⟩ (a.read (by decide))
  have frame {u : X86.State σ} {k : Nat} (path : CertPath s u k) (regs : gpr u = gpr s) :
      Fr u k n vs :=
    ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same (congrFun regs 4) path.mem⟩
  by_cases dead : memLoad s.external 0x10002f2c4 32 = 4
  · rw [dead] at pb
    have path : CertPath s b 0xc11 := pb
    exact ⟨b,gb,.inr ⟨fun h => h.1 dead,path,frame path gb⟩⟩
  rw [beq_eq_false_iff_ne.mpr dead] at pb
  have path : CertPath s b 0xbf3 := pb
  obtain ⟨t,pt,gt⟩ := closeBuffer path.toAt ((a.same path.mem).read (by decide))
  rw [path.mem] at pt
  have z := emptyTest ok atS online
  by_cases empty : sock.q.buf = []
  · rw [z.mpr empty] at pt
    have full : CertPath s t 0xbfd := path.join pt
    exact ⟨t,gt.trans gb,.inl ⟨⟨dead,empty⟩,full,frame full (gt.trans gb)⟩⟩
  · have ne := mt z.mp empty
    have h : (memLoad s.external 0x10002f2a0 64 == 0) = false := by
      exact beq_eq_false_iff_ne.mpr ne
    rw [h] at pt
    have full : CertPath s t 0xc11 := path.join pt
    exact ⟨t,gt.trans gb,.inr ⟨fun h => empty h.2,full,frame full (gt.trans gb)⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
