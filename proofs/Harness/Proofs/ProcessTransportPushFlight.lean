import Harness.Proofs.ProcessTransportPushIdle
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue}

structure FlightAt (s : X86.State σ) (q : Queue) : Prop where
  seq : dword s 7 = q.nxt.toBitVec
  used : (gpr s 2).toNat = q.flight
  len : (gpr s 0).toNat = q.buf.length

theorem pushFlight (p : At s 0xd0a) (access : GlobalAccess s) (queue : QueueAt s q)
    (cap : q.buf.length ≤ capacity) :
    ∃ t, CertPath s t (if q.buf.length ≤ q.flight then 0xdd1 else 0xd28) ∧
      FlightAt t q ∧ Keep s t [0,2,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opd0a p.wide) 0xd10 7
    ((memLoad s.external Global.snd_nxt 32).setWidth 64)
    (pinnedd0a p.wide) ⟨p.ip,access.read (x := Global.snd_nxt) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd10 p.wide) 0xd12 2
    ((dword a 7).setWidth 64) (pinnedd10 p.wide) pa.ip rfl rfl
  have ac := access.same pb.mem
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opd12 p.wide) 0xd18 2
    ((dword b 2 - memLoad b.external Global.snd_una 32).setWidth 64)
    (pinnedd12 p.wide) ⟨pb.ip,ac.read (x := Global.snd_una) (by decide)⟩ rfl rfl
  have ad := access.same pc.mem
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd18 p.wide) 0xd1f 0
    (memLoad c.external Global.snd_len 64) (pinnedd18 p.wide)
    ⟨pc.ip,ad.read (x := Global.snd_len) (by decide)⟩ rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := opd1f p.wide) 0xd22
    (pinnedd1f p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opd22 p.wide) 0xdd1 0xd28 6
    (pinnedd22 p.wide) pe.ip rfl rfl
  have seq : dword a 7 = q.nxt.toBitVec := by
    unfold dword
    rw [ga,queue.nxt]
    exact CoreTransfer.low32 _
  have used : (gpr d 2).toNat = q.flight := by
    have v : dword b 2 = q.nxt.toBitVec := by
      unfold dword
      rw [gb,seq]
      exact CoreTransfer.low32 _
    rw [gd,gc,pb.mem,v,queue.una]
    change ((q.nxt.toBitVec - q.una.toBitVec).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  have len : (gpr d 0).toNat = q.buf.length := by
    rw [gd,pc.mem,queue.len]
    change (BitVec.ofNat 64 q.buf.length).toNat = _
    unfold capacity at cap
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cmp : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 2) := sameFlags flags.flags
  rw [CoreTransfer.cond,condHolds_6,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,len,used] at pt
  refine ⟨t,by simpa only [decide_eq_true_eq] using pt,⟨?_,?_,?_⟩,?_⟩
  · unfold dword
    rw [gt,ge,gd,gc,gb]
    exact seq
  · rw [gt,ge,used]
  · rw [gt,ge,len]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  rw [gt,ge,gd,gc,gb,ga]
  simp only [setReg,hi.1,hi.2.1,hi.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
