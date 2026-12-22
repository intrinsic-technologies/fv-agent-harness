import Harness.Proofs.ProcessTransportPushTimer
import Harness.Proofs.ProcessTransportPushFlight
import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue} {mss wnd : UInt16}

theorem pushAdvance [Separate σ] (p : At s 0xda8) (g : GlobalAccess s)
    (queue : QueueAt s q) (cap : q.buf.length ≤ capacity) (regs : PushCursors s q)
    (count : (gpr s 14).toNat = q.count mss wnd) :
    let q' := q.advance mss wnd
    ∃ t, At t 0xdb2 ∧ CertWalk s t ∧ Keep s t [14] ∧
      Binary.Change s t Global.snd_nxt.toNat (Global.snd_nxt.toNat+4) ∧
      QueueAt t q' ∧ dword t 14 = q'.nxt.toBitVec ∧ dword t 0 = q'.una.toBitVec := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opda8 p.wide) 0xdab 14
    ((dword s 14 + dword s 1).setWidth 64) (pinnedda8 p.wide) p.ip rfl rfl
  have w := (g.same pa.mem).write (x := Global.snd_nxt) (n := 4) (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := opdab p.wide) pa.toAt 0xdb2 Global.snd_nxt
    (dword a 14) w (by decide) (pinneddab p.wide) ⟨pa.ip,w⟩ rfl rfl
  have val : dword a 14 = memLoad s.external Global.snd_nxt 32 + BitVec.ofNat 32 (q.count mss wnd) := by
    have cnt : dword s 14 = BitVec.ofNat 32 (q.count mss wnd) := by
      rw [← count,BitVec.ofNat_toNat]; rfl
    have add : dword a 14 = dword s 14 + dword s 1 := by
      unfold dword
      rw [ga]
      exact CoreTransfer.low32 _
    rw [add,regs.nxt,queue.nxt,cnt,BitVec.add_comm]
  have delta := (Binary.Change.still pa.mem).then st.change
  have eq := readBack st.toPutBlock (by decide) (by decide)
  have qa := queue.advance cap delta mss wnd (eq.trans val)
  refine ⟨t,pt,pa.walk.join (.one st.cert),?_,delta,qa,?_,?_⟩
  · intro i free
    simp only [List.mem_singleton] at free
    simp only [st.regs,ga,setReg,free,ite_false]
  · unfold dword
    rw [st.regs]
    exact eq.symm.trans qa.nxt
  · unfold dword; rw [st.regs,ga]; exact regs.una

theorem pushAgain [StackModel σ] (p : At s 0xdb2) (g : GlobalAccess s)
    (queue : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (next : dword s 14 = q.nxt.toBitVec) (base : dword s 0 = q.una.toBitVec) :
    ∃ t, CertPath s t (if q.flight < q.buf.length then 0xd35 else 0xdd1) ∧
      FlightAt t q ∧ Keep s t [0,2,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opdb2 p.wide) 0xdb5 2
    ((dword s 14).setWidth 64) (pinneddb2 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdb5 p.wide) 0xdb7 2
    ((dword a 2 - dword a 0).setWidth 64) (pinneddb5 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opdb7 p.wide) 0xdbe 0
    (memLoad b.external Global.snd_len 64)
    (pinneddb7 p.wide) ⟨pb.ip,(g.same pb.mem).read (x := Global.snd_len) (by decide)⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opdbe p.wide) 0xdc1 7
    ((dword c 14).setWidth 64) (pinneddbe p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opdc1 p.wide) 0xdc4
    (pinneddc1 p.wide) pd.ip rfl rfl
  obtain ⟨x,px,gx⟩ := pe.branch (op := opdc4 p.wide) 0xd35 0xdca 7
    (pinneddc4 p.wide) pe.ip rfl rfl
  have seq : dword d 7 = q.nxt.toBitVec := by
    have h : dword c 14 = q.nxt.toBitVec := by unfold dword; rw [gc,gb,ga]; exact next
    unfold dword; rw [gd,h]; exact CoreTransfer.low32 _
  have used : (gpr d 2).toNat = q.flight := by
    have va : dword a 2 = q.nxt.toBitVec := by
      unfold dword; rw [ga,next]; exact CoreTransfer.low32 _
    have vb : dword a 0 = q.una.toBitVec := by unfold dword; rw [ga]; exact base
    rw [gd,gc,gb,va,vb]
    change ((q.nxt.toBitVec - q.una.toBitVec).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  have len : (gpr d 0).toNat = q.buf.length := by
    rw [gd,gc,pb.mem,queue.len]
    change (BitVec.ofNat 64 q.buf.length).toNat = _
    unfold capacity at cap
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cmp : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 2) := sameFlags ee.flags
  rw [CoreTransfer.cond,condHolds_7,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,len,used] at px
  have endPath : ∃ t, CertPath s t (if q.flight < q.buf.length then 0xd35 else 0xdd1) ∧
      gpr t = gpr d := by
    by_cases more : q.flight < q.buf.length
    · rw [ite_eq_left more]
      rw [decide_eq_false (Nat.not_le_of_gt more)] at px
      exact ⟨x,px,gx.trans ge⟩
    rw [ite_eq_right more]
    rw [decide_eq_true (Nat.le_of_not_lt more)] at px
    obtain ⟨t,pt,gt,_⟩ := px.plain (op := opdca p.wide) 0xdd1
      (pinneddca p.wide) px.ip rfl rfl
    exact ⟨t,pt,gt.trans (gx.trans ge)⟩
  obtain ⟨t,pt,gt⟩ := endPath
  refine ⟨t,pt,⟨by unfold dword; rw [gt]; exact seq,by rw [gt,used],by rw [gt,len]⟩,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
