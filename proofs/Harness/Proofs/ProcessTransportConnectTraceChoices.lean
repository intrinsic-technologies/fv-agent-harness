import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceTests
import Harness.Proofs.ProcessTransportConnectTraceEntry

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
open JobChannel.Network.TCP

variable {s : Slot.CPU} {n : Nat} {vs : List Word} {cfg : FilterConfig} {z sock : Socket}

theorem protectedDrainDecision (p : Fr s 0xbc9 n vs) (a : GlobalAccess s)
    (atS : SocketAt s sock) (online : sock.phase = .online) :
    let next := if sock.q.una.toBitVec == sock.q.nxt.toBitVec then 0xbea else 0xbd7
    ∃ t, ProtectedPath s t next ∧ Fr t next n vs ∧ Keep s t [0] := by
  obtain ⟨t,pt,gt⟩ := protectedCloseDrained ⟨p.mapped,p.ready,p.wide,p.rip⟩
    (a.read (by decide)) (a.read (by decide))
  have q := atS.queue online
  have x : memLoad s.external 0x10002f2c0 32 = sock.q.una.toBitVec := q.una
  have y : memLoad s.external 0x10002f2bc 32 = sock.q.nxt.toBitVec := q.nxt
  rw [x,y] at pt
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt]; rfl
  refine ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same sp pt.mem⟩,?_⟩
  intro r free
  rw [gt,setReg,ite_eq_right (by simpa only [List.mem_singleton] using free)]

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

theorem protectedFinishDecision (p : Fr s 0xbea n vs) (a : GlobalAccess s)
    (atS : SocketAt s sock) (online : sock.phase = .online) (ok : Reach cfg sock) :
    ∃ t, gpr t = gpr s ∧
      ((CanFinish s sock ∧ ProtectedPath s t 0xbfd ∧ Fr t 0xbfd n vs) ∨
       (¬ CanFinish s sock ∧ ProtectedPath s t 0xc11 ∧ Fr t 0xc11 n vs)) := by
  obtain ⟨b,pb,gb⟩ := protectedCloseDead ⟨p.mapped,p.ready,p.wide,p.rip⟩ (a.read (by decide))
  have frame {u : Slot.CPU} {k : Nat} (path : ProtectedPath s u k) (regs : gpr u = gpr s) :
      Fr u k n vs :=
    ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same (congrFun regs 4) path.mem⟩
  by_cases dead : memLoad s.external 0x10002f2c4 32 = 4
  · rw [dead] at pb
    have path : ProtectedPath s b 0xc11 := pb
    exact ⟨b,gb,.inr ⟨fun h => h.1 dead,path,frame path gb⟩⟩
  rw [beq_eq_false_iff_ne.mpr dead] at pb
  have path : ProtectedPath s b 0xbf3 := pb
  obtain ⟨t,pt,gt⟩ := protectedCloseBuffer path.toAt ((a.same path.mem).read (by decide))
  rw [path.mem] at pt
  have z := emptyTest ok atS online
  by_cases empty : sock.q.buf = []
  · rw [z.mpr empty] at pt
    have full : ProtectedPath s t 0xbfd := path.join pt
    exact ⟨t,gt.trans gb,.inl ⟨⟨dead,empty⟩,full,frame full (gt.trans gb)⟩⟩
  · have ne := mt z.mp empty
    have h : (memLoad s.external 0x10002f2a0 64 == 0) = false := by
      exact beq_eq_false_iff_ne.mpr ne
    rw [h] at pt
    have full : ProtectedPath s t 0xc11 := path.join pt
    exact ⟨t,gt.trans gb,.inr ⟨fun h => empty h.2,full,frame full (gt.trans gb)⟩⟩

theorem openingCheck (h : ConnectWait s cfg z) (p : Fr s 0x361 n vs) :
    ∃ t, ProtectedPath s t 0x36c ∧ Fr t 0x36c n vs ∧ ConnectWait t cfg z ∧
      gpr t 15 = gpr s 15 ∧ gpr t 14 = gpr s 14 ∧ stackPtr t = stackPtr s ∧ Keep s t [1] := by
  obtain ⟨t,pt,gt,_⟩ := protectedConnectCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (h.access.read (by decide))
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

theorem openingTimer (h : ConnectWait s cfg z) (p : Fr s 0x357 n vs) :
    ∃ t, ProtectedPath s t 0x36c ∧ Fr t 0x36c n vs ∧ ConnectWait t cfg z ∧
      gpr t 15 = gpr s 3 * 1000000 + gpr s 0 ∧ gpr t 14 = gpr s 14 ∧
      stackPtr t = stackPtr s ∧ Keep s t [1,15] := by
  obtain ⟨u,pu,gu⟩ := protectedConnectTimer ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  have reg : gpr u 14 = gpr s 14 := by rw [gu]; rfl
  obtain ⟨t,pt,q,r,deadline,retry,st,k⟩ := openingCheck (h.same pu.mem reg)
    ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩
  refine ⟨t,pu.join pt,q,r,by rw [deadline,gu]; rfl,retry.trans reg,st.trans sp,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.1),gu,setReg,ite_eq_right free.2]

theorem openingNext (h : ConnectWait s cfg z) (p : Fr s 0x371 n vs) :
    ∃ t, ConnectWait t cfg z ∧ gpr t 15 = gpr s 15 ∧ gpr t 14 = gpr s 14 ∧
      stackPtr t = stackPtr s ∧ Keep s t [3] ∧
      (((gpr s 15).toNat ≤ (gpr s 0).toNat ∧ ProtectedPath s t 0x3cc ∧ Fr t 0x3cc n vs) ∨
      ((gpr s 0).toNat < (gpr s 15).toNat ∧ gpr t 3 = gpr s 0 ∧
       (((gpr s 14).toNat ≤ (gpr s 0).toNat ∧ ProtectedPath s t 0x37e ∧ Fr t 0x37e n vs) ∨
        (z.phase = .sentSyn ∧ (gpr s 0).toNat < (gpr s 14).toNat ∧
         ProtectedPath s t 0x3ac ∧ Fr t 0x3ac n vs)))) := by
  obtain ⟨u,pu,gu⟩ := protectedSynDeadline ⟨p.mapped,p.ready,p.wide,p.rip⟩
  by_cases before : (gpr s 0).toNat < (gpr s 15).toNat
  · rw [decide_eq_true before] at pu
    obtain ⟨t,pt,gt⟩ := protectedSynDispatch pu.toAt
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

theorem closingStart
    (h : CloseWait s cfg z) (p : Fr s 0xba6 (n+3) vs)
    (live : memLoad s.external Global.state 32 ≠ 4)
    (high : Launch.Machine.srcEnd + 24 ≤ (stackPtr s).toNat) :
    ∃ t pad, ProtectedWalk s t ∧ CloseWait t cfg z ∧
      Fr t 0xbba n (pad :: gpr s 3 :: gpr s 5 :: vs) ∧
      (stackPtr t).toNat + 24 = (stackPtr s).toNat ∧
      Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat ∧ Keep s t [0,4,5] := by
  have status := h.socket.state
  rw [h.phase] at status
  have flag : memLoad s.external 0x10002f2c4 32 &&& 0xfffffffe = 2 := by
    change memLoad s.external 0x10002f2c4 32 = 2 ∨
      memLoad s.external 0x10002f2c4 32 = 3 ∨ memLoad s.external 0x10002f2c4 32 = 4 at status
    rcases status with st|st|st
    · rw [st]; decide
    · rw [st]; decide
    · exact absurd st live
  obtain ⟨u,pu,gu⟩ := protectedCloseCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (h.access.read (by decide))
  rw [flag] at pu
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  obtain ⟨t,q,walk⟩ := closeSavesProtected (n := n) (vs := vs)
    (s := u) ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩ (by rw [sp]; exact high)
  have frame := q.frame
  rw [show gpr u 3 = gpr s 3 by rw [gu]; rfl,show gpr u 5 = gpr s 5 by rw [gu]; rfl] at frame
  have d := q.delta
  rw [sp] at d
  have delta := (Binary.Change.still pu.mem).then d
  refine ⟨t,gpr u 0,pu.safe.join walk,h.stack delta frame.bank.free.low,frame,
    q.sp.trans (congrArg BitVec.toNat sp),delta,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [q.keep j (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using free.2),
    gu,setReg,ite_eq_right free.1]

theorem closingTimer (h : CloseWait s cfg z) (p : Fr s 0xbbf n vs) :
    let next := if z.q.una.toBitVec == z.q.nxt.toBitVec then 0xbea else 0xbd7
    ∃ t, ProtectedPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧
      gpr t 3 = gpr s 0 + 2000000000 ∧ Keep s t [0,3] := by
  obtain ⟨u,pu,gu⟩ := protectedCloseTimer ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu]; rfl
  have wait := h.same pu.mem
  have f : Fr u 0xbc9 n vs := ⟨pu.mapped,p.wide,pu.ready,pu.ip,p.bank.same sp pu.mem⟩
  obtain ⟨t,pt,q,k⟩ := protectedDrainDecision f wait.access wait.socket wait.phase
  refine ⟨t,pu.join pt,q,wait.same pt.mem,by rw [k 3 (by decide),gu]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa only [List.mem_singleton] using free.1),gu,setReg,ite_eq_right free.2]

theorem closingDeadline (h : CloseWait s cfg z) (p : Fr s 0xbdc n vs) :
    let next := if (gpr s 0).toNat < (gpr s 3).toNat then 0xbe1 else 0xbea
    ∃ t, ProtectedPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧ gpr t = gpr s := by
  obtain ⟨t,pt,gt⟩ := protectedCloseDeadline ⟨p.mapped,p.ready,p.wide,p.rip⟩
  by_cases low : (gpr s 0).toNat < (gpr s 3).toNat
  · rw [decide_eq_true low] at pt
    simp only [low,ite_true]
    exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,h.same pt.mem,gt⟩
  · rw [decide_eq_false low] at pt
    simp only [low,ite_false]
    exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,h.same pt.mem,gt⟩

theorem closingAfter (h : CloseWait s cfg z) (p : Fr s 0xbe6 n vs) :
    let next := if dword s 0 == 0 then 0xbc9 else 0xbea
    ∃ t, ProtectedPath s t next ∧ Fr t next n vs ∧ CloseWait t cfg z ∧ gpr t = gpr s := by
  obtain ⟨t,pt,gt⟩ := protectedCloseRepeat ⟨p.mapped,p.ready,p.wide,p.rip⟩
  exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,
    h.same pt.mem,gt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
