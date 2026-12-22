import Harness.Proofs.ServiceHighPostStack
import Harness.Proofs.ServiceHighPostGuard
import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ServiceHttpReady
import Harness.Proofs.AppWalk
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ServiceSecureArena

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu ServiceElf.Ops
open Secure (globalEnd Point)
section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes} {ra : Word}

theorem setup [Separate σ] (h : At s 0x1ac8) (w : SlotsWritable s (Http.Cpu.descriptor s)) :
    ∃ t, CertWalk s t ∧ Setup s t := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start h).edit (op := op1ac8 h.wide) 0x1acb 15
    (gpr s 6) (pinned1ac8 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1acb h.wide) 0x1ace 13
    (gpr a 7) (pinned1acb h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1ace h.wide) 0x1ad5 0
    (stackBuf b) (pinned1ace h.wide) pb.ip rfl rfl
  have regs : gpr c =
      setReg (setReg (setReg (gpr s) 15 (gpr s 6)) 13 (gpr s 7)) 0 (stackBuf s) := by
    rw [gc,stackBuf,gb,ga]; rfl
  have bp : gpr c 5 = gpr s 5 := by rw [regs]; rfl
  have val : gpr c 0 = stackBuf s := by rw [regs]; rfl
  have below := w.low
  have high := w.high
  have p8 : (Http.Cpu.descriptor s + 8).toNat = (Http.Cpu.descriptor s).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have p16 : (Http.Cpu.descriptor s + 16).toNat = (Http.Cpu.descriptor s).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  have p24 : (Http.Cpu.descriptor s + 24).toNat = (Http.Cpu.descriptor s).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  have q : Binary.Change s c 0 0 := .still pc.mem
  have adr : gpr c 5 + (-0x48#64) = Http.Cpu.descriptor s := by rw [bp]; rfl
  obtain ⟨d,pd,sd⟩ := packetStore pc.toAt (op := op1ad5 h.wide) 0x1ad9 (Http.Cpu.descriptor s)
    (stackBuf s) (q.write w.base) below (pinned1ad5 h.wide)
    ⟨pc.ip,by have w0 := q.write w.base; rw [← adr] at w0; exact w0⟩ rfl
    (by rw [← adr,← val]; rfl)
  have a8 : gpr d 5 + (-0x40#64) = Http.Cpu.descriptor s + 8 := by
    rw [sd.regs,bp,Http.Cpu.descriptor,BitVec.add_assoc]; rfl
  have w8 := sd.change.write (q.write w.used)
  obtain ⟨e,pe,se⟩ := packetStore pd (op := op1ad9 h.wide) 0x1ae1 (Http.Cpu.descriptor s + 8)
    (0#64) w8 (by omega) (pinned1ad9 h.wide)
    ⟨pd.ip,by rw [← a8] at w8; exact w8⟩ rfl (by rw [← a8]; rfl)
  have a16 : gpr e 5 + (-0x38#64) = Http.Cpu.descriptor s + 16 := by
    rw [se.regs,sd.regs,bp,Http.Cpu.descriptor,BitVec.add_assoc]; rfl
  have w16 := se.change.write (sd.change.write (q.write w.cap))
  obtain ⟨f,pf,sf⟩ := packetStore pe (op := op1ae1 h.wide) 0x1ae9 (Http.Cpu.descriptor s + 16)
    (1408#64) w16 (by omega) (pinned1ae1 h.wide)
    ⟨pe.ip,by rw [← a16] at w16; exact w16⟩ rfl (by rw [← a16]; rfl)
  have a24 : gpr f 5 + (-0x30#64) = Http.Cpu.descriptor s + 24 := by
    rw [sf.regs,se.regs,sd.regs,bp,Http.Cpu.descriptor,BitVec.add_assoc]; rfl
  have w24 := sf.change.write (se.change.write (sd.change.write (q.write w.flag)))
  obtain ⟨t,pt,st⟩ := packetStore pf (op := op1ae9 h.wide) 0x1af0 (Http.Cpu.descriptor s + 24)
    (0#32) w24 (by omega) (pinned1ae9 h.wide)
    ⟨pf.ip,by rw [← a24] at w24; exact w24⟩ rfl (by rw [← a24]; rfl)
  have last := st.change
  have tail_ := (sf.change.expand (Nat.le_refl _) (show _ ≤ (Http.Cpu.descriptor s).toNat + 28 by omega)).then
    (last.expand (by omega) (by omega))
  have tail' := (se.change.expand (Nat.le_refl _) (show _ ≤ (Http.Cpu.descriptor s).toNat + 28 by omega)).then
    (tail_.expand (by omega) (Nat.le_refl _))
  have path := pc.walk.join (.cons sd.cert (.cons se.cert (.cons sf.cert (.one st.cert))))
  refine ⟨t,path,path.forget,pt,
    ((Binary.Change.still pc.mem).then (sd.change.expand (Nat.le_refl _) (by omega))).then
      (tail'.expand (by omega) (Nat.le_refl _)),
    by rw [st.regs,sf.regs,se.regs,sd.regs,regs],?_,?_,?_,readBack st.toPutBlock rfl (by decide)⟩
  · rw [loadBefore tail' _ _ (by omega) (by omega)]
    exact readBack sd.toPutBlock rfl (by decide)
  · rw [loadBefore tail_ _ _ (by omega) (by omega)]
    exact readBack se.toPutBlock rfl (by decide)
  · rw [loadBefore last _ _ (by omega) (by omega)]
    exact readBack sf.toPutBlock rfl (by decide)

variable [StackModel σ] [Separate σ]

theorem postEntry (p : PostInput s ra key body) :
    ∃ t, Opening s t ∧ BeforeHeader s t ra 0x1af0 key body ∧
      gpr t 7 = accessPtr ∧ gpr t 3 = 0 ∧
      Binary.Change s t (localBase s).toNat (stackPtr s).toNat := by
  obtain ⟨a,pa,wa⟩ := HighPost.prologue p.frame
  have high := p.high
  have dist := p.distance
  have small := (stackPtr s).isLt
  have lower : globalEnd ≤ (localBase s).toNat := by omega
  have orig := alignedOrigin pa
  have ok := p.valid
  obtain ⟨same,b,wb,pb⟩ := guardEntry pa (by rw [p.access]; exact p.keyData.read)
    (by
      rw [p.access]
      exact Nat.le_trans (by decide : (accessPtr+8).toNat + 4 + 48 ≤ globalEnd) (by omega))
  have pass := same.trans ok
  obtain ⟨r7,r6,r12,r14⟩ := pb.args pass
  have path := pb.path
  rw [ite_eq_left pass] at path
  have aligned : stackPtr b = stackBuf b := by
    rw [pb.rsp,pa.aligned,stackBuf,stackBuf,pb.rbp]
  have atB := pb.rsp.trans orig
  have d : Http.Cpu.descriptor b = localBase s + 1416 := by rw [descriptorOffset aligned,atB]
  have tail : (localBase s).toNat + 1416 = (Http.Cpu.descriptor b).toNat := by
    rw [d]; exact p.buffer.extent
  have limit := pa.distance
  have ch : Binary.Change s b (localBase s).toNat (stackPtr s).toNat :=
    (pa.delta.expand (by omega) (Nat.le_refl _)).then (.still path.mem)
  obtain ⟨t,wt,st⟩ := HighPost.setup path.toAt (by rw [d]; exact p.slots.move ch)
  have sp : stackPtr t = stackPtr b := by change gpr t 4 = _; rw [st.regs]; rfl
  have bp : gpr t 5 = gpr b 5 := by rw [st.regs]; rfl
  have atT := sp.trans atB
  have ds : Http.Cpu.descriptor t = Http.Cpu.descriptor b := by rw [Http.Cpu.descriptor,Http.Cpu.descriptor,bp]
  have patch := (Binary.Change.still path.mem).then st.change
  have change := ch.then (st.change.expand (by omega) (by omega))
  have frame : PostFrame s t ra 0x1af0 := by
    refine ⟨⟨⟨st.here.mapped,st.here.wide,st.here.ready,st.here.ip,?_,trivial⟩,?_,
      p.tls.next change⟩,atT,by rw [atT]; exact dist,?_,?_,?_,p.input.move change,p.line.move change⟩
    · rw [atT]; exact p.room.move change
    · rw [atT]; omega
    · rw [sp,aligned,stackBuf,stackBuf,bp]
    · rw [sp,pb.rsp]; exact pa.frame.2.move patch (by omega)
    · rw [atT]; exact p.buffer.room.move change
  have request : RequestAt t (stackPtr t) (Http.Cpu.descriptor t) [] := by
    apply requestInit
    · rw [atT,ds,d]; exact p.buffer.change change
    · rw [ds,sp,aligned]; exact st.init
  have scratch : Scratch t := by
    intro x lo hi
    rw [atT] at lo hi
    obtain ⟨read,write⟩ := p.decimal x lo hi
    exact ⟨change.read read,change.write write⟩
  have ac := r7.trans ((pa.args 7 (by decide)).trans p.access)
  have bodyArg := r6.trans (pa.args 6 (by decide))
  have out := r14.trans ((pa.args 1 (by decide)).trans p.output)
  have keyAtT := p.keyData.move change (Nat.le_trans (by decide : 0x1013e8520 ≤ globalEnd) lower) (by omega)
  have wireAtT := p.wire.move change lower (by omega)
  refine ⟨t,wa.join (wb.join wt),⟨frame,request,scratch,
    p.literals.move change (Nat.le_trans (by decide) lower),?_,keyAtT,?_,?_,?_⟩,
    by rw [st.regs]; exact ac,by rw [st.regs]; exact pb.zero,change⟩
  · rw [st.regs,bodyArg]; exact wireAtT
  · rw [st.regs,ac]; rfl
  · rw [st.regs]; exact out
  · have num : dword t 12 = dword a 2 := by
      rw [dword,st.regs]
      change (gpr b 12).setWidth 32 = _
      rw [r12,CoreTransfer.low32]
    rw [num,pa.args.dword 2 (by decide),p.count]

theorem callStart (p : PostInput s ra key body) :
    ∃ a u, Opening s u ∧ BeforeHeader s a ra 0x1af0 key body ∧
      Called a a u 0x1af0 0x1325 0x1af5 ∧ Point u 0x1325 17 [pcAt 0x1af5] ∧
      gpr u 7 = accessPtr ∧ Binary.Change s u (stackPtr u).toNat (stackPtr s).toNat := by
  obtain ⟨a,path,h,ptr,_,ch⟩ := HighPost.postEntry p
  have q := h.frame
  obtain ⟨u,c⟩ := startCall (savedAt q.point.toFrame) q.point.bank.room
  obtain ⟨site,_,dist,_⟩ := q.descend c (n := 17) (by decide)
  have pushed := Binary.store c.store (Nat.le_trans q.point.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at pushed
  have high := q.dist
  rw [← q.sp] at ch
  have step := CertStep.ofStep (savedAt q.point.toFrame) (op1af0 q.point.wide)
    ⟨q.point.rip,q.point.bank.room⟩ (pinned1af0 q.point.wide) (by decide)
    (by rw [c.push.rip]; decide) c.push.step
  exact ⟨a,u,path.join (.one step),h,c,site,(c.push.keep 7 (by decide)).trans ptr,
    (ch.expand (by omega) (Nat.le_refl _)).then (pushed.expand (Nat.le_refl _) (by omega))⟩

theorem enterStart (p : PostReady s ra key body) :
    ∃ u, StartEntry s u ra key body ∧ Opening s u := by
  obtain ⟨a,u,w,q,c,point,arg,ch⟩ := HighPost.callStart p.input
  have large := point.high
  have dist := q.frame.dist
  obtain ⟨_,_,offset,_⟩ := q.frame.descend c (n := 17) (by decide)
  have small := (stackPtr s).isLt
  have addr : (stackPtr u - 72).toNat = (stackPtr u).toNat - 72 :=
    BitVec.toNat_sub_of_le (by change 72 ≤ (stackPtr u).toNat; omega)
  refine ⟨u,⟨w.forget,⟨a,q,c⟩,point,arg,p.start.move ch point.top,
    ⟨Nat.le_trans (by decide : endText ≤ globalEnd) (by omega),by omega,?_⟩,ch⟩,w⟩
  intro k lt
  have pos : (bump (stackPtr u - 72) k).toNat = (stackPtr u - 72).toNat + k := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  exact ch.write (p.stack _ 1 (by decide) (by omega) (by omega)).2

end

open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture (mac)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s u : Slot.CPU} {key body : Bytes} {z : Socket}

theorem startArgs (h : StartEntry s u (pcAt 0x4aed) key body)
    (high : globalEnd + 2304 ≤ (stackPtr s).toNat)
    (rest : AppWalk.Resting r k z s) (valid : (Main.bootKey r k).isSome = true) :
    globalEnd + 408 ≤ (stackPtr u).toNat ∧ SameTransport s u ∧ Secure.Scrubbed u.external ∧
      Resident u.external Secure.accessAddr (mac (AppWalk.config r k).nicMac) := by
  obtain ⟨a,q,c⟩ := h.frame
  obtain ⟨_,_,step,_⟩ := q.frame.descend c (n := 17) (by decide)
  have size := q.frame.dist
  have low := h.point.top
  have flags := Secure.flags_stack h.change low
  refine ⟨by omega,SameTransport.above h.change (Nat.le_trans (by decide) low),
    ⟨(flags _ (.inl rfl)).trans rest.cleared.1,
      (flags _ (.inr (.inl rfl))).trans rest.cleared.2.1,
      (flags _ (.inr (.inr rfl))).trans rest.cleared.2.2.1,
      Secure.arenaStack h.change low rest.cleared.2.2.2⟩,?_⟩
  apply h.change.resident (rest.address valid)
  · change Secure.accessAddr.toNat + 6 ≤ _
    exact Nat.le_trans (by decide) low
  exact Nat.le_of_lt (stackPtr u).isLt

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
