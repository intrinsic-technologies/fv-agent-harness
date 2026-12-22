import Harness.Proofs.ProcessTransportBufferGuestGuard
import Harness.Proofs.ProcessTransportBufferGuestCopy
import Harness.Proofs.ProcessTransportCertStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

variable [DataModel σ] [StackModel σ] [Separate σ]

structure Inside (s t : X86.State σ) (ra : Word) (i : Nat) : Prop where
  frame : Saved t i 0 [gpr s 5,ra]
  walk : CertWalk s t
  safe : srcEnd + 8 ≤ (stackPtr s).toNat → ProtectedWalk s t
  saved : Keep s t [0,1,4,5,8,9,10]
  dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  plus : stackPtr t + 8 = stackPtr s

theorem enter (h : Saved s 0x190 1 [ra]) (a : Args s d base used cap xs) :
    ∃ t, Inside s t ra 0x1cb ∧ gpr t 0 = used+base ∧ gpr t 1 = 0 ∧
      Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat := by
  obtain ⟨b,pb,vb,kb⟩ := guard (savedAt h) a
  have sp : stackPtr b = stackPtr s := kb 4 (by decide)
  have qb : Saved b 0x1c2 1 [ra] := ⟨pb.mapped,h.wide,pb.ready,pb.ip,h.bank.same sp pb.mem⟩
  obtain ⟨c,push⟩ := ((savedAt qb).site (pinned1c2 h.wide)).pushReg qb.bank.room 0x1c3 5 1
    (op1c2 h.wide).step (op1c2 h.wide).writes rfl rfl rfl
  have pushCert := CertStep.ofStep (savedAt qb) (op1c2 h.wide)
    ⟨qb.rip,qb.bank.room⟩ (pinned1c2 h.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨qc,dc⟩ := pushFrameStep qb push.step push.ready push.rip push.keep push.sp push.slot push.mem
  have store := Binary.store push.mem (Nat.le_trans qb.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at store
  have ch : Binary.Change b c (stackPtr c).toNat (stackPtr b).toNat :=
    store.expand (Nat.le_refl _) (Nat.le_of_eq (show (stackPtr c).toNat + 8 = _ from dc.rsp))
  have dist : (stackPtr c).toNat + 8 = (stackPtr s).toNat := by rw [← sp]; exact dc.rsp
  rw [kb 5 (by decide)] at qc
  rw [sp,show (stackPtr c).toNat = (stackPtr s).toNat-8 by omega] at ch
  have ac := (Binary.Change.still pb.mem).then ch
  obtain ⟨e,pe,ge⟩ := (ProtectedPath.start (savedAt qc)).edit (op := op1c3 h.wide) 0x1c6 5
    (gpr c 4) (pinned1c3 h.wide) qc.rip rfl rfl
  have ptr : gpr e 7 + 0 = d := by
    rw [ge,show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x]
    exact (dc.saved 7 (by decide)).trans ((kb 7 (by decide)).trans a.ptr)
  have ae := ac.then (Binary.Change.still pe.mem)
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op1c6 h.wide) 0x1c9 0
    (gpr e 0 + memLoad e.external (gpr e 7 + 0) 64) (pinned1c6 h.wide)
    ⟨pe.ip,by change DataReadable e (gpr e 7 + 0) 8; rw [ptr]; exact ae.read a.loadBase⟩ rfl rfl
  rw [ptr,ae.above a.toSpace.ranges.2.2.2.2 a.loadBase,a.data] at gf
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op1c9 h.wide) 0x1cb 1
    ((dword f 1 ^^^ dword f 1).setWidth 64) (pinned1c9 h.wide) pf.ip rfl rfl
  rw [BitVec.xor_self] at gt
  have same : stackPtr t = stackPtr c := by change gpr t 4 = _; rw [gt,gf,ge]; rfl
  refine ⟨t,⟨⟨pt.mapped,h.wide,pt.ready,pt.ip,qc.bank.same same pt.mem⟩,
    pb.walk.join ((CertWalk.one pushCert).join pt.walk),?_,?_,by rw [same,dist],by rw [same,dc.one,sp]⟩,
    ?_,by rw [gt]; rfl,ac.then (.still pt.mem)⟩
  · intro high
    exact pb.safe.join ((arrive pushCert (ProtectedWrite.stack ch (by omega)) push.rip).join pt.safe)
  · intro j hj
    have free : ∀ r, r ∉ ([0,1,4,5,8,9,10] : List Reg) →
        r ≠ 1 ∧ r ≠ 0 ∧ r ≠ 5 ∧ r ∉ ([4] : List Reg) ∧ r ∉ ([0,1,8,9,10] : List Reg) := by decide
    obtain ⟨n1,n0,n5,plain,out⟩ := free j hj
    rw [gt,gf,ge]
    simp only [setReg,n1,n0,n5,ite_false]
    exact (dc.saved j plain).trans (kb j out)
  · rw [gt,gf,ge]
    change gpr c 0 + base = _
    rw [dc.saved 0 (by decide),vb]

theorem body (h : Saved s 0x190 1 [ra]) (a : Args s d base used cap xs) :
    ∃ b t, Inside s t ra 0x1db ∧ Binary.Change s b ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
      Binary.Change b t (used+base).toNat ((used+base).toNat+xs.length) ∧
      Resident t.external (used+base) xs := by
  obtain ⟨b,pb,dst,z,ch⟩ := enter h a
  have src := pb.saved 6 (by decide)
  have len := pb.saved 2 (by decide)
  have low := a.toSpace.ranges.2.2.1
  have dist := pb.dist
  obtain ⟨t,w,protect,pt,kt,ct,bytes⟩ := copy pb.frame z
    (by rw [src]; exact a.toInput.move ch)
    (by rw [dst]; exact a.room.move ch)
    (by rw [len,a.count]) a.positive
    (by rw [dst]; change (stackPtr b).toNat + 16 ≤ _; omega)
    (by rw [src,dst]; exact a.ahead)
  rw [dst] at ct bytes
  have sp : stackPtr t = stackPtr b := kt 4 (by decide)
  refine ⟨b,t,⟨pt,pb.walk.join w,?_,?_,by rw [sp,dist],by rw [sp,pb.plus]⟩,ch,ct,bytes⟩
  · intro high
    exact (pb.safe high).join (protect (by rw [dst]; omega))
  intro j hj
  exact (kt j ((show ∀ r, r ∉ ([0,1,4,5,8,9,10] : List Reg) →
    r ∉ ([1,8] : List Reg) by decide) j hj)).trans (pb.saved j hj)

theorem buf_put (h : Saved s 0x190 1 [ra]) (target : ra.toNat < memoryLimit σ)
    (a : Args s d base used cap xs) (safe : SafeReturn ra) :
    ∃ t, Appended s t ra d base used xs ∧ CertWalk s t ∧
      (srcEnd + 8 ≤ (stackPtr s).toNat → Ordinary ra → ProtectedWalk s t) := by
  obtain ⟨b,c,pc,ch,ct,bytes⟩ := body h a
  obtain ⟨_,off,low,high,below⟩ := a.toSpace.ranges
  have ptr : gpr c 7 = d := (pc.saved 7 (by decide)).trans a.ptr
  have len : memLoad c.external (d+8) 64 = used := by
    rw [ct.above high (ch.read a.loadUsed),ch.above (by omega) a.loadUsed,a.len]
  obtain ⟨e,pe,ge⟩ := (ProtectedPath.start (savedAt pc.frame)).edit (op := op1db h.wide) 0x1df 0
    (memLoad c.external (gpr c 7 + 8) 64) (pinned1db h.wide)
    ⟨pc.frame.rip,by change DataReadable c (gpr c 7 + 8) 8
                     rw [ptr]; exact ct.read (ch.read a.loadUsed)⟩ rfl rfl
  rw [ptr,len] at ge
  have se : stackPtr e = stackPtr c := by change gpr e 4 = _; rw [ge]; rfl
  have qe : Saved e 0x1df 0 [gpr s 5,ra] :=
    ⟨pe.mapped,h.wide,pe.ready,pe.ip,pc.frame.bank.same se pe.mem⟩
  obtain ⟨f,qf,pop⟩ := restore qe 0x1e0 5 1 (pinned1df h.wide)
    (op1df h.wide).step (op1df h.wide).writes rfl
  have popCert := CertStep.ofStep (savedAt qe) (op1df h.wide)
    ⟨qe.rip,qe.bank.used.1⟩ (pinned1df h.wide) (by decide) (by rw [qf.rip]; decide) pop.step
  have sf : stackPtr f = stackPtr s := by rw [pop.rsp,se]; exact pc.plus
  obtain ⟨g,pg,gg⟩ := (ProtectedPath.start (savedAt qf)).edit (op := op1e0 h.wide) 0x1e3 0
    (gpr f 0 + gpr f 2) (pinned1e0 h.wide) qf.rip rfl rfl
  have sg : stackPtr g = stackPtr f := by change gpr g 4 = _; rw [gg]; rfl
  have addr : gpr g 7 = d := by
    rw [gg]; exact (pop.keep 7 (by decide)).trans (by rw [ge]; exact ptr)
  have total : gpr g 0 = used + BitVec.ofNat 64 xs.length := by
    rw [gg,pop.keep 0 (by decide),pop.keep 2 (by decide),ge,← a.count,BitVec.ofNat_toNat]
    change used + gpr c 2 = _
    rw [pc.saved 2 (by decide),BitVec.setWidth_eq]
  have mg : g.external = c.external := pg.mem.trans (pop.mem.trans pe.mem)
  have write := (ct.write (ch.write a.writable)).of_external_eq mg
  have floor' : 0x100300000 ≤ (stackPtr s).toNat := h.bank.free.low
  obtain ⟨k,pk,wk⟩ := packetStore pg.toAt (op := op1e3 h.wide) 0x1e7 (d+8)
    (used + BitVec.ofNat 64 xs.length) write (by change 0x100026d6b ≤ _; omega)
    (pinned1e3 h.wide) ⟨pg.ip,by rw [← addr] at write; exact write⟩ rfl
    (by rw [← addr,← total]; rfl)
  have sk : stackPtr k = stackPtr g := congrFun wk.regs 4
  have qk : Saved k 0x1e7 0 [ra] := by
    refine ⟨pk.mapped,h.wide,pk.ready,pk.ip,?_,?_⟩
    · rw [sk,sg,sf]; exact h.bank.free.low
    · rw [sk,sg]
      exact Mover.upperBelow wk.change (Upper.move qf.bank.used (.still (lo := 0) pg.mem)
        (Nat.zero_le _)) (by rw [sf]; change (stackPtr s).toNat + 8 ≤ _; omega)
  obtain ⟨t,last⟩ := done qk target (pinned1e7 h.wide)
  have lastCert := CertStep.ofStep (savedAt qk) (op1e7 h.wide)
    ⟨⟨qk.rip,qk.bank.used.1⟩,by rw [qk.bank.top]; exact target⟩ (pinned1e7 h.wide)
    (by decide) (by rw [last.rip,qk.bank.top]; exact safe.edge _) last.step
  have delta : Binary.Change c t (d+8).toNat ((d+8).toNat + 8) :=
    ((Binary.Change.still mg).then wk.change).then (.still last.mem)
  have walk := pc.walk.join (pe.walk.join (.cons popCert
    (pg.walk.join (.cons wk.cert (.one lastCert)))))
  have protectedCall : srcEnd + 8 ≤ (stackPtr s).toNat → Ordinary ra → ProtectedWalk s t := by
    intro upper ordinary
    have popWalk := readOnly popCert pop.mem qf.rip
    have update := arrive wk.cert (ProtectedWrite.stack wk.change (by omega)) pk.ip
    have ret := readOnly lastCert last.mem (last.rip.trans qk.bank.top) ordinary
    exact (pc.safe upper).join (pe.safe.join (popWalk.join (pg.safe.join (update.join ret))))
  refine ⟨t,?_,walk,protectedCall⟩
  refine ⟨walk.forget,
    last.ready,last.rip.trans qk.bank.top,by rw [last.rsp,sk,sg,sf],?_,
    ⟨b,c,ch,ct,delta⟩,delta.resident bytes high (Nat.le_of_lt (d+8).isLt),
    by rw [last.mem]; exact readBack wk.toPutBlock rfl (by decide)⟩
  intro j hj
  have nz : j ≠ 0 := (show ∀ r ∈ preserved, r ≠ 0 by decide) j hj
  rw [last.keep j (by simpa using untouchedSP hj),wk.regs,gg,setReg,ite_eq_right nz]
  by_cases bp : j = 5
  · subst j; exact pop.set
  have free : ∀ r ∈ preserved, r ≠ 5 → r ∉ ([4,5] : List Reg) ∧
      r ∉ ([0,1,4,5,8,9,10] : List Reg) := by decide
  obtain ⟨out,kept⟩ := free j hj bp
  rw [pop.keep j out,ge,setReg,ite_eq_right nz,pc.saved j kept]

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
