import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ} {x : Word} {ra : Word}

structure ConfigAccess (s : X86.State σ) (x : Word) : Prop where
  r0 : DataReadable s x 8
  r8 : DataReadable s (x+8) 8
  r16 : DataReadable s (x+16) 8
  w0 : DataWritable s 0x10002f280 8
  w8 : DataWritable s 0x10002f288 8
  w16 : DataWritable s 0x10002f290 8

omit [Separate σ] in
theorem ConfigAccess.move {lo hi : Nat} (a : ConfigAccess s x) (d : Binary.Change s t lo hi) :
    ConfigAccess t x :=
  ⟨d.read a.r0,d.read a.r8,d.read a.r16,d.write a.w0,d.write a.w8,d.write a.w16⟩

structure ConfigCopied (s t : X86.State σ) (x : Word) : Prop where
  first : memLoad t.external 0x10002f280 64 = memLoad s.external x 64
  second : memLoad t.external 0x10002f288 64 = memLoad s.external (x+8) 64
  third : memLoad t.external 0x10002f290 64 = memLoad s.external (x+16) 64

theorem setupBody (p : At s 0x281) (a : ConfigAccess s (gpr s 7))
    (above : 0x10002f298 ≤ (gpr s 7).toNat) :
    ∃ t, CertWalk s t ∧ At t 0x2a1 ∧ Binary.Change s t 0x10002f280 0x10002f298 ∧
      Keep s t [0,1] ∧ ConfigCopied s t (gpr s 7) := by
  obtain ⟨b,pb,gb⟩ := (CertPath.start p).edit (op := op281 p.wide) 0x285 0
    (memLoad s.external (gpr s 7 + 16) 64) (pinned281 p.wide) ⟨p.ip,a.r16⟩ rfl rfl
  have w16 := a.w16.of_external_eq pb.mem
  obtain ⟨c,pc,sc⟩ := packetStore pb.toAt (op := op285 p.wide) 0x28c 0x10002f290 (gpr b 0)
    w16 (by decide) (pinned285 p.wide) ⟨pb.ip,w16⟩ rfl rfl
  have early : Binary.Change s c 0x10002f290 0x10002f298 :=
    (Binary.Change.still pb.mem).then sc.change
  have ptr : gpr c 7 = gpr s 7 := by rw [sc.regs,gb]; rfl
  obtain ⟨d,pd,gd⟩ := (CertPath.start pc).edit (op := op28c p.wide) 0x28f 0
    (memLoad c.external (gpr c 7 + 0#64) 64) (pinned28c p.wide)
    ⟨pc.ip,by
      change DataReadable c (gpr c 7 + 0#64) 8
      rw [BitVec.add_zero,ptr]; exact early.read a.r0⟩ rfl rfl
  have dp : gpr d 7 = gpr s 7 := by rw [gd]; exact ptr
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op28f p.wide) 0x293 1
    (memLoad d.external (gpr d 7 + 8) 64) (pinned28f p.wide)
    ⟨pd.ip,by
      change DataReadable d (gpr d 7 + 8) 8
      rw [dp]; exact (early.read a.r8).of_external_eq pd.mem⟩ rfl rfl
  have w8 := (early.write a.w8).of_external_eq pe.mem
  obtain ⟨f,pf,sf⟩ := packetStore pe.toAt (op := op293 p.wide) 0x29a 0x10002f288 (gpr e 1)
    w8 (by decide) (pinned293 p.wide) ⟨pe.ip,w8⟩ rfl rfl
  have w0 := sf.change.write ((early.write a.w0).of_external_eq pe.mem)
  obtain ⟨t,pt,st⟩ := packetStore pf (op := op29a p.wide) 0x2a1 0x10002f280 (gpr f 0)
    w0 (by decide) (pinned29a p.wide) ⟨pf.ip,w0⟩ rfl rfl
  have late : Binary.Change c t 0x10002f280 0x10002f290 :=
    (Binary.Change.still pe.mem).then
      ((sf.change.expand (by decide) (by decide)).then (st.change.expand (by decide) (by decide)))
  have space := a.r0.low
  have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have add8 : (gpr s 7 + 8).toNat = (gpr s 7).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  refine ⟨t,pb.walk.join ((CertWalk.one sc.cert).join (pe.walk.join
    ((CertWalk.one sf.cert).join (CertWalk.one st.cert)))),pt,
    (early.expand (by decide) (by decide)).then (late.expand (by decide) (by decide)),
    ?_,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.regs,sf.regs,ge,gd,sc.regs,gb]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [readBack st.toPutBlock rfl (by decide),sf.regs,ge,gd,BitVec.add_zero,ptr]
    exact early.above above a.r0
  · rw [loadAbove st.change _ _ (by decide) (by decide),readBack sf.toPutBlock rfl (by decide),ge,dp,pd.mem]
    exact early.above (by omega) a.r8
  · rw [loadAbove late _ _ (by decide) (by decide),readBack sc.toPutBlock rfl (by decide),gb]
    rfl

variable [StackModel σ]

structure SetupResult (s t : X86.State σ) : Prop where
  path : Walk s t
  cert : stackTop s = pcAt 0x155e → CertWalk s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  keep : Keep s t [0,1,4]
  copied : ConfigCopied s t (gpr s 7)
  writes : ∃ u, Binary.Change s u ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
    Binary.Change u t 0x10002f280 0x10002f298

theorem netSetup (p : Fr s 0x27d 1 [ra]) (limit : ra.toNat < memoryLimit σ)
    (a : ConfigAccess s (gpr s 7)) (above : (stackPtr s).toNat ≤ (gpr s 7).toNat) :
    ∃ t, SetupResult s t := by
  have entry : At s 0x27d := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,eb⟩ := (entry.site (pinned27d p.wide)).pushReg p.bank.room 0x27e 5 1
    (op27d p.wide).step (op27d p.wide).writes rfl rfl rfl
  obtain ⟨qb,db,cb⟩ := Clock.pushedFrame p eb
  have hb : At b 0x27e := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,pc,gc⟩ := (CertPath.start hb).edit (op := op27e p.wide) 0x281 5 (gpr b 4)
    (pinned27e p.wide) hb.ip rfl rfl
  have sc : stackPtr c = stackPtr b := by change gpr c 4 = _; rw [gc]; rfl
  have ptr : gpr c 7 = gpr s 7 := by rw [gc]; exact eb.keep 7 (by decide)
  have cc := cb.then (.still pc.mem)
  have low : 0x10002f298 ≤ (stackPtr s).toNat :=
    Nat.le_trans (by decide : 0x10002f298 ≤ floor) p.bank.free.low
  obtain ⟨d,wd,pd,cd,kd,copied⟩ := setupBody pc.toAt (by rw [ptr]; exact a.move cc)
    (by rw [ptr]; exact Nat.le_trans low above)
  have sd : stackPtr d = stackPtr b := (kd 4 (by decide)).trans sc
  have bank := qb.bank.next sd ((Binary.Change.still pc.mem).then cd)
    (Nat.le_trans (by decide : 0x10002f298 ≤ floor) qb.bank.free.low)
  have qd : Fr d 0x2a1 0 [gpr s 5,ra] := ⟨pd.mapped,p.wide,pd.ready,pd.ip,bank⟩
  obtain ⟨e,re,ie,pop⟩ := (pd.site (pinned2a1 p.wide)).popReg bank.used.1
    0x2a2 5 1 (op2a1 p.wide).step (op2a1 p.wide).writes rfl rfl rfl
  have qe := qd.pop re ie pop.mem pop.rsp
  have pe : At e 0x2a2 := ⟨qe.mapped,re,p.wide,ie⟩
  obtain ⟨t,last⟩ := ret (pe.site (pinned2a2 p.wide)) qe.bank.used.1
    (by rw [qe.bank.top]; exact limit) rfl rfl
  have mem := last.mem.trans pop.mem
  have pushCert := CertStep.ofStep entry (op27d p.wide) ⟨entry.ip,p.bank.room⟩
    (pinned27d p.wide) (by decide) (by rw [eb.rip]; decide) eb.step
  have popCert := CertStep.ofStep pd (op2a1 p.wide) ⟨pd.ip,bank.used.1⟩
    (pinned2a1 p.wide) (by decide) (by rw [ie]; decide) pop.step
  have retCert (r : stackTop s = pcAt 0x155e) : CertStep e t :=
    CertStep.ofStep pe (op2a2 p.wide)
      ⟨⟨pe.ip,qe.bank.used.1⟩,by rw [qe.bank.top]; exact limit⟩ (pinned2a2 p.wide)
      (by decide) (by rw [last.rip,qe.bank.top,← p.bank.top,r]; decide) last.step
  have body : CertWalk s e := .cons pushCert (pc.walk.join (wd.join (.one popCert)))
  refine ⟨t,body.forget.join (walk_one last.step),fun r => body.join (.one (retCert r)),
    last.ready,last.rip.trans (qe.bank.top.trans p.bank.top.symm),
    by rw [last.rsp,pop.rsp,sd]; exact congrArg (fun x : Word => x + 8) db.one,?_,?_,⟨c,cc,cd.then (.still mem)⟩⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [last.keep j (by simpa using free.2.2)]
    by_cases bp : j = 5
    · subst j; rw [pop.set,bank.top]
    have hp : j ∉ ([4,5] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨free.2.2,bp⟩
    have hk : j ∉ ([0,1] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨free.1,free.2.1⟩
    rw [pop.keep j hp,kd j hk,gc,setReg,ite_eq_right bp,eb.keep j (by simpa using free.2.2)]
  · have space := a.r0.low
    have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
    have add8 : (gpr s 7 + 8).toNat = (gpr s 7).toNat + 8 := by
      rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
    have add16 : (gpr s 7 + 16).toNat = (gpr s 7).toNat + 16 := by
      rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
    rw [ptr] at copied
    exact ⟨by rw [mem,copied.first,cc.above above a.r0],
      by rw [mem,copied.second,cc.above (by omega) a.r8],
      by rw [mem,copied.third,cc.above (by omega) a.r16]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
