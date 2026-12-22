import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ServiceElfClockAsk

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
    {s t : X86.State σ} {n : Nat} {vs : List Word}

theorem txArguments (p : At s 0x6e4) :
    ∃ t, CertPath s t 0x6ef ∧ gpr t 7 = 34 ∧ gpr t 6 = gpr s 15 ∧
      gpr t 2 = gpr s 14 ∧ Keep s t [2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op6e4 p.wide) 0x6e9 7 34
    (pinned6e4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op6e9 p.wide) 0x6ec 6 (gpr a 15)
    (pinned6e9 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op6ec p.wide) 0x6ef 2 (gpr b 14)
    (pinned6ec p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

theorem syscallArguments (p : At s 0xee7) :
    ∃ t, CertPath s t 0xef3 ∧ gpr t 0 = gpr s 7 ∧ gpr t 7 = gpr s 6 ∧
      gpr t 6 = gpr s 2 ∧ gpr t 5 = stackPtr s ∧ Keep s t [0,5,6,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opee7 p.wide) 0xeea 5 (gpr s 4)
    (pinnedee7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opeea p.wide) 0xeed 0 (gpr a 7)
    (pinnedeea p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opeed p.wide) 0xef0 7 (gpr b 6)
    (pinnedeed p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opef0 p.wide) 0xef3 6 (gpr c 2)
    (pinnedef0 p.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

variable [DataModel σ] [StackModel σ] [Separate σ]

structure TxIssue (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  path : CertWalk s t
  frame : Fr t 0xef3 n (gpr s 5 :: pcAt 0x6f4 :: vs)
  number : gpr t 0 = 34
  buffer : gpr t 7 = gpr s 15
  length : gpr t 6 = gpr s 14
  base : gpr t 5 = stackPtr t
  depth : (stackPtr t).toNat + 16 = (stackPtr s).toNat
  kept : Keep s t [0,2,4,5,6,7]
  delta : Binary.Change s t ((stackPtr s).toNat-16) (stackPtr s).toNat

theorem txIssue (p : Fr s 0x6e4 (n+2) vs) : ∃ t, TxIssue s t n vs := by
  obtain ⟨a,pa,nr,buf,len,ka⟩ := txArguments ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x6ef (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨b,eb⟩ := pa.toAt.call qa.bank.room 0xee6 0x6f4 0x7f2
    (pinned6ef p.wide) rfl rfl (by decide)
  obtain ⟨qb,db,cb⟩ := Clock.pushedFrame qa eb
  have hb : At b 0xee6 := ⟨qb.mapped,qb.ready,qb.wide,qb.rip⟩
  obtain ⟨c,ec⟩ := (hb.site (pinnedee6 p.wide)).pushReg qb.bank.room 0xee7 5 1
    (opee6 p.wide).step (opee6 p.wide).writes rfl rfl rfl
  obtain ⟨qc,dc,cc⟩ := Clock.pushedFrame qb ec
  obtain ⟨t,pt,num,arg₁,arg₂,bp,kt⟩ := syscallArguments ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  have st : stackPtr t = stackPtr c := kt 4 (by decide)
  have rb : (stackPtr b).toNat+8 = (stackPtr a).toNat := db.rsp
  have rc : (stackPtr c).toNat+8 = (stackPtr b).toNat := dc.rsp
  rw [sa] at rb cb
  have call := CertStep.ofStep pa.toAt (op6ef p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned6ef p.wide) (by decide) (by rw [eb.rip]; decide) eb.step
  have push := CertStep.ofStep hb (opee6 p.wide) ⟨hb.ip,qb.bank.room⟩
    (pinnedee6 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  refine ⟨t,pa.walk.join (.cons call (.cons push pt.walk)),?_,?_,?_,?_,
    bp.trans st.symm,by rw [st]; omega,?_,?_⟩
  · have bank := qc.bank.same st pt.mem
    rw [eb.keep 5 (by decide),ka 5 (by decide)] at bank
    exact ⟨pt.mapped,p.wide,pt.ready,pt.ip,bank⟩
  · rw [num,ec.keep 7 (by decide),eb.keep 7 (by decide),nr]
  · rw [arg₁,ec.keep 6 (by decide),eb.keep 6 (by decide),buf]
  · rw [arg₂,ec.keep 2 (by decide),eb.keep 2 (by decide),len]
  · intro j free
    have prop : ∀ r : Reg, r ∉ ([0,2,4,5,6,7] : List Reg) →
        r ∉ ([0,5,6,7] : List Reg) ∧ r ∉ ([4] : List Reg) ∧ r ∉ ([2,6,7] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := prop j free
    rw [kt j t₀,ec.keep j b₀,eb.keep j b₀,ka j a₀]
  · exact ((Binary.Change.still pa.mem).then (cb.expand (by omega) (by omega))).then
      ((cc.expand (by omega) (by omega)).then (.still pt.mem))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
