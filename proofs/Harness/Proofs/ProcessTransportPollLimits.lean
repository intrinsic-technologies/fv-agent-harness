import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ServiceSecureAvailable

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ}
    {i j n : Nat} {vs : List Word}

theorem limits (p : At s 0x12b3) (access : GlobalAccess s) :
    ∃ t, CertPath s t 0x12d4 ∧ Keep s t [0,1,2] ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op12b3 p.wide) 0x12b6
    (pinned12b3 p.wide) p.ip rfl rfl
  have fa : cond a 5 = !(gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op12b6 p.wide) 0x12b9 1
    (mergeGPR 8 (if cond a 5 then 1 else 0) (gpr a 1)) (pinned12b6 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op12b9 p.wide) 0x12c0
    (pinned12b9 p.wide) ⟨pb.ip,(access.read (x := deadlineAddr) (n := 8) (by decide)).of_external_eq pb.mem⟩ rfl rfl
  have fc : cond c 2 = decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) := by
    have f : CoreTransfer.status c = cmpSpec (gpr b 0) (memLoad b.external deadlineAddr 64) :=
      sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,pb.mem,gb,ga]; rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op12c0 p.wide) 0x12c3 2
    (mergeGPR 8 (if cond c 2 then 1 else 0) (gpr c 2)) (pinned12c0 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op12c3 p.wide) 0x12ca
    (pinned12c3 p.wide) ⟨pd.ip,(access.read (x := finishByAddr) (n := 8) (by decide)).of_external_eq pd.mem⟩ rfl rfl
  have fe : cond e 2 = decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
    have f : CoreTransfer.status e = cmpSpec (gpr d 0) (memLoad d.external finishByAddr 64) :=
      sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,pd.mem,gd,gc,gb,ga]; rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op12ca p.wide) 0x12cd 0
    (mergeGPR 8 (if cond e 2 then 1 else 0) (gpr e 0)) (pinned12ca p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op12cd p.wide) 0x12cf 0
    (mergeGPR 8 (octet f 0 &&& octet f 2) (gpr f 0)) (pinned12cd p.wide) pf.ip rfl rfl
  obtain ⟨l,pl,gl⟩ := pg.edit (op := op12cf p.wide) 0x12d1 0
    (mergeGPR 8 (octet g 0 &&& octet g 1) (gpr g 0)) (pinned12cf p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pl.edit (op := op12d1 p.wide) 0x12d4 0
    ((octet l 0).setWidth 64) (pinned12d1 p.wide) pl.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gl,gg,gf,ge,gd,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2,ite_false]
  · simp +decide only [gt,gl,gg,gf,ge,gd,gc,gb,ga,octet,setReg,↓reduceIte,narrow,fe,fc,fa]
    exact timeBits _ _ _

theorem returnAvailable [StackModel σ]
    (p : Fr s 0x12b3 n (gpr root 5 :: pcAt 0x773 :: vs)) (access : GlobalAccess s)
    (kept : ∀ j ∈ preserved, j ≠ 5 → gpr s j = gpr root j) :
    ∃ t, Fr t 0x773 0 vs ∧ CertWalk s t ∧ Kept root t ∧
      stackPtr t = stackPtr s + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = if inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
        (memLoad s.external finishByAddr 64) then 1 else 0 := by
  obtain ⟨b,pb,kb,ans⟩ := limits ⟨p.mapped,p.ready,p.wide,p.rip⟩ access
  have sp : stackPtr b = stackPtr s := kb 4 (by decide)
  have bank := p.bank.same sp pb.mem
  have fb : Fr b 0x12d4 n (gpr root 5 :: pcAt 0x773 :: vs) :=
    ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,r,ip,pop⟩ := (pb.toAt.site (pinned12d4 p.wide)).popReg bank.used.1
    0x12d5 5 1 (op12d4 p.wide).step (op12d4 p.wide).writes rfl rfl rfl
  have popCut := CertStep.ofStep pb.toAt (op12d4 p.wide) ⟨pb.ip,bank.used.1⟩
    (pinned12d4 p.wide) (by decide) (by rw [ip]; decide) pop.step
  have pc := fb.pop r ip pop.mem pop.rsp
  have hc : At c 0x12d5 := ⟨pc.mapped,r,p.wide,ip⟩
  obtain ⟨t,last⟩ := ret (hc.site (pinned12d5 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have retCut := CertStep.ofStep hc (op12d5 p.wide)
    ⟨⟨ip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned12d5 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; decide) last.step
  refine ⟨t,pc.pop last.ready (last.rip.trans pc.bank.top) last.mem last.rsp,
    pb.walk.join (.cons popCut (.one retCut)),?_,by rw [last.rsp,pop.rsp,sp]; rfl,
    last.mem.trans (pop.mem.trans pb.mem),by rw [last.keep 0 (by decide),pop.keep 0 (by decide),ans]⟩
  intro j hj
  rw [singleKept last.keep j hj]
  by_cases eq : j = 5
  · subst j; exact pop.set.trans bank.top
  have off : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([4,5] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
  obtain ⟨x,y⟩ := off j hj eq
  rw [pop.keep j x,kb j y,kept j hj eq]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
