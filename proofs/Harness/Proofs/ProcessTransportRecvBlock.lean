import Harness.Proofs.ProcessTransportBioEntry
import Harness.Proofs.ProcessTransportPollClockCert

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}

variable [Separate σ] [StackModel σ]

theorem enter (p : Launch.Machine.Frame s 0x1685 (n+3) [ra]) :
    ∃ t, SavedArgs s t 0x1692 n ra ∧ CertWalk s t ∧
      Binary.Change s t ((stackPtr s).toNat - 24) (stackPtr s).toNat := by
  obtain ⟨a,sa⟩ := ((Bio.atFrame p).site (pinned1685 p.wide)).pushReg p.bank.room
    0x1686 5 1 (op1685 p.wide).step (op1685 p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,ca⟩ := pushed p sa
  obtain ⟨b,hb,gb⟩ := (CertPath.start (Bio.atFrame pa)).edit (op := op1686 p.wide) 0x1689 5 (gpr a 4)
    (pinned1686 p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := Bio.afterFrame pa hb sp
  obtain ⟨c,sc⟩ := ((Bio.atFrame pb).site (pinned1689 p.wide)).pushReg pb.bank.room
    0x168b 14 2 (op1689 p.wide).step (op1689 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,cc⟩ := pushed pb sc
  obtain ⟨d,sd⟩ := ((Bio.atFrame pc).site (pinned168b p.wide)).pushReg pc.bank.room
    0x168c 3 1 (op168b p.wide).step (op168b p.wide).writes rfl rfl rfl
  obtain ⟨pd,dd,cd⟩ := pushed pc sd
  obtain ⟨e,he,ge⟩ := (CertPath.start (Bio.atFrame pd)).edit (op := op168c p.wide) 0x168f 3 (gpr d 2)
    (pinned168c p.wide) pd.rip rfl rfl
  obtain ⟨t,ht,gt⟩ := he.edit (op := op168f p.wide) 0x1692 14 (gpr e 6)
    (pinned168f p.wide) he.ip rfl rfl
  have top : stackPtr t = stackPtr d := by change gpr t 4 = _; rw [gt,ge]; rfl
  have pt := Bio.afterFrame pd ht top
  have preservedReg : ∀ r : Reg, r ≠ 4 → r ≠ 5 → gpr d r = gpr s r := by
    intro r h4 h5
    have ok : r ∉ ([4] : List Reg) := by simpa using h4
    rw [sd.keep r ok,sc.keep r ok,gb,setReg,ite_eq_right h5,sa.keep r ok]
  have bx : gpr c 3 = gpr s 3 := by rw [sc.keep 3 (by decide),gb]; exact sa.keep 3 (by decide)
  have r14 : gpr b 14 = gpr s 14 := by rw [gb]; exact sa.keep 14 (by decide)
  rw [bx,r14] at pt
  rw [sp] at dc cc
  have csa := CertStep.ofStep (Bio.atFrame p) (op1685 p.wide)
    ⟨p.rip,p.bank.room⟩ (pinned1685 p.wide) (by decide)
    (by rw [sa.rip]; decide) sa.step
  have csc := CertStep.ofStep (Bio.atFrame pb) (op1689 p.wide)
    ⟨pb.rip,pb.bank.room⟩ (pinned1689 p.wide) (by decide)
    (by rw [sc.rip]; decide) sc.step
  have csd := CertStep.ofStep (Bio.atFrame pc) (op168b p.wide)
    ⟨pc.rip,pc.bank.room⟩ (pinned168b p.wide) (by decide)
    (by rw [sd.rip]; decide) sd.step
  refine ⟨t,⟨pt,?_,by rw [top]; omega,?_,?_,?_⟩,
    CertWalk.cons csa (hb.walk.join (.cons csc (.cons csd ht.walk))),?_⟩
  · rw [top,sd.sp,pushAddr,BitVec.sub_add_cancel,sc.sp,pushAddr,BitVec.sub_add_cancel,
      sp,sa.sp,pushAddr,BitVec.sub_add_cancel]
  · rw [gt,ge]; exact preservedReg 2 (by decide) (by decide)
  · rw [gt,ge]; exact preservedReg 6 (by decide) (by decide)
  · intro r h
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ≠ 14 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := by decide
    obtain ⟨h14,h3,h4,h5⟩ := disj r h
    rw [gt,ge,setReg,ite_eq_right h14,setReg,ite_eq_right h3,preservedReg r h4 h5]
  · exact ((ca.expand (by omega) (Nat.le_refl _)).then (.still hb.mem)).then
      ((cc.expand (by omega) (by omega)).then ((cd.expand (by omega) (by omega)).then (.still ht.mem)))

theorem request (p : Launch.Machine.Frame s 0x1685 (n+9) [ra]) :
    ∃ t a b, SavedArgs s t 0x1692 (n+6) ra ∧ CertClockCall t a b 0x1697 ∧
      CertWalk s t ∧ Binary.Change s t ((stackPtr s).toNat-24) (stackPtr s).toNat ∧
      CertWalk s b ∧ Binary.Change s b ((stackPtr s).toNat-72) (stackPtr s).toNat := by
  obtain ⟨t,st,wt,ct⟩ := enter (n := n+6) p
  have q := st.point
  obtain ⟨a,ea⟩ := (Bio.atFrame q).call q.bank.room 0x164 0x1697 0xffffeacd
    (pinned1692 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep (Bio.atFrame q) (op1692 p.wide)
    ⟨q.rip,q.bank.room⟩ (pinned1692 p.wide) (by decide)
    (by rw [ea.rip]; decide) ea.step
  obtain ⟨b,hb⟩ := certClockCall q ea edge
  have dist := st.dist
  exact ⟨t,a,b,st,hb,wt,ct,wt.join hb.cert,
    (ct.expand (by omega) (Nat.le_refl _)).then (hb.delta.expand (by omega) (by omega))⟩

omit [Separate σ] in
theorem leave (p : Launch.Machine.Frame s 0x16f8 n (saved root ra)) (limit : ra.toNat < memoryLimit σ)
    (safe : SafeReturn ra) :
    ∃ t, CertWalk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = gpr s 0 ∧ gpr t 3 = gpr root 3 ∧ gpr t 5 = gpr root 5 ∧
      gpr t 14 = gpr root 14 ∧ Keep s t [3,4,5,14] := by
  obtain ⟨a,pa,sa⟩ := Launch.Machine.popFrame p
    (c := ⟨0x16f8,[0x5b]⟩) (pinned16f8 p.wide)
    0x16f9 3 1 (op16f8 p.wide).step (op16f8 p.wide).writes rfl rfl rfl
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame pa
    (c := ⟨0x16f9,[0x41,0x5e]⟩) (pinned16f9 p.wide)
    0x16fb 14 2 (op16f9 p.wide).step (op16f9 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame pb
    (c := ⟨0x16fb,[0x5d]⟩) (pinned16fb p.wide)
    0x16fc 5 1 (op16fb p.wide).step (op16fb p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x16fc,[0xc3]⟩) (pinned16fc p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  have edge16f8 := CertStep.ofStep (atFrame p) (op16f8 p.wide)
    ⟨p.rip,p.bank.used.1⟩ (pinned16f8 p.wide) (by decide)
    (by rw [pa.rip]; decide) sa.step
  have edge16f9 := CertStep.ofStep (atFrame pa) (op16f9 p.wide)
    ⟨pa.rip,pa.bank.used.1⟩ (pinned16f9 p.wide) (by decide)
    (by rw [pb.rip]; decide) sb.step
  have edge16fb := CertStep.ofStep (atFrame pb) (op16fb p.wide)
    ⟨pb.rip,pb.bank.used.1⟩ (pinned16fb p.wide) (by decide)
    (by rw [pc.rip]; decide) sc.step
  have done := CertStep.ofStep (atFrame pc) (op16fc p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact limit⟩ (pinned16fc p.wide)
    (by decide) (by rw [last.rip,pc.bank.top]; exact safe.edge 0x16fc) last.step
  refine ⟨t,CertWalk.cons edge16f8 (.cons edge16f9 (.cons edge16fb (.one done))),
    last.ready,last.rip.trans pc.bank.top,by rw [last.rsp,sc.rsp,sb.rsp,sa.rsp]; rfl,
    last.mem.trans (sc.mem.trans (sb.mem.trans sa.mem)),?_,?_,?_,?_,?_⟩
  · rw [last.keep 0 (by decide),sc.keep 0 (by decide),sb.keep 0 (by decide),sa.keep 0 (by decide)]
  · rw [last.keep 3 (by decide),sc.keep 3 (by decide),sb.keep 3 (by decide),sa.set]
  · rw [last.keep 5 (by decide),sc.set]
  · rw [last.keep 14 (by decide),sc.keep 14 (by decide),sb.set]
  intro j hj
  have disj : ∀ r : Reg, r ∉ ([3,4,5,14] : List Reg) →
      r ∉ ([4] : List Reg) ∧ r ∉ ([4,5] : List Reg) ∧
      r ∉ ([4,14] : List Reg) ∧ r ∉ ([4,3] : List Reg) := by decide
  obtain ⟨w,x,y,z⟩ := disj j hj
  rw [last.keep j w,sc.keep j x,sb.keep j y,sa.keep j z]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
