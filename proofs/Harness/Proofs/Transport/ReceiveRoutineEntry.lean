import Harness.Proofs.Transport.ReceiveRoutineEdges

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t root : Slot.CPU} {n i j : Nat} {vs : List Word} {ra : Word}

theorem saveArguments (p : Launch.Machine.Frame s 0x1685 (n+3) [ra]) :
    ∃ t, SavedArgs s t 0x1692 n ra ∧ Edges s s t ∧
      Binary.Change s t ((stackPtr s).toNat - 24) (stackPtr s).toNat := by
  obtain ⟨a,sa⟩ := ((Bio.atFrame p).site (pinned1685 p.wide)).pushReg p.bank.room
    0x1686 5 1 (op1685 p.wide).step (op1685 p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,ca⟩ := pushed p sa
  obtain ⟨b,hb,gb⟩ := (ReadPath.start (Bio.atFrame pa)).edit (op := op1686 p.wide) 0x1689 5 (gpr a 4)
    (pinned1686 p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := Bio.afterFrame pa hb.toCertPath sp
  obtain ⟨c,sc⟩ := ((Bio.atFrame pb).site (pinned1689 p.wide)).pushReg pb.bank.room
    0x168b 14 2 (op1689 p.wide).step (op1689 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,cc⟩ := pushed pb sc
  obtain ⟨d,sd⟩ := ((Bio.atFrame pc).site (pinned168b p.wide)).pushReg pc.bank.room
    0x168c 3 1 (op168b p.wide).step (op168b p.wide).writes rfl rfl rfl
  obtain ⟨pd,dd,cd⟩ := pushed pc sd
  obtain ⟨e,he,ge⟩ := (ReadPath.start (Bio.atFrame pd)).edit (op := op168c p.wide) 0x168f 3 (gpr d 2)
    (pinned168c p.wide) pd.rip rfl rfl
  obtain ⟨t,ht,gt⟩ := he.edit (op := op168f p.wide) 0x1692 14 (gpr e 6)
    (pinned168f p.wide) he.ip rfl rfl
  have top : stackPtr t = stackPtr d := by change gpr t 4 = _; rw [gt,ge]; rfl
  have pt := Bio.afterFrame pd ht.toCertPath top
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
    Edges.cons (by rw [p.rip]; decide) csa (ca.expand (by omega) (by omega))
      ((hb.edges s).join (.cons (by rw [pb.rip]; decide) csc (cc.expand (by omega) (by omega))
        (.cons (by rw [pc.rip]; decide) csd (cd.expand (by omega) (by omega))
          (ht.edges s)))),?_⟩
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

theorem toClock : ToClock := by
  intro root ra p
  obtain ⟨t,st,wt,ct⟩ := saveArguments (n := 42) p
  have q := st.point
  obtain ⟨a,ea⟩ := (Bio.atFrame q).call q.bank.room 0x164 0x1697 0xffffeacd
    (pinned1692 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep (Bio.atFrame q) (op1692 p.wide)
    ⟨q.rip,q.bank.room⟩ (pinned1692 p.wide) (by decide)
    (by rw [ea.rip]; decide) ea.step
  obtain ⟨_,_,spill⟩ := Bio.pushed (n := 41) q ea
  have dist := st.dist
  exact ⟨t,a,st,ct,wt,ea,edge,spill.expand (by omega) (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
