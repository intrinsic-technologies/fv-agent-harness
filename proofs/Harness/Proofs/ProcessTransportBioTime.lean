import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.Broker.ScratchSpace
import Harness.Proofs.ServiceSecureTimeCheck

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n : Nat} {vs : List Word} {ra : Word}

theorem atFrame {i : Nat} (p : Launch.Machine.Frame s i n vs) : At s i :=
  ⟨p.mapped,p.ready,p.wide,p.rip⟩

theorem afterFrame {i j : Nat} (p : Launch.Machine.Frame s i n vs)
    (path : CertPath s t j) (sp : stackPtr t = stackPtr s) :
    Launch.Machine.Frame t j n vs :=
  ⟨path.mapped,p.wide,path.ready,path.ip,p.bank.same sp path.mem⟩

theorem stackBound {i : Nat} (p : Launch.Machine.Frame s i n vs) :
    floor + 8*n ≤ (stackPtr s).toNat := by
  obtain ⟨y,free,dist⟩ := (p.bank.free.fewer (k := 0+n) (by omega)).reserve (n := 0) (i := n)
  have := free.low
  omega

theorem checkTime (p : Launch.Machine.Frame s 0x1642 n vs) (m : GlobalAccess s) :
    ∃ t, CertPath s t (if timely s then 0x1661 else 0x1680) ∧
      gpr t = setReg (setReg (gpr s) 1 (gpr s 0)) 0 0xffff9800 := by
  obtain ⟨x,px,gx⟩ := (CertPath.start (atFrame p)).edit (op := op1642 p.wide) 0x1645 1 (gpr s 0)
    (pinned1642 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.edit (op := op1645 p.wide) 0x164a 0 0xffff9800
    (pinned1645 p.wide) px.ip rfl rfl
  have regs := gy.trans (congrArg (fun g => setReg g 0 0xffff9800) gx)
  have count : gpr y 1 = gpr s 0 := by rw [regs]; rfl
  obtain ⟨a,pa,ga,ea⟩ := py.plain (op := op164a p.wide) 0x164d
    (pinned164a p.wide) py.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op164d p.wide) 0x1680 0x164f 4
    (pinned164d p.wide) pa.ip rfl rfl
  have fa : cond a 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr y 1 &&& gpr y 1) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,count]
  rw [fa] at pb
  have unfoldTime : timely s = ((!(gpr s 0 == 0)) &&
      decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) &&
      decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) := rfl
  rw [unfoldTime]
  cases zero : (gpr s 0 == 0) with
  | true => rw [zero] at pb; exact ⟨b,pb,gb.trans (ga.trans regs)⟩
  | false =>
    rw [zero] at pb
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op164f p.wide) 0x1656
      (pinned164f p.wide) ⟨pb.ip,(m.read (x := deadlineAddr) (n := 8) (by decide)).of_external_eq pb.mem⟩ rfl rfl
    obtain ⟨d,pd,gd⟩ := pc.branch (op := op1656 p.wide) 0x1680 0x1658 3
      (pinned1656 p.wide) pc.ip rfl rfl
    have fc : cond c 3 = !decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) := by
      have f : CoreTransfer.status c = cmpSpec (gpr b 1) (memLoad b.external deadlineAddr 64) :=
        sameFlags ec.flags
      rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pb.mem,gb,ga,count]
    rw [fc] at pd
    have same := gd.trans (gc.trans (gb.trans ga))
    cases first : decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) with
    | false => rw [first] at pd; exact ⟨d,pd,same.trans regs⟩
    | true =>
      rw [first] at pd
      obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op1658 p.wide) 0x165f
        (pinned1658 p.wide) ⟨pd.ip,(m.read (x := finishByAddr) (n := 8) (by decide)).of_external_eq pd.mem⟩ rfl rfl
      obtain ⟨t,pt,gt⟩ := pe.branch (op := op165f p.wide) 0x1680 0x1661 3
        (pinned165f p.wide) pe.ip rfl rfl
      have fe : cond e 3 = !decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
        have f : CoreTransfer.status e = cmpSpec (gpr d 1) (memLoad d.external finishByAddr 64) :=
          sameFlags ee.flags
        rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pd.mem,same,count]
      rw [fe] at pt
      cases second : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
        rw [second] at pt <;> exact ⟨t,pt,gt.trans (ge.trans (same.trans regs))⟩

def saved (s : X86.State σ) (ra : Word) : List Word :=
  [gpr s 3,gpr s 14,gpr s 5,ra]

variable [StackModel σ]

theorem leave (p : Launch.Machine.Frame s 0x1680 n (saved root ra)) (limit : ra.toNat < memoryLimit σ)
    (safe : SafeReturn ra) :
    ∃ t, CertWalk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = gpr s 0 ∧ gpr t 3 = gpr root 3 ∧ gpr t 5 = gpr root 5 ∧
      gpr t 14 = gpr root 14 ∧ Keep s t [3,4,5,14] := by
  obtain ⟨a,pa,sa⟩ := Launch.Machine.popFrame p
    (c := ⟨0x1680,[0x5b]⟩) (pinned1680 p.wide)
    0x1681 3 1 (op1680 p.wide).step (op1680 p.wide).writes rfl rfl rfl
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame pa
    (c := ⟨0x1681,[0x41,0x5e]⟩) (pinned1681 p.wide)
    0x1683 14 2 (op1681 p.wide).step (op1681 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame pb
    (c := ⟨0x1683,[0x5d]⟩) (pinned1683 p.wide)
    0x1684 5 1 (op1683 p.wide).step (op1683 p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x1684,[0xc3]⟩) (pinned1684 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  have xa := CertStep.ofStep (atFrame p) (op1680 p.wide) ⟨p.rip,p.bank.used.1⟩
    (pinned1680 p.wide) (by decide) (by rw [pa.rip]; decide) sa.step
  have xb := CertStep.ofStep (atFrame pa) (op1681 p.wide) ⟨pa.rip,pa.bank.used.1⟩
    (pinned1681 p.wide) (by decide) (by rw [pb.rip]; decide) sb.step
  have xc := CertStep.ofStep (atFrame pb) (op1683 p.wide) ⟨pb.rip,pb.bank.used.1⟩
    (pinned1683 p.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have xr := CertStep.ofStep (atFrame pc) (op1684 p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact limit⟩
    (pinned1684 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; exact safe.edge 0x1684) last.step
  refine ⟨t,.cons xa (.cons xb (.cons xc (.one xr))),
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
