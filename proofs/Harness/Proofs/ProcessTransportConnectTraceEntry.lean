import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ServiceStepsWindow
import Harness.Proofs.ProcessTransportConnectEntry
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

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

open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local instance] SiteScope.noFill
variable {s : Slot.CPU} {n : Nat} {vs : List Word}

theorem connectSavesProtected (p : Fr s 0x2a3 (n+5) vs)
    (high : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    ∃ t, Saves s t 0x2ad n 40
      (gpr s 0 :: gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) ∧ ProtectedWalk s t := by
  have entry : At s 0x2a3 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinned2a3 p.wide)).pushReg p.bank.room 0x2a4 5 1
    (op2a3 p.wide).step (op2a3 p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0x2a4 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start atA).edit (op := op2a4 p.wide) 0x2a7 5 (gpr a 4)
    (pinned2a4 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinned2a7 p.wide)).pushReg hb.frame.bank.room 0x2a9 15 2
    (op2a7 p.wide).step (op2a7 p.wide).writes rfl rfl rfl
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinned2a9 p.wide)).pushReg hc.frame.bank.room 0x2ab 14 2
    (op2a9 p.wide).step (op2a9 p.wide).writes rfl rfl rfl
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinned2ab p.wide)).pushReg hd.frame.bank.room 0x2ac 3 1
    (op2ab p.wide).step (op2ab p.wide).writes rfl rfl rfl
  have he := hd.more 3 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinned2ac p.wide)).pushReg he.frame.bank.room 0x2ad 0 1
    (op2ac p.wide).step (op2ac p.wide).writes rfl rfl rfl
  have hf := he.more 0 (by decide) ef
  have ca := CertStep.ofStep entry (op2a3 p.wide) ⟨entry.ip,p.bank.room⟩
    (pinned2a3 p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  have cc := CertStep.ofStep hb.here (op2a7 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinned2a7 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have cd := CertStep.ofStep hc.here (op2a9 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinned2a9 p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have ce := CertStep.ofStep hd.here (op2ab p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinned2ab p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have cf := CertStep.ofStep he.here (op2ac p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinned2ac p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have wa := protectedPush ca ea (by omega) (by decide)
  have wc := protectedPush cc ec (by have := hb.sp; omega) (by decide)
  have wd := protectedPush cd ed (by have := hc.sp; omega) (by decide)
  have we := protectedPush ce ee (by have := hd.sp; omega) (by decide)
  have wf := protectedPush cf ef (by have := he.sp; omega) (by decide)
  exact ⟨f,hf,wa.join (pb.safe.join (wc.join (wd.join (we.join wf))))⟩

theorem closeSavesProtected (p : Fr s 0xbb4 (n+3) vs)
    (high : Launch.Machine.srcEnd + 24 ≤ (stackPtr s).toNat) :
    ∃ t, Saves s t 0xbba n 24
      (gpr s 0 :: gpr s 3 :: gpr s 5 :: vs) ∧ ProtectedWalk s t := by
  have entry : At s 0xbb4 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedbb4 p.wide)).pushReg p.bank.room 0xbb5 5 1
    (opbb4 p.wide).step (opbb4 p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xbb5 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start atA).edit (op := opbb5 p.wide) 0xbb8 5 (gpr a 4)
    (pinnedbb5 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedbb8 p.wide)).pushReg hb.frame.bank.room 0xbb9 3 1
    (opbb8 p.wide).step (opbb8 p.wide).writes rfl rfl rfl
  have hc := hb.more 3 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinnedbb9 p.wide)).pushReg hc.frame.bank.room 0xbba 0 1
    (opbb9 p.wide).step (opbb9 p.wide).writes rfl rfl rfl
  have hd := hc.more 0 (by decide) ed
  have ca := CertStep.ofStep entry (opbb4 p.wide) ⟨entry.ip,p.bank.room⟩
    (pinnedbb4 p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  have cc := CertStep.ofStep hb.here (opbb8 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinnedbb8 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have cd := CertStep.ofStep hc.here (opbb9 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinnedbb9 p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have wa := protectedPush ca ea (by omega) (by decide)
  have wc := protectedPush cc ec (by have := hb.sp; omega) (by decide)
  have wd := protectedPush cd ed (by have := hc.sp; omega) (by decide)
  exact ⟨d,hd,wa.join (pb.safe.join (wc.join wd))⟩

theorem randomRequestProtected (p : Fr s 0x2a3 (n+5) vs)
    (high : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    ∃ t, RandomRequest s t n vs ∧ ProtectedWalk s t := by
  obtain ⟨a,ha,ca⟩ := connectSavesProtected p high
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start ha.here).edit (op := op2ad p.wide) 0x2b0 3 (gpr a 7)
    (pinned2ad p.wide) ha.here.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2b0 p.wide) 0x2b3 14
    ((dword b 14 ^^^ dword b 14).setWidth 64) (pinned2b0 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op2b3 p.wide) 0x2b7 7
    (gpr c 5 + (-30#64)) (pinned2b3 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op2b7 p.wide) 0x2bc 6 6
    (pinned2b7 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op2bc p.wide) 0x2c1 0 33
    (pinned2bc p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op2c1 p.wide) 0x2c3 2
    ((dword f 2 ^^^ dword f 2).setWidth 64) (pinned2c1 p.wide) pf.ip rfl rfl
  rw [BitVec.xor_self] at gt gc
  have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt,gf,ge,gd,gc,gb]; rfl
  have base : gpr a 5 = stackPtr a + 32 := by
    have size := ha.sp
    have bound := (stackPtr s).isLt
    rw [ha.bp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega),
      BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word).toNat = 8 by rfl,show (32 : Word).toNat = 32 by rfl] <;> omega
  have path := ca.join pt.safe
  refine ⟨t,?_,path⟩
  refine ⟨CleanProtectedWalk.forgetWalk path.walk,⟨pt.mapped,p.wide,pt.ready,pt.ip,ha.frame.bank.same sp pt.mem⟩,
    by rw [sp]; exact ha.sp,by rw [sp]; exact ha.delta.then (.still pt.mem),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sp,gt,gf,ge,gd,gc,gb]; exact base
  · rw [gt,gf,ge,gd,gc,gb]; exact ha.keep 7 (by decide)
  · rw [gt,gf,ge,gd,gc]; rfl
  · rw [gt,gf]; rfl
  · rw [sp,gt,gf,ge,gd,gc,gb]
    change gpr a 5 + (-30#64) = _
    rw [base,BitVec.add_assoc]; rfl
  · rw [gt,gf,ge]; rfl
  · rw [gt]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    have old : j ∉ ([4,5] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨free.2.2.2.1,free.2.2.2.2.1⟩
    rw [gt,gf,ge,gd,gc,gb]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.2.2.1,
      free.2.2.2.2.2.2.1,free.2.2.2.2.2.2.2,ite_false]
    exact ha.keep j old

end JobChannel.HTTPS.Agent.ServiceElf.Transport
