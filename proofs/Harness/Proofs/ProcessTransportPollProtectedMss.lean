import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollMss
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem pollMss [Separate σ] (p : At s 0x951) (access : GlobalAccess s) :
    let m := (memLoad s.external peer_mss 16).toNat
    ∃ t, At t (if m = 0 then 0xb9a else 0x974) ∧ PollWalk 0x100060130 s t ∧ Keep s t [0] ∧
      Binary.Change s t peer_mss.toNat (peer_mss.toNat+2) ∧
      (memLoad t.external peer_mss 16).toNat = min m 1460 := by
  let x := memLoad s.external peer_mss 16
  change ∃ t, At t (if x.toNat = 0 then 0xb9a else 0x974) ∧ PollWalk 0x100060130 s t ∧ Keep s t [0] ∧
    Binary.Change s t peer_mss.toNat (peer_mss.toNat+2) ∧
    (memLoad t.external peer_mss 16).toNat = min x.toNat 1460
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op951 p.wide) 0x958 0 (x.setWidth 64)
    (pinned951 p.wide) ⟨p.ip,access.read (x := peer_mss) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op958 p.wide) 0x95b
    (pinned958 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op95b p.wide) 0xb9a 0x961 4
    (pinned95b p.wide) pb.ip rfl rfl
  have ax : (gpr a 0).setWidth 16 = x := by
    rw [ga]
    change (x.setWidth 64).setWidth 16 = x
    simp
  have zero : cond b 4 = decide (x.toNat = 0) := by
    have z : (CoreTransfer.status b).ZF =
        (((gpr a 0).setWidth 16 &&& (gpr a 0).setWidth 16) == 0) := eb.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,ax,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,
      ← BitVec.toNat_inj,decide_eq_true_eq]
    rfl
  rw [zero] at pc
  by_cases invalid : x.toNat = 0
  · rw [decide_eq_true invalid] at pc
    rw [ite_eq_left invalid,Nat.min_eq_left (by omega)]
    refine ⟨c,pc.toAt,pc.pollNet,?_,.still pc.mem,by rw [pc.mem]⟩
    intro j free
    rw [gc,gb,ga,setReg,ite_eq_right (by simpa using free)]
  rw [decide_eq_false invalid] at pc
  rw [ite_eq_right invalid]
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op961 p.wide) 0x964 0
    (((gpr c 0).setWidth 16).setWidth 64) (pinned961 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op964 p.wide) 0x969
    (pinned964 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.branch (op := op969 p.wide) 0x974 0x96b 2
    (pinned969 p.wide) pe.ip rfl rfl
  have val : (dword d 0).toNat = x.toNat := by
    unfold dword
    rw [gd,gc,gb,ax]
    change ((x.setWidth 64).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    have := x.isLt
    omega
  have flag : cond e 2 = decide (x.toNat < 1461) := by
    have h : CoreTransfer.status e = cmpSpec (dword d 0) 1461 := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_2,h,Refine.cmpSpec_CF,val]
    rfl
  rw [flag] at pf
  have keep : Keep s f [0] := by
    intro j free
    have ne : j ≠ 0 := by simpa using free
    rw [gf,ge,gd,gc,gb,ga]
    simp only [setReg,ne,ite_false]
  by_cases fits : x.toNat < 1461
  · rw [decide_eq_true fits] at pf
    exact ⟨f,pf.toAt,pf.pollNet,keep,.still pf.mem,by rw [pf.mem,Nat.min_eq_left (by omega)]⟩
  rw [decide_eq_false fits] at pf
  have slot : DataWritable f peer_mss 2 := (access.same pf.mem).write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := op96b p.wide) pf.toAt 0x974 peer_mss (1460#16) slot
    (by decide) (pinned96b p.wide) ⟨pf.ip,slot⟩ rfl rfl
  exact ⟨t,pt,pf.pollNet.join (w.pollBefore (by decide)),fun j free => (congrFun w.regs j).trans (keep j free),
    (Binary.Change.still pf.mem).then w.change,by
      rw [readBack w.toPutBlock (by decide) (by decide),Nat.min_eq_right (by omega)]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
