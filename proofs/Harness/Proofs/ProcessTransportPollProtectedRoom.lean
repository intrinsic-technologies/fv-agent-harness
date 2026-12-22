import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollRoom
import Harness.Proofs.ProcessTransportPollProtectedRing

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

theorem selectRoom (p : At s 0xa0b) (access : GlobalAccess s)
    (size : (memLoad s.external rcv_len 64).toNat ≤ 65536) :
    ∃ t, StablePath 0 s t 0xa21 ∧ Keep s t [0,1] ∧
      gpr t 1 = memLoad s.external rcv_len 64 ∧
      (gpr t 0).toNat = min (gpr s 15).toNat (65536 - (memLoad s.external rcv_len 64).toNat) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opa0b p.wide) 0xa12 1
    (memLoad s.external rcv_len 64) (pinneda0b p.wide)
    ⟨p.ip,access.read (x := rcv_len) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opa12 p.wide) 0xa17 0 65536
    (pinneda12 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opa17 p.wide) 0xa1a 0 (gpr b 0 - gpr b 1)
    (pinneda17 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := opa1a p.wide) 0xa1d
    (pinneda1a p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := opa1d p.wide) 0xa21 0
    (if CoreTransfer.cond d 2 then gpr d 15 else gpr d 0) (pinneda1d p.wide) pd.ip rfl rfl
  have room : (gpr c 0).toNat = 65536 - (memLoad s.external rcv_len 64).toNat := by
    rw [gc,gb,ga]
    exact BitVec.toNat_sub_of_le (show memLoad s.external rcv_len 64 ≤ (65536 : Word) from size)
  have len : gpr c 15 = gpr s 15 := by rw [gc,gb,ga]; rfl
  have f : CoreTransfer.status d = cmpSpec (gpr c 15) (gpr c 0) := sameFlags ed.flags
  refine ⟨t,pt,?_,by rw [gt,gd,gc,gb,ga]; rfl,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,gd,len] at gt
  rw [gt,← room]
  change (if decide ((gpr s 15).toNat < (gpr c 0).toNat) then gpr s 15 else gpr c 0).toNat = _
  by_cases lt : (gpr s 15).toNat < (gpr c 0).toNat
  · rw [ite_eq_left (decide_eq_true lt),Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [ite_eq_right (by rw [decide_eq_false lt]; decide),Nat.min_eq_right (Nat.le_of_not_gt lt)]

theorem ringStart (p : At s 0xa21) (access : GlobalAccess s)
    (pkt : Payload (gpr s 10) (gpr s 13) (gpr s 15))
    (fits : (gpr s 0).toNat ≤ (gpr s 15).toNat) :
    ∃ t, (StablePath 0 s t 0xa54 ∨ StablePath 0 s t 0xa3c ∧ RingAt t) ∧ Keep s t [2,6,9,10] := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := opa21 p.wide) 0xa24
    (pinneda21 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.editEffect (op := opa24 p.wide) 0xa2b 9 rcvbuf
    (pinneda24 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := opa2b p.wide) 0xa54 0xa2d 4
    (pinneda2b p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ea.flags.2.2.2.1
  have copy : CoreTransfer.status b = CoreTransfer.status a :=
    eb.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
  rw [CoreTransfer.cond,condHolds_4,copy,z,BitVec.and_self] at pc
  by_cases empty : gpr s 0 = 0
  · rw [empty,beq_self_eq_true] at pc
    refine ⟨c,.inl pc,?_⟩
    intro r free
    have ne : r ≠ 9 := by intro eq; subst r; exact free (by decide)
    rw [gc,gb,ga,setReg,ite_eq_right ne]
  rw [beq_eq_false_iff_ne.mpr empty] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opa2d p.wide) 0xa30 10 (gpr c 10 + gpr c 13)
    (pinneda2d p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opa30 p.wide) 0xa37 2 _
    (pinneda30 p.wide) ⟨pd.ip,(access.same pd.mem).read (x := rcv_head) (by decide)⟩ rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := opa37 p.wide) 0xa3a 2 _
    (pinneda37 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := opa3a p.wide) 0xa3c 6
    ((dword f 6 ^^^ dword f 6).setWidth 64) (pinneda3a p.wide) pf.ip rfl rfl
  have keep : Keep s t [2,6,9,10] := by
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]
  have head : gpr t 10 = gpr s 10 + gpr s 13 := by rw [gt,gf,ge,gd,gc,gb,ga]; rfl
  have zero : gpr t 6 = 0 := by rw [gt,BitVec.xor_self]; rfl
  have low : rxf.toNat ≤ (gpr s 10).toNat := pkt.low
  have limit := pkt.limit
  have addr : (gpr t 10).toNat = (gpr s 10).toNat + (gpr s 13).toNat := by
    rw [head,BitVec.toNat_add_of_lt (by omega)]
  refine ⟨t,.inr ⟨pt,?_,by rw [addr]; omega,?_,?_⟩,keep⟩
  · rw [gt,gf,ge,gd,gc,gb]; rfl
  · rw [addr,keep 0 (by decide)]; omega
  · rw [zero,keep 0 (by decide)]
    rw [← BitVec.toNat_inj] at empty
    change 0 < (gpr s 0).toNat
    exact Nat.pos_of_ne_zero empty

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
