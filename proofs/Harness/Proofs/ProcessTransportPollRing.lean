import Harness.Proofs.ProcessTransportPollPayload

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ}

structure RingAt (s : X86.State σ) : Prop where
  base : gpr s 9 = rcvbuf
  low : rxf.toNat ≤ (gpr s 10).toNat
  limit : (gpr s 10).toNat + (gpr s 0).toNat ≤ 0x100070000
  more : (gpr s 6).toNat < (gpr s 0).toNat

theorem RingAt.read (h : RingAt s) (access : GlobalAccess s) :
    DataReadable s (gpr s 10 + (gpr s 6 <<< 0) + 0) 1 := by
  have lo : 0x10005f910 ≤ (gpr s 10).toNat := h.low
  have bound := h.limit
  have index := h.more
  apply access.rxRead
  have eq : gpr s 10 + (gpr s 6 <<< 0) + 0 = gpr s 10 + gpr s 6 := by simp
  rw [eq,BitVec.toNat_add_of_lt (by omega)]
  omega

theorem ringByte [Separate σ] (p : At s 0xa3c) (h : RingAt s) (access : GlobalAccess s) :
    ∃ t, At t 0xa4c ∧ CertWalk s t ∧ Keep s t [7,8] ∧
      Binary.Change s t rcvbuf.toNat (rcvbuf.toNat+65536) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opa3c p.wide) 0xa40 7 _
    (pinneda3c p.wide) ⟨p.ip,h.read access⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opa40 p.wide) 0xa44 8 _
    (pinneda40 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opa44 p.wide) 0xa48 8
    (((gpr b 8).setWidth 16).setWidth 64) (pinneda44 p.wide) pb.ip rfl rfl
  have buf : gpr c 9 = rcvbuf := by rw [gc,gb,ga]; exact h.base
  let x := gpr c 8 + (gpr c 9 <<< 0) + 0
  have addr : x = ((gpr b 8).setWidth 16).setWidth 64 + rcvbuf := by
    unfold x
    rw [buf,gc]
    simp [setReg]
  have room : rcvbuf.toNat ≤ x.toNat ∧ x.toNat+1 ≤ rcvbuf.toNat+65536 := by
    have off := ((gpr b 8).setWidth 16).isLt
    have fixed : rcvbuf.toNat = 0x10004f320 := by decide
    have index : (((gpr b 8).setWidth 16).setWidth 64).toNat < 65536 := by
      rw [BitVec.toNat_setWidth]; omega
    rw [addr,BitVec.toNat_add_of_lt (by omega)]
    omega
  have w : DataWritable c x 1 := (access.same pc.mem).write
    ⟨Nat.le_trans (by decide) room.1,Nat.le_trans room.2 (by decide)⟩
  obtain ⟨t,pt,wt⟩ := packetStore (op := opa48 p.wide) pc.toAt 0xa4c x (octet c 7) w
    (Nat.le_trans (by decide) room.1) (pinneda48 p.wide) ⟨pc.ip,w⟩ rfl rfl
  refine ⟨t,pt,pc.walk.join (.one wt.cert),?_,
    (Binary.Change.still pc.mem).then (wt.change.expand room.1 room.2)⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [wt.regs,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem ringTest (p : At s 0xa4c) :
    ∃ t, CertPath s t (if gpr s 0 = gpr s 6 + 1 then 0xa54 else 0xa3c) ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opa4c p.wide) 0xa4f 6
    (gpr s 6 + 1) (pinneda4c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opa4f p.wide) 0xa52
    (pinneda4f p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opa52 p.wide) 0xa3c 0xa54 5
    (pinneda52 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 0) (gpr a 6) := sameFlags eb.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,ga] at pt
  have eq : (if !(setReg (gpr s) 6 (gpr s 6+1) 0 ==
      setReg (gpr s) 6 (gpr s 6+1) 6) then 0xa3c else 0xa54 : Nat) =
      (if gpr s 0 = gpr s 6+1 then 0xa54 else 0xa3c) := by
    change (if !(gpr s 0 == gpr s 6+1) then 0xa3c else 0xa54 : Nat) = _
    simp
  rw [eq] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem ringLoop [Separate σ] (p : At s 0xa3c) (h : RingAt s) (access : GlobalAccess s) :
    ∃ t, At t 0xa54 ∧ CertWalk s t ∧ Keep s t [6,7,8] ∧
      Binary.Change s t rcvbuf.toNat (rcvbuf.toNat+65536) := by
  generalize eq : (gpr s 0).toNat - (gpr s 6).toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    obtain ⟨a,pa,walk,keep,delta⟩ := ringByte p h access
    obtain ⟨b,pb,gb⟩ := ringTest pa
    have kb : Keep s b [6,7,8] := by
      intro r free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gb,setReg,ite_eq_right free.1]
      apply keep
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact free.2
    rw [keep 0 (by decide),keep 6 (by decide)] at pb
    split at pb
    · exact ⟨b,pb.toAt,walk.join pb.walk,kb,delta.then (.still pb.mem)⟩
    rename_i ne
    have more := h.more
    have bound := (gpr s 0).isLt
    have inc : (gpr s 6 + 1).toNat = (gpr s 6).toNat + 1 :=
      BitVec.toNat_add_of_lt (by change (gpr s 6).toNat + 1 < 2^64; omega)
    rw [← BitVec.toNat_inj,inc] at ne
    have count : (gpr b 6).toNat = (gpr s 6).toNat + 1 := by
      rw [gb,keep 6 (by decide)]; exact inc
    have len := kb 0 (by decide)
    have data := kb 10 (by decide)
    have hb : RingAt b := ⟨(kb 9 (by decide)).trans h.base,by rw [data]; exact h.low,
      by rw [data,len]; exact h.limit,by rw [count,len]; omega⟩
    have d := delta.then (.still pb.mem)
    obtain ⟨t,pt,w,k,c⟩ := ih ((gpr b 0).toNat - (gpr b 6).toNat)
      (by rw [len,count]; omega) pb.toAt hb (access.keep d) rfl
    exact ⟨t,pt,walk.join (pb.walk.join w),fun r free => (k r free).trans (kb r free),d.then c⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
