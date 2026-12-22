import Harness.Proofs.HighLinesRefill

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu
open ServiceElf.Ops
open Secure (Point Delta ReadDelta globalEnd)

variable {A : Journal} {n : Nat} {z : Socket} {s t u : Slot.CPU}
  {ra : Word} {xs ys : Bytes}

open Secure (SameFlags flags_same)
variable {root : Slot.CPU}

theorem lineEnter (p : Point s 0x21ee 19 [ra]) :
    ∃ t, Point t 0x21f8 14 (lineBank s ra) ∧ ProtectedWalk s t ∧ SameTransport s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+40 = (stackPtr s).toNat ∧ Keep s t [4,5] := by
  obtain ⟨a0,s0⟩ := (p.here.site (pinned21ee p.wide)).pushReg p.bank.room
    0x21ef 5 1 (op21ee p.wide).step (op21ee p.wide).writes rfl rfl rfl
  obtain ⟨p0,d0,f0,l0⟩ := p.push s0
  obtain ⟨b,hb,gb⟩ := (ProtectedPath.start p0.here).edit (op := op21ef p.wide) 0x21f2 5 (gpr a0 4)
    (pinned21ef p.wide) p0.rip rfl rfl
  have sp : stackPtr b = stackPtr a0 := by change gpr b 4 = _; rw [gb]; rfl
  have pb := p0.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨a1,s1⟩ := (pb.here.site (pinned21f2 p.wide)).pushReg pb.bank.room
    0x21f4 15 2 (op21f2 p.wide).step (op21f2 p.wide).writes rfl rfl rfl
  obtain ⟨p1,d1,f1,l1⟩ := pb.push s1
  have val1 : gpr b 15 = gpr s 15 := by
    rw [gb]; exact s0.keep 15 (by decide)
  rw [val1] at p1
  obtain ⟨a2,s2⟩ := (p1.here.site (pinned21f4 p.wide)).pushReg p1.bank.room
    0x21f6 14 2 (op21f4 p.wide).step (op21f4 p.wide).writes rfl rfl rfl
  obtain ⟨p2,d2,f2,l2⟩ := p1.push s2
  have val2 : gpr a1 14 = gpr s 14 := by
    rw [s1.keep 14 (by decide),gb]; exact s0.keep 14 (by decide)
  rw [val2] at p2
  obtain ⟨a3,s3⟩ := (p2.here.site (pinned21f6 p.wide)).pushReg p2.bank.room
    0x21f7 3 1 (op21f6 p.wide).step (op21f6 p.wide).writes rfl rfl rfl
  obtain ⟨p3,d3,f3,l3⟩ := p2.push s3
  have val3 : gpr a2 3 = gpr s 3 := by
    rw [s2.keep 3 (by decide),s1.keep 3 (by decide),gb]; exact s0.keep 3 (by decide)
  rw [val3] at p3
  obtain ⟨a4,s4⟩ := (p3.here.site (pinned21f7 p.wide)).pushReg p3.bank.room
    0x21f8 0 1 (op21f7 p.wide).step (op21f7 p.wide).writes rfl rfl rfl
  obtain ⟨p4,d4,f4,l4⟩ := p3.push s4
  have val4 : gpr a3 0 = gpr s 0 := by
    rw [s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),gb]; exact s0.keep 0 (by decide)
  rw [val4] at p4
  have dist : (stackPtr b).toNat = (stackPtr a0).toNat := congrArg BitVec.toNat sp
  have e0 := CertStep.ofStep p.here (op21ee p.wide) ⟨p.rip,p.bank.room⟩
    (pinned21ee p.wide) (by decide) (by rw [s0.rip]; decide) s0.step
  have e1 := CertStep.ofStep pb.here (op21f2 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned21f2 p.wide) (by decide) (by rw [s1.rip]; decide) s1.step
  have e2 := CertStep.ofStep p1.here (op21f4 p.wide) ⟨p1.rip,p1.bank.room⟩
    (pinned21f4 p.wide) (by decide) (by rw [s2.rip]; decide) s2.step
  have e3 := CertStep.ofStep p2.here (op21f6 p.wide) ⟨p2.rip,p2.bank.room⟩
    (pinned21f6 p.wide) (by decide) (by rw [s3.rip]; decide) s3.step
  have e4 := CertStep.ofStep p3.here (op21f7 p.wide) ⟨p3.rip,p3.bank.room⟩
    (pinned21f7 p.wide) (by decide) (by rw [s4.rip]; decide) s4.step
  refine ⟨a4,p4,(((((pushWalk p s0 e0).join hb.safe).join (pushWalk pb s1 e1)).join
    (pushWalk p1 s2 e2)).join (pushWalk p2 s3 e3)).join (pushWalk p3 s4 e4),
    (((((pushedSame p s0).trans (unchanged hb.mem)).trans (pushedSame pb s1)).trans
      (pushedSame p1 s2)).trans (pushedSame p2 s3)).trans (pushedSame p3 s4),
    (((((d0.join (.same hb.mem)).join (d1.widen (by omega))).join (d2.widen (by omega))).join (d3.widen (by omega))).join (d4.widen (by omega))),
    (((((f0.then (flags_same hb.mem)).then f1).then f2).then f3).then f4),?_,by omega,?_⟩
  · rw [s4.sp,pushAddr,BitVec.sub_add_cancel,s3.sp,pushAddr,BitVec.sub_add_cancel,s2.sp,pushAddr,BitVec.sub_add_cancel,s1.sp,pushAddr,BitVec.sub_add_cancel,sp,s0.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj
    have ne4 : j ∉ ([4] : List Reg) := by simp at hj ⊢; exact hj.1
    have ne5 : j ≠ 5 := by simp at hj; exact hj.2
    rw [s4.keep j ne4,s3.keep j ne4,s2.keep j ne4,s1.keep j ne4,gb,setReg,ite_eq_right ne5,s0.keep j ne4]

theorem lineLeave (p : Point s 0x2254 14 (lineBank root ra))
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) :
    ∃ t, ReturnPath s t ∧ ReadyToStep t ∧ t.RIP = ra ∧ stackPtr t = stackPtr s + 8 + 8 + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = (dword s 3).setWidth 64 ∧
      gpr t 3 = gpr root 3 ∧ gpr t 14 = gpr root 14 ∧ gpr t 15 = gpr root 15 ∧ gpr t 5 = gpr root 5 ∧
      Keep s t [0,4,3,14,15,5] := by
  obtain ⟨a,ha,ga⟩ := (ProtectedPath.start p.here).edit (op := op2254 p.wide) 0x2256 0
    ((dword s 3).setWidth 64) (pinned2254 p.wide) p.rip rfl rfl
  obtain ⟨b,hb,gb⟩ := ha.edit (op := op2256 p.wide) 0x225a 4
    (gpr a 4 + 8) (pinned2256 p.wide) ha.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 8 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q := p.toFrame.pop hb.ready hb.ip hb.mem sp
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame q
    (c := ⟨0x225a,[0x5b]⟩) (pinned225a p.wide)
    0x225b 3 1 (op225a p.wide).step (op225a p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0x225b,[0x41,0x5e]⟩) (pinned225b p.wide)
    0x225d 14 2 (op225b p.wide).step (op225b p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0x225d,[0x41,0x5f]⟩) (pinned225d p.wide)
    0x225f 15 2 (op225d p.wide).step (op225d p.wide).writes rfl rfl rfl
  obtain ⟨a3,p3,s3⟩ := Launch.Machine.popFrame p2
    (c := ⟨0x225f,[0x5d]⟩) (pinned225f p.wide)
    0x2260 5 1 (op225f p.wide).step (op225f p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (p3.site (c := ⟨0x2260,[0xc3]⟩) (pinned2260 p.wide)) p3.bank.used.1
    (by rw [p3.bank.top]; exact limit) rfl rfl
  have e0 := CertStep.ofStep (savedAt q) (op225a p.wide) ⟨q.rip,q.bank.used.1⟩
    (pinned225a p.wide) (by decide) (by rw [p0.rip]; decide) s0.step
  have e1 := CertStep.ofStep (savedAt p0) (op225b p.wide) ⟨p0.rip,p0.bank.used.1⟩
    (pinned225b p.wide) (by decide) (by rw [p1.rip]; decide) s1.step
  have e2 := CertStep.ofStep (savedAt p1) (op225d p.wide) ⟨p1.rip,p1.bank.used.1⟩
    (pinned225d p.wide) (by decide) (by rw [p2.rip]; decide) s2.step
  have e3 := CertStep.ofStep (savedAt p2) (op225f p.wide) ⟨p2.rip,p2.bank.used.1⟩
    (pinned225f p.wide) (by decide) (by rw [p3.rip]; decide) s3.step
  have back := CertStep.ofStep (savedAt p3) (op2260 p.wide)
    ⟨⟨p3.rip,p3.bank.used.1⟩,by rw [p3.bank.top]; exact limit⟩ (pinned2260 p.wide)
    (by decide) (by rw [last.rip,p3.bank.top]; exact safe.edge _) last.step
  have pops := (((hb.safe.join (fixedStep e0 p0.rip s0.mem)).join
    (fixedStep e1 p1.rip s1.mem)).join (fixedStep e2 p2.rip s2.mem)).join
    (fixedStep e3 p3.rip s3.mem)
  refine ⟨t,(returnStep back last.mem).before pops,
    last.ready,last.rip.trans p3.bank.top,
    by rw [last.rsp,s3.rsp,s2.rsp,s1.rsp,s0.rsp,sp]; rfl,
    (((((last.mem.trans s3.mem).trans s2.mem).trans s1.mem).trans s0.mem).trans hb.mem),
    by rw [last.keep 0 (by decide),s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide),gb,ga]; rfl,
    by rw [last.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set],
    by rw [last.keep 14 (by decide),s3.keep 14 (by decide),s2.keep 14 (by decide),s1.set],
    by rw [last.keep 15 (by decide),s3.keep 15 (by decide),s2.set],
    by rw [last.keep 5 (by decide),s3.set],
    ?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),
    s3.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.2⟩),
    s2.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.1⟩),
    s1.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.1⟩),
    s0.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.1⟩),
    gb,ga]
  simp only [setReg,hj.1,hj.2.1,ite_false]

theorem lineSetup (p : At s 0x21f8) :
    ∃ t, ProtectedPath s t 0x2204 ∧ Keep s t [3,14,15] ∧ gpr t 3 = 0 ∧
      gpr t 14 = lineBuf ∧ gpr t 15 = 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op21f8 p.wide) 0x21fa 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned21f8 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op21fa p.wide) 0x2201 14 lineBuf
    (pinned21fa p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op2201 p.wide) 0x2204 15
    ((dword b 15 ^^^ dword b 15).setWidth 64) (pinned2201 p.wide) pb.ip rfl rfl
  rw [BitVec.xor_self] at ga gt
  refine ⟨t,pt,?_,by rw [gt,gb,ga]; rfl,by rw [gt,gb]; rfl,by rw [gt]; rfl⟩
  intro j off
  rw [gt,gb,ga]
  simp at off
  simp [setReg,off]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
