import Harness.Proofs.ServiceWallTimeProtected

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {i j k n : Nat}
    {vs : List Word} {v a ra x : Word} {value : Clock.Reading}

variable [StackModel σ]

theorem enter [Separate σ] (p : Point s 0xf8e 7 [ra]) :
    ∃ t, Point t 0xf95 4 (wallBank s ra) ∧ ProtectedWalk s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+24 = (stackPtr s).toNat ∧ gpr t 5 = stackPtr s - 8 ∧ Keep s t [4,5] ∧
      (ZeroArena s.external → ZeroArena t.external) ∧ SameTransport s t := by
  obtain ⟨a0,s0⟩ := (p.here.site (pinnedf8e p.wide)).pushReg p.bank.room
    0xf8f 5 1 (opf8e p.wide).step (opf8e p.wide).writes rfl rfl rfl
  obtain ⟨p0,d0,f0,l0⟩ := p.push s0
  obtain ⟨b,hb,gb⟩ := (ProtectedPath.start p0.here).edit (op := opf8f p.wide) 0xf92 5 (gpr a0 4)
    (pinnedf8f p.wide) p0.rip rfl rfl
  have sp : stackPtr b = stackPtr a0 := by change gpr b 4 = _; rw [gb]; rfl
  have pb := p0.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨a1,s1⟩ := (pb.here.site (pinnedf92 p.wide)).pushReg pb.bank.room
    0xf94 14 2 (opf92 p.wide).step (opf92 p.wide).writes rfl rfl rfl
  obtain ⟨p1,d1,f1,l1⟩ := pb.push s1
  have val1 : gpr b 14 = gpr s 14 := by
    rw [gb]; exact s0.keep 14 (by decide)
  rw [val1] at p1
  obtain ⟨a2,s2⟩ := (p1.here.site (pinnedf94 p.wide)).pushReg p1.bank.room
    0xf95 3 1 (opf94 p.wide).step (opf94 p.wide).writes rfl rfl rfl
  obtain ⟨p2,d2,f2,l2⟩ := p1.push s2
  have val2 : gpr a1 3 = gpr s 3 := by
    rw [s1.keep 3 (by decide),gb]; exact s0.keep 3 (by decide)
  rw [val2] at p2
  have dist : (stackPtr b).toNat = (stackPtr a0).toNat := congrArg BitVec.toNat sp
  have e₀ := CertStep.ofStep p.here (opf8e p.wide) ⟨p.rip,p.bank.room⟩
    (pinnedf8e p.wide) (by decide) (by rw [s0.rip]; decide) s0.step
  have e₁ := CertStep.ofStep pb.here (opf92 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinnedf92 p.wide) (by decide) (by rw [s1.rip]; decide) s1.step
  have e₂ := CertStep.ofStep p1.here (opf94 p.wide) ⟨p1.rip,p1.bank.room⟩
    (pinnedf94 p.wide) (by decide) (by rw [s2.rip]; decide) s2.step
  have m₀ := Binary.store s0.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  have m₁ := Binary.store s1.mem (Nat.le_trans pb.bank.room.low MemoryLayout.limit_le)
  have m₂ := Binary.store s2.mem (Nat.le_trans p1.bank.room.low MemoryLayout.limit_le)
  rw [← s0.sp] at m₀
  rw [← s1.sp] at m₁
  rw [← s2.sp] at m₂
  have first := ProtectedWalk.one e₀ (stack m₀ p0.top) (target p0.rip)
  have second := ProtectedWalk.one e₁ (stack m₁ p1.top) (target p1.rip)
  have third := ProtectedWalk.one e₂ (stack m₂ p2.top) (target p2.rip)
  refine ⟨a2,p2,first.join (hb.safe.join (second.join third)),
    (((d0.join (.same hb.mem)).join (d1.widen (by omega))).join (d2.widen (by omega))),
    (((f0.then (flags_same hb.mem)).then f1).then f2),?_,by omega,?_,?_,?_,?_⟩
  · rw [s2.sp,pushAddr,BitVec.sub_add_cancel,s1.sp,pushAddr,BitVec.sub_add_cancel,sp,s0.sp,pushAddr,BitVec.sub_add_cancel]
  · rw [s2.keep 5 (by decide),s1.keep 5 (by decide),gb]; exact s0.sp
  · intro j hj
    have ne4 : j ∉ ([4] : List Reg) := by simp at hj ⊢; exact hj.1
    have ne5 : j ≠ 5 := by simp at hj; exact hj.2
    rw [s2.keep j ne4,s1.keep j ne4,gb,setReg,ite_eq_right ne5,s0.keep j ne4]
  · intro z
    have z0 := arenaPush p s0 z
    have zb : ZeroArena b.external := by rw [hb.mem]; exact z0
    have z1 := arenaPush pb s1 zb
    have z2 := arenaPush p1 s2 z1
    exact z2
  · have same : SameTransport a0 b := fun x _ => by rw [hb.mem]
    exact (((SameTransport.above m₀ (Nat.le_trans (by decide) p0.top)).trans same).trans
      (.above m₁ (Nat.le_trans (by decide) p1.top))).trans
        (.above m₂ (Nat.le_trans (by decide) p2.top))

theorem leave (p : Launch.Machine.Frame s 0xffb n (wallBank root ra))
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra) (ok : ReturnTarget ra) :
    ∃ t, ProtectedWalk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧ stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 0 ∧
      gpr t 3 = gpr root 3 ∧ gpr t 14 = gpr root 14 ∧ gpr t 5 = gpr root 5 ∧
      Keep s t [0,4,3,14,5] := by
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame p
    (c := ⟨0xffb,[0x5b]⟩) (pinnedffb p.wide)
    0xffc 3 1 (opffb p.wide).step (opffb p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0xffc,[0x41,0x5e]⟩) (pinnedffc p.wide)
    0xffe 14 2 (opffc p.wide).step (opffc p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0xffe,[0x5d]⟩) (pinnedffe p.wide)
    0xfff 5 1 (opffe p.wide).step (opffe p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (p2.site (c := ⟨0xfff,[0xc3]⟩) (pinnedfff p.wide)) p2.bank.used.1
    (by rw [p2.bank.top]; exact limit) rfl rfl
  have h : At s 0xffb := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have h₀ : At a0 0xffc := ⟨p0.mapped,p0.ready,p0.wide,p0.rip⟩
  have h₁ : At a1 0xffe := ⟨p1.mapped,p1.ready,p1.wide,p1.rip⟩
  have h₂ : At a2 0xfff := ⟨p2.mapped,p2.ready,p2.wide,p2.rip⟩
  have e₀ := CertStep.ofStep h (opffb p.wide) ⟨p.rip,p.bank.used.1⟩
    (pinnedffb p.wide) (by decide) (by rw [p0.rip]; decide) s0.step
  have e₁ := CertStep.ofStep h₀ (opffc p.wide) ⟨p0.rip,p0.bank.used.1⟩
    (pinnedffc p.wide) (by decide) (by rw [p1.rip]; decide) s1.step
  have e₂ := CertStep.ofStep h₁ (opffe p.wide) ⟨p1.rip,p1.bank.used.1⟩
    (pinnedffe p.wide) (by decide) (by rw [p2.rip]; decide) s2.step
  have e₃ := CertStep.ofStep h₂ (opfff p.wide)
    ⟨⟨p2.rip,p2.bank.used.1⟩,by rw [p2.bank.top]; exact limit⟩
    (pinnedfff p.wide) (by decide) (by rw [last.rip,p2.bank.top]; exact safe.edge _) last.step
  have first := ProtectedWalk.one e₀ (unchanged s0.mem) (target p0.rip)
  have second := ProtectedWalk.one e₁ (unchanged s1.mem) (target p1.rip)
  have third := ProtectedWalk.one e₂ (unchanged s2.mem) (target p2.rip)
  have back := ProtectedWalk.one e₃ (unchanged last.mem) (target (last.rip.trans p2.bank.top) ok)
  refine ⟨t,first.join (second.join (third.join back)),last.ready,last.rip.trans p2.bank.top,
    by rw [last.rsp,s2.rsp,s1.rsp,s0.rsp]; rfl,
    (((last.mem.trans s2.mem).trans s1.mem).trans s0.mem),
    by rw [last.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide)],
    by rw [last.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set],
    by rw [last.keep 14 (by decide),s2.keep 14 (by decide),s1.set],
    by rw [last.keep 5 (by decide),s2.set],
    ?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),
    s2.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2⟩),
    s1.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.1⟩),
    s0.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.1⟩)]

omit [StackModel σ] in
theorem prepare (p : Point s 0xf95 4 vs) (bp : gpr s 5 = stackPtr s + 8 + 8) :
    ∃ t, Point t 0xfa3 2 [] ∧ ProtectedWalk s t ∧ t.external = s.external ∧
      stackPtr t = stackPtr s - 16 ∧ gpr t 7 = stackPtr t ∧ gpr t 14 = stackPtr t ∧
      gpr t 3 = gpr s 7 ∧ Keep s t [3,4,7,14] ∧
      DataWritable t (stackPtr t) 8 ∧ DataWritable t (stackPtr t + 8) 8 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p.here).edit (op := opf95 p.wide) 0xf99 4
    (gpr s 4 - 16) (pinnedf95 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opf99 p.wide) 0xf9c 3 (gpr a 7)
    (pinnedf99 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opf9c p.wide) 0xfa0 14 (gpr b 5 + (-32#64))
    (pinnedf9c p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opfa0 p.wide) 0xfa3 7 (gpr c 14)
    (pinnedfa0 p.wide) pc.ip rfl rfl
  have sp : stackPtr t = stackPtr s - 16 := by
    change gpr t 4 = _
    rw [gt,gc,gb,ga]; rfl
  have ptr : gpr c 14 = stackPtr t := by
    rw [sp,gc,gb,ga]
    change gpr s 5 + (-32#64) = _
    rw [bp,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have z : stackPtr t = stackPtr s - 8 - 8 := by rw [sp,BitVec.sub_sub]; rfl
  have high : globalEnd + 8*2 ≤ (stackPtr t).toNat := by
    have := p.high
    rw [sp,BitVec.toNat_sub_of_le (by change 16 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat-16; omega
  have ch : Binary.Change s t 0 0 := .still pt.mem
  refine ⟨t,⟨⟨pt.mapped,p.wide,pt.ready,pt.ip,?_,trivial⟩,high,p.acc.next ch⟩,pt.safe,pt.mem,
    sp,by rw [gt]; exact ptr,by rw [gt]; exact ptr,by rw [gt,gc,gb,ga]; rfl,?_,?_,?_⟩
  · rw [z]; exact p.bank.free.2.2.2.2.2.2.move ch
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,ite_false]
  · rw [z]; exact ch.write p.bank.free.2.2.2.2.1
  · rw [z,BitVec.sub_add_cancel]; exact ch.write p.bank.free.2.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
