import Harness.Proofs.ProcessAppSendStack

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n : Nat} {vs : List Word} {xs : Bytes}

theorem sameStack {i j n : Nat} {v : Word} (p : Secure.Point s i (n+1) vs)
    (call : Pushed s t j v) (hi : globalEnd ≤ (stackPtr t).toNat) :
    SameTransport s t := by
  have m := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at m
  exact .above m (Nat.le_trans (by decide) hi)

theorem sameMemory (mem : t.external = s.external) : SameTransport s t :=
  fun x _ => by rw [mem]

variable {ra : Word}

theorem enterDetailed (p : Secure.Point s 0x16fd 13 [ra]) :
    ∃ t, Secure.Point t 0x170b 6 (sendBank s ra) ∧ CleanWalk s t ∧ SameTransport s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 + 8 + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+56 = (stackPtr s).toNat ∧ Keep s t [4,5] ∧
      (stackPtr s = 0x103fef978 → StackWalk s t) := by
  obtain ⟨a0,s0⟩ := (p.here.site (pinned16fd p.wide)).pushReg p.bank.room
    0x16fe 5 1 (op16fd p.wide).step (op16fd p.wide).writes rfl rfl rfl
  obtain ⟨p0,d0,f0,l0⟩ := p.push s0
  obtain ⟨b,hb,gb⟩ := (Path.start p0.here).edit (op := op16fe p.wide) 0x1701 5 (gpr a0 4)
    (pinned16fe p.wide) p0.rip rfl rfl
  have sp : stackPtr b = stackPtr a0 := by change gpr b 4 = _; rw [gb]; rfl
  have pb := p0.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨a1,s1⟩ := (pb.here.site (pinned1701 p.wide)).pushReg pb.bank.room
    0x1703 15 2 (op1701 p.wide).step (op1701 p.wide).writes rfl rfl rfl
  obtain ⟨p1,d1,f1,l1⟩ := pb.push s1
  have val1 : gpr b 15 = gpr s 15 := by
    rw [gb]; exact s0.keep 15 (by decide)
  rw [val1] at p1
  obtain ⟨a2,s2⟩ := (p1.here.site (pinned1703 p.wide)).pushReg p1.bank.room
    0x1705 14 2 (op1703 p.wide).step (op1703 p.wide).writes rfl rfl rfl
  obtain ⟨p2,d2,f2,l2⟩ := p1.push s2
  have val2 : gpr a1 14 = gpr s 14 := by
    rw [s1.keep 14 (by decide),gb]; exact s0.keep 14 (by decide)
  rw [val2] at p2
  obtain ⟨a3,s3⟩ := (p2.here.site (pinned1705 p.wide)).pushReg p2.bank.room
    0x1707 13 2 (op1705 p.wide).step (op1705 p.wide).writes rfl rfl rfl
  obtain ⟨p3,d3,f3,l3⟩ := p2.push s3
  have val3 : gpr a2 13 = gpr s 13 := by
    rw [s2.keep 13 (by decide),s1.keep 13 (by decide),gb]; exact s0.keep 13 (by decide)
  rw [val3] at p3
  obtain ⟨a4,s4⟩ := (p3.here.site (pinned1707 p.wide)).pushReg p3.bank.room
    0x1709 12 2 (op1707 p.wide).step (op1707 p.wide).writes rfl rfl rfl
  obtain ⟨p4,d4,f4,l4⟩ := p3.push s4
  have val4 : gpr a3 12 = gpr s 12 := by
    rw [s3.keep 12 (by decide),s2.keep 12 (by decide),s1.keep 12 (by decide),gb]; exact s0.keep 12 (by decide)
  rw [val4] at p4
  obtain ⟨a5,s5⟩ := (p4.here.site (pinned1709 p.wide)).pushReg p4.bank.room
    0x170a 3 1 (op1709 p.wide).step (op1709 p.wide).writes rfl rfl rfl
  obtain ⟨p5,d5,f5,l5⟩ := p4.push s5
  have val5 : gpr a4 3 = gpr s 3 := by
    rw [s4.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),gb]; exact s0.keep 3 (by decide)
  rw [val5] at p5
  obtain ⟨a6,s6⟩ := (p5.here.site (pinned170a p.wide)).pushReg p5.bank.room
    0x170b 0 1 (op170a p.wide).step (op170a p.wide).writes rfl rfl rfl
  obtain ⟨p6,d6,f6,l6⟩ := p5.push s6
  have val6 : gpr a5 0 = gpr s 0 := by
    rw [s5.keep 0 (by decide),s4.keep 0 (by decide),s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),gb]; exact s0.keep 0 (by decide)
  rw [val6] at p6
  have dist : (stackPtr b).toNat = (stackPtr a0).toNat := congrArg BitVec.toNat sp
  obtain ⟨a0step,edge0,site0⟩ := stackEdge p.here (op16fd p.wide) ⟨p.rip,p.bank.room⟩
    (pinned16fd p.wide) s0.step s0.rip
  have a0same := sameStack p s0 p0.top
  obtain ⟨a1step,edge1,site1⟩ := stackEdge pb.here (op1701 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned1701 p.wide) s1.step s1.rip
  have a1same := sameStack pb s1 p1.top
  obtain ⟨a2step,edge2,site2⟩ := stackEdge p1.here (op1703 p.wide) ⟨p1.rip,p1.bank.room⟩
    (pinned1703 p.wide) s2.step s2.rip
  have a2same := sameStack p1 s2 p2.top
  obtain ⟨a3step,edge3,site3⟩ := stackEdge p2.here (op1705 p.wide) ⟨p2.rip,p2.bank.room⟩
    (pinned1705 p.wide) s3.step s3.rip
  have a3same := sameStack p2 s3 p3.top
  obtain ⟨a4step,edge4,site4⟩ := stackEdge p3.here (op1707 p.wide) ⟨p3.rip,p3.bank.room⟩
    (pinned1707 p.wide) s4.step s4.rip
  have a4same := sameStack p3 s4 p4.top
  obtain ⟨a5step,edge5,site5⟩ := stackEdge p4.here (op1709 p.wide) ⟨p4.rip,p4.bank.room⟩
    (pinned1709 p.wide) s5.step s5.rip
  have a5same := sameStack p4 s5 p5.top
  obtain ⟨a6step,edge6,site6⟩ := stackEdge p5.here (op170a p.wide) ⟨p5.rip,p5.bank.room⟩
    (pinned170a p.wide) s6.step s6.rip
  have a6same := sameStack p5 s6 p6.top
  refine ⟨a6,p6,(((((((a0step.join hb.clean).join a1step).join a2step).join a3step).join a4step).join a5step).join a6step),
    ((((((a0same.trans (sameMemory hb.mem)).trans a1same).trans a2same).trans a3same).trans a4same).trans a5same).trans a6same,
    (((((((d0.join (.same hb.mem)).join (d1.widen (by omega))).join (d2.widen (by omega))).join (d3.widen (by omega))).join (d4.widen (by omega))).join (d5.widen (by omega))).join (d6.widen (by omega))),
    (((((((f0.then (flags_same hb.mem)).then f1).then f2).then f3).then f4).then f5).then f6),?_,by omega,?_,?_⟩
  · rw [s6.sp,pushAddr,BitVec.sub_add_cancel,s5.sp,pushAddr,BitVec.sub_add_cancel,s4.sp,pushAddr,BitVec.sub_add_cancel,s3.sp,pushAddr,BitVec.sub_add_cancel,s2.sp,pushAddr,BitVec.sub_add_cancel,s1.sp,pushAddr,BitVec.sub_add_cancel,sp,s0.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj
    have ne4 : j ∉ ([4] : List Reg) := by simp at hj ⊢; exact hj.1
    have ne5 : j ≠ 5 := by simp at hj; exact hj.2
    rw [s6.keep j ne4,s5.keep j ne4,s4.keep j ne4,s3.keep j ne4,s2.keep j ne4,s1.keep j ne4,
      gb,setReg,ite_eq_right ne5,s0.keep j ne4]
  · intro base
    have origin : (stackPtr s).toNat = 0x103fef978 := by rw [base] <;> rfl
    have st0 := StackWalk.push p s0 edge0 site0 (by unfold Launch.Machine.srcEnd; omega)
    have st1 := StackWalk.push pb s1 edge1 site1 (by unfold Launch.Machine.srcEnd; omega)
    have st2 := StackWalk.push p1 s2 edge2 site2 (by unfold Launch.Machine.srcEnd; omega)
    have st3 := StackWalk.push p2 s3 edge3 site3 (by unfold Launch.Machine.srcEnd; omega)
    have st4 := StackWalk.push p3 s4 edge4 site4 (by unfold Launch.Machine.srcEnd; omega)
    have st5 := StackWalk.push p4 s5 edge5 site5 (by unfold Launch.Machine.srcEnd; omega)
    have st6 := StackWalk.push p5 s6 edge6 site6 (by unfold Launch.Machine.srcEnd; omega)
    exact ((((((st0.join (.same hb.unchanged)).join st1).join st2).join st3).join st4).join st5).join st6

theorem enter (p : Secure.Point s 0x16fd 13 [ra]) :
    ∃ t, Secure.Point t 0x170b 6 (sendBank s ra) ∧ CleanWalk s t ∧ SameTransport s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 + 8 + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+56 = (stackPtr s).toNat ∧ Keep s t [4,5] := by
  obtain ⟨t,point,walk,same,delta,flags,sp,dist,keep,_⟩ := enterDetailed p
  exact ⟨t,point,walk,same,delta,flags,sp,dist,keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
