import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportAppEntrySpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s : Slot.CPU}

theorem unchanged {u : Slot.CPU} (eq : u.external = s.external) : SameTransport s u :=
  fun _ _ => by rw [eq]

theorem stackWrite {u : Slot.CPU} {i j d : Nat} {vs : List Word} {v : Word}
    (p : Point s i (d+1) vs) (st : Pushed s u j v) : SameTransport s u := by
  have bytes := Binary.store st.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← st.sp] at bytes
  exact SameTransport.above bytes (Nat.le_trans (by decide : deadlineAddr.toNat ≤ globalEnd)
    (p.push st).1.top)

theorem protectedAt {u : Slot.CPU} {i : Nat} (ip : u.RIP = pcAt i)
    (ok : ProtectedOffset i := by decide) : ProtectedTarget u := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨ok.1,ok.2.1,fun eq => (ok.2.2 eq).elim⟩

theorem privatePush {u : Slot.CPU} {i j d : Nat} {vs : List Word} {v : Word}
    (p : Point s i (d+1) vs) (st : Pushed s u j v) : ProtectedWrite s u := by
  have bytes := Binary.store st.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← st.sp] at bytes
  have high := (p.push st).1.top
  exact ⟨Code.preserve bytes (.inr (Nat.le_trans (by decide : Launch.Machine.dstEnd ≤ globalEnd)
    high)) (.inr high),.stack bytes high⟩

theorem protectedPush [zone : SiteScope] {u : Slot.CPU} {i j d : Nat} {vs : List Word} {v : Word}
    (p : Point s i (d+1) vs) (st : Pushed s u j v) (edge : CertStep s u)
    (ok : ProtectedOffset j := by decide) : ProtectedWalk s u :=
  .one edge (privatePush p st) (protectedAt st.rip ok)

theorem enterStack {ra : Word} (p : Point s 0x1325 17 [ra]) :
    ∃ t, Point t 0x1332 11 (startBank s ra) ∧ ProtectedWalk s t ∧ SameTransport s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+48 = (stackPtr s).toNat ∧ gpr t 5 = stackPtr s - 8 ∧ Keep s t [4,5] ∧
      (ZeroArena s.external → ZeroArena t.external) := by
  obtain ⟨a0,s0⟩ := (p.here.site (pinned1325 p.wide)).pushReg p.bank.room
    0x1326 5 1 (op1325 p.wide).step (op1325 p.wide).writes rfl rfl rfl
  obtain ⟨p0,d0,f0,l0⟩ := p.push s0
  obtain ⟨b,hb,gb⟩ := (ProtectedPath.start p0.here).edit (op := op1326 p.wide) 0x1329 5 (gpr a0 4)
    (pinned1326 p.wide) p0.rip rfl rfl
  have sp : stackPtr b = stackPtr a0 := by change gpr b 4 = _; rw [gb]; rfl
  have pb := p0.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨a1,s1⟩ := (pb.here.site (pinned1329 p.wide)).pushReg pb.bank.room
    0x132b 15 2 (op1329 p.wide).step (op1329 p.wide).writes rfl rfl rfl
  obtain ⟨p1,d1,f1,l1⟩ := pb.push s1
  have val1 : gpr b 15 = gpr s 15 := by
    rw [gb]; exact s0.keep 15 (by decide)
  rw [val1] at p1
  obtain ⟨a2,s2⟩ := (p1.here.site (pinned132b p.wide)).pushReg p1.bank.room
    0x132d 14 2 (op132b p.wide).step (op132b p.wide).writes rfl rfl rfl
  obtain ⟨p2,d2,f2,l2⟩ := p1.push s2
  have val2 : gpr a1 14 = gpr s 14 := by
    rw [s1.keep 14 (by decide),gb]; exact s0.keep 14 (by decide)
  rw [val2] at p2
  obtain ⟨a3,s3⟩ := (p2.here.site (pinned132d p.wide)).pushReg p2.bank.room
    0x132f 13 2 (op132d p.wide).step (op132d p.wide).writes rfl rfl rfl
  obtain ⟨p3,d3,f3,l3⟩ := p2.push s3
  have val3 : gpr a2 13 = gpr s 13 := by
    rw [s2.keep 13 (by decide),s1.keep 13 (by decide),gb]; exact s0.keep 13 (by decide)
  rw [val3] at p3
  obtain ⟨a4,s4⟩ := (p3.here.site (pinned132f p.wide)).pushReg p3.bank.room
    0x1331 12 2 (op132f p.wide).step (op132f p.wide).writes rfl rfl rfl
  obtain ⟨p4,d4,f4,l4⟩ := p3.push s4
  have val4 : gpr a3 12 = gpr s 12 := by
    rw [s3.keep 12 (by decide),s2.keep 12 (by decide),s1.keep 12 (by decide),gb]; exact s0.keep 12 (by decide)
  rw [val4] at p4
  obtain ⟨a5,s5⟩ := (p4.here.site (pinned1331 p.wide)).pushReg p4.bank.room
    0x1332 3 1 (op1331 p.wide).step (op1331 p.wide).writes rfl rfl rfl
  obtain ⟨p5,d5,f5,l5⟩ := p4.push s5
  have val5 : gpr a4 3 = gpr s 3 := by
    rw [s4.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),gb]; exact s0.keep 3 (by decide)
  rw [val5] at p5
  have dist : (stackPtr b).toNat = (stackPtr a0).toNat := congrArg BitVec.toNat sp
  have e0 := CertStep.ofStep p.here (op1325 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned1325 p.wide) (by decide) (by rw [s0.rip]; decide) s0.step
  have e1 := CertStep.ofStep pb.here (op1329 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned1329 p.wide) (by decide) (by rw [s1.rip]; decide) s1.step
  have e2 := CertStep.ofStep p1.here (op132b p.wide) ⟨p1.rip,p1.bank.room⟩
    (pinned132b p.wide) (by decide) (by rw [s2.rip]; decide) s2.step
  have e3 := CertStep.ofStep p2.here (op132d p.wide) ⟨p2.rip,p2.bank.room⟩
    (pinned132d p.wide) (by decide) (by rw [s3.rip]; decide) s3.step
  have e4 := CertStep.ofStep p3.here (op132f p.wide) ⟨p3.rip,p3.bank.room⟩
    (pinned132f p.wide) (by decide) (by rw [s4.rip]; decide) s4.step
  have e5 := CertStep.ofStep p4.here (op1331 p.wide) ⟨p4.rip,p4.bank.room⟩
    (pinned1331 p.wide) (by decide) (by rw [s5.rip]; decide) s5.step
  have walk := (protectedPush p s0 e0).join (hb.safe.join
    ((protectedPush pb s1 e1).join ((protectedPush p1 s2 e2).join
      ((protectedPush p2 s3 e3).join ((protectedPush p3 s4 e4).join (protectedPush p4 s5 e5))))))
  have same := (stackWrite p s0).trans ((unchanged hb.mem).trans
    ((stackWrite pb s1).trans ((stackWrite p1 s2).trans ((stackWrite p2 s3).trans
      ((stackWrite p3 s4).trans (stackWrite p4 s5))))))
  refine ⟨a5,p5,walk,same,
    ((((((d0.join (.same hb.mem)).join (d1.widen (by omega))).join (d2.widen (by omega))).join (d3.widen (by omega))).join (d4.widen (by omega))).join (d5.widen (by omega))),
    ((((((f0.then (flags_same hb.mem)).then f1).then f2).then f3).then f4).then f5),?_,by omega,?_,?_,?_⟩
  · rw [s5.sp,pushAddr,BitVec.sub_add_cancel,s4.sp,pushAddr,BitVec.sub_add_cancel,s3.sp,pushAddr,BitVec.sub_add_cancel,s2.sp,pushAddr,BitVec.sub_add_cancel,s1.sp,pushAddr,BitVec.sub_add_cancel,sp,s0.sp,pushAddr,BitVec.sub_add_cancel]
  · rw [s5.keep 5 (by decide),s4.keep 5 (by decide),s3.keep 5 (by decide),s2.keep 5 (by decide),s1.keep 5 (by decide),gb]; exact s0.sp
  · intro j hj
    have ne4 : j ∉ ([4] : List Reg) := by simp at hj ⊢; exact hj.1
    have ne5 : j ≠ 5 := by simp at hj; exact hj.2
    rw [s5.keep j ne4,s4.keep j ne4,s3.keep j ne4,s2.keep j ne4,s1.keep j ne4,gb,setReg,ite_eq_right ne5,s0.keep j ne4]
  · intro z
    have z0 := arenaPush p s0 z
    have zb : ZeroArena b.external := by rw [hb.mem]; exact z0
    have z1 := arenaPush pb s1 zb
    have z2 := arenaPush p1 s2 z1
    have z3 := arenaPush p2 s3 z2
    have z4 := arenaPush p3 s4 z3
    have z5 := arenaPush p4 s5 z4
    exact z5

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
