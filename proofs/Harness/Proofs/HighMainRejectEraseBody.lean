import Harness.Proofs.HighMainRejectEraseLoop
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (nextPc)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section Scoped
attribute [local instance] SiteScope.noFill

theorem eraseBodyNoFill : EraseBody := by
  intro s x n j p limit safe ordinary space positive cut high apart dst len
  have entry : At s 0x18cc := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,push⟩ := (entry.site (pinned18cc p.wide)).pushReg p.bank.room
    0x18cd 5 1 (op18cc p.wide).step (op18cc p.wide).writes rfl rfl rfl
  obtain ⟨pa,sa⟩ := Launch.Machine.pushFrameStep p push.step push.ready push.rip push.keep
    push.sp push.slot push.mem
  have first := CertStep.ofStep entry (op18cc p.wide) ⟨p.rip,p.bank.room⟩
    (pinned18cc p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have dist : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
  have stack : Binary.Change s a ((stackPtr s).toNat - 8) (stackPtr s).toNat := by
    have st := Binary.store push.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
    rw [← push.sp] at st
    apply st.expand (by omega)
    change (stackPtr a).toNat + 8 ≤ _
    exact Nat.le_of_eq dist
  obtain ⟨b,pb,start⟩ := Erase.enterErase pa ((push.keep 7 (by decide)).trans dst)
    (by rw [push.keep 6 (by decide),len]) positive
  have ch : Binary.Change s b floor (stackPtr s).toNat := sa.delta.then (.still pb.mem)
  obtain ⟨d,pd,done,md,bytes⟩ := Erase.eraseLoop start (space.move ch) cut
    (by change x.toNat+n ≤ (stackPtr a).toNat ∨ (stackPtr a).toNat+8*2 ≤ x.toNat; omega)
  have pos := done.pos
  rw [nextPc,ite_eq_left rfl] at pos
  obtain ⟨e,pe,re⟩ := Launch.Machine.popFrame pos
    (c := ⟨0x18e3,[0x5d]⟩) (pinned18e3 p.wide)
    0x18e4 5 1 (op18e3 p.wide).step (op18e3 p.wide).writes rfl rfl rfl
  have pre : At d 0x18e3 := ⟨pos.mapped,pos.ready,p.wide,pos.rip⟩
  have pop := CertStep.ofStep pre (op18e3 p.wide) ⟨pos.rip,pos.bank.used.1⟩
    (pinned18e3 p.wide) (by decide) (by rw [pe.rip]; decide) re.step
  have target := Nat.lt_of_lt_of_le limit p.wide
  obtain ⟨t,last⟩ := ret (pe.site (c := ⟨0x18e4,[0xc3]⟩) (pinned18e4 p.wide))
    pe.bank.used.1 (by rw [pe.bank.top]; exact target) rfl rfl
  have endAt : At e 0x18e4 := ⟨pe.mapped,pe.ready,p.wide,pe.rip⟩
  have retStep := CertStep.ofStep endAt (op18e4 p.wide)
    ⟨⟨pe.rip,pe.bank.used.1⟩,by rw [pe.bank.top]; exact target⟩ (pinned18e4 p.wide)
    (by decide) (by rw [last.rip,pe.bank.top]; exact safe.edge _) last.step
  have sp : stackPtr d = stackPtr a := done.saved 4 (by decide)
  have rsp : stackPtr e = stackPtr s := by rw [re.rsp,sp]; exact sa.one
  have kept : Kept s e := by
    intro i m
    by_cases bp : i = 5
    · subst i; exact re.set
    have ne := untouchedSP m
    have nz : i ≠ 0 := (show ∀ i ∈ preserved, i ≠ 0 by decide) i m
    exact (re.keep i (by simp; exact ⟨ne,bp⟩)).trans
      ((done.saved i (by simp; exact ⟨nz,bp⟩)).trans (singleKept sa.saved _ m))
  have same := last.mem.trans re.mem
  refine ⟨t,?_,⟨last.ready,(last.rip.trans pe.bank.top).trans p.bank.top.symm,
    by rw [last.rsp,rsp],thenKept kept (singleKept last.keep),
    ⟨b,ch,md.then (.still same)⟩,by rw [same]; exact bytes⟩,
    b,stack.then (.still pb.mem),md.then (.still same)⟩
  have ordinaryAt {u : Slot.CPU} {i : Nat} (ip : u.RIP = pcAt i)
      (ok : ProtectedOffset i) : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [ip]
    exact ⟨ok.1,ok.2.1,fun eq => (ok.2.2 eq).elim⟩
  refine .cons first (.inl (ProtectedWrite.stack stack (by omega))) (ordinaryAt push.rip (by decide))
    ((EraseWalk.ordinary pb.safe).join (pd.join ?_))
  exact .cons pop (.inl (.still re.mem)) (ordinaryAt pe.rip (by decide))
    (.cons retStep (.inl (.still last.mem))
      (ordinaryAt (last.rip.trans pe.bank.top) ordinary) (.nil _))

end Scoped

private theorem ordinaryErase {x : Word} {n : Nat} {s t : Slot.CPU}
    (h : EraseWalk (zone := SiteScope.noFill) x n s t) : EraseWalk x n s t := by
  induction h with
  | nil => exact .nil _
  | cons step effect target _ ih =>
    exact .cons (CleanProtectedWalk.step step) effect target ih

theorem eraseBody : EraseBody := by
  intro s x n j p limit safe ordinary space positive cut high apart dst len
  obtain ⟨t,walk,finish,delta⟩ :=
    eraseBodyNoFill p limit safe ordinary space positive cut high apart dst len
  exact ⟨t,ordinaryErase walk,finish,delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
