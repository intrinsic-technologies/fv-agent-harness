import Kernel.Proofs.NicAdminSubmitClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {s a ret dst p : Addr} {i j h : Nat} {cmd : ByteArray}

abbrev ReplyBuffer (s dst : Addr) : Prop :=
  s.toNat+8 ≤ dst.toNat ∧ dst.toNat+64 ≤ 0x1240000

omit [Kernel.Proofs.NetworkConfig] in
theorem ReplyBuffer.inside (buf : ReplyBuffer s dst) (hs : Slot s) :
    Inside Workspace dst 64 := by
  have lo : 0x1220000 ≤ s.toNat := by rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨sep,top⟩ := buf
  exact ⟨by omega,by omega,fun _ hl hr => .inr (.inl ⟨by omega,by omega⟩)⟩

def ReturnKept (w : InitialWorld) (s a dst p : Addr) :=
  NicAdmin.Protected w p ∧ ¬ Window (s-96).toNat 96 p ∧ preserved a p ∧
    ¬ Window dst.toNat 64 p ∧ ¬ Window 0x62a9e0 2 p

def PollKept (w : InitialWorld) (s dst p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window (s-96).toNat 48 p ∧ ¬ Window dst.toNat 64 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Slot.regions (hs : Slot s) :
    (s-96).toNat+48 = (s-48).toNat ∧ (s-48).toNat+48 = s.toNat ∧
      s.toNat+8 ≤ 0x1240000 := by
  rcases hs with rfl | rfl | rfl <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnKept.entry (hp : ReturnKept w s a dst p) (hs : Slot s) : Kept w s a p := by
  refine ⟨hp.1.1,?_,hp.2.2.1⟩
  have := hs.regions.1
  have skip := hp.2.1
  unfold Window at skip ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnKept.poll (hp : ReturnKept w s a dst p) : PollKept w s dst p := by
  refine ⟨hp.1.1,?_,hp.2.2.2.1⟩
  have skip := hp.2.1
  unfold Window at skip ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PollKept.clock (hp : PollKept w s dst p) : ClockKept w s p := by
  refine ⟨hp.1,?_⟩
  have skip := hp.2.1
  unfold Window at skip ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Slot.savedByte (hs : Slot s) (hw : valid w) (hp : Window (s-48).toNat 56 p) :
    NicAdmin.Protected w p ∧ TailKept w p := by
  have := hs.clock.1
  have := hs.regions
  unfold Window at hp
  have safe := NicExec.protectedOfWorkspace (p := p) hw (.inr (.inl ⟨by omega,by omega⟩))
  refine ⟨safe,safe.1,?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PollKept.saves (hw : valid w) (hs : Slot s) (buf : ReplyBuffer s dst)
    (hp : Window (s-48).toNat 56 p) : PollKept w s dst p := by
  refine ⟨(hs.savedByte hw hp).1.1,?_,?_⟩
  all_goals
    have := hs.regions
    have := buf.1
    unfold Window at hp ⊢
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PollKept.tail (hw : valid w) (hs : Slot s) (buf : ReplyBuffer s dst) :
    Inside (PollKept w s dst) 0x62a9e0 2 := by
  have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
  refine ⟨area.1,area.2.1,fun p lo hi => ?_⟩
  refine ⟨(NicExec.protectedOfWorkspace hw (area.2.2 p lo hi)).1,?_,?_⟩
  all_goals
    have := hs.clock.1
    have := hs.regions
    have := buf.1
    simp only [BitVec.reduceToNat] at hi
    unfold Window
    omega

structure PollSaved (w : InitialWorld) (e : PlatformEnv) (s a dst ret : Addr) (h : Nat)
    (b x : PlatformState) : Prop where
  ready : NicBar.Ready w e x
  sp : x.cpu.GPR[4] = s-(72 : Addr)
  bp : x.cpu.GPR[5] = s-(8 : Addr)
  owner : x.cpu.GPR[3] = 1
  limit : x.cpu.GPR[15] = b.cpu.GPR[2]
  keep : Across b.cpu.GPR x.cpu.GPR
  saved : Saved s ret b.cpu.GPR x.cpu.external
  tail : memLoad x.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1)
  strings : StringStep b x
  frame : Frame (ReturnKept w s a dst) b.cpu.external x.cpu.external

theorem PollSaved.next (pre : PollSaved w e s a dst ret h b x) (hs : Slot s)
    (buf : ReplyBuffer s dst) (ready : NicBar.Ready w e y) (str : StringStep x y)
    (regs : KeepsRegs [0,1,2,6,7,8,12,13,14] x.cpu.GPR y.cpu.GPR)
    (fr : Frame (PollKept w s dst) x.cpu.external y.cpu.external) :
    PollSaved w e s a dst ret h b y := by
  have hw := ready.cpu.world
  exact ⟨ready,(regs 4 (by decide) (by decide)).trans pre.sp,
    (regs 5 (by decide) (by decide)).trans pre.bp,
    (regs 3 (by decide) (by decide)).trans pre.owner,
    (regs 15 (by decide) (by decide)).trans pre.limit,pre.keep.trans (regs.mono (by simp)),
    pre.saved.frame hs (fr.mono fun _ => PollKept.saves hw hs buf),
    (fr.load (n := 16) (PollKept.tail hw hs buf)).trans pre.tail,
    pre.strings.trans str,pre.frame.trans (fr.mono fun _ hp => hp.poll)⟩

theorem PollSaved.clock {next : Addr} (pre : PollSaved w e s a dst ret h b x)
    (hs : Slot s) (buf : ReplyBuffer s dst) (out : Clocked w e s next x y) :
    PollSaved w e s a dst ret h b y :=
  pre.next hs buf out.ready out.strings (out.keep.mono (by simp))
    (out.frame.mono fun _ hp => hp.clock)

theorem Signalled.saved (out : Signalled w e sig s a ret h cmd i b j x) (hs : Slot s)
    (dst : Addr) : PollSaved w e s a dst ret h b x := by
  obtain ⟨_,c,_,_,bell,_,_,sent⟩ := out.atBell
  have hw := sent.ready.cpu.world
  have regs : KeepsRegs [0,1] c.cpu.GPR x.cpu.GPR := by rw [sent.regs]; exact bell.keep
  have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
  refine ⟨sent.ready,(regs 4 (by decide) (by decide)).trans bell.pre.sp,
    (regs 5 (by decide) (by decide)).trans bell.pre.bp,
    (regs 3 (by decide) (by decide)).trans bell.pre.owner,
    (regs 15 (by decide) (by decide)).trans bell.pre.limit,
    bell.pre.keep.trans (regs.mono (by simp)),bell.pre.saved.frame hs ?_,
    (sent.frame.load (n := 16) (area.mono fun _ => NicExec.protectedOfWorkspace hw)).trans bell.tail,
    bell.strings.trans sent.strings,?_⟩
  · exact (bell.frame.mono fun _ hp => (hs.savedByte hw hp).2).trans
      (sent.frame.mono fun _ hp => (hs.savedByte hw hp).1)
  · exact (bell.pre.kept.mono fun _ hp => hp.entry hs).trans
      ((bell.frame.mono fun _ hp => ⟨hp.1.1,hp.2.2.2.2⟩).trans
        (sent.frame.mono fun _ hp => hp.1))

theorem Signalled.arguments (out : Signalled w e sig s a ret h cmd i b j x)
    (call : Clocked w e s 0x209e1b x y) :
    y.cpu.GPR[12] = b.cpu.GPR[6] ∧ y.cpu.GPR[13] = bump h ∧
      y.cpu.GPR[14] = (b.cpu.GPR[1].setWidth 32).setWidth 64 := by
  obtain ⟨_,_,_,_,bell,_,_,sent⟩ := out.atBell
  exact ⟨by rw [call.keep 12 (by decide) (by decide),sent.regs,
      bell.keep 12 (by decide) (by decide),bell.pre.reply],
    by rw [call.keep 13 (by decide) (by decide),sent.regs,
      bell.keep 13 (by decide) (by decide),bell.pre.tag],
    by rw [call.keep 14 (by decide) (by decide),sent.regs,
      bell.keep 14 (by decide) (by decide),bell.pre.count]⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
