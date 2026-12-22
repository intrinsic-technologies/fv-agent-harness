import Kernel.Proofs.NicAdminSubmitScratch
import Kernel.Proofs.NicAdminSubmitReturned

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {s a dst ret p : Addr} {i j k h : Nat} {cmd : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem Slot.scratchBounds (hs : Slot s) :
    (s-96).toNat+32 = (s-64).toNat ∧ (s-64).toNat+8 = (s-56).toNat := by
  rcases hs with rfl | rfl | rfl <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Slot.scratchArea (hs : Slot s) (hw : valid w) :
    Inside (ClockKept w s) (s-64) 8 ∧ Inside (ClockKept w s) (s-56) 8 := by
  have left := hs.clock.1
  have top := hs.regions
  have mid := hs.scratchBounds
  constructor
  all_goals
    refine ⟨by omega,by omega,fun p lo hi => ?_⟩
    refine ⟨Inputs.stable hw (.inl (.inr (.inl ⟨by omega,by omega⟩))),?_⟩
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PollKept.frequency (hw : valid w) (hs : Slot s) (buf : ReplyBuffer s dst) :
    Inside (PollKept w s dst) 0x20d200 8 := by
  have := hs.clock.1
  have := hs.regions
  have := buf.1
  refine ⟨by decide,by decide,fun p lo hi => ?_⟩
  refine ⟨Inputs.stable hw (NanoTime.mhz_input.2.2 p lo hi),?_,?_⟩
  all_goals
    simp only [BitVec.reduceToNat] at hi
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PollKept.tables (hw : valid w) (hs : Slot s) (buf : ReplyBuffer s dst)
    (hp : BootPT.area p) : PollKept w s dst p := by
  have := hs.regions
  have := buf.2
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_,?_⟩
  all_goals
    unfold BootPT.area at hp
    unfold Window
    omega

structure PollAt (w : InitialWorld) (e : PlatformEnv) (s a dst ret : Addr) (h : Nat)
    (b x : PlatformState) : Prop extends PollSaved w e s a dst ret h b x where
  hs : Slot s
  buf : ReplyBuffer s dst
  polling : DmaRun.Polling h x
  nz : NanoTime.mhz x.cpu.external ≠ 0
  addr : x.cpu.GPR[12] = bump (slot h) + (3 : Addr)
  ptr : memLoad x.cpu.external (s-64) 64 = dst
  tag : memLoad x.cpu.external (s-56) 64 = bump h

theorem PollAt.advance (pre : PollAt w e s a dst ret h b x)
    (ready : NicBar.Ready w e y) (str : StringStep x y) (poll : DmaRun.Polling h y)
    (regs : KeepsRegs [0,1,2,6,14] x.cpu.GPR y.cpu.GPR)
    (fr : Frame (ClockKept w s) x.cpu.external y.cpu.external) :
    PollAt w e s a dst ret h b y := by
  have hw := ready.cpu.world
  have area := pre.hs.scratchArea hw
  have kept : Frame (PollKept w s dst) x.cpu.external y.cpu.external :=
    fr.mono fun _ hp => hp.clock
  refine ⟨pre.toPollSaved.next pre.hs pre.buf ready str (regs.mono (by simp)) kept,
    pre.hs,pre.buf,poll,?_,(regs 12 (by decide) (by decide)).trans pre.addr,
    (fr.load (n := 64) area.1).trans pre.ptr,(fr.load (n := 64) area.2).trans pre.tag⟩
  unfold NanoTime.mhz
  rw [kept.load (n := 64) (PollKept.frequency hw pre.hs pre.buf)]
  exact pre.nz

theorem PollAt.ordinary (pre : PollAt w e s a dst ret h b x)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y)
    (str : StringStep x y) (live : Live.Ready w e y)
    (regs : KeepsRegs [0,1,2,6,14] x.cpu.GPR y.cpu.GPR)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external) :
    PollAt w e s a dst ret h b y := by
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1.1
  have ready := ready_quiet pre.ready live quiet
    (fr.mono fun _ hp => Inputs.stable live.cpu.world (Inputs.tables hp))
  have poll := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ g => .inl g.1
  exact pre.advance ready str (pre.polling.through (pollSpan pre.polling.dma poll))
    regs (fr.mono fun _ hp => hp.1)

theorem PollSaved.prepared (pre : PollSaved w e s a dst ret h b x)
    (hs : Slot s) (buf : ReplyBuffer s dst) (p : DmaRun.Polling h x)
    (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y)
    (str : StringStep x y) (live : Live.Ready w e y) {u : View}
    (done : PreparedPoll s dst h (view x) u) (mt : Matches u (view y))
    (fr : Frame (Resume.StableByte w) u.ram y.cpu.external) :
    PollAt w e s a dst ret h b y := by
  have hw := live.cpu.world
  have regs : y.cpu.GPR = u.regs := mt.regs
  rw [done.ram] at fr
  have kept : Frame (PollKept w s dst) x.cpu.external y.cpu.external := by
    refine ((scratchFrame hs dst h x.cpu.external).mono ?_).trans (fr.mono fun _ hp => hp.1)
    intro q hp
    have skip := hp.2.1
    have := hs.scratchBounds.1
    unfold Window at skip ⊢
    omega
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1.1
  have ready := ready_quiet pre.ready live quiet (kept.mono fun _ => PollKept.tables hw hs buf)
  have poll := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ g => .inl g.1
  have area := hs.scratchArea hw
  have pair := scratchValues hs dst h x.cpu.external
  refine ⟨pre.next hs buf ready str (by rw [regs]; exact done.keep.mono (by simp)) kept,
    hs,buf,p.through (pollSpan p.dma poll),?_,by rw [regs]; exact done.owner,
    (fr.load (n := 64) (area.1.mono fun _ hp => hp.1)).trans pair.1,
    (fr.load (n := 64) (area.2.mono fun _ hp => hp.1)).trans pair.2⟩
  unfold NanoTime.mhz
  rw [kept.load (n := 64) (PollKept.frequency hw hs buf)]
  exact nz

theorem Signalled.startPoll (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer s dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (p : DmaRun.Polling h x) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 33 j x
      (fun _ y => PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209e50) := by
  refine (out.clock he hs nz).history.bind (m := 14) ?_
  rintro k z ⟨prior,_,tm⟩
  have pre := (out.saved hs dst).clock hs buf tm
  have poll := p.through (pollSpan (w := w) p.dma (prior.map fun _ _ _ _ _ q => q.1))
  obtain ⟨ptr,tag,left⟩ := out.arguments tm
  have ne : z.cpu.GPR[14].setWidth 32 ≠ 0 := by rw [left,count]; decide
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.preparePoll (x := view z)
    hs p.small tm.pc pre.bp (ptr.trans si) tag ne
  have plan := StringStep.guarded (i := k) (sig := sig) he pre.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro l y ⟨path,_,str,live,u,done,mt,fr⟩
  exact ⟨pre.prepared hs buf poll (by rw [tm.frequency hs]; exact nz) path str live done mt fr,
    mt.pc.trans done.pc⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
