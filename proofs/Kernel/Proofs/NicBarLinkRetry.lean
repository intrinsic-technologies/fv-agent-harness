import Kernel.Proofs.NicBarLinkTimeout
import Kernel.Proofs.NicBarAckHistory
import Kernel.Proofs.NicBarLinkClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def restart (n : Nat) (x y : PlatformState) : Prop :=
  y.cpu.RIP = 0x2092b0 ∨ (n+1 < limit ∧ y.cpu.RIP = 0x2091e9 ∧
    y.cpu.GPR[12] = bump (n+1) ∧ y.cpu.GPR[0] = (x.cpu.GPR[3].setWidth 32).setWidth 64 ∧
    y.cpu.GPR[1] = 16)

structure Decide (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  keep : KeepsRegs [0,1,12] x.cpu.GPR y.cpu.GPR
  result : restart n x y

structure Retried (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  keep : KeepsRegs [0,1,2,6,12] x.cpu.GPR y.cpu.GPR
  frame : Frame (LinkClock.outside w) x.cpu.external y.cpu.external
  string : StringStep x y
  path : Span e sig (NicExec.Quiet w e sig) i x j y
  result : restart n x y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {start n i j h : Nat} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
private theorem advanceKeep (r : Regs) : KeepsRegs [0,1,12] r (advance r n) := by
  intro t ht ne
  simp at ne
  simp (disch := omega) only [advance,Vector.getElem_set_ne]

private theorem restartPlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x20929e) (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Decide w e sig n i x) := by
  have cert := advanceGuard (v := view x) ip count before
  apply (Ack.registers (sig := sig) (i := i) he ready cert).plan.bind
  rintro k z ⟨part,pc,regs⟩
  change z.cpu.GPR = advance x.cpu.GPR n at regs
  by_cases last : n+1 = limit
  · exact .here ⟨part,by rw [regs]; exact advanceKeep _,.inl (pc.trans (ite_eq_left last))⟩
  have reset := resetGuard (v := view z) (pc.trans (ite_eq_right last))
  apply (Ack.registers (sig := sig) (i := k) he part.ready reset).plan.weaken
  rintro j y ⟨tail,rip,done⟩
  change y.cpu.GPR = Vector.set z.cpu.GPR 1 16 at done
  rw [regs] at done
  refine ⟨part.trans tail,?_,.inr ⟨by omega,rip,?_,?_,?_⟩⟩
  · intro t ht ne
    simp at ne
    simp (disch := omega) only [done,advance,Vector.getElem_set_ne]
  · simp [done,advance]
  · simp [done,advance]
  · simp [done]

theorem decidePlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x209292) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Decide w e sig n i x) := by
  have cert := timeoutGuard (v := view x) ip bp
  apply (Ack.registers (sig := sig) (i := i) he ready cert).plan.bind
  rintro k z ⟨part,pc,regs⟩
  have keep : KeepsRegs [0,1,12] x.cpu.GPR z.cpu.GPR := by
    intro t ht ne
    simp at ne
    rw [regs,elapsedRegs,Vector.getElem_set_ne _ _ (by omega)] <;> rfl
  by_cases late : timedOut (view x) = true
  · exact .here ⟨part,keep,.inl (pc.trans (ite_eq_left late))⟩
  have same : z.cpu.GPR[12] = x.cpu.GPR[12] := by
    rw [regs,elapsedRegs,Vector.getElem_set_ne _ _ (by decide)] <;> rfl
  apply (restartPlan (sig := sig) (i := k) he part.ready (pc.trans (ite_eq_right late))
    (same.trans count) before).weaken
  intro j y out
  refine ⟨part.trans out.toGroupSpan,keep.trans out.keep,?_⟩
  have result := out.result
  unfold restart at result
  rw [keep 3 (by decide) (by decide)] at result
  exact result

theorem retryPlan (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (ip : x.cpu.RIP = 0x20928d) (sp : x.cpu.GPR[4] = 0x123fe90) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Retried w e sig n i x) := by
  apply (LinkClock.retry (sig := sig) (i := i) he ready ip sp nz).plan.bind
  intro k z clock
  apply (decidePlan (sig := sig) (i := k) he clock.ready clock.pc
    ((clock.keep 5 (by decide) (by decide)).trans bp)
    ((clock.keep 12 (by decide) (by decide)).trans count) before).weaken
  intro j y out
  have result := out.result
  unfold restart at result
  rw [clock.keep 3 (by decide) (by decide)] at result
  refine ⟨out.ready,?_,clock.frame.trans (out.frame.mono fun _ hp => hp.1),
    clock.string.trans out.string,clock.path.trans out.path,result⟩
  exact (clock.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
    (out.keep.mono (by intro t ht; simp at ht ⊢; omega))

theorem Retried.settled (out : Retried w e sig n i x j y)
    (paid : Ack.Settled e sig b start h up i x) : Ack.Settled e sig b start h up j y := by
  obtain ⟨run,credits⟩ := paid.state.throughQuiet out.path
  have same : Drain.word y = Drain.word x := by
    have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
    apply out.frame.load (a := 0x123ffa4) (n := 32)
    refine ⟨hit.1,hit.2.1,?_⟩
    intro p lo hi
    refine ⟨Inputs.stable out.ready.cpu.world (hit.2.2 p lo hi),?_⟩
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi
    omega
  exact paid.transfer (paid.toSaved.keep run same)
    (out.path.fold (fun t _ => i ≤ t) (Nat.le_refl _) (fun _ _ _ _ l _ _ => Nat.le_succ_of_le l))
    credits

end Kernel.Proofs.Direct.NicBar.LinkPoll
