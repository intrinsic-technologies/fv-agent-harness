import Kernel.Proofs.FlowCertTransportEarlyLinkEntry

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkPoll
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.LinkPoll.timeoutGuard
early_guard_full Kernel.Proofs.Direct.NicBar.LinkPoll.advanceGuard
early_guard_full Kernel.Proofs.Direct.NicBar.LinkPoll.resetGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem linkAdvanceKeep (r : Regs) : KeepsRegs [0,1,12] r (advance r n) := by
  intro t ht ne
  simp at ne
  simp (disch := omega) only [advance,Vector.getElem_set_ne]

variable [Kernel.Proofs.NetworkConfig]

theorem linkRestartKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x20929e) (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Decide w e sig n i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.LinkPoll.advanceGuard (v := view x) ip count before
  apply (linkRegistersKept (sig := sig) (i := i) he ready cert).plan.bind
  rintro k z ⟨part,pc,regs⟩
  change z.cpu.GPR = advance x.cpu.GPR n at regs
  by_cases last : n+1 = limit
  · exact .here ⟨part,by rw [regs]; exact linkAdvanceKeep _,.inl (pc.trans (ite_eq_left last))⟩
  have reset := Local.Kernel.Proofs.Direct.NicBar.LinkPoll.resetGuard (v := view z) (pc.trans (ite_eq_right last))
  apply (linkRegistersKept (sig := sig) (i := k) he part.ready reset).plan.weaken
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

theorem linkDecisionKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x209292) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Decide w e sig n i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.LinkPoll.timeoutGuard (v := view x) ip bp
  apply (linkRegistersKept (sig := sig) (i := i) he ready cert).plan.bind
  rintro k z ⟨part,pc,regs⟩
  have keep : KeepsRegs [0,1,12] x.cpu.GPR z.cpu.GPR := by
    intro t ht ne
    simp at ne
    rw [regs,elapsedRegs,Vector.getElem_set_ne _ _ (by omega)] <;> rfl
  by_cases late : timedOut (view x) = true
  · exact .here ⟨part,keep,.inl (pc.trans (ite_eq_left late))⟩
  have same : z.cpu.GPR[12] = x.cpu.GPR[12] := by
    rw [regs,elapsedRegs,Vector.getElem_set_ne _ _ (by decide)] <;> rfl
  apply (linkRestartKept (sig := sig) (i := k) he part.ready (pc.trans (ite_eq_right late))
    (same.trans count) before).weaken
  intro j y out
  refine ⟨part.trans out.toGroupSpan,keep.trans out.keep,?_⟩
  have result := out.result
  unfold restart at result
  rw [keep 3 (by decide) (by decide)] at result
  exact result

theorem linkRetryKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x20928d) (sp : x.cpu.GPR[4] = 0x123fe90) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (count : x.cpu.GPR[12] = bump n) (before : n < limit) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Retried w e sig n i x) := by
  apply (linkRetryClockKept (sig := sig) (i := i) he ready ip sp nz).plan.bind
  intro k z clock
  apply (linkDecisionKept (sig := sig) (i := k) he clock.ready clock.pc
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

end Kernel.Proofs.Direct.NetRun.Early
