import Kernel.Proofs.TrapLandingDelivery
import Kernel.Proofs.TrapLandingGuardPlan
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k j l nr : Nat} {b c d z : PlatformState} {i : Fin 16} {o : StepObs}

theorem Preserving.passage (h : Preserving w e sig k c d o) : Passage e sig k c d o := by
  refine ⟨h.inputs,h.step.memory.mono (fun _ hp => .inr ⟨0,hp⟩),
    h.step.root,h.step.priv.2,?_,h.step.replays⟩
  unfold Tx.txDoorbellWrites
  rw [h.step.live.quiet.2.2]
  rfl

theorem Preserving.conditions (path : Span e sig (Preserving w e sig) k d j z)
    (old : UserRun.Conditions w sig k d) (ready : Ready w e z)
    (kernel : KernelState z) : UserRun.Conditions w sig j z := by
  have state := path.fold (fun m x => UserRun.Prior sig m x ∧
    x.cpu.MXCSR = d.cpu.MXCSR ∧ UserRun.TableFrame d x)
    ⟨old.prior,rfl,Frame.refl _⟩
    (fun _ _ _ _ h _ p => ⟨p.step.prior h.1,p.mxcsr.trans h.2.1,
      Frame.trans h.2.2 p.step.descriptors⟩)
  refine ⟨⟨ready.present,ready.precise⟩,⟨?_,?_,?_⟩,state.1,state.2.2.gdt old.gdt⟩
  · rw [kernel.ss]; rfl
  · rw [kernel.ss]; rfl
  · rw [state.2.1]; exact old.mxcsr

structure Reentry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (k : Nat) (c d : PlatformState) (l : Nat) (z : PlatformState) : Prop where
  atLstar : AtLstar w e i c d z
  selected : Selected w e i z
  conditions : UserRun.Conditions w sig l z
  steps : Span e sig (Preserving w e sig) (k+1) d l z
  passage : Span e sig (Passage e sig) k c l z
  elapsed : k+13 ≤ l

theorem reentryPlan (he : EnvValid c6iMetalLayout e) (db : UserRun.SysDebug i c)
    (entry : UserRun.DebugEntry w e sig k i c) (clean : CallClean c)
    (off : UserInstr.BusLockOff c.cpu) (old : UserRun.Conditions w sig k c) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (UserFault.debugResult e a)).1
    Resume.PlanCost e sig (Preserving w e sig) 12 (k+1) d (Reentry w e sig i k c d) := by
  obtain ⟨ready,_,trap,saved,fr⟩ := entry.landing
  apply (protectedPlan (sig := sig) (k := k+1) he ready trap saved clean).history.weaken
  rintro l z ⟨path,lo,r⟩
  have atL : AtLstar w e i c _ z := ⟨r,fr.trans r.frame,trap.system.transfer r.kept.regs,
    r.image trap,trap.memory.holes.keep r.tables⟩
  have selected := atL.selected (path.map fun _ _ _ _ _ h => h.step) trap.memory off
  refine ⟨atL,selected,Preserving.conditions path (entry.conditions old) r.ready r.kernel,
    path,?_,lo⟩
  have start := delivery entry db old.precise
  exact (Span.snoc (.zero _ _) entry.retirement.step.retire start).trans
    (path.map fun _ _ _ _ _ h => h.passage)

theorem Reentry.request (h : Reentry w e sig i k c d l z)
    (start : traceWith e sig b k = c)
    (prior : Transport.request KernelLinkMap.pinned pin (traceWith e sig b) j k nr) :
    Transport.request KernelLinkMap.pinned pin (traceWith e sig b) j l nr :=
  Passage.request h.passage start prior

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
