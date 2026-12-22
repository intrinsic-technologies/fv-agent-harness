import Kernel.Proofs.UserRunScheduled
import Kernel.Proofs.UserRunMarked
import Kernel.Proofs.SlotModelReady
import Kernel.Proofs.RunServiceResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {h j k : Nat} {a b c d : PlatformState} {i : Fin 16} {x : View} {f : Addr}

theorem AtUser.sinceBoot (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c) :
    Resume.Boundary (RunPrefix (fun u _ s _ n y => AtUser u s n i y)) w e sig b k c := by
  obtain ⟨cov,actual,_⟩ := path.traced (b₀ := b) rfl covered_zero
  have frame := path.fold (fun _ y => Frame (Fixed w) b.cpu.external y.cpu.external)
    (Frame.refl _) (fun _ _ _ _ old _ step => old.trans step.frame)
  have cfg := path.fold (fun _ y => y.nic.cfg = b.nic.cfg) rfl
    (fun _ _ _ _ old edge _ => edge.timing.2.2.1.trans old)
  refine ⟨hb,cov,actual,⟨path,src⟩,⟨frame,?_,src.ready.masked⟩,cfg⟩
  intro kernel
  have bad := kernel.symm.trans src.ready.slot.user.cpl
  contradiction

def MarkedAttempt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h k : Nat) (i : Fin 16) (c : PlatformState) : Prop :=
  Checked w e sig b k c i ∧
    (UserGap e (raiseSignal (sig k) c) ∨
      ∃ d o, Transition w e sig b k c i d o ∧ MarkedNext w e sig b h k c i d o)

theorem MarkedUser.next (src : MarkedUser w e sig b h k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c) :
    MarkedAttempt w e sig b h k i c ∨ Remaining i e (raiseSignal (sig k) c) := by
  have now := src.user.sinceBoot hb path
  apply (src.user.stepCases now src.tables).imp_left
  intro checked
  refine ⟨checked.checked,checked.outcome.imp_right ?_⟩
  rintro ⟨y,o,step⟩
  exact ⟨y,o,step,step.marked (at_prefix now) src⟩

end Kernel.Proofs.Direct.UserRun
