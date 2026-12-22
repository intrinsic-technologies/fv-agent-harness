import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessFilePoolExecBody
import Kernel.Proofs.ProcessOutsideSelected
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l t num : Nat} {i : Fin 16} {ip : Addr}

theorem routed (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = num) (small : num < 34)
    (part : Interval (traceWith e sig b) j t) :
    ∃ l, j+1 ≤ l ∧ l ≤ t ∧ Keeps (traceWith e sig b) (j+1) l ∧
      Span e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig)
        (j+1) (traceWith e sig b (j+1)) l (traceWith e sig b l) ∧
      ProcessFiles.Routed w e sig b j i ip num l (traceWith e sig b l) := by
  obtain ⟨r,c,path,hi,done⟩ := KeyHandoff.before_user
    (ProcessOutside.route (num := num) call nr small) rfl call.covered
    (fun h => h.1.2.1) part.order part.user
  obtain ⟨_,atC,ticks⟩ := path.traced rfl call.covered
  subst c
  have lo := path.fold (fun k _ => j+1 ≤ k) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  refine ⟨r,lo,hi,?_,path.map (fun _ _ _ _ _ h => h.1.1),done⟩
  apply keepsOfFrames
  intro k low high
  have h := ticks k low high
  have pid : PidStep w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) :=
    h.1.1.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
  exact Image.joinMetadata pid.files h.2

theorem nonblocking (schedule : AnswerSchedule)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RunGuardCold.Fresh.RepliedW w e sig b j i ip l (traceWith e sig b l))
    (value : (view (traceWith e sig b l)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : j+1+1 ≤ l) (le : l ≤ t) (cov : CoveredPrefix e sig b t)
    (part : Interval (traceWith e sig b) j t) : Keeps (traceWith e sig b) l t := by
  intro fd o inode held
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst t
    exact keepsOfFrames (i := l) (j := l) (fun _ lo hi => False.elim (by omega)) held
  exact afterReply wideAnswer schedule ent call rp value long cov
    ⟨lt,part.user,fun r lo hi => part.quiet r (by omega) hi,
      fun r lo hi => part.live r (by omega) hi⟩ held

end Kernel.Proofs.Direct.ProcessFilePool
