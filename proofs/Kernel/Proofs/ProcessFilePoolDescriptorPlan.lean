import Kernel.Proofs.ProcessFilePoolFollow
import Kernel.Proofs.ProcessFilePoolCloseSpec
import Kernel.Proofs.ProcessFilePoolPlan

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution Kernel.Proofs.Registry.PC
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i : Fin 16} {x : View} {ip : Addr} {j n num k cost : Nat}
  {P : Addr → Prop} {Q : View → Prop}

def ReleaseTick : Check :=
  fun _ a c _ => a.cpu.CPL = 0 ∧ ReleaseStep a.cpu.external c.cpu.external

theorem ReleaseStep.tables {m r : Ram} (fr : Frame FsRun.TableBytes m r) : ReleaseStep m r := by
  constructor
  · intro f
    rw [FsRun.fd_low,FsRun.fd_low,(FsRun.TableBytes.channels fr).fd]
  intro o busy
  rw [FsRun.TableBytes.ofile fr o] at busy ⊢
  exact ⟨busy,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem releaseDispatch (route : Dispatch) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : ProcessView.nr (traceWith e sig b) j = num)
    (small : num < 34) :
    Resume.PrefixPlan e sig ReleaseTick (j+1) (traceWith e sig b (j+1))
      (ProcessFiles.Routed w e sig b j i ip num) :=
  (dispatchPlan route ent call nr small).map fun _ _ _ _ _ hit => ⟨hit.1,.tables hit.2.1⟩

theorem releaseBody (inp : ∀ p, P p → Inputs p) (handler : SlotModel.KernelHandler w e sig)
    (ready : SlotModel.Ready w e a) (kernel : SlotModel.KernelState a)
    (cert : Tracked P Avoid.OtherSite cost x Q) (matched : Matches x (view a)) :
    Resume.PrefixPlan e sig ReleaseTick k a (fun l d =>
      Span e sig (Avoid.OtherStep P w e sig) k a l d ∧ k+cost ≤ l ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧
      SlotModel.Kept a d ∧ SlotModel.DataKept a d ∧
      d.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view d)) := by
  have plan := Tracked.follow (i := k) inp handler ready kernel cert matched
  apply (plan.history.toPrefix.map (Q := ReleaseTick)
    (fun _ _ _ _ _ hit => ⟨hit.1.1.1.kernel.priv.1,hit.2⟩)).weaken
  rintro l d ⟨path,rest⟩
  exact ⟨path.map fun _ _ _ _ _ hit => hit.1,rest⟩

theorem descriptorRow {select : Nat → Prop}
    (plan : ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip → select (ProcessView.nr (traceWith e sig b) j) → i ≠ 1 →
      Resume.PrefixPlan e sig ReleaseTick (j+1) (traceWith e sig b (j+1))
        (AnswerStop w e sig b j i)) : DescriptorRow select := by
  unfold DescriptorRow
  dsimp only
  intro w e sig b j i n ip t ent call nr peer lt user
  obtain ⟨m,d,path,hi,stop⟩ := KeyHandoff.before_user (plan ent call nr peer) rfl ent.here.covered
    (fun h => h.1) lt user
  obtain ⟨_,actual,steps⟩ := path.traced rfl ent.here.covered
  have lo := path.fold (fun k _ => j+1 ≤ k) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  refine ⟨m,d,lo,hi,actual,stop,?_⟩
  have keep : ReleasePath (traceWith e sig b) (j+1) m :=
    ReleaseStep.path (fun k a c => (steps k a c).2)
  apply keep.descriptions lo
  rw [actual]
  obtain ⟨_,ready⟩ := stop
  exact ready.resources.tables.balanced

end Kernel.Proofs.Direct.ProcessFilePool
