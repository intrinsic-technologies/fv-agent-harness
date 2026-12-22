import Kernel.Proofs.AssemblyPhysicalHeads
import Kernel.Proofs.SysTransitionPidGuard
import Kernel.Proofs.FsSyscallSeekAnswer
import Kernel.Proofs.AssemblyStrongDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.SysSeek (SeekTick)
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.NanoTime.Sys (clockBytes)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n t : Nat} {V : Resume.Post} {o : StepObs}
  {P : Check} {v : Fin 16} {ip : Addr}

structure PassiveEffects (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop where
  site : PassiveSite e sig b k
  clock : Frame clockBytes (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external
  roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
    (traceWith e sig b (k+1)).cpu.external
  counter : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
    (traceWith e sig b (k+1)).cpu.external
  extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

theorem passivePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig P n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, P k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig P j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      P k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects H w e sig b k) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig P j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := PhysicalTick H w e sig b) (H := I) rfl cv initial ?_).weaken
    (fun out => out.1)
  rintro k a c obs edge hit atK cov ⟨span,bal,time,old⟩
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  have facts := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => (check s).2
  have ctx := dev.guardedInterval hb cv prior reg
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := time.frame (Nat.le_succ k) facts.clock
  exact ⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,fun p => p.frame facts.roles facts.counter,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
