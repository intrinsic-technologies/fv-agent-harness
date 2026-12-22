import Kernel.Proofs.SysTransitionParkTypedRxCheck
import Kernel.Proofs.AssemblyPipeEffects
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.ScheduleRunParkDriver
import Kernel.Proofs.SysTransitionCopyOutEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NanoTime.Sys (clockBytes)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {V : Resume.Post} {P : Check}

theorem passivePlanKeep (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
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
    Resume.PlanCost e sig (fun k a c o => PhysicalTick H w e sig b k a c o ∧ P k a c o)
      n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig P j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := fun k a c o => PhysicalTick H w e sig b k a c o ∧ P k a c o)
    (H := I) rfl cv initial ?_).weaken (fun out => out.1)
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
  exact ⟨⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,fun p => p.frame facts.roles facts.counter,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,hit⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects PassiveAccess PhysicalTick
  VisitInvariant passivePlanKeep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k n : Nat} {V : Resume.Post} {T : Check} {p : Addr}
  {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.ofPassive (h : PassiveBytes p) : PhysKeep p := .inr h

omit [Kernel.Proofs.NetworkConfig] in
theorem NonRow.ofPassive (h : PassiveBytes p) : NonRow PhysKeep p := by
  refine ⟨PhysKeep.ofPassive h,fun row => ?_⟩
  have := h.bounds
  have := row.bounds
  omega

theorem physEffectsRows (rows : RowsAt e sig b k) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (chk : CodeCheck (fun _ => False) J w e sig (WithRx (TameKc (NonRow PhysKeep) e sig)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : RunGuardCold.ParkTick w e sig b k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (access : PassiveAccess e sig b k) :
    PassiveEffects VisitInvariant w e sig b k := by
  have step := (CodeCheck.control chk).1
  have fr := PipeEffects.frame hb.1 step
    (fun p v mem hp => (CodeCheck.check chk).1.1 p v mem (NonRow.ofPassive hp))
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inl (.inr hp)
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
  have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  refine ⟨⟨receiveCopy_of_safe (CodeCheck.check chk).2,access,PipeEffects.ioStores hb.1 step nic,
    fr.mono fun _ hp => .inr (.inr (.inr hp)),rows⟩,clock,roles,pid,?_⟩
  exact Kernel.Proofs.Direct.NetRun.DenialVisit.VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1 step.priv.2 roles pid clock

theorem physEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (chk : CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeep e sig)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : RunGuardCold.ParkTick w e sig b k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (access : PassiveAccess e sig b k) :
    PassiveEffects VisitInvariant w e sig b k := by
  have rows := PipeEffects.trapRows hb.1 (CodeCheck.control chk).1
    (fun p v mem hp => (CodeCheck.check chk).1.1 p v mem (.inl hp))
  refine physEffectsRows (J := J) rows hb edge ?_ park nic access
  exact ⟨⟨chk.control,⟨fun q v mem hp => chk.check.1.1 q v mem hp.1,
    chk.check.1.2⟩,chk.check.2⟩,chk.skip⟩

def PipeOrigin (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (l : Nat) : Prop :=
  ∀ t, l ≤ t → (∀ r, l ≤ r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3) →
    ProcessPipeVisit.Anchor e sig b t

theorem PipeOrigin.fresh {i : Fin 16} {ip : Addr} {l : Nat} {h : PlatformState}
    (call : IssuedCall w e sig b j i n ip)
    (io : (regRax (traceWith e sig b j).cpu).toNat < 4)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l h) :
    PipeOrigin e sig b l := by
  intro t le inside
  have start : j+1 ≤ l := span.fold (fun r _ => j+1 ≤ r) (Nat.le_refl _)
    (fun _ _ _ _ ih _ _ => Nat.le.step ih)
  refine .inl ⟨w,j,i,n,ip,call,io,by omega,?_⟩
  intro r lo hi
  by_cases hr : r < l
  · have tick := (span.traced rfl call.covered).2.2 r (by omega) hr
    rw [tick.priv]
    decide
  exact inside r (by omega) hi

theorem parkPhysicalRows (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (origin : PipeOrigin e sig b j)
    (dev : Kernel.Proofs.Direct.Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : Kernel.Proofs.Direct.RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Kernel.Proofs.Direct.NetRun.Ledger w e sig b j)
    (cal : Kernel.Proofs.Direct.NetRun.Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig T n j (traceWith e sig b j) V)
    (raw : ∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (WithRx (TameKc (NonRow PhysKeep) e sig)) t a c o ∧
        RunGuardCold.StrongParkTick w e sig b t a c o)
    (rows : ∀ {t a c o}, T t a c o → LocalRowEdge w e sig j (traceWith e sig b j) t a c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (access : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      PassiveAccess e sig b t) :
    Resume.PlanCost e sig (fun t a c o => PhysicalTick VisitInvariant w e sig b t a c o ∧ T t a c o)
      n j (traceWith e sig b j) V := by
  refine passivePlanKeep hb cv dev reg ledger cal held path
    (fun hit => ⟨(raw hit).2.strong,(raw hit).2.1.2.2.2.2.1⟩) ?_
  intro t cov span edge hit
  have le : j ≤ t := span.fold (fun r _ => j ≤ r) (Nat.le_refl _)
    (fun _ _ _ _ ih _ _ => Nat.le.step ih)
  have source : ProcessPipeVisit.Anchor e sig b t := by
    apply origin t le
    intro r lo hi
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · have prior := (span.traced rfl cv).2.2 r lo lt
      rw [(CodeCheck.control (raw prior).1).1.priv.1]
      decide
    rw [(CodeCheck.control (raw hit).1).1.priv.1]
    decide
  exact physEffectsRows ((rows hit).actual rfl cv source) hb edge
    (raw hit).1 (raw hit).2.1 nic (access cov span edge hit)

end Kernel.Proofs.Direct.SlotModel.SysTransition
