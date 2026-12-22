import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.FamilyWait4Free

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
  {b : PlatformState} {j n : Nat} {V : Resume.Post} {T : Check}

theorem guardedUpdatePlanKeep (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig T n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate H w e sig b k) :
    Resume.PlanCost e sig (fun k a c o => PhysicalTick H w e sig b k a c o ∧ T k a c o)
      n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig T j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := fun k a c o => PhysicalTick H w e sig b k a c o ∧ T k a c o)
    (H := I) rfl cv initial ?_).weaken (fun out => out.1)
  rintro k a c obs edge hit atK cov ⟨span,bal,time,old⟩
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  have facts := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check edge hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ e s => (check e s).2
  have ctx := dev.guardedInterval hb cv prior reg
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := facts.clock time
  exact ⟨⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,hit⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveAccess PhysicalTick
  VisitInvariant GuardedUpdate guardedUpdatePlanKeep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {V : Resume.Post} {T : Check} {p : Addr} {o : StepObs}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

def PhysKeepR (p : Addr) : Prop :=
  (FreeKeep p ∨ BootRows p) ∨ Window 0x20d1f0 4 p ∨ Window 0x20d1f4 4 p ∨ NanoTime.Sys.clockBytes p ∨
    Kernel.Proofs.Direct.NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p

def PassiveR (p : Addr) : Prop :=
  Window 0x20d1f0 4 p ∨ Window 0x20d1f4 4 p ∨ NanoTime.Sys.clockBytes p ∨
    Kernel.Proofs.Direct.NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeepR.phys (h : PhysKeepR p) : PhysKeep p := by
  rcases h with (kept | row) | guard | rest
  · exact .inl kept.park
  · exact .inl (BootRows.park row)
  · exact .inr (.inl (.inl guard))
  · exact .inr (.inr rest)

omit [Kernel.Proofs.NetworkConfig] in
theorem PassiveR.keepR (h : PassiveR p) : PhysKeepR p := .inr h

omit [Kernel.Proofs.NetworkConfig] in
theorem PassiveR.passive (h : PassiveR p) : PassiveBytes p := by
  rcases h with guard | rest
  · exact .inl (.inl guard)
  · exact .inr rest

theorem frameR (hw : valid w) (step : HighCert.TrapSecure D J w e sig k a c o)
    (avoid : StoresAvoid PassiveR e sig k a) : Frame PassiveR a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)
  intro p hp
  have := (PassiveR.passive hp).bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem CodeCheck.roles (hw : valid w)
    (h : CodeCheck D J w e sig (WithRx (TameKc PhysKeep e sig)) k a c o) :
    Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external :=
  (PipeEffects.frame hw (CodeCheck.control h).1
    (fun q v mem hq => (CodeCheck.check h).1.1 q v mem (PhysKeep.ofPassive hq))).mono
    fun _ hq => .inl (.inr hq)

theorem physUpdate (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (chk : CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeepR e sig)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : RunGuardCold.ParkTick w e sig b k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (access : PassiveAccess e sig b k)
    (roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
        (traceWith e sig b (k+1)).cpu.external ∨
      ((NetRun.PidRun (traceWith e sig b) k → NetRun.PidRun (traceWith e sig b) (k+1)) ∧
        (VisitInvariant w e sig b k (traceWith e sig b k) →
          VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1))))) :
    GuardedUpdate VisitInvariant w e sig b k := by
  have step := (CodeCheck.control chk).1
  have fr := frameR hb.1 step (fun p v mem hp => (CodeCheck.check chk).1.1 p v mem (PassiveR.keepR hp))
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
  have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  have avoid : StoresAvoid BootRows e sig k (traceWith e sig b k) :=
    fun p v mem row => (CodeCheck.check chk).1.1 p v mem (.inl (.inr row))
  have rows : RowsAt e sig b k := by
    obtain ⟨_,ret,keep⟩ := RunService.cpu_frame step.replays avoid
    exact RowsAt.frame (keep.trans (device_frame_on step.edge ret step.dma (trap_bar step)
      fun _ hp => (BootRows.park hp).nic hb.1)) fun _ => trap_noHead step avoid
  have site : NetRun.DenialVisit.PassiveSite e sig b k :=
    ⟨receiveCopy_of_safe (CodeCheck.check chk).2,access,PipeEffects.ioStores hb.1 step nic,
      (fr.mono fun _ hp => .inr (.inr (.inr hp))),rows⟩
  rcases roles with rf | ⟨pidStep,upd⟩
  · exact ⟨site,fun cal => cal.frame (Nat.le_succ k) clock,fun old => old.frame rf pid,
      Kernel.Proofs.Direct.NetRun.DenialVisit.VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1
        step.priv.2 rf pid clock⟩
  · exact ⟨site,fun cal => cal.frame (Nat.le_succ k) clock,pidStep,upd⟩

theorem parkGuardedPlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Kernel.Proofs.Direct.Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : Kernel.Proofs.Direct.RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Kernel.Proofs.Direct.NetRun.Ledger w e sig b j)
    (cal : Kernel.Proofs.Direct.NetRun.Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig T n j (traceWith e sig b j) V)
    (raw : ∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeepR e sig)) t a c o ∧
        RunGuardCold.StrongParkTick w e sig b t a c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (access : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      PassiveAccess e sig b t)
    (roles : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      Frame ProcessRun.RoleBytes (traceWith e sig b t).cpu.external
          (traceWith e sig b (t+1)).cpu.external ∨
        ((NetRun.PidRun (traceWith e sig b) t → NetRun.PidRun (traceWith e sig b) (t+1)) ∧
          (VisitInvariant w e sig b t (traceWith e sig b t) →
            VisitInvariant w e sig b (t+1) (traceWith e sig b (t+1))))) :
    Resume.PlanCost e sig (fun t a c o => PhysicalTick VisitInvariant w e sig b t a c o ∧ T t a c o)
      n j (traceWith e sig b j) V :=
  guardedUpdatePlanKeep hb cv dev reg ledger cal held path
    (fun _ hit => ⟨(raw hit).2.strong,(raw hit).2.1.2.2.2.2.1⟩)
    (fun cov span edge hit => physUpdate hb edge (raw hit).1 (raw hit).2.1 nic
      (access cov span edge hit) (roles cov span edge hit))

end Kernel.Proofs.Direct.SlotModel.SysTransition
