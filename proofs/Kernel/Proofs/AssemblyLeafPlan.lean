import Kernel.Proofs.ProcessRingsUsed
import Kernel.Proofs.AssemblyPhysicalSeek
import Kernel.Proofs.AssemblyPhysicalLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n : Nat} {V : Resume.Post} {o : StepObs}
  {P : Addr → Prop} {T : Check}

class ProtectsRows (P : Addr → Prop) : Prop where
  keep : ∀ q, BootRows q → P q

omit [Kernel.Proofs.NetworkConfig] in
theorem rowFileBytes {q : Addr} (h : BootRows q) : Registry.fileBytes q := by
  have := h.bounds
  exact .inr ⟨by omega,by omega⟩

instance : ProtectsRows Registry.PC.Journal.kept :=
  ⟨fun _ row => .inr (rowFileBytes row)⟩

instance : ProtectsRows SlotModel.SysTransition.History.Protected :=
  ⟨fun _ row => .inr (rowFileBytes row)⟩

instance : ProtectsRows SlotModel.FsRecovery.Close.ReleaseAll := by
  constructor
  rintro _ ⟨r,row⟩
  exact .inr ⟨r,trivial,.inr row⟩

instance [ProtectsRows P] : ProtectsRows (Widen P) :=
  ⟨fun q row => .inl (ProtectsRows.keep (P := P) q row)⟩

theorem Leaf.effectsRows (rows : SlotModel.SysTransition.RowsAt e sig b k) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Leaf P w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k := by
  have cpu := (Leaf.checked (b := b) hb.1 s).2
  have chk := s.1.1.kernel
  have fr := s.1.1.frame
  have access : PassiveAccess e sig b k :=
    .inr (.inr ⟨kernel_gap cpu.priv,fun _ => (kernel_guard hb rfl edge chk).1⟩)
  refine ⟨PassiveSite.kernel hb edge chk s.2 access ?_ rows,?_,fr.mono Widen.roles,?_,extra⟩
  · exact fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))
  · exact fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  · exact fr.mono fun _ hp => .inr (.inr (.inl hp))

theorem Leaf.effects [ProtectsRows P] (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Leaf P w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k :=
  Leaf.effectsRows (SlotModel.SysTransition.RowsAt.ofLogged s.1.1
    (ProtectsRows.keep (P := Widen P))) hb edge s extra

theorem leafPlan [ProtectsRows P] (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (carry : ∀ {k}, CoveredPrefix e sig b k →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      Leaf P w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1)))
    (path : Resume.PlanCost e sig (Leaf P w e sig) n j (traceWith e sig b j) V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j (traceWith e sig b j) V :=
  passivePlan hb cv dev reg ledger cal held path (fun s => Leaf.checked hb.1 s)
    fun cov _ edge s => Leaf.effects hb edge s (carry cov edge s)

structure GuardedUpdate (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop where
  site : PassiveSite e sig b k
  clock : Calibrated e sig b k (traceWith e sig b k) →
    Calibrated e sig b (k+1) (traceWith e sig b (k+1))
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

theorem PassiveEffects.update (s : PassiveEffects H w e sig b k) :
    GuardedUpdate H w e sig b k :=
  ⟨s.site,fun cal => cal.frame (Nat.le_succ k) s.clock,
    fun p => p.frame s.roles s.counter,s.extra⟩

theorem guardedUpdatePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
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
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig T j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := PhysicalTick H w e sig b) (H := I) rfl cv initial ?_).weaken
    (fun out => out.1)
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
  exact ⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
