import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessOutsideVmEntry
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open NetRun (Ledger Calibrated)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

open Direct.ProcessOutside (Keep replyLeaf leafHistory)

def Storage (p : Addr) : Prop := FsRun.Metadata p ∨ c6iMetalLayout.ramfsPool.contains p

omit [Kernel.Proofs.NetworkConfig] in
theorem together {m n : Ram} (metaBytes : Frame FsRun.Metadata m n)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m n) : Frame Storage m n :=
  fun p hp => hp.elim (metaBytes p) (pool p)

def WithStorage (P : Check) : Check :=
  fun k a c o => P k a c o ∧ Frame Storage a.cpu.external c.cpu.external

def Tick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := WithStorage (PhysicalTick H w e sig b)

def Effects (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  PassiveEffects H w e sig b k ∧
    Frame Storage (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j n : Nat} {V : Resume.Post} {P : Check} {v : Fin 16}

theorem atCut {v : Fin 16} (ent : PhysicalEntry H w e sig b k v)
    {l y} (path : Span e sig (Tick H w e sig b) (k+1) (traceWith e sig b (k+1)) l y) :
    AtCut H w e sig b k l y :=
  ent.cut (path.map fun _ _ _ _ _ h => h.1)

theorem framePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : NetRun.DeferredTx.Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig P n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, P k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig P j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      P k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      Effects H w e sig b k) :
    Resume.PlanCost e sig (Tick H w e sig b) n j (traceWith e sig b j) V := by
  let I : Resume.Post := fun k a => Span e sig P j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧
      NetRun.DeferredTx.Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) := ⟨.zero _ _,ledger,cal,held⟩
  refine (path.onTrace (Q := Tick H w e sig b) (H := I) rfl cv initial ?_).weaken
    (fun out => out.1)
  rintro k a c obs edge hit atK cov ⟨span,bal,time,old⟩
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  obtain ⟨facts,fr⟩ := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => (check s).2
  have ctx := dev.guardedInterval hb cv prior reg
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := time.frame (Nat.le_succ k) facts.clock
  exact ⟨⟨⟨cpu.priv,⟨strong,guard⟩,next.cut,fun p => p.frame facts.roles facts.counter,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,fr⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

theorem ordinary (entry : PhysicalEntry VisitInvariant w e sig b j v)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig (WithStorage (OrdinaryCall w e sig)) n (j+1)
      (traceWith e sig b (j+1)) V) :
    Resume.PlanCost e sig (Tick VisitInvariant w e sig b) n (j+1)
      (traceWith e sig b (j+1)) V := by
  have keep := SlotModel.FsRun.FamilyFiles.FstatVisit.ordinaryCallPlanKeep
    (T := WithStorage (OrdinaryCall w e sig)) entry db path (fun step => step.1)
  exact keep.map fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩

open SlotModel
open RunGuardCold.Fresh (HistKept)
open RunGuardCold.Fresh.VisitRead (dispatchRequest)

variable {cost : Nat} {i : Fin 16} {ip : Addr}

theorem dispatch (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      ProcessOutside.Save.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig (Tick VisitInvariant w e sig b) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c =>
        (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
          (regRax (traceWith e sig b j).cpu).toNat) ∧ restricted w c.cpu.external ∧
        ∃ k a, Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c ∧ k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ x y, SysTransition.Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have hb := entry.here.boot
  refine ⟨c0,ordinary entry
    (fun act db ent pr => NetRun.debugDeliveryProtected hb act db ent pr) ?_⟩
  refine (first.history.map (Q := WithStorage (OrdinaryCall w e sig))
    fun _ _ _ _ _ hit => ⟨.inl (.inl hit),
      together ((SysTransition.Driver.Framed.entryFrame hit).mono fun p hp => Keep.input p (.inr hp))
        (ProcessFiles.dispatchPool hb.1 (SysTransition.PidStep.dispatch (.inl hit.1.1)))⟩).bind ?_
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := SysTransition.PidStep w e sig)
    fun _ _ _ _ _ hit => Or.inl hit.1.1
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := k)
    (Widen.input Keep.input) (kernelHandler call.env)
    ent.selected.ready ent.selected.kernel
    (replyLeaf (route ent.origin)) (.refl _)
  haveI : ProtectsRows Keep :=
    ⟨fun p row => .inl (ProtectsRows.keep (P := HistKept) p row)⟩
  refine (path.history.map (Q := WithStorage (OrdinaryCall w e sig))
    fun _ _ _ _ _ hit => ⟨.inr (RowLeaf.fixed (P := Keep) hit),
      together (hit.1.1.frame.mono fun _ hp => .inl (.inr hp))
        ((SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono fun _ hp =>
          ProcessFiles.poolOutside hb.1 hp)⟩).weaken ?_
  rintro l c ⟨wide,lo,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => leafHistory hit
  have trace := (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := trace.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨dispatchRequest ent hist,hm,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Vm
