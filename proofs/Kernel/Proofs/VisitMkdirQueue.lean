import Kernel.Proofs.VisitMkdirFilter
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open RunGuardCold.Fresh (HistKept EndAt)
open NetRun.DenialVisit (DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits QueueRow QueueCut passivePlanKeep prefixVisitEffects transferHeld)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j m k : Nat} {i : Fin 16} {B : Check} {V : Resume.Post}
    {a c : PlatformState} {o : StepObs}

theorem quietOf (hw : valid w)
    (check : ∀ {k a c o}, B k a c o →
      StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o)
    (hit : VisitTick B w e sig k a c o) : RunService.QuietCpu e sig k a c o := by
  rcases hit with (pre | leaf) | body
  · exact (Prefix.passive (b := b) hw pre).1.toQuietCpu
  · exact (NetRun.DenialVisit.RowLeaf.checked (b := b) hw leaf).2.toQuietCpu
  · exact (check body).2.toQuietCpu

theorem visitPlanKeep (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig (VisitTick B w e sig) m (j+1) (traceWith e sig b (j+1)) V)
    (check : ∀ {k a c o}, B k a c o →
      StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o)
    (effects : ∀ {k}, Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      B k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects VisitInvariant w e sig b k) :
    Resume.PlanCost e sig (fun k a c o => PhysicalTick VisitInvariant w e sig b k a c o ∧
      VisitTick B w e sig k a c o) m (j+1) (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  refine passivePlanKeep hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path ?_ ?_
  · intro k a c o hit
    rcases hit with (pre | leaf) | body
    · have p := Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    · exact NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
    · exact check body
  intro k _ _ edge hit
  rcases hit with (pre | leaf) | body
  · exact prefixVisitEffects hb db edge pre
  · exact NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf
  · exact effects edge body

theorem capVisitQueue {rr land r : Addr} {depth dcost : Nat}
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check)
    (db : ∀ {w e sig b}, Booted pin w e b → DebugProtection w e sig b)
    (inRange : rr.toNat < 36) (ordinary : rr ≠ 19) (away : rr ≠ 34 ∧ rr ≠ 35)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof dcost x (SlotModel.SysTransition.Answer i x r))
    (dpos : 0 < dcost)
    (check : ∀ {w e sig b k a c o}, B w e sig b k a c o →
      StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o)
    (effects : ∀ {w e sig b k}, Booted pin w e b →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      B w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects VisitInvariant w e sig b k)
    (body : ∀ {w e sig b j n i ip k a l h y x},
      LaterUser w e sig b j (traceWith e sig b j) i → IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (B w e sig b) cost l h (fun t c =>
        EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  intro w e sig b j i n ip lent call ok qcut
  have entry := lent.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = rr := BitVec.eq_of_toNat_eq ok
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have typed : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VisitTick (B w e sig b) w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (FinalL w e sig b j i) := by
    by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
    · obtain ⟨c,big,plan⟩ := deniedPlan (B := B w e sig b) call
        (fun o => deny o nr cap)
      have pos : 0 < c := by omega
      refine ⟨c,pos,plan.weaken ?_⟩
      rintro l d ⟨path,lo,_,_,sched⟩
      obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
        SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
      exact ⟨⟨⟨_,RunGuardCold.refusedReady p src call pos ⟨path,lo,sched.queued,sched.conditions,
        ⟨roles,ch,files,bal,ends,tables,sched.queued.selected.memory,
          svc.finish (sched.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
        svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers sched.queued⟩⟩,
        sched.queued.selected.ready.core.priv,sched.queued.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩⟩,
        (ProcessRun.field_load d i (off := 688) (by decide)).trans
          (congrArg UInt32.toBitVec sched.queued.runnable),
        sched.queued.frame.mono fun q hq => ⟨filterInput q hq,filterOutside i q hq⟩⟩
    exact allowedPlanF call p src chk nr inRange ordinary route jump cap
      fun pre ent hist fresh hd mt ae rd kc hm => body src call pre ent hist fresh hd mt ae rd kc hm
  obtain ⟨m,pos,path⟩ := typed
  have hw : valid w := p.boot.1
  have phys := visitPlanKeep entry (db p.boot) path check fun edge hit => effects p.boot edge hit
  refine ⟨m,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => hit.1⟩
  rintro l d ⟨span0,_,⟨stop,priv,keep⟩,run,filt⟩
  have span := span0.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ hit => hit.1
  exact ⟨stop,transferHeld src (by rw [nr]; exact ⟨away.1,away.2,by intro bad; rw [bad] at inRange; simp at inRange⟩) (entry.cut span).actual priv
    ((RunGuardCold.Fresh.FreshKeep.guards keep).mono fun _ hp => .inr hp)
    (fun _ ne => RunGuardCold.Fresh.FreshKeep.held keep ne),
    lent.freshLocal span priv run (keep.mono fun _ hp => hp.1) filt,
    qcut.fresh lent span0 (fun hit => quietOf hw check hit.2)
      (keep.mono fun _ hp => hp.1)⟩

theorem pathVisitQueue {rr land : Addr} {depth : Nat}
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check)
    (db : ∀ {w e sig b}, Booted pin w e b → DebugProtection w e sig b)
    (pn : SlotModel.FsRun.Paths.PathNumber rr) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (check : ∀ {w e sig b k a c o}, B w e sig b k a c o →
      StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o)
    (effects : ∀ {w e sig b k}, Booted pin w e b →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      B w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects VisitInvariant w e sig b k)
    (body : ∀ {w e sig b j n i ip k a l h y x},
      LaterUser w e sig b j (traceWith e sig b j) i → IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (B w e sig b) cost l h (fun t c =>
        EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  have range : rr.toNat < 36 ∧ rr ≠ 34 ∧ rr ≠ 35 := by
    rcases pn with h | h | h | h <;> subst h <;> decide
  have deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof (SlotModel.FsRun.Paths.deniedCost rr) x
        (SlotModel.SysTransition.Answer i x SlotModel.FsRun.Paths.eacces) := by
    intro s j i ip x o nr cap
    have d := SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer o (nr.symm ▸ pn) cap
    rw [nr] at d
    exact d
  intro w e sig b j i n ip lent call ok qcut
  exact capVisitQueue B db range.1 ordinary range.2 route jump deny
    (SlotModel.FsRun.Paths.deniedCost_pos rr) check effects body lent call ok qcut

theorem mkdirQueue : QueueRow (fun r _ _ _ => r = 12) AnswerStop :=
  pathVisitQueue (rr := 12) SlotModel.FsRun.Paths.BodyTick
    (fun hb => by
      intro _ _ _ actual dbg entry pre
      exact NetRun.debugDeliveryProtected hb actual dbg entry pre)
    (.inl rfl) (by decide) SlotModel.SysTransition.Driver.Framed.Safe.routeMkdir
    SlotModel.SysTransition.Driver.Framed.Safe.tail208482
    (fun hit => SlotModel.FsRun.Paths.BodyTick.check hit)
    (fun hb edge hit => SlotModel.FsRun.Paths.BodyTick.effects hb edge hit)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.VisitMkdir.mkdirBodyF src call pre ent hist fresh hd mt ae rd kc hm)

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
