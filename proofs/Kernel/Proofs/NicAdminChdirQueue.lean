import Kernel.Proofs.NicAdminChdirLocal
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open RunGuardCold.Fresh (HistKept EndAt EndAtCwd FreshKeep FreshKeepCwd)
open NetRun.DenialVisit (DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits QueueRow QueueCut transferHeld)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16}

theorem queueCutFrames {k j : Nat} {K : Check} {y : PlatformState}
    (src : QueueCut e sig b k (traceWith e sig b k))
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig K (k+1) (traceWith e sig b (k+1)) j y)
    (step : ∀ {l a c o}, K l a c o → RunService.QuietCpu e sig l a c o)
    (driver : Frame RunService.DriverWord (traceWith e sig b k).cpu.external y.cpu.external)
    (indices : Frame Direct.EgressRun.TxIndices (traceWith e sig b k).cpu.external
      y.cpu.external) :
    QueueCut e sig b j y := by
  apply (src.entry ent).quiet ent.here.boot path step
  · intro p hp
    refine (driver p hp).trans (ent.log.frame p (.inl ?_)).symm
    have := hp.range
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · intro p hp
    refine (indices p hp).trans (ent.log.frame p (.inl ?_)).symm
    have r0 : 0x62a9e4 ≤ p.toNat ∧ p.toNat < 0x62a9e4 + 4 := hp
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega

theorem capVisitQueueCwd {rr land r : Addr} {depth dcost : Nat}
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
        (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
          (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  intro w e sig b j i n ip lent call ok qcut
  have entry := lent.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = rr := BitVec.eq_of_toNat_eq ok
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have typed : ∃ cost, 0 < cost ∧
      Resume.PlanCost e sig (VisitMkdir.VisitTick (B w e sig b) w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (FinalCwd w e sig b j i) := by
    by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
    · obtain ⟨c,big,plan⟩ := VisitMkdir.deniedPlan (B := B w e sig b) call
        (fun o => deny o nr cap)
      have pos : 0 < c := by omega
      refine ⟨c,pos,plan.weaken ?_⟩
      rintro l d ⟨path,lo,_,_,sched⟩
      obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
        SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
      have fk : Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external :=
        sched.queued.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
      exact ⟨⟨⟨_,RunGuardCold.refusedReady p src call pos ⟨path,lo,sched.queued,sched.conditions,
        ⟨roles,ch,files,bal,ends,tables,sched.queued.selected.memory,
          svc.finish (sched.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
        svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers sched.queued⟩⟩,
        sched.queued.selected.ready.core.priv,fk.mono fun _ hp => hp.1⟩,
        (ProcessRun.field_load d i (off := 688) (by decide)).trans
          (congrArg UInt32.toBitVec sched.queued.runnable),
        sched.queued.frame.mono fun q hq =>
          ⟨VisitMkdir.filterInput q hq,VisitMkdir.filterOutside i q hq⟩⟩
    exact allowedPlanFCwd call p src chk nr inRange ordinary route jump cap
      fun pre ent hist fresh hd mt ae rd kc hm => body src call pre ent hist fresh hd mt ae rd kc hm
  obtain ⟨m,pos,path⟩ := typed
  have hw : valid w := p.boot.1
  have phys := VisitMkdir.visitPlanKeep entry (db p.boot) path check fun edge hit =>
    effects p.boot edge hit
  refine ⟨m,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => hit.1⟩
  rintro l d ⟨span0,_,atStop⟩
  obtain ⟨drv,txi⟩ := FinalCwd.frames atStop
  obtain ⟨⟨stop,priv,keep⟩,run,filt⟩ := atStop
  have span := span0.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ hit => hit.1
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    (RunGuardCold.Fresh.FreshKeepCwd.guards keep).mono fun _ hp => .inr hp
  have held : ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external d.cpu.external :=
    fun _ ne => RunGuardCold.Fresh.FreshKeepCwd.held keep ne
  exact ⟨stop,transferHeld src (by rw [nr]; exact ⟨away.1,away.2,by intro bad; rw [bad] at inRange; simp at inRange⟩) (entry.cut span).actual priv roles held,
    lent.answerLocal span priv run roles held (fun _ ne => localPeerFdsCwd keep ne) drv filt,
    queueCutFrames qcut lent span0 (fun hit => VisitMkdir.quietOf hw check hit.2) drv txi⟩

theorem chdirQueue : QueueRow (fun r _ _ _ => r = 16) AnswerStop :=
  capVisitQueueCwd (rr := 16) (r := 0xfffffffffffffff3) SlotModel.FsRun.VisitChmod.RowStep
    (fun hb => by
      intro _ _ _ actual dbg entry pre
      exact NetRun.debugDeliveryProtected hb actual dbg entry pre)
    (by decide) (by decide) (by decide)
    SlotModel.ChdirReplay.Framed.Safe.routeChdir SlotModel.ChdirReplay.Framed.Safe.tail2084ec
    (fun o nr cap => SlotModel.ChdirReplay.chdirClosedF o nr cap) (by decide)
    (fun hit => SlotModel.FsRun.VisitChmod.RowStep.check hit)
    (fun hb edge hit => SlotModel.FsRun.VisitChmod.RowStep.effects hb edge hit)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.VisitChdir.chdirBodyF src call pre ent hist fresh hd mt ae rd kc hm)

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitChdir
