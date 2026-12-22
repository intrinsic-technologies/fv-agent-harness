import Kernel.Proofs.UserCopyFsVisit
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes HistKeptF fileLeafF leafHistoryF)
open RunGuardCold.Fresh (HistKept FreshKeepW)
open NetRun.DenialVisit (Leaf Widen DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits QueueRow QueueCut transferHeld)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

open CopyGuard (WithSite WithBoundary)

theorem capVisitQueueU {rr r : Addr} {dcost : Nat}
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check)
    (inRange : rr.toNat < 34) (away : rr ≠ 34 ∧ rr ≠ 35)
    (deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.NoCopy.Proof dcost x (SlotModel.SysTransition.Answer i x r))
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
      restricted w h.cpu.external → regRax (traceWith e sig b j).cpu = rr →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (WithSite e sig i (B w e sig b)) cost l h
        (BodyReturn w e sig b i l h)) :
    CopyGuard.QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  intro w e sig b j i n ip lent call ok qcut
  have entry := lent.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = rr := BitVec.eq_of_toNat_eq ok
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have typed : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (WithBoundary e sig b (VisitTick (B w e sig b) w e sig)) cost
      (j+1) (traceWith e sig b (j+1)) (AnswerEnd w e sig b j i) := by
    by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
    · obtain ⟨c,big,plan⟩ :=
        Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir.deniedPlan (B := B w e sig b) call
          (fun o => deny o nr cap)
      have pos : 0 < c := by omega
      refine ⟨c,pos,((CopyGuard.offTrace plan rfl p.covered (fun t => t.2)).map
        (Q := WithBoundary e sig b (VisitTick (B w e sig b) w e sig))
        fun _ _ _ _ _ t => ⟨t.1.1,t.2⟩).weaken ?_⟩
      rintro l d ⟨path,lo,_,_,sched⟩
      obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
        SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
      exact .inl ⟨⟨_,RunGuardCold.refusedReady p src call pos ⟨path,lo,sched.queued,sched.conditions,
        ⟨roles,ch,files,bal,ends,tables,sched.queued.selected.memory,
          svc.finish (sched.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
        svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers sched.queued⟩⟩,
        sched.queued.selected.ready.core.priv,sched.queued.frame.mono fun _ hp => ⟨hp.1.1,hp.1.2.1⟩,
        (ProcessRun.field_load d i (off := 688) (by decide)).trans
          (congrArg UInt32.toBitVec sched.queued.runnable),
        sched.queued.frame.mono fun q hq => ⟨filterInput q hq,filterOutside i q hq⟩⟩
    exact allowedPlanU call p src chk nr inRange cap (fun t => (check t).2.priv)
      fun pre ent hist fresh hd mt ae rd kc hm => body src call pre ent hist fresh hd mt ae rd kc hm nr
  obtain ⟨m,pos,path⟩ := typed
  have hw : valid w := p.boot.1
  have phys := visitPlanKeepU entry
    (fun actual dbg ent pre => NetRun.debugDeliveryProtected p.boot actual dbg ent pre)
    path check fun edge hit => effects p.boot edge hit
  refine ⟨m,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2⟩⟩
  rintro l d ⟨span0,_,atStop⟩
  have span := span0.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ hit => hit.1
  rcases atStop with ⟨stop,priv,keep,run,filt⟩ | atStop
  · exact ⟨stop,transferHeld src (by rw [nr]; exact ⟨away.1,away.2,by intro bad; rw [bad] at inRange; simp at inRange⟩) (entry.cut span).actual priv
      ((RunGuardCold.Fresh.FreshKeepW.guards keep).mono fun _ hp => .inr hp)
      (fun _ ne => RunGuardCold.Fresh.FreshKeepW.held keep ne),
      lent.freshLocal span priv run keep filt,
      qcut.fresh lent span0 (fun hit => quietOf hw check hit.2.1) keep⟩
  obtain ⟨drv,txi⟩ := VisitChdir.FinalCwd.frames atStop
  obtain ⟨⟨stop,priv,keep⟩,run,filt⟩ := atStop
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    (RunGuardCold.Fresh.FreshKeepCwd.guards keep).mono fun _ hp => .inr hp
  have held : ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external d.cpu.external :=
    fun _ ne => RunGuardCold.Fresh.FreshKeepCwd.held keep ne
  exact ⟨stop,transferHeld src (by rw [nr]; exact ⟨away.1,away.2,by intro bad; rw [bad] at inRange; simp at inRange⟩) (entry.cut span).actual priv roles held,
    lent.answerLocal span priv run roles held (fun _ ne => VisitChdir.localPeerFdsCwd keep ne) drv filt,
    VisitChdir.queueCutFrames qcut lent span0 (fun hit => quietOf hw check hit.2.1) drv txi⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
