import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer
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

def FinalW (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun l d =>
  AnswerStop w e sig b j i l d ∧ d.cpu.CPL = 0 ∧
    Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external ∧
    SlotModel.Schedule.stateWord d.cpu.external i = 1 ∧
    Frame FilterBytes (traceWith e sig b j).cpu.external d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m : Nat} {i : Fin 16} {ip : Addr} {B : Check}

theorem allowedPlanW {rr land : Addr} {depth : Nat} (call : IssuedCall w e sig b j i n ip)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = rr) (inRange : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (cap : field (traceWith e sig b j) i lm.procFsCapOff ≠ 0)
    (body : ∀ {k a l h y x},
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig B cost l h (fun t c =>
        RunGuardCold.Fresh.EndAtW w e sig b i l h t c ∧
          (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
          ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
          (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VisitTick B w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (FinalW w e sig b j i) := by
  have he := call.env
  have hw : valid w := p.boot.1
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have plan1 : Resume.PlanCost e sig (VisitTick B w e sig) (c0+(162+((9+depth)+2))) (j+1)
      (traceWith e sig b (j+1)) (fun l h => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h ∧
        SlotModel.Ready w e h ∧ SlotModel.KernelState h ∧ SlotModel.Kept a h ∧
        SlotModel.DataKept a h ∧ Frame FilterBytes a.cpu.external h.cpu.external ∧
        ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view h)) := by
    refine (first.history.map (Q := VisitTick B w e sig)
      fun _ _ _ _ _ hit => .inl (.inl (.inl hit))).bind ?_
    rintro k a ⟨pre0,_,ent⟩
    apply ((Registry.PC.Avoid.followOther (sig := sig) (i := k)
      (Widen.input HistKeptF.input) (SlotModel.kernelHandler he)
      ent.selected.ready ent.selected.kernel
      (fileLeafF (SlotModel.FsRun.VisitMkdir.Framed.routedFile ent.origin nr inRange ordinary
        route jump)) (.refl _)).history.map (Q := VisitTick B w e sig)
      fun _ _ _ _ _ s => .inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s))).weaken
    rintro l h ⟨span,_,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
    exact ⟨k,a,pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1,ent,
      span.map fun _ _ _ _ _ hit => leafHistoryF hit,rd,kc,kp,dk,
      SlotModel.FsRun.FamilyFiles.VisitStatPath.Span.filter
      (fun hit => SlotModel.FsRun.FamilyFiles.VisitStatPath.Leaf.filter (fun _ hp => .inr hp) hit) span,x,y,fresh,hd,mt⟩
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable plan1
    (S := fun l c => RunGuardCold.Fresh.RepliedW w e sig b j i ip l c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame FilterBytes (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨k,a,pre,ent,hist,rd,kc,kp,dk,fd,x,y,fresh,hd,mt⟩
    rw [nr] at hd
    have ticks : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l h :=
      (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
        (hist.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inr (Or.inl s))
    have hm : restricted w h.cpu.external :=
      ticks.fold (fun _ z => restricted w z.cpu.external) p.restricted fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
    have fj : Frame FilterBytes (traceWith e sig b j).cpu.external h.cpu.external :=
      (ent.frame.mono filterInput).trans fd
    obtain ⟨count,_,run⟩ := body pre ent hist fresh hd mt (allowedEntry src ent fresh hd mt cap)
      rd kc hm
    exact ⟨count,(run.map (Q := VisitTick B w e sig) fun _ _ _ _ _ s => .inr s).weaken fun out =>
      ⟨RunGuardCold.Fresh.finishAtW src call pre ent hist rd kp dk fresh hd mt out.1 out.2.1
        out.2.2.1,out.2.2.2.1,fj.trans out.2.2.2.2⟩⟩)
  refine ⟨c0+(162+((9+depth)+2))+m+14,by omega,path.history.bind ?_⟩
  rintro l c ⟨_,long,rp,nb,fc⟩
  apply ((RunGuardCold.Fresh.DescriptorPhysical.answerPhysF he p src chk call rp long nb).map
    (Q := VisitTick B w e sig) fun _ _ _ _ _ s => .inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s))).weaken
  rintro _ d ⟨⟨pick,res⟩,rd,keep,run,fr⟩
  exact ⟨⟨_,pick.ready (by omega) res⟩,rd.core.priv,keep,
    (ProcessRun.field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec run),
    fc.trans fr⟩

theorem capVisitQueueW {rr land r : Addr} {depth dcost : Nat}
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
      restricted w h.cpu.external → regRax (traceWith e sig b j).cpu = rr →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (B w e sig b) cost l h (fun t c =>
        RunGuardCold.Fresh.EndAtW w e sig b i l h t c ∧
          (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
          ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
          (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  intro w e sig b j i n ip lent call ok qcut
  have entry := lent.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = rr := BitVec.eq_of_toNat_eq ok
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have typed : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VisitTick (B w e sig b) w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (FinalW w e sig b j i) := by
    by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
    · obtain ⟨c,big,plan⟩ := deniedPlan (B := B w e sig b) call
        (fun o => deny o nr cap)
      have pos : 0 < c := by omega
      refine ⟨c,pos,plan.weaken ?_⟩
      rintro l d ⟨path,lo,_,_,sched⟩
      obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
        SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
      exact ⟨⟨_,RunGuardCold.refusedReady p src call pos ⟨path,lo,sched.queued,sched.conditions,
        ⟨roles,ch,files,bal,ends,tables,sched.queued.selected.memory,
          svc.finish (sched.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
        svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers sched.queued⟩⟩,
        sched.queued.selected.ready.core.priv,sched.queued.frame.mono fun _ hp => ⟨hp.1.1,hp.1.2.1⟩,
        (ProcessRun.field_load d i (off := 688) (by decide)).trans
          (congrArg UInt32.toBitVec sched.queued.runnable),
        sched.queued.frame.mono fun q hq => ⟨filterInput q hq,filterOutside i q hq⟩⟩
    exact allowedPlanW call p src chk nr inRange ordinary route jump cap
      fun pre ent hist fresh hd mt ae rd kc hm => body src call pre ent hist fresh hd mt ae rd kc hm nr
  obtain ⟨m,pos,path⟩ := typed
  have hw : valid w := p.boot.1
  have phys := visitPlanKeep entry (db p.boot) path check fun edge hit => effects p.boot edge hit
  refine ⟨m,pos,(phys.history.weaken ?_).map fun _ _ _ _ _ hit => hit.1⟩
  rintro l d ⟨span0,_,stop,priv,keep,run,filt⟩
  have span := span0.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ hit => hit.1
  exact ⟨stop,transferHeld src (by rw [nr]; exact ⟨away.1,away.2,by intro bad; rw [bad] at inRange; simp at inRange⟩) (entry.cut span).actual priv
    ((RunGuardCold.Fresh.FreshKeepW.guards keep).mono fun _ hp => .inr hp)
    (fun _ ne => RunGuardCold.Fresh.FreshKeepW.held keep ne),
    lent.freshLocal span priv run keep filt,
    qcut.fresh lent span0 (fun hit => quietOf hw check hit.2) keep⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
