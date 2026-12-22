import Kernel.Proofs.UserFaultLeafLoadLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.RunGuardPhysicalFaultQueueReap
import Kernel.Proofs.ScheduleRunParkLocalLoad

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open NetRun.DenialVisit (AtCut PhysicalPlan PhysicalTick VisitInvariant ServiceCut Waiting QueueCut
  installWaiting freshAnswer savedAnswer)
open SlotModel.Schedule (stateWord LoadSite modeAddr InstallBytes Restored Popped flagsRam)
open SlotModel.SysTransition (SavedFrame FastResult procWord CanResume)
open SlotModel.FaultDispatch (RestorePoint Context SavedReturn)
open RunService (DriverWord)
open EgressRun (TxIndices)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a z f x y : PlatformState} {j n q l k t : Nat} {v i : Fin 16} {ret entry sp : Addr} {T : Check}
  {p : Addr} {u r : View}

theorem txInput (hp : TxIndices p) : Inputs p := by
  unfold TxIndices Window at hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem txOutside (hp : TxIndices p) (i : Fin 16) : SlotModel.Schedule.OutsideRestore i p := by
  unfold TxIndices Window at hp
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem driverInstall (hp : DriverWord p) : InstallBytes p := by
  have := hp.range
  refine ⟨⟨hp.input,?_,?_⟩,?_⟩ <;> unfold Window <;> omega

theorem txInstall (hp : TxIndices p) : InstallBytes p := by
  have inp := txInput hp
  unfold TxIndices Window at hp
  refine ⟨⟨inp,?_,?_⟩,?_⟩ <;> unfold Window <;> omega

theorem flagsKeep (ram : Ram) : Frame (fun p => ¬ Window 0x123ffe8 8 p) ram (flagsRam ram) :=
  Frame.afterWrite ram 0x123ffe8 (SysTransition.sanitize (memLoad ram 0x123ffe8 64))
    (.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem txPopped {i : Fin 16} {ret : Addr} {u0 v0 z0 : View}
    (start : Matches u0 (view x)) (restore : Restored i ret u0 v0)
    (pop : Popped (flagsRam v0.ram) z0) (mt : Matches z0 (view y)) :
    Frame TxIndices x.cpu.external y.cpu.external := by
  intro p hp
  have inp := txInput hp
  have last := mt.mem p inp
  rw [pop.ram] at last
  have safe : ¬ Window 0x123ffe8 8 p := by
    unfold TxIndices Window at hp
    unfold Window
    omega
  exact last.trans ((flagsKeep v0.ram p safe).trans
    ((restore.frame p (txOutside hp i)).trans (start.mem p inp).symm))

variable [Kernel.Proofs.NetworkConfig]

theorem FreshTrapVisit.txFrame {f z : PlatformState} (hw : valid w)
    (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    Frame TxIndices f.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,mt,_,_,_,_,_,_,stable,_⟩ := out
  exact (txPopped (.refl _) restore pop mt.ordinary).trans
    (stable.mono fun _ hp => Inputs.stable hw (txInput hp))

theorem RestorePoint.freshQueue (p : RestorePoint w e sig b q z v ret l f)
    (h : WaitingScan w e sig b q z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord f.cpu.external v = 1) (ctx : RoleLoader.Context f.cpu.external v entry sp)
    (lo : entry.toNat < 2^47) (hi : sp.toNat < 2^47)
    (svc : ServiceCut (traceWith e sig b) l) (ready : RankedVisitInputs f)
    (queue : QueueCut e sig b l f) :
    Resume.PlanCost e sig (Known (FreshReturn w e sig)) 157 l f (fun t y =>
      FaultAnswer w e sig b z q t y ∧ ServiceCut (traceWith e sig b) t ∧ RankedVisitInputs y ∧ QueueCut e sig b t y) := by
  have hb := h.boot
  have facts := RestorePoint.facts p h
  have loaded := p.reached.loaded
  have wait (u : Fin 16) (hu : Waiting (traceWith e sig b q) u) : Waiting z u := by
    rw [← h.actual]
    exact hu
  have cpu : ∀ {k a c o}, Edge e sig k a c o → FreshReturn w e sig k a c o →
      RunService.GuardedCpu w e sig k a c o := fun edge s => (freshReturnFacts.check (b := b) hb.1 edge s).2
  have plan := freshTrapReturnReturn (l := l) (sig := sig) hb.2.1 loaded p.reached.memory
    p.reached.mxcsr p.reached.gdt p.word allowed ctx lo hi
  apply (knownReturn cpu freshReturnKeeps hb p.actual ready plan.history).weaken
  rintro t y ⟨path,_,out⟩
  obtain ⟨here,later⟩ := freshFaultArrival facts loaded.atRestore run out
    (FreshTrapVisit.tables out) (FreshTrapVisit.peers out ctx loaded.atRestore.owned facts.peers)
    (FreshTrapVisit.resources out hb.1 facts.resources)
  have guarded := path.map fun _ _ _ _ edge s => cpu edge s
  have roles : Frame ProcessRun.RoleBytes f.cpu.external y.cpu.external :=
    path.fold (fun _ c => Frame ProcessRun.RoleBytes f.cpu.external c.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans ((freshReturnFacts (b := b)).roles s)
  have keeps : Frame Registry.PC.ReturnJournal.kept f.cpu.external y.cpu.external :=
    path.fold (fun _ c => Frame Registry.PC.ReturnJournal.kept f.cpu.external c.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (freshReturnKeeps.keeps hb.1 s)
  have queueT := queue.quiet hb guarded (fun s => s.toQuietCpu) (out.driver hb.1)
    (FreshTrapVisit.txFrame hb.1 out)
  refine ⟨⟨.inl (.inl ⟨here,v,later⟩),fun u hu _ => freshAnswer p ctx out (wait u hu)⟩,
    (ServiceRoles.frame roles).service svc p.actual p.covered guarded (fun s => s.priv)
      (fun _ => serviceSavedImage (i := 0) (out.savedImageFrame 0)) later.serviceAway,
    ready.after (.ofReturn guarded (restoreDma hb p.actual) keeps),queueT⟩

theorem RestorePoint.savedNullQueue (p : RestorePoint w e sig b q z v ret l f)
    (h : WaitingScan w e sig b q z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord f.cpu.external v = 1)
    (live : ProcessRun.field f v ProcessRun.lm.procStateOff = 1)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) (ok : CanResume v f.cpu.external)
    {old : X86.Helpers.Segment} (null : f.cpu.SS = nullDataSegment old)
    (svc : ServiceCut (traceWith e sig b) l) (ready : RankedVisitInputs f)
    (queue : QueueCut e sig b l f) :
    Resume.PlanCost e sig (Known (SavedReturn w e sig v (procWord v f.cpu.external 19))) 153 l f
      (fun t y => FaultAnswer w e sig b z q t y ∧ ServiceCut (traceWith e sig b) t ∧
        RankedVisitInputs y ∧ QueueCut e sig b t y) := by
  have hb := h.boot
  have facts := RestorePoint.facts p h
  have loaded := p.reached.loaded
  have wait (u : Fin 16) (hu : Waiting (traceWith e sig b q) u) : Waiting z u := by
    rw [← h.actual]
    exact hu
  have cpu : ∀ {k a c o}, Edge e sig k a c o →
      SavedReturn w e sig v (procWord v f.cpu.external 19) k a c o →
      RunService.GuardedCpu w e sig k a c o := fun edge s => (savedReturnFacts.check (b := b) hb.1 edge s).2
  have plan := loaded.savedNullReturn (l := l) (sig := sig) hb.2.1 allowed p.word mode ok
    p.reached.memory p.reached.mxcsr p.prior p.reached.gdt null
  apply (knownReturn cpu savedReturnKeeps hb p.actual ready plan.history).weaken
  rintro t y ⟨path,_,out,user⟩
  have own : SlotModel.FaultDispatch.Owner v f :=
    ⟨loaded.root,SlotModel.FaultDispatch.restoreCurrent loaded.atRestore,live⟩
  have typed := path.map fun _ _ _ _ _ s => SlotModel.FaultDispatch.SavedPhys.typed s.phys
  obtain ⟨here,later⟩ := savedFaultArrival facts loaded.atRestore run mode own typed out user
  have guarded := path.map fun _ _ _ _ edge s => cpu edge s
  have roles : Frame ProcessRun.RoleBytes f.cpu.external y.cpu.external :=
    path.fold (fun _ c => Frame ProcessRun.RoleBytes f.cpu.external c.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans ((savedReturnFacts (b := b)).roles s)
  have keeps : Frame Registry.PC.ReturnJournal.kept f.cpu.external y.cpu.external :=
    path.fold (fun _ c => Frame Registry.PC.ReturnJournal.kept f.cpu.external c.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (savedReturnKeeps.keeps hb.1 s)
  have saved : Frame (SavedFrame 0) f.cpu.external y.cpu.external := by
    obtain ⟨_,restore,fr⟩ := out.copied hb.1
    exact (restore.frame.mono (Q := SavedFrame 0) fun _ hp => serviceSavedRestore hp v).trans
      (fr.mono fun _ hp => SavedFrame.input hp)
  have queueT : QueueCut e sig b t y := by
    obtain ⟨_,restoreQ,frQ⟩ := out.copied hb.1
    exact queue.quiet hb guarded (fun s => s.toQuietCpu)
      ((restoreQ.frame.mono fun _ hp => DriverWord.outside hp v).trans (frQ.mono fun _ hp => DriverWord.input hp))
      ((restoreQ.frame.mono fun _ hp => txOutside hp v).trans (frQ.mono fun _ hp => txInput hp))
  refine ⟨⟨.inl (.inl ⟨here,v,later⟩),fun u hu _ => savedAnswer hb.1 p out user (wait u hu)⟩,
    (ServiceRoles.frame roles).service svc p.actual p.covered guarded (fun s => s.priv)
      (fun _ => saved) later.serviceAway,
    ready.after (.ofReturn guarded (restoreDma hb p.actual) keeps),queueT⟩

theorem RestorePoint.savedKernelQueue (p : RestorePoint w e sig b q z v ret l f)
    (h : WaitingScan w e sig b q z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord f.cpu.external v = 1)
    (live : ProcessRun.field f v ProcessRun.lm.procStateOff = 1)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0) (ok : CanResume v f.cpu.external)
    (kss : f.cpu.SS = DescriptorRead.kss)
    (svc : ServiceCut (traceWith e sig b) l) (ready : RankedVisitInputs f)
    (queue : QueueCut e sig b l f) :
    Resume.PlanCost e sig
      (Known (ReturnLog.Saved Registry.PC.ReturnJournal.Extra w e sig v (procWord v f.cpu.external 19)))
      153 l f (fun t y => FaultAnswer w e sig b z q t y ∧ ServiceCut (traceWith e sig b) t ∧
        RankedVisitInputs y ∧ QueueCut e sig b t y) := by
  have hb := h.boot
  have facts := RestorePoint.facts p h
  have loaded := p.reached.loaded
  have wait (u : Fin 16) (hu : Waiting (traceWith e sig b q) u) : Waiting z u := by
    rw [← h.actual]
    exact hu
  have selF : SlotModel.Trap.Selected w e v f :=
    ⟨loaded.ctx.ready,loaded.ctx.segments,loaded.ctx.system,loaded.ctx.image,loaded.root,
      p.reached.memory,loaded.ctx.busOff⟩
  have ks : SlotModel.KernelState f := ⟨.inl loaded.ctx.cs,kss,loaded.ctx.data⟩
  have cpu : ∀ {k a c o}, Edge e sig k a c o →
      ReturnLog.Saved Registry.PC.ReturnJournal.Extra w e sig v (procWord v f.cpu.external 19) k a c o →
      RunService.GuardedCpu w e sig k a c o :=
    fun edge s => ((RankedTick.saved s.narrow).checks (b := b) hb.1 hb.2.1 edge).2
  have plan := ReturnLog.savedAtFiltered (k := l) (sig := sig) (selF.toSlot ks) hb.2.1
    (loaded.reloadReturn allowed p.word mode ok) loaded.ordinary p.reached.mxcsr p.prior p.reached.gdt
  apply (knownReturn cpu savedKernelKeeps hb p.actual ready plan.history).weaken
  rintro t y ⟨path,_,out,user⟩
  have own : SlotModel.FaultDispatch.Owner v f :=
    ⟨loaded.root,SlotModel.FaultDispatch.restoreCurrent loaded.atRestore,live⟩
  have typed := path.map (Q := SlotModel.FaultDispatch.SavedStep w e sig v (procWord v f.cpu.external 19))
    fun _ _ _ _ _ s => .inr (.inr (ReturnLog.Saved.record hb.1 s))
  obtain ⟨here,later⟩ := savedFaultArrival facts loaded.atRestore run mode own typed out user
  have guarded := path.map fun _ _ _ _ edge s => cpu edge s
  have keeps : Frame Registry.PC.ReturnJournal.kept f.cpu.external y.cpu.external :=
    path.fold (fun _ c => Frame Registry.PC.ReturnJournal.kept f.cpu.external c.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.keeps hb.1)
  have roles : Frame ProcessRun.RoleBytes f.cpu.external y.cpu.external :=
    keeps.mono fun _ hp => .inl (.inl hp)
  have saved : Frame (SavedFrame 0) f.cpu.external y.cpu.external := by
    obtain ⟨_,restore,fr⟩ := out.copied hb.1
    exact (restore.frame.mono (Q := SavedFrame 0) fun _ hp => serviceSavedRestore hp v).trans
      (fr.mono fun _ hp => SavedFrame.input hp)
  have queueT : QueueCut e sig b t y := by
    obtain ⟨_,restoreQ,frQ⟩ := out.copied hb.1
    exact queue.quiet hb guarded (fun s => s.toQuietCpu)
      ((restoreQ.frame.mono fun _ hp => DriverWord.outside hp v).trans (frQ.mono fun _ hp => DriverWord.input hp))
      ((restoreQ.frame.mono fun _ hp => txOutside hp v).trans (frQ.mono fun _ hp => txInput hp))
  refine ⟨⟨.inl (.inl ⟨here,v,later⟩),fun u hu _ => savedAnswer hb.1 p out user (wait u hu)⟩,
    (ServiceRoles.frame roles).service svc p.actual p.covered guarded (fun s => s.priv)
      (fun _ => saved) later.serviceAway,
    ready.after (.ofReturn guarded (restoreDma hb p.actual) keeps),queueT⟩

theorem WaitingScan.levelQueue (h : WaitingScan w e sig b q z none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e z) (loc : LoadSite v z)
    (outer : memLoad z.cpu.external 0x123ff48 64 = ret) (active : stateWord z.cpu.external v = 1)
    (svc : ServiceCut (traceWith e sig b) q) (ready : RankedVisitInputs z) (queue : QueueCut e sig b q z) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (Known (LoadTick w e sig v)) n q z
      (fun t y => LevelPost w e sig b z q t y ∧ QueueCut e sig b t y) := by
  have hb := h.boot
  have hw : valid w := hb.1
  have install := (h.installLocal ctx loc outer active svc ready).map
    (Q := Known (LoadTick w e sig v)) fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  obtain ⟨m,joined⟩ := Cost.bindVariable install
    (S := fun t y => LevelPost w e sig b z q t y ∧ QueueCut e sig b t y) (by
    rintro l f ⟨p,svcL,readyF⟩
    have facts := RestorePoint.facts p h
    have loaded := p.reached.loaded
    have qF : QueueCut e sig b l f := queue.quiet hb
      (p.typed.map fun _ _ _ _ _ s => (FaultTick.install (b := b) s).guarded hw) (fun s => s.toQuietCpu)
      (loaded.frame.mono fun _ hp => driverInstall hp) (loaded.frame.mono fun _ hp => txInstall hp)
    have wait (u : Fin 16) (hu : Waiting (traceWith e sig b q) u) : Waiting z u := by
      rw [← h.actual]
      exact hu
    have run : stateWord f.cpu.external v = 1 :=
      (loaded.frame.load (n := 32)
        (SlotModel.Schedule.InstallBytes.field v (off := 688) (len := 4) (by decide))).trans active
    have live : ProcessRun.field f v ProcessRun.lm.procStateOff = 1 :=
      UInt32.toBitVec_inj.mp ((ProcessRun.field_load f v (off := 688) (by decide)).symm.trans run)
    obtain ⟨_,status⟩ := facts.peers v (.inl live)
    cases status with
    | fresh _ fctx lo hi =>
      exact ⟨157,((RestorePoint.freshQueue p h allowed run fctx lo hi svcL readyF qF).map
        (Q := Known (LoadTick w e sig v)) fun _ _ _ _ _ s => ⟨.inr (.inl s.1),s.2⟩).weaken
        fun ⟨ans,s,r,qq⟩ => ⟨⟨.inl ans,s,r⟩,qq⟩⟩
    | saved _ reply =>
      have mode : memLoad f.cpu.external (modeAddr v) 32 = 0 := reply.mode
      by_cases ok : CanResume v f.cpu.external
      · rcases loaded.ctx.ss with kss | ⟨old,null⟩
        · exact ⟨153,((RestorePoint.savedKernelQueue p h allowed run live mode ok kss svcL readyF qF).map
            (Q := Known (LoadTick w e sig v))
            fun _ _ _ _ _ s => ⟨.inr (.inr (.inr (.inl ⟨_,s.1⟩))),s.2⟩).weaken
            fun ⟨ans,s,r,qq⟩ => ⟨⟨.inl ans,s,r⟩,qq⟩⟩
        · exact ⟨153,((RestorePoint.savedNullQueue p h allowed run live mode ok null svcL readyF qF).map
            (Q := Known (LoadTick w e sig v))
            fun _ _ _ _ _ s => ⟨.inr (.inr (.inl ⟨_,s.1⟩)),s.2⟩).weaken
            fun ⟨ans,s,r,qq⟩ => ⟨⟨.inl ans,s,r⟩,qq⟩⟩
      · have bad := (loaded.richBadReturnPhys (l := l) (sig := sig) hb.2.1 allowed p.word mode ok).history
        obtain ⟨n,plan⟩ := Cost.bindVariable (S := fun t y => LevelPost w e sig b z q t y ∧ QueueCut e sig b t y) (bad.map (Q := Known (LoadTick w e sig v))
          fun _ _ _ _ _ s => ⟨.inr (.inr (.inr (.inr (.inl s)))),.inl (richEnd s)⟩) (by
          rintro m g ⟨_,_,path,bound,gctx,root,keep,data,out⟩
          have tf := RestorePoint.failure p h active (path.map fun _ _ _ _ _ s => s.1) bound gctx
            root keep data out
          have svcM := tf.badService svcL
          have readyG := readyF.after tf.badEndpoint
          obtain ⟨n,_,next⟩ := tf.nextWaitingQueue svcM (tf.badQueue qF)
          obtain ⟨covM,actM,_⟩ := path.traced p.actual p.covered
          have ql := p.bound
          refine ⟨n,(next.history.map (Q := Known (LoadTick w e sig v))
            fun _ _ _ _ _ s => ⟨.inr (.inr (.inr (.inr (.inr ⟨_,s⟩)))),.inl s.1.kernelEnd⟩).weaken ?_⟩
          rintro t y ⟨span,lo,⟨rn,dead,others⟩,endpoint,svcT,qT⟩
          obtain ⟨_,actT,_⟩ := span.traced actM covM
          have qt : q ≤ t := by omega
          have away (u : Fin 16) (alive' : ∀ s, q ≤ s → s ≤ t →
              Transport.live ProcessRun.lm (traceWith e sig b s) u) : u ≠ v := by
            intro eq
            subst eq
            have now := alive' t qt (Nat.le_refl _)
            rw [actT] at now
            exact dead now
          refine ⟨⟨?_,svcT,readyG.after endpoint⟩,qT⟩
          rcases rn with done | ⟨u,_,_,lt,move,ctx',loc',word',run',_⟩
          · refine .inl ⟨done,?_⟩
            intro u hu alive'
            obtain ⟨still,priv⟩ := others u (away u fun s lo hi => alive' s lo hi)
              (installWaiting p (wait u hu))
            exact NetRun.DenialVisit.Answer.kernel priv still
          refine .inr ⟨u,lt,move.state,ctx',loc',word',run',?_⟩
          intro l' y' le fa
          obtain ⟨park,ans⟩ := fa
          refine ⟨rejectEarlier lt park,ans.restart qt (by omega) ?_⟩
          intro u hu alive'
          rw [actT]
          exact (others u (away u alive') (installWaiting p (wait u hu))).1)
        exact ⟨_,plan⟩
    | blocked wait' _ _ =>
      exact absurd (run.symm.trans wait') (by decide))
  exact ⟨27+m,by omega,joined⟩

theorem faultLoadQueueBelow (n : Nat) : ∀ {start q : Nat} {z : PlatformState} {ret : Addr} {v : Fin 16},
    alive z < n → WaitingScan w e sig b q z none ret → (ret = 0x20749b ∨ ret = 0x2071d0) →
    Context w e z → LoadSite v z → memLoad z.cpu.external 0x123ff48 64 = ret →
    stateWord z.cpu.external v = 1 → AtCut VisitInvariant w e sig b start q z →
    ServiceCut (traceWith e sig b) q → RankedVisitInputs z → QueueCut e sig b q z →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) q z := by
  induction n with
  | zero => intro _ _ _ _ _ lt; exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro start q z ret v lt h allowed ctx loc outer active cut svc ready queue
    obtain ⟨m,pos,known⟩ := h.levelQueue allowed ctx loc outer active svc ready queue
    have lifted := (loadFacts.plan cut h.seen h.common.device h.registered h.common.roles known).history
    obtain ⟨c,joined⟩ := Cost.bindVariable lifted (S := fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) (by
      rintro l y ⟨span,_,⟨post,svcL,readyY⟩,qY⟩
      rcases post with done | ⟨u,less,scan,ctx',loc',word',run',transfer⟩
      · exact ⟨0,.here ⟨⟨done,svcL,readyY⟩,qY⟩⟩
      have cut' := cut.advanceSeen h.seen span
      obtain ⟨c,_,tail⟩ := ih (by omega) scan (.inr rfl) ctx' loc' word' run' cut' svcL readyY qY
      refine ⟨c,tail.history.weaken ?_⟩
      rintro l' y' ⟨_,lo',⟨ans,svc',ready'⟩,q'⟩
      exact ⟨⟨transfer (by omega) ans,svc',ready'⟩,q'⟩)
    exact ⟨m+c,by omega,joined⟩

theorem WaitingScan.faultLoadQueue {start : Nat} (h : WaitingScan w e sig b q z none ret)
    (cut : AtCut VisitInvariant w e sig b start q z) (svc : ServiceCut (traceWith e sig b) q)
    (ready : RankedVisitInputs z) (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e z)
    (loc : LoadSite v z) (outer : memLoad z.cpu.external 0x123ff48 64 = ret)
    (run : stateWord z.cpu.external v = 1) (queue : QueueCut e sig b q z) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b z q 16 l y ∧ QueueCut e sig b l y) q z :=
  faultLoadQueueBelow (alive z + 1) (Nat.lt_succ_self _) h allowed ctx loc outer run cut svc ready queue

end Kernel.Proofs.Direct.RunGuardCold
