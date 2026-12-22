import Kernel.Proofs.ProcessForkShort

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall GuardBytes ForkNM ForkScratch
  OutsideFork SuccNM SuccScratch)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes stateWord)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ForkRunL ForkOutcomeL ForkPreL PrepL
  forkChosenLocal forkSuccessQueue CopyHandoffWithTrapWords SuccessTameTick)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open RunGuardCold (ParkLocal ParkEndpoint ParkSlot)
open ProcessRun (RoleBytes)
open Schedule (procTF_nat OutsideTF)
open DeferredTx (Retained)
open ProcessFiles (ForkCopyFrom ForkCut forkService forkQueueStart)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f d : PlatformState} {j k h l m n : Nat} {T : Check} {i c : Fin 16} {ip v : Addr}

theorem ServiceOrigin.forkSpan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (origin : ServiceOrigin w e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Span e sig T j (traceWith e sig b j) m d)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate VisitInvariant w e sig b k) :
    Span e sig (PhysicalTick VisitInvariant w e sig b) j (traceWith e sig b j) m d := by
  let I : Resume.Post := fun k a =>
    Span e sig (PhysicalTick VisitInvariant w e sig b) j (traceWith e sig b j) k a ∧
    Span e sig T j (traceWith e sig b j) k a ∧
    Ledger w e sig b k ∧ Calibrated e sig b k a ∧ Retained w (traceWith e sig b) (obsWith e sig b) k
  have initial : I j (traceWith e sig b j) :=
    ⟨.zero _ _,.zero _ _,ledger,cal,held⟩
  suffices I m d from this.1
  apply path.fold I initial
  rintro k a c obs ⟨physical,span,bal,time,old⟩ edge hit
  obtain ⟨cov,atK,_⟩ := span.traced rfl cv
  obtain ⟨_,atC,atObs⟩ := edge.actual atK cov
  subst a c obs
  have facts := effects cov span edge hit
  obtain ⟨strong,cpu⟩ := check edge hit
  have prior := span.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ e s => (check e s).2
  obtain ⟨_,_,ctx⟩ := origin.interval hb prior
  obtain ⟨sent,service,retained⟩ := old.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb bal cpu edge facts.site sent service
  have next := facts.clock time
  exact ⟨physical.snoc edge ⟨cpu.priv,⟨strong,guard⟩,next.cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,span.snoc edge hit,bal.advance guard,next,retained⟩

theorem forkSuccessCut (start : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : regRax (traceWith e sig b k).cpu = 22)
    (closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff ≠ 0)
    (path : Span e sig (ForkRunL w e sig b i) (k+1) (traceWith e sig b (k+1)) l f)
    (source : ForkCopyFrom w e sig b k i ip h x c l f)
    (tspan2 : Span e sig (SuccessTameTick w e sig b i c (NetRun.pidCounter f)) l f m d)
    (ready : RunGuardCold.AnswerReady w e sig b (UserResources w) i v m d)
    (pend : PendingKept i (traceWith e sig b k).cpu.external d.cpu.external)
    (state : ∀ a, a ≠ i → stateWord (traceWith e sig b k).cpu.external a = 1 →
      stateWord d.cpu.external a = 1)
    (live : SlotModel.ProcessRun.ForkLive w (view x).regs i c (view f) (view d))
    (frU : Frame (SuccNM i c) (traceWith e sig b k).cpu.external d.cpu.external)
    (last : Shrinking (traceWith e sig b) m) : ForkCut w e sig b k i v m d := by
  have entry := forkService start
  have qcut := forkQueueStart start
  have away : regRax (traceWith e sig b k).cpu ≠ 34 ∧ regRax (traceWith e sig b k).cpu ≠ 35 ∧ regRax (traceWith e sig b k).cpu ≠ 36 := by
    rw [nr]
    decide
  have ent := entry.backedVisit.forgetBacking
  have hb := ent.here.boot
  have hw := hb.1
  have he := call.env
  have src := ent.src
  have user := src.user.cpu.ready.slot.user.cpl
  have chk := (ent.log.user user).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk ent.here.covered src.registered
  have span := (forkPrefixPhysical ent path).1
  have cut := ent.cut span
  have gspan := path.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ edge g => (ForkRunL.checked he hw edge g).2
  have atL := cut.actual
  subst atL
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 := ⟨k,cut.order,user⟩
  have pidL := cut.pid seen
  obtain ⟨_,_,_,ent',_⟩ := source.entry.1
  have userF := source.frame
  have run := source.resources.run
  have pn := SlotModel.ProcessRun.Family.forker_ne_zero ent'.origin.roles (.inl ent'.origin.runnable) closed
  have diff := source.diff
  have dz : c ≠ 0 := by have := source.big; omega
  have origin : ServiceOrigin w e sig b l (traceWith e sig b l) :=
    ⟨k+1,_,dev,reg,ent.here.covered,gspan⟩
  have dma : (traceWith e sig b l).nic.cfg.dma = c6iMetalLayout.nicDma := by
    have d0 := (DmaRun.config hb sig l).1
    change (raiseSignal (sig l) (traceWith e sig b l)).nic.cfg.dma = c6iMetalLayout.nicDma at d0
    rwa [(raised_fields _ _).1] at d0
  have span2 := ServiceOrigin.forkSpan hb cut.covered origin cut.balance
    (cut.extra seen).calibrated cut.held tspan2 (fun _ g => ⟨g.strong,g.cpu⟩)
    fun _ sspan _ g => SuccessTameTick.visitUpdate (j := l) g hb pn dz diff run pidL sspan
      call.start.origin.entered nr closed cut.order
      (SlotModel.ProcessRun.Family.guardedKernel gspan)
      (ProcessRun.role_eq ((ForkNM.guards userF).mono fun _ hp => .inr hp) i (by decide) (by decide))
      (fun u _ => SlotModel.ProcessRun.Family.familyUsed (cut.extra seen).family u)
  have queue : QueueCut e sig b m d :=
    queueOf qcut entry (gspan.trans (tspan2.map fun _ _ _ _ _ g => g.cpu))
      (frU.mono fun _ hp => succ_driver hp) (frU.mono fun _ hp => succ_indices hp)
  have whole := span.trans span2
  have priv := ready.selected.ready.core.priv
  have rolesF : Frame RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b l).cpu.external := (ForkNM.guards userF).mono fun _ hp => .inr hp
  have park := SlotModel.ProcessRun.Family.chosenPark hw dma pn dz tspan2 live
  have ep := (frameEndpoint (y := traceWith e sig b l) run rolesF
    (fun _ ne => userF.mono fun _ hp => nm_fds ne hp) (userF.mono fun _ hp => nm_driver hp)
    (userF.mono fun _ hp => nm_filter hp)).trans park.1
  have lo : 4 ≤ NetRun.pidCounter (traceWith e sig b l) := pidL.bound.1
  exact ⟨ent.cut whole,ready,transferPending src away (ent.cut whole).actual priv state pend,
    entry.localOf whole priv ep
      (fun h => SlotModel.ProcessRun.Family.chosenServiceParent hw diff pn run lo tspan2
        (h.frame rolesF))
      (fun _ => (ParkSlot.held (ForkNM.held userF fun h => pn h.symm)).trans park.2),queue,last⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
