import Kernel.Proofs.FamilyForkQueueSuccess
import Kernel.Proofs.FamilyForkQueueRefused
import Kernel.Proofs.FamilyForkLocalRow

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
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l n : Nat} {i c v : Fin 16} {ip : Addr} {m r : Ram} {q : Addr}

theorem nm_indices (hq : TxIndices q) : ForkNM i q := by
  obtain ⟨inp,out⟩ := queued_indices (i := i) hq
  have := i.isLt
  unfold TxIndices Window at hq
  refine ⟨inp,out,?_⟩
  rintro (hw | hr)
  · unfold Window at hw
    omega
  · have := SlotModel.SysTransition.region_nat i hr
    omega

theorem of_indices (hq : TxIndices q) : OutsideFork i q := by
  obtain ⟨inp,out⟩ := queued_indices (i := i) hq
  unfold TxIndices Window at hq
  refine ⟨inp,out,?_⟩
  unfold Window
  omega

theorem succ_driver (hq : RunService.DriverWord q) : SuccNM i c q := by
  obtain ⟨inp,out⟩ := queued_driver (i := i) hq
  have rg := hq.range
  exact ⟨inp,out,SlotModel.ProcessRun.Family.succ_off_high (by omega) (by omega)⟩

theorem succ_indices (hq : TxIndices q) : SuccNM i c q := by
  obtain ⟨inp,out⟩ := queued_indices (i := i) hq
  unfold TxIndices Window at hq
  exact ⟨inp,out,SlotModel.ProcessRun.Family.succ_off_high (by omega) (by omega)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem forkQueue : QueueRow (fun r _ _ _ => r = 22) AnswerStop := by
  intro w e sig b k i n ip entry call acc qcut
  have nr : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq (by rw [acc]; rfl)
  have away : regRax (traceWith e sig b k).cpu ≠ 34 ∧ regRax (traceWith e sig b k).cpu ≠ 35 ∧ regRax (traceWith e sig b k).cpu ≠ 36 := by
    rw [nr]
    decide
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact forkDeniedQueue entry call nr qcut closed
  by_cases full : SlotModel.ProcessRun.pidFull (traceWith e sig b k).cpu.external
  · exact forkFullQueue entry call nr qcut closed full
  have ent := entry.backedVisit.forgetBacking
  have hb := ent.here.boot
  have hw := hb.1
  have he := call.env
  have src := ent.src
  have user := src.user.cpu.ready.slot.user.cpl
  have chk := (ent.log.user user).1
  obtain ⟨dev,reg⟩ := src.user.system.device.covered hb chk ent.here.covered src.registered
  have db : DebugProtection w e sig b := fun act d en pre =>
    NetRun.debugDeliveryProtected hb act d en pre
  have dormant := ent.prior.2.dormant (.inl user)
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have next := entry.pid.bound
    unfold Direct.LoaderBoundary.PidBound at next ⊢
    rw [same] at next
    exact next
  obtain ⟨c0,pos0,plan⟩ := forkChosenLocal ent.here src ent.log call nr closed full bound
  have phys1 := guardedUpdatePlan hb ent.here.covered dev reg ent.balance ent.calibrated
    ent.current.1 plan.history (fun edge h => ForkRunL.checked he hw edge h)
    fun _ _ edge h => (ForkRunL.effects he hb db edge h).update
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable phys1.history (S := fun l y =>
      AnswerStop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (by
    rintro l f ⟨span,_,tspan,_,out⟩
    have cut := ent.cut span
    have gspan : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l f :=
      tspan.map fun _ _ _ _ edge h => (ForkRunL.checked he hw edge h).2
    rcases out with ⟨ready,_,fr⟩ | ⟨ready,_,fr⟩ | hand
    · have priv := ready.selected.ready.core.priv
      have roles := (OutsideFork.guards fr).mono fun _ hp => .inr hp
      exact ⟨0,.here ⟨⟨_,ready⟩,
        transferHeld src away cut.actual priv roles fun _ ne => OutsideFork.held fr ne,
        entry.answerLocal span priv ready.runnable roles (fun _ ne => OutsideFork.held fr ne)
          (fun _ ne => fr.mono fun _ hp => of_fds ne hp) (fr.mono fun _ hp => of_driver hp)
          (fr.mono fun _ hp => of_filter hp),
        queueOf qcut entry gspan (fr.mono fun _ hp => of_driver hp)
          (fr.mono fun _ hp => of_indices hp)⟩⟩
    · have priv := ready.selected.ready.core.priv
      have roles := (ForkNM.guards fr).mono fun _ hp => .inr hp
      exact ⟨0,.here ⟨⟨_,ready⟩,
        transferHeld src away cut.actual priv roles fun _ ne => ForkNM.held fr ne,
        entry.answerLocal span priv ready.runnable roles (fun _ ne => ForkNM.held fr ne)
          (fun _ ne => fr.mono fun _ hp => nm_fds ne hp) (fr.mono fun _ hp => nm_driver hp)
          (fr.mono fun _ hp => nm_filter hp),
        queueOf qcut entry gspan (fr.mono fun _ hp => nm_driver hp)
          (fr.mono fun _ hp => nm_indices hp)⟩⟩
    have atL := cut.actual
    subst atL
    have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 := ⟨k,cut.order,user⟩
    have pidL := cut.pid seen
    obtain ⟨_,_,_,_,_,_,_,ent',_,_,_,_,userF,_,_,_,_,_,_,_,_,_,_,_,fres,_,_⟩ := id hand
    have run := fres.run
    have pn : i ≠ 0 :=
      SlotModel.ProcessRun.Family.forker_ne_zero ent'.origin.roles (.inl ent'.origin.runnable) closed
    obtain ⟨c,diff,dz,_,n2,_,sp⟩ := forkSuccessQueue ent.here src ent.log call dormant hand
    have origin : ServiceOrigin w e sig b l (traceWith e sig b l) :=
      ⟨k+1,_,dev,reg,ent.here.covered,gspan⟩
    have dma : (traceWith e sig b l).nic.cfg.dma = c6iMetalLayout.nicDma := by
      have d0 := (DmaRun.config hb sig l).1
      change (raiseSignal (sig l) (traceWith e sig b l)).nic.cfg.dma = c6iMetalLayout.nicDma at d0
      rwa [(raised_fields _ _).1] at d0
    have phys2 := ServiceOrigin.guardPlan hb cut.covered origin cut.balance
      (cut.extra seen).calibrated cut.held sp.history (fun _ g => ⟨g.strong,g.cpu⟩)
      fun _ sspan _ g => SuccessTameTick.visitUpdate (j := l) g hb pn dz diff run pidL sspan
        call.start.origin.entered nr closed cut.order
        (SlotModel.ProcessRun.Family.guardedKernel gspan)
        (ProcessRun.role_eq ((ForkNM.guards userF).mono fun _ hp => .inr hp) i (by decide) (by decide))
        (fun u _ => SlotModel.ProcessRun.Family.familyUsed (cut.extra seen).family u)
    refine ⟨n2,phys2.history.weaken ?_⟩
    rintro l' d ⟨span2,_,tspan2,_,ready,pend,state,⟨rs,live⟩,frU⟩
    have queue : QueueCut e sig b l' d :=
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
    exact ⟨⟨_,ready⟩,transferPending src away (ent.cut whole).actual priv state pend,
      entry.localOf whole priv ep
        (fun h => SlotModel.ProcessRun.Family.chosenServiceParent hw diff pn run lo tspan2
          (h.frame rolesF))
        (fun _ => (ParkSlot.held (ForkNM.held userF fun h => pn h.symm)).trans park.2),queue⟩)
  exact ⟨c0+m,by omega,total⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
