import Kernel.Proofs.UserCopyCallerWait
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.VisitWaitQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open ProcessRun (lm FieldEq role_eq extend_boot)
open SlotModel.SysTransition (CodeCheck WithRx WaitKcP WaitParkTickP SlotEdge ParkPaired
  frameR PassiveR waitRaw waitRoles physUpdate slotStores_nic edgeAccess spanBacked current_load)
open SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j l k n nr : Nat} {i : Fin 16} {C : Prop} {o : StepObs}
  {V : Resume.Post}

theorem bodyPhysicalChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (cut : AtCut VisitInvariant w e sig b j l h)
    (dev : Assembly.Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (req : i = 0 → Transport.request lm pin (traceWith e sig b) j l nr)
    (back : UserRun.TrapBacked h.cpu.external)
    (path : Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (BodyTick w e sig b C i)) n l h V) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) n l h V := by
  have hb := cut.boot
  have actual := cut.actual
  subst h
  have vi := cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
  refine CopyGuard.guardedUpdatePlan hb cut.covered dev reg cut.balance vi.calibrated cut.held path
    (fun _ hit => ⟨hit.checked.2.strong,hit.paired.1.tick.2.2.2.2.1⟩) ?_
  intro t _ span edge hit
  refine physUpdate hb edge (waitRaw hit.raw) hit.paired.1.tick (slotStores_nic hb.1) ?_
    (waitRoles hb edge hit.checked)
  by_cases zero : i = 0
  · exact .request (requestThrough hb.1 cut.covered (req zero) span)
  have present := spanBacked (fun h => (CodeCheck.control h.raw).1) span back
  exact edgeAccess (CodeCheck.control hit.raw).1.priv.1
    (SlotEdge.protected hb rfl edge hit.slot zero present)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
open NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {i : Fin 16} {j n k l : Nat} {ip : Addr} {x y : View}

caller_cost [] in Kernel.Proofs.Direct.SlotModel.SysTransition.waitTicksPairedP

theorem AtHandler.followChecked {Kc : Check} (p : AtHandler w e sig b l i c)
    (code : SysTransition.TrapCodeU (CopyGuard.Entry i) (fun _ => False) (UserCopy.Bulk.slotStores true i)
      w e sig Kc n (view c) (Result w i c))
    (pause : ∀ {k a d o}, Trap.Interruption w e sig k a d o → Kc k a d o) :
    0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (SysTransition.CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (SysTransition.WithRx Kc)) n l c (BodyPost w e i c) := by
  refine ⟨?_,SysTransition.followCodeUK (i := l) code (Trap.handler p.env) p.ready
    (.inl p.kernel.segments) ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _)
    (UserCopy.Bulk.slotStores.protects p.world true i) Direct.HighCert.Policy.none trivial
    pause p.kernel.cs (CopyGuard.Caller.trap (Trap.handler p.env))⟩
  rcases Nat.eq_zero_or_pos n with zero | pos
  · subst zero
    cases code with
    | done q =>
      obtain ⟨z,done,shz⟩ := q
      have zpc : z.pc = 0x201c50 := shz.pc.symm.trans p.pc
      rcases done with ⟨_,r⟩ | ⟨_,_,_,_,r,_⟩ | ⟨_,r,_⟩ <;>
      · have := r.pc
        rw [p.word,zpc] at this
        exact absurd this (by decide)
  exact pos

theorem AtHandler.serviceChecked (p : AtHandler w e sig b l i c)
    (zero : i = 0) (hm : Direct.restricted w c.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (BodyTick w e sig b False i) m l c (BodyPost w e i c) := by
  have hw := p.world
  have safe := UserCopy.Bulk.slotStores.protects hw true i
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  obtain ⟨m,code⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodyS
    (C := False) (e := e) (sig := sig) hw safe stack p.pc p.sp p.caller p.low p.proc
    p.layout p.tree p.backed p.present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) (fun f => f.elim)
  obtain ⟨pos,full⟩ := p.followChecked code SysTransition.WaitKcS.pause
  have raw := CopyGuard.Caller.PlanCost.map full (fun _ _ _ _ _ t => SysTransition.CodeCheck.dropWait t)
  have pair := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.SysTransition.waitTicksPairedP b raw hm root hw SysTransition.slotStores_dma
    (SysTransition.slotStores_nic hw)
  exact ⟨m,pos,(CopyGuard.Caller.PlanCost.map pair (Q := BodyTick w e sig b False i) fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2,fun ne => (ne zero).elim⟩).weaken fun out => out.1.2.2⟩

theorem AtHandler.otherChecked (p : AtHandler w e sig b l i c)
    (ne : i ≠ 0) (hm : Direct.restricted w c.cpu.external) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (BodyTick w e sig b True i) m l c (BodyPost w e i c) := by
  have hw := p.world
  have safe := UserCopy.Bulk.slotStores.protects hw true i
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  obtain ⟨m,code⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodySlot (e := e) (sig := sig) hw safe stack p.pc p.sp
    p.caller p.low p.proc p.layout p.tree p.backed p.present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) (.inl ne)
  obtain ⟨pos,raw⟩ := p.followChecked code SysTransition.WaitKcS.pause
  have pair := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.SysTransition.waitTicksAtPairedS b raw hm hw SysTransition.slotStores_dma
    (SysTransition.slotStores_nic hw)
  exact ⟨m,pos,(CopyGuard.Caller.PlanCost.map pair (Q := BodyTick w e sig b True i) fun _ _ _ _ _ hit =>
    ⟨SysTransition.CodeCheck.dropWait hit.1,hit.2,
      fun _ => SysTransition.WaitKcS.slotEdge hit.1.1.2.1 trivial⟩).weaken fun out => out.1.2.2⟩

theorem AtHandler.bodyChecked (p : AtHandler w e sig b l i c)
    (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (cut : AtCut VisitInvariant w e sig b j l c)
    (active : CopyGuard.Active (traceWith e sig b) i l)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (kp : SlotModel.Kept a c) (hm : Direct.restricted w c.cpu.external)
    (req : i = 0 → Transport.request ProcessRun.lm pin (traceWith e sig b) j l
      (regRax (traceWith e sig b j).cpu).toNat) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (fun t d =>
      (∃ C, Span e sig (BodyTick w e sig b C i) l c t d) ∧
      l + 1 ≤ t ∧ BodyPost w e i c t d) l c := by
  have path : ∃ C m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (BodyTick w e sig b C i) m l c
      (BodyPost w e i c) := by
    by_cases zero : i = 0
    · refine ⟨False,p.serviceChecked zero hm ?_⟩
      intro v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    exact ⟨True,p.otherChecked zero hm⟩
  obtain ⟨C,m,pos,steps⟩ := path
  have bounded := CopyGuard.onTrace (P := BodyTick w e sig b C i)
    (CopyGuard.Caller.PlanCost.history steps) cut.actual cut.covered active
    (fun t => (SysTransition.CodeCheck.control t.raw).1.priv.1)
  have plan := bodyPhysicalChecked entry cut p.dev p.reg req p.back bounded
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro t d ⟨path,lo,post⟩
  exact ⟨⟨C,path⟩,by omega,post⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
