import Kernel.Proofs.UserCopyNetTxLeaf
import Kernel.Proofs.VisitTxSendIssue
import Kernel.Proofs.UserCopyOtherSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.EgressRun (Point IssueAt)
open Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert followOther)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b root a c : PlatformState} {i k n : Nat} {x y : View} {Q : View → Prop}

theorem Cursor.markCopy (cur : Cursor w e sig b root x i a) (handler : KernelHandler w e sig)
    (cert : CopyGuard.OtherCert Shield 1 x (fun z => z = y))
    (bound : ∀ {u v : PlatformState}, Matches x (view u) → Matches y (view v) → Charge u v) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (Tick w e sig)) 1 i a
      (fun j c => Cursor w e sig b root y j c ∧
        ∃ k, i ≤ k ∧ j = k+1 ∧ IssueAt (traceWith e sig b) k x y) := by
  cases cert with
  | @issue _ x _ pc op site ip guard safe cont =>
    have p := cur.point
    refine Live.single (G := Resume.Eligible sig)
      (I := fun _ u => Ready w e u ∧ KernelState u ∧ Kept root u ∧ DataKept root u ∧
        Matches x (view u)) ⟨p.ready,cur.kernel,p.kept,cur.data,p.mt⟩ ?_ ?_
    · rintro k u le path ⟨ha,seg,keep,dat,mt⟩ blocked
      have raised := ha.raise (sig k)
      have clear : ¬ Resume.Pending (raiseSignal (sig k) u) :=
        fun pending => blocked ⟨pending,raised.free,raised.run.movss⟩
      have atSite : u.cpu.RIP = pc := mt.pc.trans ip
      obtain ⟨guard',eq⟩ := site.1.original.site.stable mt guard
      obtain ⟨v,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
        ordinary (op := op) ha clear (atSite.symm ▸ site.1.original.site) guard'
      have ret : Retirement w e sig k u v o op :=
        ⟨ha,seg.segments,clear,atSite.symm ▸ site.1.original.site,guard',tracked,t,issue,svc⟩
      rw [eq] at res issue
      have em : Matches y (view v) := by
        cases cont (reading e sig op k u) with
        | done h => rw [← h]; exact (mt.apply _).trans res
      have step : Tick w e sig k u v o :=
        ⟨⟨⟨Registry.PC.Avoid.logged shieldInput ret issue svc (safe _) site.1.original.stable,
          fun hit => site.1.skip (atSite.symm.trans hit)⟩,fun hit => site.2.1 (atSite.symm.trans hit)⟩,
          bound mt em⟩
      obtain ⟨cov,act,_⟩ := path.traced p.actual p.covered
      obtain ⟨cov',act',_⟩ := edge.actual act cov
      have away : CopyGuard.Away u.cpu.RIP := atSite.symm ▸ site.2
      refine ⟨v,o,edge,⟨step,away.2.1,away.site⟩,⟨⟨⟨post,(ret.kernel seg).segments,keep.trans ret.kept,act',cov',em⟩,
        ret.kernel seg,dat.trans ret.data⟩,k,le,rfl,?_⟩,carry⟩
      exact ⟨by rw [act]; exact ha.core.priv,by rw [act]; exact mt,by rw [act']; exact em⟩
    · rintro k u _ _ ⟨ha,seg,keep,dat,mt⟩ go
      have here : u.cpu.RIP = pc := mt.pc.trans ip
      have text : inText u.cpu.RIP := here.symm ▸ site.1.original.site.bytes.1
      obtain ⟨d,v,o,r,trip⟩ := handler ha seg.segments text go
      obtain ⟨kp,res⟩ := Kept.resume ha trip.ready trip.trip trip.mx
      have leave : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
        unfold Registry.PC.skip
        rw [trip.trip.delivery.rip]
        decide
      have inp := Widen.input lowInput
      have arr := Registry.PC.Avoid.pause inp (.enter trip) ⟨fun _ => text,ha.masked⟩
      have back := Registry.PC.Avoid.pause inp (.leave trip) (Registry.PC.Journal.entered trip)
      refine ⟨_,v,trip.trip.detour ?_ ?_,⟨trip.ready,trip.kernel seg,keep.trans kp,
        dat.trans trip.data,mt.trans res⟩,trip.consumes⟩
      · have away : CopyGuard.Away u.cpu.RIP := here.symm ▸ site.2
        exact ⟨ordinaryTick ⟨⟨arr,fun hit => site.1.skip (here.symm.trans hit)⟩,
          fun hit => site.2.1 (here.symm.trans hit)⟩,away.2.1,away.site⟩
      · have away : CopyGuard.Away d.cpu.RIP := by
          rw [trip.trip.delivery.rip]
          unfold CopyGuard.Away
          decide
        exact ⟨ordinaryTick ⟨⟨back,leave.1⟩,leave.2⟩,away.2.1,away.site⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
