import Kernel.Proofs.VisitTxSendBudget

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

structure Cursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b root : PlatformState)
    (x : View) (i : Nat) (a : PlatformState) : Prop where
  point : Point w e sig b root x i a
  kernel : KernelState a
  data : DataKept root a

theorem Cursor.block (cur : Cursor w e sig b root x i a) (handler : KernelHandler w e sig)
    (cert : StackOnly.RxRoute.Cert n x Q) :
    Resume.PlanCost e sig (Tick w e sig) n i a
      (fun k c => i+n ≤ k ∧ ∃ y, Q y ∧ Cursor w e sig b root y k c) := by
  have p := cur.point
  have plan := followOther (i := i) (Widen.input lowInput) handler p.ready cur.kernel (leaf cert) p.mt
  apply (plan.map (Q := Tick w e sig) (fun _ _ _ _ _ s => ordinaryTick s)).history.weaken
  rintro k c ⟨span,le,hc,state,keep,dat,_,y,out,mt⟩
  obtain ⟨cov,actual,_⟩ := span.traced p.actual p.covered
  exact ⟨le,y,out,⟨hc,state.segments,p.kept.trans keep,actual,cov,mt⟩,state,cur.data.trans dat⟩

theorem Cursor.mark (cur : Cursor w e sig b root x i a) (handler : KernelHandler w e sig)
    (cert : OtherCert Shield 1 x (fun z => z = y))
    (bound : ∀ {u v : PlatformState}, Matches x (view u) → Matches y (view v) → Charge u v) :
    Resume.PlanCost e sig (Tick w e sig) 1 i a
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
          fun hit => site.1.skip (atSite.symm.trans hit)⟩,fun hit => site.2 (atSite.symm.trans hit)⟩,
          bound mt em⟩
      obtain ⟨cov,act,_⟩ := path.traced p.actual p.covered
      obtain ⟨cov',act',_⟩ := edge.actual act cov
      refine ⟨v,o,edge,step,⟨⟨⟨post,(ret.kernel seg).segments,keep.trans ret.kept,act',cov',em⟩,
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
      · exact ordinaryTick ⟨⟨arr,fun hit => site.1.skip (here.symm.trans hit)⟩,
          fun hit => site.2 (here.symm.trans hit)⟩
      · exact ordinaryTick ⟨⟨back,leave.1⟩,leave.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
