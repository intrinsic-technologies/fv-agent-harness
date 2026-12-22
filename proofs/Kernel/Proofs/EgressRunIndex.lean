import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Point (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ root : PlatformState) (x : View) (i : Nat) (b : PlatformState) : Prop where
  ready : Ready w e b
  seg : Segments b
  kept : Kept root b
  actual : traceWith e sig b₀ i = b
  covered : CoveredPrefix e sig b₀ i
  mt : Matches x (view b)

structure IssueAt (s : TraceStates) (k : Nat) (x y : View) : Prop where
  priv : (s k).cpu.CPL = 0
  before : Matches x (view (s k))
  after : Matches y (view (s (k+1)))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ root b : PlatformState} {i n : Nat} {x y : View} {Q : View → Prop}

theorem Point.block (p : Point w e sig b₀ root x i b) (handler : Handler w e sig)
    (cert : Cert n x Q) :
    Resume.PlanCost e sig (Checked w e sig) n i b
      (fun j c => i+n ≤ j ∧ ∃ y, Q y ∧ Point w e sig b₀ root y j c) := by
  apply (followWith (i := i) handler p.ready p.seg cert p.mt).history.weaken
  rintro j c ⟨path,le,hc,seg,kept,y,hy,mt⟩
  obtain ⟨cov,actual,_⟩ := path.traced p.actual p.covered
  exact ⟨le,y,hy,hc,seg,p.kept.trans kept,actual,cov,mt⟩

theorem Point.mark (p : Point w e sig b₀ root x i b) (handler : Handler w e sig)
    (cert : Cert 1 x (fun z => z = y)) :
    Resume.PlanCost e sig (Checked w e sig) 1 i b
      (fun j c => Point w e sig b₀ root y j c ∧
        ∃ k, i ≤ k ∧ j = k+1 ∧ IssueAt (traceWith e sig b₀) k x y) := by
  cases cert with
  | @issue n x _ pc op site hx guard cont =>
    have entryPc : b.cpu.RIP = pc := p.mt.pc.trans hx
    have text : inText b.cpu.RIP := entryPc.symm ▸ site.bytes.1
    apply afterPausesWith handler p.ready p.seg text (fun _ _ _ _ _ h => .inl h)
    intro k a le path ha seg keep matchA _ clear
    have mt := p.mt.trans matchA
    have atSite : a.cpu.RIP = pc := mt.pc.trans hx
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) ha clear (atSite.symm ▸ site) guard'
    obtain ⟨keep',seg'⟩ := issue.kept ha.world (seg.raise _) svc
    have checked : Checked w e sig k a c o :=
      .inr ⟨op,ha,seg,clear,atSite.symm ▸ site,guard',tracked,t,issue,svc⟩
    obtain ⟨cov,act,_⟩ := path.traced p.actual p.covered
    obtain ⟨cov',act',_⟩ := edge.actual act cov
    rw [eq] at res
    have endMatch : Matches y (view c) := by
      cases cont (reading e sig op k a) with
      | done h => rw [← h]; exact (mt.apply _).trans res
    refine ⟨c,o,edge,checked,⟨⟨post,seg',p.kept.trans
      (keep.trans ((Kept.raise a _).trans keep')),act',cov',endMatch⟩,k,le,rfl,?_⟩,carry⟩
    exact ⟨by rw [act]; exact ha.core.priv,by rw [act]; exact mt,by rw [act']; exact endMatch⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun
