import Kernel.Proofs.ProcessFilesForkStopped
import Kernel.Proofs.ProcessFilesForkSource
import Kernel.Proofs.ProcessForkChild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {p : Fin 16} {j t : Nat} {ip v : Addr}

theorem ForkRefusedAt.valuePool (a : ForkRefusedAt w e sig b j p ip v t d)
    (hw : valid w) (negative : v.toInt < 0) :
    ForkValue p (traceWith e sig b j) d ∧
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  obtain ⟨k,r,pre,src,path,_,_,_,z,⟨_,fresh,rej⟩,mt⟩ := a
  have span : Span e sig (PidStep w e sig) k r t d :=
    (SlotModel.SysTransition.Driver.Framed.Step.path path).map fun _ _ _ _ _ h => .inr h
  exact ⟨forkRefusalValue src fresh rej mt negative,poolSpan hw (pre.trans span)⟩

theorem ForkAt.valuePool (a : ForkAt w e sig b j p ip t d)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (copy : Copyable (traceWith e sig b j).cpu.external) :
    ForkValue p (traceWith e sig b j) d ∧
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  have hw := ent.here.boot.1
  rcases a with no | full | ex | route
  · exact no.valuePool hw (by decide)
  · exact full.valuePool hw (by decide)
  · obtain ⟨h,x,⟨⟨_,_,pre,_,enter⟩,fa⟩,scan,_,_,_,_,_,ret,mt⟩ := ex
    exact ⟨forkScanValue fa ret mt,(poolSpan hw pre).trans (forkSpanPool hw (enter.trans scan))⟩
  obtain ⟨h,x,c,l,f,fromF,_,_,_,_,_,point,result⟩ := route
  obtain ⟨_,_,pre,_,enter⟩ := fromF.entry.1
  obtain ⟨_,_,scan,save⟩ := fromF.route
  have pool := (poolSpan hw pre).trans
    ((forkSpanPool hw (enter.trans scan)).trans (forkPrepPool hw save))
  rcases result with ⟨ok,_,post⟩ | ⟨bad,_,post⟩
  · obtain ⟨state,pos,pid,_⟩ := forkChildResult point post
    exact ⟨(forkSuccessValue ent fromF.entry.2 fromF.free fromF.frame fromF.selected.ready.present
      copy point post fromF.big state pos pid).1,pool.trans (forkReplyPool hw point (post.reply ok))⟩
  exact ⟨forkFailedValue fromF.frame bad point post,pool.trans (forkReplyPool hw point post)⟩

end Kernel.Proofs.Direct.ProcessFiles
