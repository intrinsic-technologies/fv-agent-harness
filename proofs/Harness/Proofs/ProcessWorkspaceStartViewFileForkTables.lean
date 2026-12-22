import Harness.Proofs.ProcessWorkspaceStartViewFileChmodTables
import Kernel.Proofs.ProcessForkResult
import Kernel.Proofs.ProcessForkRefusedCopy
import Kernel.Proofs.ProcessRunSelected
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Proofs.Direct

open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.ProcessRun (fork_stack_frame awayCall call_frame call_reads)
open SlotModel.ProcessRun.Family (ForkReply copyIssueReads)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j m t l : Nat} {ip : BitVec 64}

private theorem forkRefusalTables {v : Addr}
    (ans : ProcessFiles.ForkRefusedAt w e sig b j i ip v t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,ent,_,_,_,_,_,⟨_,fresh,rej⟩,mt⟩ := ans
  intro p hp
  have area := (UserState.PageReads.slot hp).1
  have inp := Inputs.tables area
  have finish := mt.mem p inp
  rw [rej.mem] at finish
  exact finish.trans ((fresh.afterPush.tables p area).trans (ent.frame p inp))

private theorem forkAtTables {n : Nat}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : SlotModel.SysTransition.IssuedCall w e sig b j i n ip)
    (ans : ProcessFiles.ForkAt w e sig b j i ip t c) :
    Frame (c6iMetalLayout.slotTables i).contains
      (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  rcases ans with no | full | exhausted | copied
  · exact forkRefusalTables no
  · exact forkRefusalTables full
  · obtain ⟨_,x,⟨_,fa⟩,_,_,_,_,_,_,ret,mt⟩ := exhausted
    intro p hp
    have area := (UserState.PageReads.slot hp).1
    have inp := Inputs.tables area
    have last := mt.mem p inp
    rw [ret.ram] at last
    have outside : ¬ Window 0x123fef0 40 p := by
      have := UserState.slot_tables hp
      unfold Window
      omega
    exact last.trans ((fork_stack_frame (view x).regs x.cpu.external p outside).trans
      (fa.frame p ⟨SlotModel.ClockRow.protected_outsideCall (.inl area),inp⟩))
  obtain ⟨_,x,child,_,f,src,_,_,_,_,z,point,result⟩ := copied
  have reply : ForkReply (view x).regs i child (view f) z := by
    rcases result with ⟨ok,_,post⟩ | ⟨_,_,post⟩
    · exact post.reply ok
    exact post
  obtain ⟨y,eq,u,post,tail⟩ := reply
  have push : Frame awayCall f.cpu.external y.ram := by
    rw [eq]
    exact call_frame _ _
  have finish : Frame (UserState.Reads i) u.ram z.ram := by
    rcases tail with ⟨_,_,success⟩ | ⟨_,_,error⟩
    · exact success.reads i
    rw [error.ram]
    exact Frame.refl _
  have reads := ((copyIssueReads ent issued src i).trans (call_reads push i)).trans
    ((post.reads src.diff).trans finish)
  intro p hp
  exact (point.same.direct.mem p (Inputs.tables (UserState.PageReads.slot hp).1)).trans
    (UserState.slot_frame reads p hp)

theorem fileForkTables (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (_next : ProcessView.Next (traceWith e sig b) i j l)
    (_regs : ProcessView.Registers (traceWith e sig b) j l)
    (_num : ProcessView.Files.Number (traceWith e sig b j) i)
    (nr : ProcessView.nr (traceWith e sig b) j = 22)
    (_jm : j < m) (_mt : m ≤ t) (tl : t < l)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (_ax : (traceWith e sig b l).cpu.GPR[0] = (traceWith e sig b t).cpu.GPR[0]) :
    Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  apply fileTablesOfResult boot (cov.mono (Nat.le_of_lt tl)) call nr arr app
  intro n pc ent issued number _allowed order seen
  obtain ⟨u,le,applied,ans⟩ := ProcessFiles.forkResult ent issued number order (.inr seen)
  exact ⟨u,le,applied,forkAtTables ent issued ans⟩

end Harness.Proofs.ProcessWorkspace.StartView
