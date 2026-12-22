import Kernel.Proofs.ChildCreateReplySpec
import Kernel.Proofs.ProcessFilesForkSource
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessForkResult

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessView (Next User pid)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem checkedNext (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (next : Next (traceWith e sig b) 1 j l) :
    Next (Checked.Execution.traceWith e sig b) 1 j l := by
  have start := sim.state (cov.mono (Nat.le_of_lt next.order))
  have stop := sim.state cov
  refine ⟨?_,next.order,?_,?_,?_⟩
  · unfold User
    rw [← start]
    exact next.start
  · intro u lo hi
    unfold User
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact next.away u lo hi
  · unfold User
    rw [← stop]
    exact next.stop
  · unfold pid
    rw [← start,← stop]
    exact next.same

theorem allocated (reply : PipeReply) (resume : PipeResume) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (call : ProcessView.Call pin (traceWith e sig b) 1 j)
    (next : Next (traceWith e sig b) 1 j l)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 27)
    (flags : (traceWith e sig b j).cpu.GPR[6].toNat = 0)
    (free : Available (traceWith e sig b j).cpu.external)
    (ok : 0 ≤ (traceWith e sig b l).cpu.GPR[0].toInt) :
    ∃ row, Allocation (traceWith e sig b j) (traceWith e sig b l) row := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
  have start := sim.state (cov.mono (Nat.le_of_lt next.order))
  have visit := checkedNext sim cov next
  rw [start] at nr flags free
  rw [sim.state cov] at ok
  obtain ⟨t,lo,hi,bound,rp,nb,out⟩ := reply ent issued nr flags free visit.order visit.stop.1
  rw [start,sim.state cov]
  exact resume ent issued nr flags free visit (sim.covered.mp cov) lo hi bound rp nb out ok

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.ProcessRun (tailRam tail_entries root_frame call_frame)
open SlotModel.ProcessRun.Family (StageReply ForkPoint tables_stage)
open ProcessView (link)
open ProcessFiles
open FsRun (TableBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {p c : Fin 16} {j t : Nat}

private theorem stageEntry {z : View} {rs : Regs}
    (before : Frame TableBytes x.cpu.external a.cpu.external)
    (point : ForkPoint w e z y) (post : StageReply rs p c (view a) z) (f : Fin 32) :
    FsRecovery.entry y.cpu.external c f =
      FsRecovery.inherited (FsRecovery.entry x.cpu.external p f) := by
  obtain ⟨v,d,u,r,bp,eq,image,st,_⟩ := post
  have pre : Frame TableBytes a.cpu.external r.ram := by
    intro q hq
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := c) q hq
    rw [st.root.ram]
    refine (root_frame _ c _ q root).trans ((st.child.frame q ch).trans ((image.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have last : Frame TableBytes (tailRam r.ram bp p c) y.cpu.external := by
    rw [← st.done.ram]
    exact point.same.direct.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have old : FsRecovery.entry r.ram p f = FsRecovery.entry x.cpu.external p f :=
    (before.trans pre).load (TableBytes.fd p f)
  have new : FsRecovery.entry y.cpu.external c f = FsRecovery.entry (tailRam r.ram bp p c) c f :=
    last.load (TableBytes.fd c f)
  rw [new,tail_entries st.diff st.small st.bound,ite_eq_left (rfl : c = c),old]

theorem forkEntries (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 22)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (pos : 0 < (traceWith e sig b t).cpu.GPR[0].toInt) :
    let s := traceWith e sig b
    ∃ c : Fin 16, 3 ≤ c.val ∧
      (Transport.procField link (s t) c link.procPidOff).toNat = (s t).cpu.GPR[0].toNat ∧
      Transport.procField link (s t) c link.procStateOff = 1 ∧
      ∀ f, FsRecovery.entry (s t).cpu.external c f =
        FsRecovery.inherited (FsRecovery.entry (s j).cpu.external p f) := by
  dsimp only
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := forkResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [sim.state cov] at pos
  rw [pre,sim.state cov]
  rcases ans with no | full | ex | route
  · rw [no.result.2.2] at pos
    exact absurd pos (by decide)
  · rw [full.result.2.2] at pos
    exact absurd pos (by decide)
  · obtain ⟨_,_,_,_,_,_,_,_,_,ret,mt⟩ := ex
    change 0 < (view (Checked.Execution.traceWith e sig b t)).regs[0].toInt at pos
    rw [mt.regs,ret.ax] at pos
    exact absurd pos (by decide)
  obtain ⟨_,_,child,_,a,source,_,_,_,_,_,point,result⟩ := route
  rcases result with ⟨_,_,post⟩ | ⟨bad,_,post⟩
  · obtain ⟨state,_,pid,_⟩ := forkChildResult point post
    exact ⟨child,source.big,pid,state,stageEntry
      (x := Checked.Execution.traceWith e sig b j) (forkSourceTables source.frame) point post⟩
  have neg := (forkNoMem (x := view a) (p := p) (c := child) bad point post).2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem markedEmpty {f : Fin 32}
    (copied : FsRecovery.entry y.cpu.external c f =
      FsRecovery.inherited (FsRecovery.entry x.cpu.external p f))
    (mark : ramReadU32 x.cpu.external (Transport.fdAddr link p f) &&& 0x20000 = 0x20000) :
    FsRun.number y.cpu.external c f = 0 := by
  have blocked := (FsRecovery.kernel_flag_iff x.cpu.external p f).mp mark
  have flagged : (FsRecovery.entry x.cpu.external p f).extractLsb' 16 8 &&& 2 ≠ 0 := by
    rw [FsRecovery.entry_flag]
    exact blocked
  refine (FsRecovery.entry_number _ _ _).symm.trans ?_
  rw [copied,FsRecovery.inherited,ite_eq_right flagged] <;> rfl

end Kernel.Proofs.Direct.ChildCreate
