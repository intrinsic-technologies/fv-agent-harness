import Kernel.Proofs.ChildCreateFork
import Kernel.Proofs.ChildCreatePark
import Kernel.Proofs.ProcessFilesForkComplete

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView (link)
open SlotModel.ProcessRun (tailRam cwd contextRam filesRam context_frame context_cwd cwd_frame
  files_bound published_frame root_frame call_frame fork_stack_frame)
open SlotModel.ProcessRun.Family (StageReply ForkPoint tables_stage)
open Direct.FsRecovery (Bounded)
open Direct.FsRecovery.Fork (output_frame)
open ProcessFiles
open FsRun (TableBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : Kernel.Spec.Execution.SignalSchedule}
  {x a y : PlatformState} {m : Ram} {p c q : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
private theorem tailHeader (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (q : Fin 16) :
    Frame (Window (0x212960 + 4120*q.val) 20) m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · intro r hr
    unfold Window at hr
    unfold SlotModel.ProcessRun.outsideContext Window
    constructor <;> omega
  · intro r hr
    unfold Window at hr
    unfold SlotModel.ProcessRun.outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro r hr
    unfold Window at hr
    refine ⟨⟨.inr (by omega),?_⟩,.inl (by omega)⟩
    intro j hj
    omega
  intro r hr
  unfold Window at *
  omega

private theorem stageHeader {rs : Regs} {z : View}
    (before : Frame TableBytes x.cpu.external a.cpu.external)
    (point : ForkPoint w e z y) (post : StageReply rs p c (view a) z) (q : Fin 16) :
    ∀ off, off ≤ 16 → field y.cpu.external q off = field x.cpu.external q off := by
  obtain ⟨v,d,u,r,bp,eq,image,st,_⟩ := post
  have pre : Frame TableBytes a.cpu.external r.ram := by
    intro b hb
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := c) b hb
    rw [st.root.ram]
    refine (root_frame _ c _ b root).trans ((st.child.frame b ch).trans ((image.frame b out).trans ?_))
    rw [eq]
    exact call_frame _ _ b aw
  have last : Frame TableBytes (tailRam r.ram bp p c) y.cpu.external := by
    rw [← st.done.ram]
    exact point.same.direct.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have header {b : Addr} (hb : Window (0x212960 + 4120*q.val) 20 b) : TableBytes b :=
    .inr (.inr (.inr ⟨q,hb⟩))
  have fr := ((before.trans pre).mono fun _ hp => header hp).trans
    ((tailHeader st.diff st.small st.bound bp q).trans (last.mono fun _ hp => header hp))
  intro off ho
  unfold field
  apply congrArg UInt32.toNat
  apply LoaderSpan.word32 fr
  intro i hi
  have base : (Transport.pipeAddr link q.val).toNat = 0x212960 + 4120*q.val :=
    FsRun.pipe_nat q.isLt
  unfold Window
  have start := addr_sum (Transport.pipeAddr link q.val) off (by omega)
  rw [addr_sum _ i (by omega),start]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Exclusive.peerFork (old : Exclusive x q) (other : p ≠ 1)
    (copy : ForkBindings x y p)
    (header : ∀ off, off ≤ 16 → field y.cpu.external q off = field x.cpu.external q off) :
    Exclusive y q := by
  obtain ⟨c,_,large,_,_,child,rest⟩ := copy
  have worker : (1 : Fin 16) ≠ c := by
    intro eq
    subst c
    exact absurd large (by decide)
  refine ⟨(header 0 (by decide)).trans old.live,(header 12 (by decide)).trans old.head,
    (header 16 (by decide)).trans old.count,(rest 1 worker 2 q false).mpr old.reader,
    (rest 1 worker 3 q true).mpr old.writer,?_⟩
  intro v fd wr held
  by_cases same : v = c
  · subst v
    obtain ⟨f,o,rfl,desc,kind,obj⟩ := held
    have prior := ((child f q wr).mp ⟨f,o,rfl,desc,kind,obj⟩).2
    exact (other (old.only p f.val wr prior).1).elim
  exact old.only v fd wr ((rest v same fd q wr).mp held)

open Kernel.Proofs.Checked.Execution

private theorem refusedTables {b : PlatformState} {j t : Nat} {ip val : Addr}
    (refused : ForkRefusedAt w e sig b j p ip val t y) :
    Frame TableBytes (traceWith e sig b j).cpu.external y.cpu.external := by
  obtain ⟨_,_,_,src,_,_,_,_,_,⟨_,fresh,rej⟩,mt⟩ := refused
  intro r hr
  have inp := hr.records.input
  have last := mt.mem r inp
  rw [rej.mem] at last
  exact last.trans ((fresh.afterPush.frame r (hr.call p)).trans (src.frame r inp))

private theorem peerForkAt {b : PlatformState} {j t : Nat} {ip : Addr}
    (ans : ForkAt w e sig b j p ip t y) (other : p ≠ 1)
    (copy : 0 < y.cpu.GPR[0].toInt → ForkBindings (traceWith e sig b j) y p)
    (old : Exclusive (traceWith e sig b j) q) : Exclusive y q := by
  rcases ans with no | full | ex | route
  · exact old.tables (refusedTables no)
  · exact old.tables (refusedTables full)
  · obtain ⟨_,_,⟨_,fa⟩,_,_,_,_,_,_,ret,mt⟩ := ex
    apply old.tables
    intro r hr
    have inp := hr.records.input
    have last := mt.mem r inp
    rw [ret.ram] at last
    have small := hr.records.2
    have outside : ¬ Window 0x123fef0 40 r := by unfold Window; omega
    exact last.trans ((fork_stack_frame _ _ r outside).trans (fa.frame r ⟨hr.call p,inp⟩))
  obtain ⟨_,_,c,_,f,source,_,_,_,_,_,point,result⟩ := route
  rcases result with ⟨_,_,post⟩ | ⟨bad,_,post⟩
  · exact old.peerFork other (copy (forkChildResult point post).2.1)
      (stageHeader (forkSourceTables source.frame) point post q)
  exact old.tables ((forkSourceTables source.frame).trans
    (forkNoMem (x := view f) (p := p) (c := c) bad point post).1)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees ProcessFiles

theorem Exclusive.forkApplied {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {j t : Nat} (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 22)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (other : p ≠ 1) (old : Exclusive (traceWith e sig b j) q) :
    Exclusive (traceWith e sig b t) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := forkResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have copy := forkTransfer hb cov call nr app
  rw [pre,sim.state cov] at copy
  rw [pre] at old
  rw [sim.state cov]
  exact peerForkAt ans other copy old

end Kernel.Proofs.Direct.ChildCreate
