import Kernel.Proofs.ChildCreateCell
import Kernel.Proofs.ProcessFilesForkSource
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessForkResult

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Spec.Statement
open ProcessView (link)
open Direct.FsRun (Balanced TableBytes number)
open SlotModel.ProcessRun (tailRam tail_entries cwd root_frame call_frame tailRuntime)
open SlotModel.ProcessRun.Family (StageReply ForkPoint tables_stage)
open Direct.FsRecovery (entry_number inherited Bounded)
open ProcessFiles

variable {x y a : PlatformState} {m : Ram} {p c : Fin 16} {f : Fin 32}
  {row : Fin 16} {write : Bool}

omit [Kernel.Proofs.NetworkConfig] in
private theorem copiedCell (bal : Balanced x.cpu.external) (after : Balanced y.cpu.external)
    (fields : Frame OpenFields x.cpu.external y.cpu.external)
    (slot : FsRecovery.entry y.cpu.external c f =
      inherited (FsRecovery.entry x.cpu.external p f)) :
    Binding y c f.val row write ↔ Inheritable x p f ∧ Binding x p f.val row write := by
  have n : number y.cpu.external c f =
      FsRecovery.number (inherited (FsRecovery.entry x.cpu.external p f)) :=
    (entry_number _ _ _).symm.trans (congrArg FsRecovery.number slot)
  by_cases keep : Inheritable x p f
  · unfold Inheritable at keep
    rw [inherited,ite_eq_left keep,entry_number] at n
    have cells := cell_iff (write := write) (row := row) (p := p) (f := f) n fields
    exact ⟨fun h => ⟨keep,Cell.binding bal (cells.mp h.slot)⟩,
      fun h => Cell.binding after (cells.mpr h.2.slot)⟩
  · have no : number y.cpu.external c f = 0 := by
      unfold Inheritable at keep
      rw [n,inherited,ite_eq_right keep]
      rfl
    exact ⟨fun h => (h.slot.nonzero no).elim,fun h => (keep h.1).elim⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem forkTail (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (initial : Frame TableBytes x.cpu.external m)
    (final : Frame TableBytes (tailRam m bp p c) y.cpu.external)
    (bal : Balanced x.cpu.external) (after : Balanced y.cpu.external)
    (big : 3 ≤ c.val) (state : Transport.procField link y c link.procStateOff = 1)
    (pid : (Transport.procField link y c link.procPidOff).toNat = y.cpu.GPR[0].toNat) :
    ForkBindings x y p := by
  have fr := (initial.mono fun _ hp => OpenFields.table hp).trans
    ((tail_openFields diff small bound bp).trans (final.mono fun _ hp => OpenFields.table hp))
  have slots (i : Fin 16) (d : Fin 32) :
      FsRecovery.entry y.cpu.external i d = if i = c then inherited (FsRecovery.entry x.cpu.external p d)
        else FsRecovery.entry x.cpu.external i d := by
    have old (i : Fin 16) : FsRecovery.entry m i d = FsRecovery.entry x.cpu.external i d :=
      initial.load (TableBytes.fd i d)
    have new : FsRecovery.entry y.cpu.external i d = FsRecovery.entry (tailRam m bp p c) i d :=
      final.load (TableBytes.fd i d)
    rw [new,tail_entries diff small bound,old,old]
  refine ⟨c,diff,big,pid,state,fun d _ _ =>
    copiedCell bal after fr ((slots c d).trans (ite_eq_left rfl)),?_⟩
  intro i other fd r wr
  have same (d : Fin 32) : Cell y.cpu.external i d r wr ↔ Cell x.cpu.external i d r wr := by
    refine cell_iff ?_ fr
    exact (entry_number _ _ _).symm.trans ((congrArg FsRecovery.number
      ((slots i d).trans (ite_eq_right other))).trans (entry_number _ _ _))
  constructor
  · intro h
    obtain ⟨d,rfl,held⟩ := h.cell
    exact Cell.binding bal ((same d).mp held)
  · intro h
    obtain ⟨d,rfl,held⟩ := h.cell
    exact Cell.binding after ((same d).mpr held)

variable {w : InitialWorld} {e : PlatformEnv} {z : View} {rs : Regs}

private theorem forkStage (before : Frame TableBytes x.cpu.external a.cpu.external)
    (rt : FsRun.RuntimeTables w a.cpu.external) (pr : Direct.Present a.cpu.external)
    (bal : Balanced x.cpu.external)
    (empty : ∀ fd, (ramReadU16 a.cpu.external (Transport.fdAddr link c fd)).toNat = 0)
    (point : ForkPoint w e z y) (post : StageReply rs p c (view a) z)
    (big : 3 ≤ c.val) : ForkBindings x y p := by
  obtain ⟨state,_,pid,_⟩ := forkChildResult point post
  obtain ⟨v,d,u,r,bp,eq,image,st,pres⟩ := post
  have pre : Frame TableBytes a.cpu.external r.ram := by
    intro q hq
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := c) q hq
    rw [st.root.ram]
    refine (root_frame _ c _ q root).trans ((st.child.frame q ch).trans ((image.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have free (fd : Fin 32) : (ramReadU16 r.ram (Transport.fdAddr link c fd)).toNat = 0 := by
    have same := LoaderSpan.word32 pre _ (TableBytes.fd c fd).byte
    rw [FsRun.fd_low,same,← FsRun.fd_low]
    exact empty fd
  have last : Frame TableBytes (tailRam r.ram bp p c) y.cpu.external := by
    rw [← st.done.ram]
    exact point.same.direct.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have tail := tailRuntime (bp := bp) (rt.of_present pre (pres pr)) (pres pr) st.diff st.small free
  exact forkTail st.diff st.small st.bound bp (before.trans pre) last bal
    (tail.of_present last point.ready.toReady.present).balanced big state pid

open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)

private theorem forkAt {sig : SignalSchedule} {b : PlatformState} {j t : Nat} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (ans : ForkAt w e sig b j p ip t y) (pos : 0 < y.cpu.GPR[0].toInt) :
    ForkBindings (traceWith e sig b j) y p := by
  rcases ans with no | full | ex | route
  · rw [no.result.2.2] at pos
    exact absurd pos (by decide)
  · rw [full.result.2.2] at pos
    exact absurd pos (by decide)
  · obtain ⟨_,_,_,_,_,_,_,_,_,ret,mt⟩ := ex
    change 0 < (view y).regs[0].toInt at pos
    rw [mt.regs,ret.ax] at pos
    exact absurd pos (by decide)
  obtain ⟨_,_,c,_,a,source,_,_,_,_,_,point,result⟩ := route
  rcases result with ⟨_,_,post⟩ | ⟨bad,_,post⟩
  · have before := forkSourceTables source.frame
    have rt := ent.src.resources.tables
    have pr := source.selected.ready.present
    exact forkStage before (rt.of_present before pr) pr rt.balanced
      (forkChildEmpty ent source.entry.2 source.free source.frame) point post source.big
  have neg := (forkNoMem (x := view a) (p := p) (c := c) bad point post).2
  omega

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec.Execution Kernel.Spec.Guarantees ProcessFiles

theorem forkTransfer : ForkTransfer := by
  intro w e sig b j t p hb cov call nr app pos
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
  exact forkAt ent ans pos

end Kernel.Proofs.Direct.ChildCreate
