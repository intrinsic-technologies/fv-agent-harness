import Kernel.Proofs.ChildCreateReap
import Kernel.Proofs.ChildCreateDup
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.FsRecoverySysCloseRetained

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRecovery.Close
open SlotModel.FsRecovery.SysClose (room handler_tables handler_frame tables_outside)
open SlotModel.ProcessRun (fdBytes same_entry)
open SlotModel.FsRun.Dup2 (Dup2Post notEarly pipes_away emptyAway callAway put_objects room96)
open FsRun (TableBytes RuntimeTables poolWords)
open ProcessFiles

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t : Nat} {ip : Addr} {p q : Fin 16} {m n : Ram}
  {x v : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem workerBytes (h : Frame TableBytes m n) : Frame (fdBytes 1) m n :=
  h.mono fun _ hp => .inr (.inl ⟨1,hp⟩)

omit [Kernel.Proofs.NetworkConfig] in
private theorem workerFixed {k : Nat} (st : Room 0x123ff18 k)
    (h : Frame (SlotModel.FsRecovery.Close.Fixed p 0x123ff18 k) m n) (other : p ≠ 1) : Frame (fdBytes 1) m n := by
  apply h.mono
  intro a ha
  have diff : p.val ≠ 1 := fun eq => other (Fin.ext eq)
  change Window (0x20d210 + 912*1 + 776) 128 a at ha
  unfold Window at ha
  exact fixed_low (i := p) (a := a) st (by unfold OutsideTable; omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
private theorem closeHeader
    (ex : SlotModel.FsRecovery.SysClose.Exit x p 0x123ff18 0x200cae poolWords v) :
    Cursors x.ram v.ram := by
  have effect := ex.effect
  split at effect
  · exact (Cursors.objects (SlotModel.FsRecovery.SysClose.entry_objects room _ _ _ _)).trans
      (Cursors.put effect.put (SlotModel.FsRecovery.SysClose.nested room))
  rw [effect]
  exact fun _ h => ⟨h,rfl,rfl⟩

private theorem peerCloseAt (rt : RuntimeTables w (traceWith e sig b j).cpu.external)
    (ans : CloseAt w e sig b j p ip t c) (other : p ≠ 1)
    (old : Exclusive (traceWith e sig b j) q) : Exclusive c q := by
  obtain ⟨_,a,_,src,_,_,x,_,_,_,fresh,hd,mt,sel,_,_,_,_,_,_,v,ex,_,vm⟩ := ans
  have dispatch : RuntimeTables w (view a).ram :=
    rt.frame (src.frame.mono fun _ hp => FsRun.Records.input hp)
  have handler := (handler_tables fresh hd dispatch sel.ready mt).frame (handler_frame fresh hd)
  have after : RuntimeTables w c.cpu.external :=
    (ex.runtime room handler).frame (vm.mem.mono fun _ hp => FsRun.Records.input hp)
  have pre : Frame TableBytes (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)).trans
      ((fresh.frame.mono fun _ hp => tables_outside hp p).trans
        ((handler_frame fresh hd).mono fun _ hp => TableBytes.records hp))
  have post : Frame TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have kept : Survives (traceWith e sig b j) c 1 :=
    ⟨(workerBytes pre).trans ((workerFixed room (ex.frame room) other).trans (workerBytes post)),
     (Retains.of_frame pre).trans ((ex.retains room).trans (.of_frame post))⟩
  exact ((Cursors.tables pre).trans ((closeHeader ex).trans (Cursors.tables post))).exclusive
    kept rt after old

omit [Kernel.Proofs.NetworkConfig] in
private theorem dupHeader {tables : FdTables x.ram}
    (entry : SlotModel.FsRun.Fcntl.Caller x p 0x200cae) (sp : x.regs[4] = 0x123ff18)
    (post : Dup2Post x p 0x200cae poolWords tables v) : Cursors x.ram v.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,body,late,_,_,_,_,_,ram⟩ |
    ⟨y,_,small,body,late,_,_,_,_,mid,release,ram⟩
  · rw [back.ram]
    exact fun _ h => ⟨h,rfl,rfl⟩
  · obtain ⟨_,small,ok⟩ := notEarly late
    rw [ram]
    intro r live
    rw [pipes_away (emptyAway body entry ok small)] at live ⊢
    exact ⟨live,rfl,rfl⟩
  have deep : 0x1220060 ≤ x.regs[4].toNat := by rw [sp]; decide
  have start := callAway body entry deep (notEarly late).2.2 small
  have before : Cursors x.ram (SlotModel.FsRun.Dup2.callRam x y p) := by
    intro r live
    rw [pipes_away start] at live ⊢
    exact ⟨live,rfl,rfl⟩
  have st : Room ((x.regs[4]-40)-8) 40 := by rw [sp]; unfold Room; decide
  rw [ram]
  exact (before.trans (Cursors.put release st)).trans
    (Cursors.objects (put_objects small _ _ _))

omit [Kernel.Proofs.NetworkConfig] in
private theorem workerHeld {a : PlatformState} {fd : Nat} {wr : Bool}
    (rt : RuntimeTables w c.cpu.external) (fr : Frame (fdBytes 1) a.cpu.external c.cpu.external)
    (files : Survivors a.cpu.external c.cpu.external) (held : Binding a 1 fd q wr) :
    Binding c 1 fd q wr := by
  obtain ⟨d,rfl,o,idx,kind,obj⟩ := held.cell
  have same : FsRun.number c.cpu.external 1 d = FsRun.number a.cpu.external 1 d :=
    (FsRecovery.entry_number _ _ _).symm.trans
      ((congrArg FsRecovery.number (same_entry fr d)).trans (FsRecovery.entry_number _ _ _))
  have num := same.trans idx
  obtain ⟨k,r⟩ := surviving_fields (o := o) files (rt.balanced.holds 1 d o num)
  exact Cell.binding (f := d) rt.balanced ⟨o,num,by rw [k]; exact kind,by rw [r]; exact obj⟩

private theorem peerDupAt (ans : DupAt w e sig b j p ip t c) (other : p ≠ 1)
    (copy : DupBindings (traceWith e sig b j) c p)
    (old : Exclusive (traceWith e sig b j) q) : Exclusive c q := by
  obtain ⟨_,_,_,src,_,h,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,z,post,ex,_,vm⟩ := ans
  have before := DupAt.enter src fresh hd mt
  have last : Frame TableBytes z.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have after : RuntimeTables w c.cpu.external :=
    ex.runtime.frame (vm.mem.mono fun _ hp => FsRun.Records.input hp)
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : SlotModel.FsRun.Fcntl.Caller (view h) p 0x200cae :=
    (SlotModel.FsRun.Desc.dup2Caller fresh.toCaller
      (by rw [fresh.spAt]; unfold SlotModel.FsRun.Fcntl.Stack; decide) hd).actual mt
  have hdr := (Cursors.tables before).trans
    ((dupHeader entry sp post).trans (Cursors.tables last))
  have sv : Survivors (view h).ram z.ram := by
    rcases ex.chan with kept | ⟨_,_,kept,_⟩ <;> exact kept.files
  have files := (Retains.of_frame before).files.trans (sv.trans (Retains.of_frame last).files)
  have worker := (workerBytes before).trans ((workerFixed room96 ex.frame other).trans
    (workerBytes last))
  have reader := workerHeld after worker files old.reader
  have live : (pipeHeader c.cpu.external q).used = 1 := by
    obtain ⟨d,_,o,num,kind,obj⟩ := reader.cell
    have active := FsRun.active_refs after.balanced (i := 1) (fd := d) (j := o)
      (by rw [FsRun.slot_read]; exact num)
    obtain ⟨tag,row⟩ := file_fields c.cpu.external o (idx := o.val+1) rfl
    exact after.ends.holds active (.inl (tag.trans kind)) (row.trans obj)
  obtain ⟨_,head,countEq⟩ := hdr q live
  refine ⟨(field_used _ q).trans live,?_,?_,reader,workerHeld after worker files old.writer,?_⟩
  · rw [field_head,head,← field_head]
    exact old.head
  · rw [field_count,countEq,← field_count]
    exact old.count
  intro i fd wr held
  rcases copy.prior i fd q wr held with prior | ⟨rfl,f,prior⟩
  · exact old.only i fd wr prior
  exact (other (old.only _ f wr prior).1).elim

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees ProcessFiles

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p q : Fin 16} {j t : Nat}

theorem Exclusive.closeApplied (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 5)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (other : p ≠ 1) (old : Exclusive (traceWith e sig b j) q) :
    Exclusive (traceWith e sig b t) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := closeResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [pre] at old
  rw [sim.state cov]
  exact peerCloseAt ent.src.resources.tables ans other old

theorem Exclusive.dupApplied (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b t) (call : ProcessView.Call pin (traceWith e sig b) p j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 28)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (other : p ≠ 1) (old : Exclusive (traceWith e sig b j) q) :
    Exclusive (traceWith e sig b t) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := dupResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have copy := dupTransfer hb cov call nr app
  rw [pre,sim.state cov] at copy
  rw [pre] at old
  rw [sim.state cov]
  exact peerDupAt ans other copy old

end Kernel.Proofs.Direct.ChildCreate
