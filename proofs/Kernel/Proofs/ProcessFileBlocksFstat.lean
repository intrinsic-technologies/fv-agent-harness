import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessSwitchStat
import Kernel.Proofs.FamilyFilesChmodTables
import Kernel.Proofs.PrepMapSeekEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open VisitStatPath (vFollowLeaf vOutPlan vOutPlanS copy32TrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {i : Fin 16} {l k : Nat}

private theorem bufferRecords (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c)
    (buf : FstatBuffer (view h).regs (view h).ram (view c)) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (fun t d =>
      StatEnd w e sig b l h t d ∧ Frame Direct.FsRun.Records h.cpu.external d.cpu.external) := by
  have ctx := fd.ctx.after seg (fstatFrame buf.2)
  have copy : ∃ n, Resume.PlanCost e sig (FstatV w e sig i b) (n+1) k c (fun t a =>
      SegEnd w e sig b k c t a ∧ ∃ z, Copy32Result i (view h).regs[2] 0x202cac (view c) z ∧
        Matches z (view a)) := by
    by_cases zero : i = 0
    · obtain ⟨n,track⟩ := buf.1.track fd.proc ctx (by decide)
      exact ⟨n,vOutPlan (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept)
        (fun hit => .inr ⟨hit,fun ne => (ne zero).elim⟩) track⟩
    obtain ⟨n,track⟩ := copy32TrackS buf.1 fd.proc ctx (by decide)
    exact ⟨n,vOutPlanS (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
      seg.kernel (filesRestricted seg ctx.ready.world hm) zero
      (fun hit => .inr ⟨hit.1,fun _ => hit.2.2⟩) track⟩
  obtain ⟨n,path⟩ := copy
  refine ⟨n+1+6,path.bind ?_⟩
  rintro t d ⟨middle,y,res,mt⟩
  have back := buf.1.copied (.refl _) res mt.mem mt.pc mt.regs
  have saved := (fstatSaves (view h).regs (view h).ram fd.ret).frame buf.2
  have same := fstatFrame (buf.2.trans back.frame)
  refine (vFollowLeaf (B := FstatStepK w e sig i) (k := t) (base := b) handler middle.ready
    middle.kernel (fun hit => .inl hit) (back.finishFstat saved)).weaken ?_
  rintro u f ⟨_,last,z,out,rel⟩
  exact ⟨out.endAt rel ((seg.trans middle).trans last) same back.nonblocking,
    scratchRecords (same.trans ((out.ram ▸ rel.mem).mono fun _ hp => hp.1))⟩

theorem fstatRecords (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost l h (fun t d =>
      StatEnd w e sig b l h t d ∧ Frame Direct.FsRun.Records h.cpu.external d.cpu.external) := by
  have path := prepareV (b := b) (l := l) fd handler pc kc hm
  let target : Resume.Post := fun t d =>
    StatEnd w e sig b l h t d ∧ Frame Direct.FsRun.Records h.cpu.external d.cpu.external
  refine Exists.elim (RunGuardCold.Cost.bindVariable path (S := target) ?_) fun _ p => ⟨_,p⟩
  intro t d test
  obtain ⟨n,inspect⟩ := inspectV (b := b) (k := t) test.2 fd.slot fd.proc handler
    test.1.ready test.1.kernel
  obtain ⟨_,full⟩ := RunGuardCold.Cost.bindVariable inspect (S := target)
    fun out => bufferRecords fd handler hm (test.1.trans out.1) out.2
  exact ⟨_,full⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.FsRun.FamilyFiles (fdContext)
open SlotModel.FsRun.FamilyFiles.FstatVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem fstatRow {P : Ram → Prop} (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (answer : AfterAnswer P) (scalar : ScalarRow P) : CallRow P (fun nr => nr = 7) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 7 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry ent
  have hw := ent.here.boot.1
  have region : ∀ {p}, ReadByte p → FsRun.Records p := by
    rintro p (tab | row)
    · exact tab.records
    exact ⟨by omega,by omega⟩
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · obtain ⟨_,pos,plan⟩ := fstatBadFramed call nr bad
    obtain ⟨t,d,lo,hi,_,_,v⟩ := ProcessSwitch.byUser plan
      (fun s => (ordinaryCpu hw (.inl s)).priv) rfl ent.here.covered next.order next.user
    have ready := Assembly.Slice.FamilyFiles.visitReady visit.here visit.src visit.log pos v.history lo v
    exact answer ent ready cov next (by omega) hi
      (frame (v.records.mono fun _ hp => ⟨region hp,(onReads i hp).2⟩) old)
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan visit call (fun o => routedFstat o nr)
  obtain ⟨u,h,lo,hi,_,atH,_,hm,k,a,pre,src,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser front (fun s => s.priv) rfl ent.here.covered next.order next.user
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext visit.src call pre src hist fresh hd mt rd kp bad
  obtain ⟨_,body⟩ := fstatRecords (b := b) (l := u) fd (SlotModel.kernelHandler call.env) pc kc hm
  obtain ⟨t,c,ut,tl,_,atC,⟨en,nb⟩,fr⟩ := ProcessSwitch.byUser body
    (fun s => (bodyCpu hw (liftV s)).priv) atH (cov.mono hi) hi next.user
  have rp := RunGuardCold.Fresh.finishAt visit.src call pre src hist rd kp dk fresh hd mt en
  have keep : Frame ReadByte (traceWith e sig b j).cpu.external c.cpu.external :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => onReads i hp).trans
        (fr.mono fun _ hp => region hp))
  subst c
  exact scalar ent call cov next tl rp nb (by omega) (frame keep old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
