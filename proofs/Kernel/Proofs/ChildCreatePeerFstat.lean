import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalPlan PhysicalEntry VisitInvariant ServiceVisits
  LocalRow transferHeld Transfer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd FreshKeep FreshKeepW)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick vFollowLeaf vOutPlan
  vOutPlanS copy32TrackS)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h c : PlatformState} {i : Fin 16} {l k j n : Nat} {ip : Addr} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem childTableOutside {a : Addr} (hp : Direct.FsRun.TableBytes a) : ¬ Scratch a := by
  have := hp.records.2
  rintro (hs | hs) <;> unfold Window at hs <;> omega

private def TableEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (l : Nat) (h : PlatformState) : Resume.Post := fun t d =>
  StatEnd w e sig b l h t d ∧ Frame Direct.FsRun.TableBytes h.cpu.external d.cpu.external

private theorem finishFstatTables (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : RunGuardCold.Fresh.SegEnd w e sig b l h k c)
    (buf : FstatBuffer (view h).regs (view h).ram (view c)) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (TableEnd w e sig b l h) := by
  have ctx := fd.ctx.after seg (fstatFrame buf.2)
  have copy : ∃ n, Resume.PlanCost e sig (FstatV w e sig i b) (n+1) k c (fun t a =>
      SegEnd w e sig b k c t a ∧ ∃ z, Copy32Result i (view h).regs[2] 0x202cac (view c) z ∧
        Matches z (view a)) := by
    by_cases zero : i = 0
    · obtain ⟨n,track⟩ := buf.1.track fd.proc ctx (by decide)
      exact ⟨n,vOutPlan (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept)
        (fun hit => .inr ⟨hit,fun ne => (ne zero).elim⟩) track⟩
    · obtain ⟨n,track⟩ := copy32TrackS buf.1 fd.proc ctx (by decide)
      exact ⟨n,vOutPlanS (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) zero
        (fun hit => .inr ⟨hit.1,fun _ => hit.2.2⟩) track⟩
  obtain ⟨n,copy⟩ := copy
  refine ⟨n+1+6,copy.bind ?_⟩
  rintro t d ⟨middle,y,res,mt⟩
  have back := buf.1.copied (.refl _) res mt.mem mt.pc mt.regs
  have saved := (fstatSaves (view h).regs (view h).ram fd.ret).frame buf.2
  have ep := back.finishFstat saved
  refine (vFollowLeaf (B := FstatStepK w e sig i) (k := t) (base := b) handler middle.ready
    middle.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro u f ⟨_,last,z,out,rel⟩
  have total : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram (view f).ram :=
    (fstatFrame (buf.2.trans back.frame)).trans ((out.ram ▸ rel.mem).mono fun _ hp => hp.1)
  exact ⟨out.endAt rel ((seg.trans middle).trans last) (fstatFrame (buf.2.trans back.frame))
    back.nonblocking,total.mono fun _ hp => ⟨hp.records.input,childTableOutside hp⟩⟩

private theorem finishFdTables (test : FstatTested w e sig b i l h k c) (fd : FdContext w e i h)
    (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (TableEnd w e sig b l h) := by
  obtain ⟨n,path⟩ := inspectV (b := b) (k := k) test.2 fd.slot fd.proc handler
    test.1.ready test.1.kernel
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path (S := TableEnd w e sig b l h)
    fun out => finishFstatTables fd handler hm (test.1.trans out.1) out.2
  exact ⟨n+m,full⟩

theorem childFstatBody (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (FstatV w e sig i b) cost l h
      (TableEnd w e sig b l h) := by
  have path := prepareV (b := b) (l := l) fd handler pc kc hm
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path (S := TableEnd w e sig b l h)
    fun out => finishFdTables out fd handler hm
  exact ⟨26+(Direct.Fill.cost 32+4)+m,by omega,full⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (handlerEntry byUser approachAnswer Approach)
open SlotModel.Schedule (stateWord)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles (fdContext)
open SlotModel.FsRun.FamilyFiles.FstatVisit
open RunGuardCold.Fresh (FreshKeep FreshKeepW Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem nonblockingTables (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip t c)
    (nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (atC : traceWith e sig b t = c) (cov : CoveredPrefix e sig b t)
    (jt : j+1+1 ≤ t) (tl : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (tables : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external c.cpu.external) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp jt nb
  obtain ⟨m,d,lo,upper,reply,_,pick,res,_⟩ := byUser ans
    (fun s => (s.guarded entry.here.boot.1).priv) atC cov tl user
  have files := (SlotModel.SysTransition.Driver.Framed.Step.path reply).fold
    (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external) (.refl _)
    fun _ _ _ _ before _ tick => before.trans tick.files
  refine ⟨m,d,by omega,upper,approachAnswer (pick.ready (by decide) res),pick.post.answer.roles,?_⟩
  exact fun q old => (PreservedTables.files (x := c) (y := d) files).2 q (old.tables tables)

private theorem fstatReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 7)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have ev := handlerEntry entry
  have hw := entry.here.boot.1
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · obtain ⟨_,pos,plan⟩ := fstatBadFramed call nr bad
    obtain ⟨t,d,jt,tl,_,_,v⟩ := byUser plan
      (fun s => (ordinaryCpu hw (.inl s)).priv) rfl entry.here.covered lt user
    have ready := Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos v.history jt v
    have tables : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external d.cpu.external :=
      v.frame.mono fun _ hp => ⟨⟨hp.call i,childTableOutside hp⟩,hp.records.input⟩
    exact ⟨t,d,by omega,tl,approachAnswer ready,v.result.roles,fun _ old => old.tables tables⟩
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (fun o => routedFstat o nr)
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext ev.src call pre ent hist fresh hd mt rd kp bad
  obtain ⟨_,_,body⟩ := childFstatBody (b := b) (l := u) fd (SlotModel.kernelHandler call.env) pc kc hm
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,bodyFrame⟩ := byUser body
    (fun s => (bodyCpu hw (liftV s)).priv) atH cov ul user
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt out.1
  have start : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => hp.records.input
  have frontFrame : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
  exact nonblockingTables entry call rp out.2 atC (path.traced atH cov).1 (by omega) tl user
    ((start.trans frontFrame).trans bodyFrame)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.fstatVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 7)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old nr
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := fstatReply ent issued (BitVec.eq_of_toNat_eq nr) lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
