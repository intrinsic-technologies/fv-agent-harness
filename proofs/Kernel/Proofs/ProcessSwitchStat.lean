import Kernel.Proofs.ProcessSwitchPaths
import Kernel.Proofs.VisitFstatQueue
import Kernel.Proofs.VisitStatQueue
import Kernel.Proofs.VisitGetcwdQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles (fdContext)
open SlotModel.FsRun.FamilyFiles.FstatVisit
open SlotModel.FsRun.FamilyFiles.VisitStatPath (StatVisit vStatRepliedL deniedAnswerF)
open RunGuardCold.Fresh (FreshKeep FreshKeepW Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem nonblockingCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip t c)
    (nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (atC : traceWith e sig b t = c) (cov : CoveredPrefix e sig b t)
    (jt : j+1+1 ≤ t) (tl : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp jt nb
  obtain ⟨m,d,lo,upper,_,_,pick,res,fr⟩ := byUser ans
    (fun s => (s.guarded entry.here.boot.1).priv) atC cov tl user
  exact scheduledCut call (pick.ready (by decide) res) pick.post.answer
    (fun _ ne => FreshKeep.held fr ne) (by omega) upper

theorem fstatCut : RegularCut 7 := by
  intro w e sig b j i n ip l entry call nr lt user
  have ev := handlerEntry entry
  have hw := entry.here.boot.1
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · obtain ⟨_,pos,plan⟩ := fstatBadFramed call nr bad
    obtain ⟨t,d,jt,tl,_,_,v⟩ := byUser plan
      (fun s => (ordinaryCpu hw (.inl s)).priv) rfl entry.here.covered lt user
    have ready := Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos v.history jt v
    have fr : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
      v.frame.mono fun _ hp => keepW_files hp
    exact scheduledCut call ready v.result (fun _ ne => FreshKeepW.held fr ne) (by omega) tl
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (fun o => routedFstat o nr)
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext ev.src call pre ent hist fresh hd mt rd kp bad
  obtain ⟨_,_,body⟩ := fstatBodyF (b := b) (l := u) fd (SlotModel.kernelHandler call.env) pc kc hm
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,_⟩ := byUser body
    (fun s => (bodyCpu hw (liftV s)).priv) atH cov ul user
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt out.1
  exact nonblockingCut entry call rp out.2 atC (path.traced atH cov).1 (by omega) tl user

theorem statCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rax : regRax (traceWith e sig b j).cpu = 8 ∨ regRax (traceWith e sig b j).cpu = 9)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  let r := regRax (traceWith e sig b j).cpu
  have routeInfo : ∃ len, r.toNat < 36 ∧ r ≠ 19 ∧
      SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len ∧
      SlotModel.SysTransition.handler r.toNat = 0x204250 := by
    unfold r
    rcases rax with small | big
    · rw [small]
      exact ⟨12,by decide,by decide,SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeStat,rfl⟩
    · rw [big]
      exact ⟨10,by decide,by decide,SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat,rfl⟩
  obtain ⟨len,low,ordinary,route,land⟩ := routeInfo
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (deniedAnswerF ent.origin rfl low route cap)
    exact framedCut entry call (by omega) plan lt user
  obtain ⟨_,pos,plan⟩ := vStatRepliedL entry.here entry.src call rfl low ordinary route land cap
  have kernel : ∀ {t a d o}, StatVisit w e sig i b t a d o → a.cpu.CPL = 0 := by
    rintro t a d o (ord | vt)
    · exact (ordinaryCpu entry.here.boot.1 ord).priv
    exact vt.2.1.2.2.2.2.1.priv
  obtain ⟨t,c,jt,tl,path,atC,⟨rp,nb⟩,_⟩ :=
    byUser plan kernel rfl entry.here.covered lt user
  exact nonblockingCut entry call rp nb atC (path.traced (b₀ := b) rfl entry.here.covered).1
    (by omega) tl user

theorem getcwdCut : RegularCut 17 := by
  intro w e sig b j i n ip l entry call nr lt user
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (cost := 185)
    (fun o => SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,plan⟩ := SlotModel.VisitGetcwd.bodyFilter ev.src call pre ent hist rd kc kp hm
    fresh hd mt
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,⟨en,value⟩,_⟩ := byUser plan
    (fun s => (SlotModel.VisitGetcwd.BodyTick.quiet entry.here.boot.1 s).priv) atH cov ul user
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt en
  exact nonblockingCut entry call rp value.nonblocking atC (path.traced atH cov).1 (by omega) tl user

end Kernel.Proofs.Direct.ProcessSwitch
