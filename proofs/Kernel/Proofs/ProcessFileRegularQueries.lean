import Kernel.Proofs.ProcessFileStatRow
import Kernel.Proofs.ProcessFilesDomainRmdir
import Kernel.Proofs.ProcessFileBlocksFstat
import Kernel.Proofs.ProcessFileBlocksGetcwd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.FamilyFiles (allowedEntry scratchRecords fdContext)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (routedStat deniedAnswerF)
open SlotModel.FsRun.FamilyFiles.FstatVisit
open SlotModel.VisitGetcwd (cwdRecords Back)
open SlotModel.SysTransition (OutsideCall)
open RunGuardCold.Fresh (finishAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000

variable {P : Ram → Prop}

theorem statSaved (frame : Framed P) (save : ReplyFrame P) : AtResult P StatStop := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨_,_,h,arr,_,_,_,_,fr,_⟩ := out
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have first : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  exact frame (scratchRecords fr) (save first old)

theorem lstatSaved (save : ReplyFrame P) (answer : AfterAnswer P) (scalar : ScalarRow P)
    (step : AtResult P StatStop) : CallRow P (fun nr => nr = 9) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 9 := BitVec.eq_of_toNat_eq num
  have route := SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact readReply save answer ent call cov next old (m := 201)
      (r := 0xfffffffffffffff3) (by decide)
      fun src => deniedAnswerF src.origin nr (by decide) route cap
  have visit := ProcessSwitch.handlerEntry ent
  obtain ⟨_,plan⟩ := RunGuardCold.Fresh.VisitRead.entryPlan visit call (cost := 183)
    fun origin => routedStat origin nr (by decide) (by decide) route rfl
  obtain ⟨u,h,lo,hi,_,atH,_,hm,k,a,pre,src,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser plan (fun s => s.priv) rfl ent.here.covered next.order next.user
  rw [num] at hd
  have same : SlotModel.SysTransition.Handler y 8 0x200cae x :=
    ⟨hd.pc,hd.args,hd.keep,hd.mem,hd.word⟩
  have arrived : Arrived w e sig b j i ip 8 u h :=
    ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,same,mt⟩
  have signed : StatResolver (fun _ => True) w e sig b j i ip := statSigned
  have ok := allowedEntry ent.src src fresh same mt cap
  obtain ⟨_,_,body⟩ :=
    Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData.body
      (Q := fun _ => True) ent.src call pre src hist fresh same mt ok rd kc hm (signed arrived ok)
  obtain ⟨t,d,late,le,span,actual,⟨en,nb⟩,post⟩ :=
    ProcessSwitch.byUser body (fun s => s.1.2.1.2.2.2.2.1.priv) atH (cov.mono hi) hi next.user
  have rp := finishAt ent.src call pre src hist rd kp dk fresh same mt en
  have stop : StatStop w e sig b j i ip t d :=
    ⟨⟨rp,nb,by omega⟩,u,h,arrived,span.map (fun _ _ _ _ _ s => s.1),post⟩
  subst d
  exact scalar ent call cov next le rp nb (by omega) (step ent call stop old)

theorem fstatSaved (frame : Framed P) (save : ReplyFrame P)
    (keep : ∀ {i m n}, Frame (fun q => FsRun.Records q ∧ OutsideCall i q) m n → P m → P n)
    (answer : AfterAnswer P) (scalar : ScalarRow P) : CallRow P (fun nr => nr = 7) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 7 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry ent
  have hw := ent.here.boot.1
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · obtain ⟨_,pos,plan⟩ := fstatBadFramed call nr bad
    obtain ⟨t,d,lo,hi,_,_,v⟩ := ProcessSwitch.byUser plan
      (fun s => (ordinaryCpu hw (.inl s)).priv) rfl ent.here.covered next.order next.user
    have ready := Assembly.Slice.FamilyFiles.visitReady visit.here visit.src visit.log pos v.history lo v
    exact answer ent ready cov next (by omega) hi (keep (i := i) v.records old)
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan visit call (fun o => routedFstat o nr)
  obtain ⟨u,h,lo,hi,_,atH,_,hm,k,a,pre,src,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser front (fun s => s.priv) rfl ent.here.covered next.order next.user
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext visit.src call pre src hist fresh hd mt rd kp bad
  obtain ⟨_,body⟩ := fstatRecords (b := b) (l := u) fd (SlotModel.kernelHandler call.env) pc kc hm
  obtain ⟨t,c,ut,tl,_,atC,⟨en,nb⟩,fr⟩ := ProcessSwitch.byUser body
    (fun s => (bodyCpu hw (liftV s)).priv) atH (cov.mono hi) hi next.user
  have rp := finishAt visit.src call pre src hist rd kp dk fresh hd mt en
  have first : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  subst c
  exact scalar ent call cov next tl rp nb (by omega) (frame fr (save first old))

theorem getcwdSaved (frame : Framed P) (save : ReplyFrame P)
    (scalar : ScalarRow P) : CallRow P (fun nr => nr = 17) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 17 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry ent
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan visit call (cost := 185)
    (fun o => SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  obtain ⟨u,h,lo,hi,_,atH,_,hm,k,a,pre,src,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser front (fun s => s.priv) rfl ent.here.covered next.order next.user
  rw [num] at hd
  obtain ⟨_,body⟩ := cwdRecords visit.src call pre src hist rd kc kp hm fresh hd mt
  obtain ⟨t,c,ut,tl,_,atC,seg,out⟩ := ProcessSwitch.byUser body
    (fun s => (SlotModel.VisitGetcwd.BodyTick.quiet ent.here.boot.1 s).priv)
      atH (cov.mono hi) hi next.user
  obtain ⟨en,value⟩ := Back.finish seg out
  have rp := finishAt visit.src call pre src hist rd kp dk fresh hd mt en
  have first : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  subst c
  exact scalar ent call cov next tl rp value.nonblocking (by omega)
    (frame (out.keep.mono fun _ hp => .inr hp) (save first old))

end Kernel.Proofs.Direct.ProcessFiles.Regular
