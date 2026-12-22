import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.ProcessFileStatRow
import Kernel.Proofs.ProcessSwitchStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (routedStat deniedAnswerF)
open SlotModel.FsRun.FamilyFiles.FstatVisit (ordinaryCpu)
open RunGuardCold.Fresh (finishAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000

variable {P : Ram → Prop}

theorem fcntlRow (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun nr => nr = 29) := by
  intro w e sig b j i n ip l entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry entry
  obtain ⟨_,_,plan⟩ := NetRun.DenialVisit.FcntlRow.fcntlTypedKeep visit call nr
  obtain ⟨t,d,lo,hi,_,_,⟨r,post,res,_⟩,fr⟩ :=
    ProcessSwitch.byUser plan (fun s => (ordinaryCpu entry.here.boot.1 s).priv)
      rfl entry.here.covered next.order next.user
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  apply answer entry (pk.ready (by decide) res) cov next (by omega) hi
  refine frame (fr.mono ?_) old
  intro q hq
  have tab : FsRun.TableBytes q := .inl hq
  have := i.isLt
  unfold FsRun.Metadata Window at hq
  refine ⟨tab.records.input,tab.call i,?_,?_,?_⟩
  · omega
  · unfold Window
    omega
  · omega

theorem lstatRow (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) (scalar : ScalarRow P) : CallRow P (fun nr => nr = 9) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 9 := BitVec.eq_of_toNat_eq num
  have route := SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact framedResult frame answer ent call cov next old (m := 201)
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
  have keep := frame ((StatStop.reads stop).mono fun _ hp => .inl (.inl hp)) old
  subst d
  exact scalar ent call cov next le rp nb (by omega) keep

end Kernel.Proofs.Direct.ProcessFiles.Regular
