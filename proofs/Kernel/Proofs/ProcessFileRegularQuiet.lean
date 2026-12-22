import Kernel.Proofs.ProcessFilesDomainRmdir
import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFileRegularReply
import Kernel.Proofs.ProcessSwitchSimple
import Kernel.Proofs.VisitPidCall
import Kernel.Proofs.VisitRefusal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (debugProtection)
open RunGuardCold (AnswerReady)
open RunGuardCold.SysArch
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {P : Ram → Prop}

theorem getpidSaved (save : ReplyFrame P) (answer : AfterAnswer P) :
    CallRow P (fun nr => nr = 31) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq num
  exact readReply save answer ent call cov next old (m := 202)
    (r := SlotModel.SysTransition.History.pid (traceWith e sig b) j i) (by decide)
    fun src => SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer src.origin nr

theorem unknownSaved (save : ReplyFrame P) (answer : AfterAnswer P) :
    CallRow P (fun nr => 37 ≤ nr) := by
  intro w e sig b j i n ip l ent call large cov next old
  exact readReply save answer ent call cov next old (m := 184)
    (r := SlotModel.SysTransition.noSys) (by decide)
    fun src => SlotModel.VisitRefusal.Framed.Safe.Origin.unknown_answer src.origin large

theorem archSaved (save : ReplyFrame P)
    (keep : ∀ {i m n}, Frame (OuterKeep i) m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun nr => nr = 21) := by
  intro w e sig b j i n ip l entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 21 := BitVec.eq_of_toNat_eq num
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · exact readReply save answer entry call cov next old
      (m := SlotModel.SysArch.rejectedCost (traceWith e sig b) j) (r := SlotModel.SysArch.einval)
      (by unfold SlotModel.SysArch.rejectedCost; omega)
      fun src => SlotModel.SysArch.Framed.rejectedAnswer src.origin nr bad
  have ent := ProcessSwitch.handlerEntry entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  have phys := archPhysPlan ent (debugProtection entry.here.boot) plan.history
  obtain ⟨t,f,jt,tl,_,_,path0,len,ans⟩ :=
    ProcessSwitch.byUser phys (fun s => s.priv) rfl entry.here.covered next.order next.user
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) t f :=
    path0.map fun _ _ _ _ _ s => ArchPhys.arch s
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun s => s.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call hb src.user chk src.registered path
  obtain ⟨_,_,_,_,_,_,_,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : AnswerReady w e sig b (UserResources w) i 0 t f :=
    ⟨⟨j+1,_,cost,p,pos,path.map fun _ _ _ _ edge s => ArchStep.checked s edge b,len⟩,
      ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
      ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
        (my.mem.load (by direct_bounds)).trans sched.ret⟩,
      ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
      ans.conditions,
      ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
        svc.finish (ans.counters call),fixA⟩,
      svc.registration,ans.peers src,ans.resources hb src call path⟩
  exact answer entry ready cov next (by omega) tl (keep ans.outer old)

theorem archHandler (answer : AfterAnswer Tables) : Handler (fun nr => nr = 21) := by
  refine archSaved Tables.replyFrame ?_ answer
  intro i m n fr old
  apply old.frame
  rintro p (tab | row)
  · exact tableKeep fr p tab
  have := i.isLt
  exact fr p (outer_rec (by omega) (by omega) (SlotModel.SysSeek.onReads i (.inr row)).2 (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem Holders.archFrame {i : Fin 16} {m n : Ram} (fr : Frame (OuterKeep i) m n)
    (old : Holders.account m) : Holders.account n := by
  refine Holders.stable (fr.mono ?_) old
  intro p hp
  have := Holders.inside hp
  refine outer_rec (by omega) (by omega) ?_ ?_
  · unfold SlotModel.SysTransition.OutsideCall Schedule.OutsideTF Window
    rw [Schedule.procTF_nat]
    rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; by_cases h : v.val < i.val <;> omega
    · unfold Window at state; by_cases h : v.val < i.val <;> omega
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; by_cases h : v.val ≤ i.val <;> omega
  · unfold Window at state; by_cases h : v.val ≤ i.val <;> omega

end Kernel.Proofs.Direct.ProcessFiles.Regular
