import Kernel.Proofs.ProcessSwitchWaitRow
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessFileBlocksPark
import Kernel.Proofs.PrepMapSeekStore
import Kernel.Proofs.FamilyWait4Effects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
open SlotModel.Schedule (WakeOutside stateWord)
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {P : Ram → Prop}

theorem waitAccount (reply : ReplyFrame P)
    (store : ∀ {i m n}, Frame (WakeOutside i) m n →
      stateWord m i = 1 → stateWord n i = 2 → P m → P n)
    (body : ∀ {w e i h c}, valid w →
      SlotModel.HighCert.TrapResult (fun _ => False) w e h (Fresh.VisitWait.Result w i h) c →
      P h.cpu.external → P c.cpu.external)
    (answer : AfterAnswer P) (park : AfterPark P) : CallRow P (fun nr => nr = 24) := by
  intro w e sig b j i n ip l start call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 24 := BitVec.eq_of_toNat_eq num
  have entry := ProcessSwitch.handlerEntry start
  obtain ⟨_,front⟩ := Fresh.VisitRead.entryPlan entry call (cost := 185) fun o =>
    Fresh.VisitWait.routedWait4 o nr
  obtain ⟨u,h,lu,ul,span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser front (fun s => s.priv) rfl entry.here.covered next.order next.user
  have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
    rw [nr] at hd
    exact hd
  have atH := Fresh.VisitWait.handler entry call pre ent hist rd kc kp fresh hd24 mt
  have cut := entry.cut span
  obtain ⟨_,_,plan⟩ := atH.body entry cut ent kp hm req
  obtain ⟨t,c,_,tl,sp,atC,⟨_,path⟩,ut,post⟩ :=
    ProcessSwitch.byUser plan (fun s => s.priv) cut.actual cut.covered ul next.user
  have stop := entry.cut (span.trans sp)
  have state := Fresh.VisitWait.atReply entry call nr pre ent hist rd kc kp dk fresh
    hd24 mt atH cut stop path (by omega) post
  have preFrame : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans (Fresh.toEntry fresh hd24 mt)
  have left := body rd.world post.1.2 (reply preFrame old)
  rcases state.2 with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · exact parkReady store park start ready cov next (by omega) tl left
  obtain ⟨v,_,env,rep,top,run,nb,rd',kc',out⟩ := ans
  have save := Fresh.VisitWrite.replyPlan (sig := sig) (l := t) env rep top run nb rd' kc'
  obtain ⟨m,d,tm,ml,_,_,finish⟩ :=
    ProcessSwitch.byUser save (fun s => s.1.1.kernel.priv.1) atC stop.covered tl next.user
  obtain ⟨⟨_,ready⟩,_⟩ := out finish
  obtain ⟨_,_,_,_,_,_,z,_,tram,md⟩ := finish
  have saved : Frame (SlotModel.SysSeek.preserved v) c.cpu.external d.cpu.external := by
    intro q hq
    have eq := md.mem q hq.1
    rw [tram] at eq
    exact eq.trans (SlotModel.SysSeek.storeFrame v _ _ q hq.2)
  exact answer start ready cov next (by omega) ml (reply saved left)

theorem waitRow (read : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (reply : ReplyFrame P) (wake : WakeFrame P)
    (answer : AfterAnswer P) (park : AfterPark P) : CallRow P (fun nr => nr = 24) := by
  refine waitAccount reply (fun fr _ _ prior => wake fr prior) ?_ answer park
  intro w e i h c hw res old
  obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,_,stable⟩ := res
  have kept := SlotModel.SysTransition.waitActual hw (.inl rfl) done sh stable
  refine read (kept.mono ?_) old
  rintro q (tab | pos)
  · exact SlotModel.SysTransition.kept_tables (.inl rfl) tab
  exact SlotModel.SysTransition.kept0_intro (.inl rfl) (.inl (by omega))
    fun k hit => by have := k.isLt; omega

end Kernel.Proofs.Direct.ProcessFiles.Regular
