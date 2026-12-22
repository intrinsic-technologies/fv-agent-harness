import Harness.Proofs.ProcessAppSendAudit
import Harness.Proofs.ProcessAppSendGuard

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t start : Nat} {s : Slot.CPU} {vs : List Word}
    {xs input : Bytes} {earlier : List TlsExchange} {ex : TlsExchange}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Audit.loop (w : Audit r k t) (h : JournalSession (k+n) r k n t cfg z peer s)
    (point : Secure.Point s 0x1728 6 vs) (sending : Secure.Sending s xs)
    (prior : Progress r k n start earlier ex input xs) :
    Stopped r k n t start earlier ex input ∨
      ∃ m y p v ok, n < m ∧ JournalSession (k+m) r k m t cfg y p v ∧
        y.prior = z.prior ∧ SentBody (environment r k t) s v vs xs ok ∧
        Recorded r k m start earlier ex input ok ∧ PostCalls r (k+n) (k+m) := by
  generalize eq : xs.length = len
  induction len using Nat.strongRecOn generalizing n z peer s xs with
  | ind len ih =>
    rcases w.sample h point with done | ⟨i,x,y,b,value,lt,current,pb,hb,run,resp,read⟩
    · exact .inl (prior.stop h.link.bound done)
    obtain ⟨c,hc,gc⟩ := AppSend.sendTime pb
    rcases w.path current hc with done | ⟨j,le,checked⟩
    · exact .inl (prior.stop h.link.bound done)
    have spc : stackPtr c = stackPtr b := congrFun gc 4
    have pc := pb.after (.same hc.mem) hc.ready hc.ip spc
    have pre := run.append (forget hc.walk)
    have sp := spc.trans hb.sp
    have change := hb.delta.join (.same hc.mem)
    have flags := hb.flags.then (flags_same hc.mem)
    have ready := sending.move change sp flags (fun g hg _ => (congrFun gc g).trans (hb.kept g hg))
    split at pc
    case isFalse =>
      have record := (prior.move (m := j) (by omega) checked.link.quiet).close
        (ok := false) (fun bad => by contradiction)
      exact .inr ⟨j,z,peer,c,false,by omega,restart checked,rfl,
        ⟨pc,⟨_,0,pre,.expired xs x y⟩,change,sp,flags,ready.failed⟩,record,checked.link.calls⟩
    rename_i within
    have live : timely c = true := by rw [timely,gc,hc.mem]; exact within
    obtain ⟨q,u,prep⟩ := prepare pc ready resp ((congrFun gc 0).trans read) live
    rcases w.invoke checked prior (by omega) prep with
      done | ⟨l,sock,p,d,later,returned,prev,pd,hd,record,paid,calls⟩
    · exact .inl done
    obtain ⟨entry,external,attempt⟩ := hd.call
    have path := pre.join external
    have ch := change.join (sp ▸ hd.delta)
    have same := flags.then hd.flags
    have next := ready.move hd.delta hd.sp hd.flags hd.saving
    have spd := hd.sp.trans sp
    rcases AppSend.resume pd next hd.limit with ⟨v,pv,sv,zv,bad⟩ | ⟨good,full | more⟩
    · rcases w.path returned pv with done | ⟨m,ord,last⟩
      · exact .inl ((record.stop returned.link.bound done).prepend calls)
      exact .inr ⟨m,sock,p,v,false,by omega,restart last,prev,
        ⟨pd.after (.same pv.mem) pv.ready pv.ip sv,
          ⟨_,0,path.append (forget pv.walk),.failed x y entry d attempt bad⟩,
          ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),zv⟩,
        record.move ord last.link.quiet,calls.append last.link.calls⟩
    · obtain ⟨v,pv,sv,one,empty⟩ := full
      rcases w.path returned pv with done | ⟨m,ord,last⟩
      · exact .inl ((record.stop returned.link.bound done).prepend calls)
      have trace : SendTrace (xs.drop (dword d 0).toNat) ([] : List (Secure.Event Slot.Mem)) 0 true :=
        by rw [empty]; exact .empty
      exact .inr ⟨m,sock,p,v,true,by omega,restart last,prev,
        ⟨pd.after (.same pv.mem) pv.ready pv.ip sv,
          ⟨_,_,path.append (forget pv.walk),.wrote x y entry d attempt good trace⟩,
          ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),one⟩,
        ((paid good).move ord last.link.quiet).close (fun _ => empty),calls.append last.link.calls⟩
    · obtain ⟨e,pe,se,rem,less⟩ := more
      rcases w.path returned pe with done | ⟨o,ord,again⟩
      · exact .inl ((record.stop returned.link.bound done).prepend calls)
      have qe := pd.after (.same pe.mem) pe.ready pe.ip se
      have prefixCalls := calls.append again.link.calls
      have progress := (paid good).move ord again.link.quiet
      rcases ih (xs.drop (dword d 0).toNat).length (by omega) (restart again) qe rem progress rfl with
        done | ⟨m,sock',p',v,ok,strict,last,before,out,complete,tailCalls⟩
      · exact .inl (done.prepend prefixCalls)
      have tail := out.prepend (forget pe.walk) pe.mem se
      obtain ⟨_,_,rest,trace⟩ := tail.path
      exact .inr ⟨m,sock',p',v,ok,by omega,last,before.trans prev,
        ⟨tail.point,⟨_,_,path.join rest,.wrote x y entry d attempt good trace⟩,
          ch.join (spd ▸ tail.delta),tail.sp.trans spd,same.then tail.flags,tail.answer⟩,
        complete,prefixCalls.append tailCalls⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
