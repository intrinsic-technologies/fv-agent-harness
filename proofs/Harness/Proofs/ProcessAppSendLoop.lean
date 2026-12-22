import Harness.Proofs.ProcessAppSendInvoke
import Harness.Proofs.ProcessAppSendGuard

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s u : Slot.CPU} {vs : List Word} {xs : Bytes}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Live.path {i : Nat} {P : Prop} (h : Live r k n t cfg z peer s P) (w : Wire r k t)
    (p : Path s u i) (src : BeforeClose s.RIP) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Live r k m t cfg z peer u P := by
  rcases h.walk w p.clean src (sameMemory p.mem) with done | ⟨m,le,last,_⟩
  · exact .inl done
  exact .inr ⟨m,le,last⟩

theorem Wire.loop (w : Wire r k t) (h : Live r k n t cfg z peer s True)
    (point : Secure.Point s 0x1728 6 vs) (input : Secure.Sending s xs) :
    WireFromTls r t ∨ ∃ m y p v ok, n < m ∧ Live r k m t cfg y p v (ok = true) ∧
      SentBody (environment r k t) s v vs xs ok := by
  generalize eq : xs.length = len
  induction len using Nat.strongRecOn generalizing n z peer s xs with
  | ind len ih =>
    rcases sample w.clock h.session (h.clear trivial) w.horizon w.view w.forms point with
      done | ⟨i,x,y,b,value,lt,session,active,pb,hb,run,resp,read⟩
    · exact .inl done
    obtain ⟨c,hc,gc⟩ := AppSend.sendTime pb
    have current : Live r k i t cfg z peer b True := ⟨session,active.eligible,fun _ => active⟩
    rcases current.path w hc (by rw [pb.rip]; decide) with done | ⟨j,le,checked⟩
    · exact .inl done
    have spc : stackPtr c = stackPtr b := congrFun gc 4
    have pc := pb.after (.same hc.mem) hc.ready hc.ip spc
    have pre := run.append (forget hc.walk)
    have sp := spc.trans hb.sp
    have change := hb.delta.join (.same hc.mem)
    have flags := hb.flags.then (flags_same hc.mem)
    have ready := input.move change sp flags (fun g hg _ => (congrFun gc g).trans (hb.kept g hg))
    split at pc
    case isFalse =>
      exact .inr ⟨j,z,peer,c,false,by omega,checked.weaken (fun _ => trivial),pc,⟨_,0,pre,.expired xs x y⟩,
        change,sp,flags,ready.failed⟩
    rename_i within
    have live : timely c = true := by rw [timely,gc,hc.mem]; exact within
    obtain ⟨q,u,prep⟩ := prepare pc ready resp ((congrFun gc 0).trans read) live
    rcases w.invoke checked pc prep with done | ⟨l,sock,p,d,later,returned,pd,hd⟩
    · exact .inl done
    obtain ⟨entry,external,attempt⟩ := hd.call
    have path := pre.join external
    have ch := change.join (sp ▸ hd.delta)
    have same := flags.then hd.flags
    have next := ready.move hd.delta hd.sp hd.flags hd.saving
    have spd := hd.sp.trans sp
    rcases AppSend.resume pd next hd.limit with ⟨v,pv,sv,zv,bad⟩ | ⟨good,full | more⟩
    · rcases returned.path w pv (by rw [pd.rip]; decide) with done | ⟨m,ord,last⟩
      · exact .inl done
      exact .inr ⟨m,sock,p,v,false,by omega,last.weaken (fun bad => by contradiction),
        pd.after (.same pv.mem) pv.ready pv.ip sv,
        ⟨_,0,path.append (forget pv.walk),.failed x y entry d attempt bad⟩,
        ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),zv⟩
    · obtain ⟨v,pv,sv,one,empty⟩ := full
      rcases returned.path w pv (by rw [pd.rip]; decide) with done | ⟨m,ord,last⟩
      · exact .inl done
      have trace : SendTrace (xs.drop (dword d 0).toNat) ([] : List (Secure.Event Slot.Mem)) 0 true :=
        by rw [empty]; exact .empty
      exact .inr ⟨m,sock,p,v,true,by omega,last.weaken (fun _ => Int.le_of_lt good.1),
        pd.after (.same pv.mem) pv.ready pv.ip sv,
        ⟨_,_,path.append (forget pv.walk),.wrote x y entry d attempt good trace⟩,
        ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),one⟩
    · obtain ⟨e,pe,se,rem,less⟩ := more
      rcases returned.path w pe (by rw [pd.rip]; decide) with done | ⟨o,ord,again⟩
      · exact .inl done
      have qe := pd.after (.same pe.mem) pe.ready pe.ip se
      rcases ih (xs.drop (dword d 0).toNat).length (by omega)
          (again.weaken (fun _ => Int.le_of_lt good.1)) qe rem rfl with
        done | ⟨m,sock',p',v,ok,progress,last,out⟩
      · exact .inl done
      have tail := out.prepend (forget pe.walk) pe.mem se
      obtain ⟨_,_,rest,trace⟩ := tail.path
      exact .inr ⟨m,sock',p',v,ok,by omega,last,tail.point,
        ⟨_,_,path.join rest,.wrote x y entry d attempt good trace⟩,
        ch.join (spd ▸ tail.delta),tail.sp.trans spd,same.then tail.flags,tail.answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
