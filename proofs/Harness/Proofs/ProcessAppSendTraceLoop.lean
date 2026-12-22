import Harness.Proofs.ProcessAppSendTraceInvoke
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
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t ra : Nat} {s root : Slot.CPU} {xs : Bytes}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem TraceContext.loop (w : TraceContext r k t) (caller : Caller root ra)
    (h : TraceSession r k i t cfg z peer s)
    (point : Secure.Point s 0x1728 6 (sendBank root (pcAt ra)))
    (dist : (stackPtr s).toNat + 64 = 0x103fef980) (input : Secure.Sending s xs) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y p v ok, TraceSession r k m t cfg y p v ∧
        SentBody (environment r k t) s v (sendBank root (pcAt ra)) xs ok := by
  generalize eq : xs.length = len
  induction len using Nat.strongRecOn generalizing i z peer s xs with
  | ind len ih =>
    apply (w.sample h point dist).bind
    rintro a _ _ _ ⟨x,y,b,value,current,pb,hb,run,resp,read⟩
    obtain ⟨c,hc,gc⟩ := AppSend.sendTime pb
    apply (w.path current (by rw [pb.rip]; decide) (by rw [pb.rip]; decide) hc).bind
    intro j _ jt _ checked
    have spc : stackPtr c = stackPtr b := congrFun gc 4
    have pc := pb.after (.same hc.mem) hc.ready hc.ip spc
    have pre := run.append (forget hc.walk)
    have sp := spc.trans hb.sp
    have change := hb.delta.join (.same hc.mem)
    have flags := hb.flags.then (flags_same hc.mem)
    have ready := input.move change sp flags (fun g hg _ => (congrFun gc g).trans (hb.kept g hg))
    split at pc
    case isFalse =>
      exact .inr ⟨j,Nat.le_refl _,jt,.empty,z,peer,c,false,checked,pc,
        ⟨_,0,pre,.expired xs x y⟩,change,sp,flags,ready.failed⟩
    rename_i within
    have live : timely c = true := by rw [timely,gc,hc.mem]; exact within
    obtain ⟨q,u,prep⟩ := prepare pc ready resp ((congrFun gc 0).trans read) live
    apply (w.invoke checked caller pc (by rw [sp]; exact dist) prep).bind
    rintro l _ _ _ ⟨sock,p,d,returned,pd,hd⟩
    obtain ⟨entry,external,attempt⟩ := hd.call
    have path := pre.join external
    have ch := change.join (sp ▸ hd.delta)
    have same := flags.then hd.flags
    have next := ready.move hd.delta hd.sp hd.flags hd.saving
    have spd := hd.sp.trans sp
    rcases AppSend.resume pd next hd.limit with ⟨v,pv,sv,zv,bad⟩ | ⟨good,full | more⟩
    · apply (w.path returned (by rw [pd.rip]; decide) (by rw [pd.rip]; decide) pv).bind
      intro m _ mt _ last
      exact .inr ⟨m,Nat.le_refl _,mt,.empty,sock,p,v,false,last,
        pd.after (.same pv.mem) pv.ready pv.ip sv,
        ⟨_,0,path.append (forget pv.walk),.failed x y entry d attempt bad⟩,
        ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),zv⟩
    · obtain ⟨v,pv,sv,one,empty⟩ := full
      apply (w.path returned (by rw [pd.rip]; decide) (by rw [pd.rip]; decide) pv).bind
      intro m _ mt _ last
      have trace : SendTrace (xs.drop (dword d 0).toNat) ([] : List (Secure.Event Slot.Mem)) 0 true :=
        by rw [empty]; exact .empty
      exact .inr ⟨m,Nat.le_refl _,mt,.empty,sock,p,v,true,last,
        pd.after (.same pv.mem) pv.ready pv.ip sv,
        ⟨_,_,path.append (forget pv.walk),.wrote x y entry d attempt good trace⟩,
        ch.join (.same pv.mem),sv.trans spd,same.then (flags_same pv.mem),one⟩
    · obtain ⟨e,pe,se,rem,less⟩ := more
      apply (w.path returned (by rw [pd.rip]; decide) (by rw [pd.rip]; decide) pe).bind
      intro o _ _ _ again
      have qe := pd.after (.same pe.mem) pe.ready pe.ip se
      have offset : (stackPtr e).toNat + 64 = 0x103fef980 := by rw [se,spd]; exact dist
      apply (ih (xs.drop (dword d 0).toNat).length (by omega) again qe offset rem rfl).bind
      rintro m _ mt _ ⟨sock',p',v,ok,last,out⟩
      have tail := out.prepend (forget pe.walk) pe.mem se
      obtain ⟨_,_,rest,trace⟩ := tail.path
      exact .inr ⟨m,Nat.le_refl _,mt,.empty,sock',p',v,ok,last,tail.point,
        ⟨_,_,path.join rest,.wrote x y entry d attempt good trace⟩,
        ch.join (spd ▸ tail.delta),tail.sp.trans spd,same.then tail.flags,tail.answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
