import Harness.Proofs.ProcessAppSendLoop
import Harness.Proofs.ProcessAppSendLeave

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t ra : Nat} {s : Slot.CPU} {vs : List Word} {xs : Bytes}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Wire.body (w : Wire r k t) (h : Live r k n t cfg z peer s True)
    (p : Secure.Point s 0x170b 6 vs) (payload : Payload s (gpr s 7) xs)
    (len : (gpr s 6).toNat = xs.length) :
    WireFromTls r t ∨ ∃ m y q v ok, n ≤ m ∧ Live r k m t cfg y q v (ok = true) ∧
      SentBody (environment r k t) s v vs xs ok ∧
      (ok = true → memLoad s.external verifiedAddr 8 = 1) ∧
      (memLoad s.external verifiedAddr 8 ≠ 1 → Binary.Walk s v) := by
  have src : BeforeClose s.RIP := by rw [p.rip]; decide
  rcases sendGuard p payload len with
      ⟨v,pv,sp,zero,_⟩ | ⟨v,pv,sp,one,empty,verified⟩ | ⟨u,pu,sp,input⟩
  · rcases h.path w pv src with done | ⟨m,le,last⟩
    · exact .inl done
    have path := forget pv.walk
    exact .inr ⟨m,z,peer,v,false,le,last.weaken (fun _ => trivial),
      ⟨p.after (.same pv.mem) pv.ready pv.ip sp,⟨[],0,.walk path,.denied xs⟩,
        .same pv.mem,sp,flags_same pv.mem,zero⟩,fun bad => by contradiction,fun _ => path⟩
  · rcases h.path w pv src with done | ⟨m,le,last⟩
    · exact .inl done
    have path := forget pv.walk
    subst xs
    exact .inr ⟨m,z,peer,v,true,le,last.weaken (fun _ => trivial),
      ⟨p.after (.same pv.mem) pv.ready pv.ip sp,⟨[],0,.walk path,.empty⟩,
        .same pv.mem,sp,flags_same pv.mem,one⟩,fun _ => verified,fun _ => path⟩
  · rcases h.path w pu src with done | ⟨i,le,current⟩
    · exact .inl done
    have verified := input.verified
    rw [pu.mem] at verified
    rcases w.loop current (p.after (.same pu.mem) pu.ready pu.ip sp) input with
      done | ⟨m,y,q,v,ok,lt,last,out⟩
    · exact .inl done
    exact .inr ⟨m,y,q,v,ok,by omega,last,out.prepend (forget pu.walk) pu.mem sp,
      fun _ => verified,fun bad => (bad verified).elim⟩

theorem returnSites (addr : ra ∈ [0x1bbb,0x1bca]) :
    (pcAt ra).toNat < memoryLimit Slot.Mem ∧ SafeReturn (pcAt ra) ∧ QuietSite (pcAt ra) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
  rcases addr with rfl | rfl <;> decide

theorem run (clock : AppRead.AppClock) (calls : OnlineCalls) : Run := by
  intro r ed k n t ra cfg z peer s xs pin cut view forms _ send tls key
    session eligible addr p payload len fit off
  rcases cut.start with done | ⟨_,first⟩
  · exact .inl done
  have w : Wire r k t := ⟨⟨⟨ed,pin⟩,cut,view,first,key,tls,forms⟩,send,clock,calls⟩
  have h : Live r k n t cfg z peer s True := ⟨session,eligible.eligible,fun _ => eligible⟩
  obtain ⟨limit,safe,quiet⟩ := returnSites addr
  obtain ⟨a,pa,entry,same,da,fa,sa,dist,ka⟩ := enter p
  rcases h.walk w entry (by rw [p.rip]; decide) same with done | ⟨i,le,current,stuck⟩
  · exact .inl done
  have moves : s.RIP ≠ a.RIP := by rw [p.rip,pa.rip]; decide
  have lt := Nat.lt_of_le_of_ne le (fun eq => moves (congrArg (·.RIP) (stuck eq)))
  have bytes : Payload s (gpr s 7) xs := ⟨payload,fit,off⟩
  have buf : Payload a (gpr a 7) xs := by
    rw [ka 7 (by decide)]
    exact bytes.move da (by omega)
  rcases w.body current pa buf (by rw [ka 6 (by decide),len]) with
    done | ⟨j,y,q,b,ok,more,returned,body,gated,denied⟩
  · exact .inl done
  obtain ⟨v,exitPath,ready,ip,sp,mem,ans,bx,g12,g13,g14,g15,bp,_⟩ :=
    leave body.point limit safe quiet
  rcases returned.walk w exitPath (by rw [body.point.rip]; decide) (sameMemory mem)
      with done | ⟨m,later,last,_⟩
  · exact .inl done
  obtain ⟨_,_,mix,trace⟩ := body.path
  have vf := fa.byte (a := verifiedAddr) (.inl rfl)
  have wa := forget entry.service
  have wt := forget exitPath.service
  refine .inr ⟨m,y,q,v,ok,by omega,last.session,last.active,last.clear,
    ⟨_,_,(mix.prepend wa).append wt,trace⟩,ready,ip.trans p.bank.top.symm,
    by rw [sp,body.sp,sa],?_,(da.join (body.delta.widen (by omega))).join (.same mem),
    (fa.then body.flags).then (flags_same mem),?_,fun yes => vf.symm.trans (gated yes),?_⟩
  · intro g hg
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · exact bx
    · exact bp
    · exact g12
    · exact g13
    · exact g14
    · exact g15
  · rw [ans,dword,body.answer]
    cases ok <;> rfl
  · intro ne
    exact wa.join ((denied (by rw [vf]; exact ne)).join wt)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
