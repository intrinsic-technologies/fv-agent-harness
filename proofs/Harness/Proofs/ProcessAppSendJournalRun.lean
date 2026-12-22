import Harness.Proofs.ProcessAppSendAuditLoop
import Harness.Proofs.ProcessAppSendWire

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

variable {r : KernelRun} {k n t start : Nat} {s : Slot.CPU} {vs : List Word}
    {xs : Bytes} {earlier : List TlsExchange} {ex : TlsExchange}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Audit.body (w : Audit r k t) (h : JournalSession (k+n) r k n t cfg z peer s)
    (p : Secure.Point s 0x170b 6 vs) (payload : Payload s (gpr s 7) xs)
    (len : (gpr s 6).toNat = xs.length) (verified : memLoad s.external verifiedAddr 8 = 1)
    (prior : Progress r k n start earlier ex xs xs) :
    Stopped r k n t start earlier ex xs ∨
      ∃ m y q v ok, n ≤ m ∧ JournalSession (k+m) r k m t cfg y q v ∧
        y.prior = z.prior ∧ SentBody (environment r k t) s v vs xs ok ∧
        Recorded r k m start earlier ex xs ok ∧ PostCalls r (k+n) (k+m) := by
  rcases sendGuard p payload len with
      ⟨v,pv,sp,zero,no⟩ | ⟨v,pv,sp,one,empty,_⟩ | ⟨u,pu,sp,input⟩
  · exact (no verified).elim
  · rcases w.path h pv with done | ⟨m,le,last⟩
    · exact .inl (prior.stop h.link.bound done)
    have path := forget pv.walk
    subst xs
    exact .inr ⟨m,z,peer,v,true,le,restart last,rfl,
      ⟨p.after (.same pv.mem) pv.ready pv.ip sp,⟨[],0,.walk path,.empty⟩,
        .same pv.mem,sp,flags_same pv.mem,one⟩,
      (prior.move le last.link.quiet).close (fun _ => rfl),last.link.calls⟩
  · rcases w.path h pu with done | ⟨i,le,current⟩
    · exact .inl (prior.stop h.link.bound done)
    have paid := prior.move le current.link.quiet
    rcases w.loop (restart current) (p.after (.same pu.mem) pu.ready pu.ip sp) input paid with
      done | ⟨m,y,q,v,ok,lt,last,prev,out,record,calls⟩
    · exact .inl (done.prepend current.link.calls)
    exact .inr ⟨m,y,q,v,ok,by omega,last,prev,out.prepend (forget pu.walk) pu.mem sp,
      record,current.link.calls.append calls⟩

theorem journalRun (walk : JournalWalk) (clock : AppRead.JournalClock)
    (calls : JournalOnlineCalls) : JournalRun := by
  intro r ed k n t ra cfg z peer s xs start earlier x pin cut view tls forms key
    session addr p payload len fit off setup verified previous _
  have prior : Progress r k n start earlier x xs xs := Progress.initial setup previous
  have bound := session.link.bound
  by_cases kt : k < t
  case neg => exact .inl (prior.stop bound (session.link.finishCut (by omega)))
  have info := _root_.Harness.Proofs.ProcessCut.start r t
  rw [← cut.first] at info
  have first := info.2.resolve_right (fun h => Nat.ne_of_lt kt h.1)
  have w : Audit r k t := ⟨⟨⟨ed,pin⟩,cut,view,first,key,tls,forms⟩,clock,walk,calls⟩
  obtain ⟨limit,safe,quiet⟩ := returnSites addr
  obtain ⟨a,pa,entry,same,da,fa,sa,dist,ka⟩ := enter p
  rcases w.travel session entry same with done | ⟨i,le,current,stuck⟩
  · exact .inl (prior.stop bound done)
  have moves : s.RIP ≠ a.RIP := by rw [p.rip,pa.rip]; decide
  have lt := Nat.lt_of_le_of_ne le (fun eq => moves (congrArg (·.RIP) (stuck eq)))
  have bytes : Payload s (gpr s 7) xs := ⟨payload,fit,off⟩
  have buf : Payload a (gpr a 7) xs := by
    rw [ka 7 (by decide)]
    exact bytes.move da (by omega)
  have vf := fa.byte (a := verifiedAddr) (.inl rfl)
  rcases w.body (restart current) pa buf (by rw [ka 6 (by decide),len]) (vf.trans verified)
      (prior.move le current.link.quiet) with
    done | ⟨j,y,q,b,ok,more,returned,prev,body,record,bodyCalls⟩
  · exact .inl (done.prepend current.link.calls)
  have prefixCalls := current.link.calls.append bodyCalls
  obtain ⟨v,exitPath,ready,ip,sp,mem,ans,bx,g12,g13,g14,g15,bp,_⟩ :=
    leave body.point limit safe quiet
  rcases w.travel returned exitPath (sameMemory mem) with done | ⟨m,later,last,_⟩
  · exact .inl ((record.stop returned.link.bound done).prepend prefixCalls)
  obtain ⟨_,_,mix,trace⟩ := body.path
  have wa := forget entry.service
  have wt := forget exitPath.service
  refine .inr ⟨m,y,q,v,ok,by omega,restart last,prev,
    ⟨⟨_,_,(mix.prepend wa).append wt,trace⟩,ready,ip.trans p.bank.top.symm,
      by rw [sp,body.sp,sa],?_,(da.join (body.delta.widen (by omega))).join (.same mem),
      (fa.then body.flags).then (flags_same mem),?_,fun _ => verified,fun ne => (ne verified).elim⟩,
    record.move later last.link.quiet,prefixCalls.append last.link.calls⟩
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
