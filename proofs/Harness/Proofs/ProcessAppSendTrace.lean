import Harness.Proofs.ProcessAppSendTraceLoop
import Harness.Proofs.ProcessAppSendWire
import Harness.Proofs.ServiceHighPostTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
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

theorem TraceContext.body (w : TraceContext r k t) (caller : Caller root ra)
    (h : TraceSession r k i t cfg z peer s)
    (p : Secure.Point s 0x170b 6 (sendBank root (pcAt ra)))
    (dist : (stackPtr s).toNat + 64 = 0x103fef980)
    (payload : Payload s (gpr s 7) xs) (len : (gpr s 6).toNat = xs.length) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y q v ok, TraceSession r k m t cfg y q v ∧
        SentBody (environment r k t) s v (sendBank root (pcAt ra)) xs ok ∧
        (ok = true → memLoad s.external verifiedAddr 8 = 1) ∧
        (memLoad s.external verifiedAddr 8 ≠ 1 → Binary.Walk s v) := by
  have src : s.RIP.toNat < 0x100004c6e := by rw [p.rip]; decide
  have clear : s.RIP ≠ pcAt 0x90 := by rw [p.rip]; decide
  rcases sendGuard p payload len with
      ⟨v,pv,sp,zero,_⟩ | ⟨v,pv,sp,one,empty,verified⟩ | ⟨u,pu,sp,input⟩
  · apply (w.path h src clear pv).bind
    intro m _ mt _ last
    have path := forget pv.walk
    exact .inr ⟨m,Nat.le_refl _,mt,.empty,z,peer,v,false,last,
      ⟨p.after (.same pv.mem) pv.ready pv.ip sp,⟨[],0,.walk path,.denied xs⟩,
        .same pv.mem,sp,flags_same pv.mem,zero⟩,fun bad => by contradiction,fun _ => path⟩
  · apply (w.path h src clear pv).bind
    intro m _ mt _ last
    have path := forget pv.walk
    subst xs
    exact .inr ⟨m,Nat.le_refl _,mt,.empty,z,peer,v,true,last,
      ⟨p.after (.same pv.mem) pv.ready pv.ip sp,⟨[],0,.walk path,.empty⟩,
        .same pv.mem,sp,flags_same pv.mem,one⟩,fun _ => verified,fun _ => path⟩
  · apply (w.path h src clear pu).bind
    intro j _ _ _ current
    have verified := input.verified
    rw [pu.mem] at verified
    apply (w.loop caller current (p.after (.same pu.mem) pu.ready pu.ip sp)
      (by rw [sp]; exact dist) input).bind
    rintro m _ mt _ ⟨y,q,v,ok,last,out⟩
    exact .inr ⟨m,Nat.le_refl _,mt,.empty,y,q,v,ok,last,out.prepend (forget pu.walk) pu.mem sp,
      fun _ => verified,fun bad => (bad verified).elim⟩

theorem traceSend (step : RegularStep) (clock : AppRead.RegularClock)
    (calls : TlsTraceOnline) : HighPost.TraceSend := by
  intro r k t i ra z peer s xs run ki it here reach key online network
    addr p payload len fit off base loc setup history
  have w : TraceContext r k t := ⟨run,key,step,clock,calls⟩
  have h : TraceSession r k i t (AppWalk.config r k) z peer s :=
    ⟨ki,it,here,reach,online,network,setup,history⟩
  obtain ⟨limit,safe,quiet⟩ := returnSites addr
  have site : ra = 0x1bbb ∨ ra = 0x1bca := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using addr
  have target : OrdinaryTarget (pcAt ra) := by rcases site with rfl | rfl <;> decide
  have origin : (stackPtr s).toNat = 0x103fef978 := by rw [base] <;> rfl
  have caller : Caller s ra :=
    ⟨.ofAddress loc (by rw [← loc,base] <;> rfl),origin,site⟩
  obtain ⟨a,pa,entry,same,da,fa,sa,dist,ka,stack⟩ := enterDetailed p
  apply (w.travel h (by rw [p.rip]; decide) (by rw [p.rip]; decide) (stack base) same).bind
  intro l _ _ _ current
  have bytes : Payload s (gpr s 7) xs := ⟨payload,fit,off⟩
  have buf : Payload a (gpr a 7) xs := by
    rw [ka 7 (by decide)]
    exact bytes.move da (by omega)
  apply (w.body caller current pa (by omega) buf (by rw [ka 6 (by decide),len])).bind
  rintro j _ _ _ ⟨y,q,b,ok,returned,body,gated,denied⟩
  obtain ⟨v,exitPath,ready,ip,sp,mem,ans,bx,g12,g13,g14,g15,bp,_,restore⟩ :=
    leaveDetailed body.point limit safe quiet
  apply (w.travel returned (by rw [body.point.rip]; decide) (by rw [body.point.rip]; decide)
    (.same (restore target)) (sameMemory mem)).bind
  intro m _ mt _ last
  obtain ⟨_,_,mix,trace⟩ := body.path
  have vf := fa.byte (a := verifiedAddr) (.inl rfl)
  have wa := forget entry.service
  have wt := forget exitPath.service
  refine .inr ⟨m,Nat.le_refl _,mt,.empty,y,q,v,ok,environment r k t,
    last.here,last.reach,last.online,last.network,
    ⟨⟨_,_,(mix.prepend wa).append wt,trace⟩,ready,ip.trans p.bank.top.symm,
      by rw [sp,body.sp,sa],?_,(da.join (body.delta.widen (by omega))).join (.same mem),
      (fa.then body.flags).then (flags_same mem),?_,fun yes => vf.symm.trans (gated yes),?_⟩,
    last.setup,last.history⟩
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
