import Harness.Proofs.ServiceSecureClockSource
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [StackModel σ] [Separate σ] {value : Clock.Reading} {ra : Word}

theorem maybeNotifyDynamic (p : Point s 0x1832 6 vs)
    (tls : MbedTlsContract env) (net : NetTransportContract env)
    (clock : ClockSource env) :
    ∃ t, Point t 0x1863 6 vs ∧ Stable env s t := by
  obtain ⟨a,pa,ha,_⟩ := verifiedTest (env := env) p
  split at pa
  · exact ⟨a,pa,ha⟩
  obtain ⟨b,call⟩ := pa.here.call pa.bank.room 0x164 0x1840 0xffffe924
    (pinned183b p.wide) rfl rfl (by decide)
  obtain ⟨_,c,pc,hc,_⟩ := clock.sample pa call (by decide)
  obtain ⟨d,pd,hd,_⟩ := nowTest (env := env) pc
  have pre := (ha.join hc).join hd
  split at pd
  · exact ⟨d,pd,pre⟩
  obtain ⟨e,pe,he,_⟩ := deadlineTest (env := env) pd
  split at pe
  · exact ⟨e,pe,pre.join he⟩
  obtain ⟨f,pf,hf,_⟩ := finishByTest (env := env) pe
  have tail := (pre.join he).join hf
  split at pf
  · exact ⟨f,pf,tail⟩
  obtain ⟨t,pt,ht⟩ := notify tls net pf
  exact ⟨t,pt,tail.join ht⟩

structure Finished (env : Environment σ) (s t : X86.State σ) : Prop where
  path : ∃ es, Mixed env s t es
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : Delta s t (stackPtr s).toNat
  scrub : memLoad s.external startedAddr 8 = 1 → Scrubbed t.external
  unchanged : memLoad s.external startedAddr 8 ≠ 1 → t.external = s.external

theorem finishDynamic (p : Point s 0x181f 9 [ra]) (limit : ra.toNat < memoryLimit σ)
    (tls : MbedTlsContract env) (net : NetTransportContract env)
    (clock : ClockSource env) : ∃ t, Finished env s t := by
  obtain ⟨a,pa,ha,ga,ma⟩ := startedTest (env := env) p
  obtain ⟨_,wa⟩ := ha.path
  split at pa
  · rename_i skip
    obtain ⟨t,last⟩ := ret (pa.here.site (pinned18cb p.wide)) pa.bank.used.1
      (by rw [pa.bank.top]; exact limit) rfl rfl
    exact ⟨t,⟨_,wa.append (walk_one last.step)⟩,last.ready,
      last.rip.trans (pa.bank.top.trans p.bank.top.symm),by rw [last.rsp,ha.sp],
      thenKept ha.kept (singleKept last.keep),.same (last.mem.trans ma),
      fun h => by simp at skip; exact False.elim (skip h),fun _ => last.mem.trans ma⟩
  rename_i start
  have one : memLoad s.external startedAddr 8 = 1 := by simpa using start
  obtain ⟨b,w,pb,wb,db,sb,lb,kb⟩ := enterFinish pa
  obtain ⟨c,pc,hc⟩ := maybeNotifyDynamic pb tls net clock
  obtain ⟨d,pd,hd,scrub,kd⟩ := cleanupBody tls net pc
  obtain ⟨t,wt,rt,ip,st,mt,bx,bp,kt⟩ := leaveFinish pd limit
  have mid := hc.toSpan.join hd
  obtain ⟨_,wmid⟩ := mid.path
  have change := db.join (mid.delta.widen lb)
  rw [ha.sp] at change
  refine ⟨t,⟨_,(wa.append wb).join (wmid.append wt)⟩,rt,ip.trans p.bank.top.symm,
    by rw [st,mid.sp,sb,ha.sp],?_,(ha.delta.join change).join (.same mt),
    fun _ => mt.symm ▸ scrub,fun ne => False.elim (ne one)⟩
  intro j hj
  by_cases b3 : j = 3
  · subst j; rw [bx,ga]
  by_cases b5 : j = 5
  · subst j; rw [bp,ga]
  have free : ∀ r ∈ preserved, r ≠ 3 → r ≠ 5 → r ∉ ([3,4,5] : List Reg) := by decide
  rw [kt j (free j hj b3 b5),kd j hj b3,hc.kept j hj,kb j hj b5,ga]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
