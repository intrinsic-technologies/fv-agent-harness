import Harness.Proofs.ProcessTransportPollTailFinish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s a b root : X86.State σ} {cfg : FilterConfig} {z z₀ z' : Socket}
    {n : Nat} {vs ws : List Word}

theorem Point.afterPush (q : Point root s cfg z₀ z 0xb72 n vs)
    (call : Pushed s a 0xceb (pcAt 0xb77))
    (depth : (stackPtr a).toNat + 8 = (stackPtr s).toNat)
    (low : floor ≤ (stackPtr s).toNat-8)
    (delta : Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat)
    (res : Push.Online a b 0xb77 ws cfg z z') :
    Point root b cfg z₀ z' 0xb77 n vs := by
  have reserve := q.here.depth
  have first : Writes s a (stackPtr s).toNat 208 := .stack delta low (Nat.le_refl _) (by omega)
  have both := first.join (res.writes.poll.grow (by omega) (by omega))
  have pos : At b 0xb77 := ⟨res.frame.mapped,res.frame.ready,res.frame.wide,res.frame.rip⟩
  have sp : stackPtr b = stackPtr s := by
    rw [res.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  have saved := thenKept (singleKept call.keep) res.saved
  obtain ⟨p,peer⟩ := res.peer
  exact ⟨⟨res.access,res.route,res.reach,res.socket,.inr res.online,peer.size,
      fun _ => ⟨p,peer⟩⟩,
    q.here.afterCall pos sp saved both.change,
    q.writes.join (both.grow (by omega) (by omega)),q.same.trans res.same,fun _ => res.online,
    fun dead => res.dead (Dead.keep (q.dead dead) delta (.inl (Nat.le_trans (by decide) low)))⟩

theorem Point.pushStatus (q : Point root s cfg z₀ z 0xb77 n vs)
    (failed : (dword s 0).msb = true → Dead s) :
    ∃ t, CertWalk s t ∧ (Point root t cfg z₀ z 0xb7b n vs ∨ Failed root t cfg z₀ z n vs) := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start q.pos).plain (op := opb77 q.pos.wide) 0xb79
    (pinnedb77 q.pos.wide) q.pos.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opb79 pa.wide) 0xb1b 0xb7b 8
    (pinnedb79 pa.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self] at pt
  have qt := q.readOnly pt (congrFun (gt.trans ga) 4) (congrFun (gt.trans ga) 5)
  refine ⟨t,pt.walk,?_⟩
  split at qt
  · rename_i neg
    exact .inr ⟨qt.here,qt.writes,qt.same,qt.access,qt.route,qt.reach,qt.phase,qt.online,
      fun live => ⟨qt.socket,qt.peer live⟩,by unfold Dead; rw [pt.mem]; exact failed neg⟩
  · exact .inl qt
end

namespace Tail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Context.retry (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb72 (d+26) (pcAt j :: vs)) (live : z.phase = .online) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨a,call⟩ := q.pos.call f.bank.room 0xceb 0xb77 0x174
    (pinnedb72 f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opb72 f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb72 f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨fr,drop,delta⟩ := Clock.pushedFrame (n := d+25) f call
  have depth : (stackPtr a).toNat + 8 = (stackPtr s).toNat := drop.rsp
  have room := fr.bank.free.low
  have low : floor ≤ (stackPtr s).toNat - 8 := by omega
  have snap := q.toSnapshot.stack delta low
  obtain ⟨p,params⟩ := snap.peer live
  refine c.follow h (.one cert) ?_
  intro m ha
  rcases ha.pushOnline (d := d) c.horizon c.run c.view c.dispatch c.ret fr
      snap.access snap.route snap.socket params live (by decide) (by decide) with done |
      ⟨e,b,w,lt,hb,res,quiet⟩
  · exact .inl done
  have qb := q.afterPush call depth low delta res
  obtain ⟨u,path,branch⟩ := qb.pushStatus res.failed
  refine Result.before (Nat.le_of_lt lt) quiet (c.follow hb path ?_)
  intro i hu
  rcases branch with good | bad
  · exact c.leave hu good
  · exact c.error hu bad

end Tail
end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
