import Harness.Proofs.ProcessWorkRunOpening

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run (Parent Opened)
open JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees.ProcessView hiding Frame Word image
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {s t u w : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n i j : Nat} {first fork shut : ResultIO.Event} {row : ResultIO.Row} {live : Live} {stop : Prop}

inductive AfterPipe (r : KernelRun) (k n : Nat) (a : Tools.Action) (s : CPU)
    (live : Live) (first : ResultIO.Event) (l : Nat) (t : CPU) : Prop
  | failed {row : ResultIO.Row} {fork shut close : ResultIO.Event} :
      live [first,fork,shut,close] l t → Parent a s t 0x1ff4 →
      Capture.Window r k n row first fork shut [] close → fork.code r < 0 →
      (gpr t 14).toInt = fork.code r → AfterPipe r k n a s live first l t
  | pumping {row : ResultIO.Row} {fork shut : ResultIO.Event} :
      live [first,fork,shut] l t → Parent a s t 0x1c78 →
      Opened r k row first fork shut → (gpr t 14).toInt = fork.code r →
      memLoad t.external (gpr t 5 + (-48#64)) 32 = 2 → AfterPipe r k n a s live first l t

theorem AfterPipe.started (h : AfterPipe r k n a s live first j t) :
    ProcessResults.Run.Started r k n a s live j t := by
  cases h with
  | failed here parent win bad code => exact .fork here parent win bad code
  | pumping here parent opened code fd => exact .parent here parent opened code fd

theorem afterShut (session : Opening r k n i f a s live stop) (entry : Entry s f a)
    (now : live [first,fork,shut] j t) (parent : Parent a s t 0x1c6f)
    (ds : Descriptors t) (pid : (gpr t 14).toInt = fork.code r)
    (call : Capture.PipeCall r first) (free : Capture.FreePair r first.issue)
    (created : ResultIO.Created r first row) (file : ResultIO.FileCall r k fork (.fork 0))
    (ne : fork.code r ≠ 0) (nr : shut.nr r = 5) (fd : shut.fd r = 3) :
    stop ∨ ∃ l u, j ≤ l ∧ AfterPipe r k n a s live first l u := by
  by_cases bad : fork.code r < 0
  · obtain ⟨x,go,ready,desc,req,num,arg,id⟩ := toClose entry parent ds (by rw [pid]; exact bad)
    rcases session.route now go with done | ⟨m,le,atClose⟩
    · exact .inl done
    have pair : PairAtFork r first fork := ⟨⟨call,free,⟨row,created⟩⟩,file.1.1⟩
    rcases session.resume atClose req (.close num arg pair nr fd) with
      done | ⟨close,u,lo,_,reply,endVisit,_⟩
    · exact .inl done
    obtain ⟨last,_,same⟩ := advance entry ready desc reply (.inl num)
    obtain ⟨closeNr,closeFd⟩ := closeEvent (fd := 2) reply num (by rw [arg]; rfl)
    have visits : Capture.Visits r k n [first,fork,shut,close] := by
      refine ⟨i,f,close.resume,[],session.bound endVisit,?_⟩
      exact (session.past endVisit).calls
    have win : Capture.Window r k n row first fork shut [] close :=
      ⟨visits,call,free,created,file,nr,fd,by intro e h; simp at h,closeNr,closeFd⟩
    have bound := reply.next.order
    exact .inr ⟨_,u,by omega,.failed endVisit last win bad (by rw [same,id,pid])⟩
  · obtain ⟨u,go,p,desc,id⟩ := toPump entry parent ds (by omega)
    rcases session.route now go with done | ⟨l,le,atPump⟩
    · exact .inl done
    have opened : Opened r k row first fork shut := ⟨call,free,created,file,nr,fd,by omega⟩
    exact .inr ⟨l,u,le,.pumping atPump p opened (by rw [id,pid]) desc.reader⟩

theorem afterFork (session : Opening r k n i f a s live stop) (entry : Entry s f a)
    (files : Files.History large r.state k (k+n)) (pair : Paired r first)
    (ready : Parent a s t 0x1c56) (desc : Descriptors t) (num : gpr t 0 = 22)
    (reply : Resume r k n fork t u 0x1c56) (forked : live [first,fork] fork.resume u) :
    stop ∨ ∃ (shut : ResultIO.Event) (w : CPU), fork.resume ≤ shut.resume ∧
      live [first,fork,shut] shut.resume w ∧ Parent a s w 0x1c6f ∧ Descriptors w ∧
      (gpr w 14).toInt = fork.code r ∧ ResultIO.FileCall r k fork (.fork 0) ∧
      fork.code r ≠ 0 ∧ shut.nr r = 5 ∧ shut.fd r = 3 := by
  obtain ⟨file,ne,nonzero⟩ := forkFile files reply num
  obtain ⟨p,d,_⟩ := advance entry ready desc reply (.inr num)
  obtain ⟨z,go,start,ds',closeReq,five,three,id⟩ := toShut entry p d ne
  rcases session.route forked go with done | ⟨m,later,atShut⟩
  · exact .inl done
  rcases session.resume atShut closeReq (.shut five three ⟨pair,file.1.1⟩) with
    done | ⟨shut,w,above,_,resp,held,_⟩
  · exact .inl done
  obtain ⟨last,ds,keep⟩ := advance entry start ds' resp (.inl five)
  obtain ⟨nr,fd⟩ := closeEvent (fd := 3) resp five (by rw [three]; rfl)
  have pid : (gpr w 14).toInt = fork.code r := by rw [keep,id,reply.result]
  have := resp.next.order
  exact .inr ⟨shut,w,by omega,held,last,ds,pid,file,nonzero,nr,fd⟩

theorem afterPipe (session : Opening r k n i f a s live stop) (entry : Entry s f a)
    (files : Files.History large r.state k (k+n)) (now : live [first] j t)
    (parent : Parent a s t 0x1c48) (ds : Descriptors t)
    (code : (gpr t 0).toInt = first.code r)
    (call : Capture.PipeCall r first) (free : Capture.FreePair r first.issue)
    (created : ResultIO.Created r first row) :
    stop ∨ ∃ l u, j ≤ l ∧ AfterPipe r k n a s live first l u := by
  obtain ⟨x,path,ready,desc,req,num⟩ := toFork entry parent ds (by rw [code]; exact call.2.2)
  rcases session.route now path with done | ⟨b,le,atFork⟩
  · exact .inl done
  have paired : Paired r first := ⟨call,free,⟨row,created⟩⟩
  rcases session.resume atFork req (.fork ready desc num paired) with
    done | ⟨fork,y,lo,_,reply,forked,_⟩
  · exact .inl done
  rcases afterFork session entry files paired ready desc num reply forked with
    done | ⟨shut,w,later,held,last,pair,pid,file,nonzero,nr,fd⟩
  · exact .inl done
  rcases afterShut session entry held last pair pid call free created file nonzero nr fd with
    done | ⟨l,u,bound,result⟩
  · exact .inl done
  have := reply.next.order
  exact .inr ⟨l,u,by omega,result⟩

theorem partialStart (session : Opening r k n i f a s live stop)
    (files : Files.History large r.state k (k+n)) (allocate : Capture.Allocate r k n)
    (tool : a.tool = .run) (now : live [] j s) (entry : Entry s f a) :
    stop ∨ ∃ l u, j ≤ l ∧ ProcessResults.Run.Started r k n a s live l u := by
  obtain ⟨x,path,h⟩ := pipe entry tool
  rcases session.route now path with done | ⟨m,lo,ready⟩
  · exact .inl done
  rcases session.resume ready h.req (.pipe h) with done | ⟨first,y,le,_,reply,resumed,pair⟩
  · exact .inl done
  obtain ⟨nr,_,flags⟩ := h.arguments reply
  obtain ⟨z,go,parent,mem,code,zero⟩ := h.leave entry reply
  rcases session.route resumed go with done | ⟨b,later,returned⟩
  · exact .inl done
  have order := reply.next.order
  by_cases bad : first.code r < 0
  · exact .inr ⟨b,z,by omega,.pipe returned parent nr flags bad code zero⟩
  have call : Capture.PipeCall r first := ⟨nr,flags,by omega⟩
  have free := pair nr call.2.2
  obtain ⟨row,created⟩ := allocate first ⟨reply.lo,reply.call,reply.next,reply.hi⟩ call free
  have ds := h.descriptors entry reply created parent mem
  rcases afterPipe session entry files returned parent ds code call free created with
    done | ⟨l,u,hi,result⟩
  · exact .inl done
  exact .inr ⟨l,u,by omega,result.started⟩

theorem start (files : Files.History large r.state k (k+n)) (allocate : Capture.Allocate r k n)
    (free : ProcessWorkspace.AllocationVacancy r k n) : ProcessResults.Run.Start r k n := by
  intro i f a live j s session tool now entry
  exact (partialStart (.ofSession session free) files allocate tool now entry).resolve_left id

end Harness.Proofs.ProcessWorkRun
