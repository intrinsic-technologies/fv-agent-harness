import Harness.Proofs.HighHttpFirstLine
import Harness.Proofs.HighHttpHeaderInit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {n k i j : Nat} {h : Fields} {xs ys : Bytes} {env : Origin}
    {bs : List Bytes} {f g : HeaderParser} {m : Mode}

def HeaderExitCert (env : Origin) (s : Slot.CPU) (f : HeaderParser) :=
  ∃ t bs, (Resolution env s t bs [] ∧ ∀ more, f (bs ++ more) = none) ∨
    ∃ h ys k, Fragment env s t 0x2079 bs ∧ BlankLine t h ys k ∧ [] ∉ bs ∧
      ∀ more, f (bs ++ more) = blankAnswer h ys k more

theorem HeaderExitCert.before (r : HeaderExitCert (env.more bs) t g)
    (p : Fragment env s t i bs) (clean : [] ∉ bs)
    (model : ∀ more, f (bs ++ more) = g more) : HeaderExitCert env s f := by
  obtain ⟨u,ds,result⟩ := r
  refine ⟨u,bs ++ ds,?_⟩
  rcases result with ⟨fail,eq⟩|⟨h,ys,k,q,b,ok,eq⟩
  · exact .inl ⟨fail.prepend p,fun more => by rw [List.append_assoc,model,eq]⟩
  exact .inr ⟨h,ys,k,p.then q,b,fun e => (List.mem_append.mp e).elim clean ok,
    fun more => by rw [List.append_assoc,model,eq]⟩

theorem headerLimitCert (r : Fragment env s t 0x2074 bs) :
    ∃ u, Resolution env s u bs [] := by
  have p := r.here.point.here
  obtain ⟨u,pu,gu,_⟩ := (ProtectedPath.start p).plain (op := op2074 p.wide) 0x2161
    (pinned2074 p.wide) p.ip rfl rfl
  exact (r.later pu (congrFun gu 4) (congrFun gu 5)).reject

theorem headersMachineCert (nonblank : FieldWalk) (fuel : Nat) (q : FrameAt s 0x1c5c) (a : HeaderTop s n h)
    (index : n + (fuel+1) = 128) (ahead : ReadAhead s xs) (counter : metaCount s = k)
    (bound : k ≤ 65536) (reader : Ready env s) :
    HeaderExitCert env s (fun more => headers (fuel+1) h ⟨xs,more,k⟩) := by
  induction fuel generalizing s h n xs k env
  case' succ fuel ih => skip
  all_goals
    have p := q.point.here
    obtain ⟨b,push⟩ := p.call q.point.bank.room 0x21ee 0x1c61 0x58d
      (pinned1c5c p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep p (op1c5c p.wide) ⟨p.ip,q.point.bank.room⟩
      (pinned1c5c p.wide) (by decide) (by rw [push.rip]; decide) push.step
    obtain ⟨c,ans,ys,count,bs,r⟩ := readLine q push cert ahead counter bound reader
    obtain ⟨d,pd,gd⟩ := fieldLineResultCert r.step.here.point.here r.result
    have read := r.model
    cases ans with
    | none =>
      have bad : ProtectedPath c d 0x2161 := pd
      obtain ⟨u,fail⟩ := (r.step.later bad (congrFun gd 4) (congrFun gd 5)).reject
      exact ⟨u,bs,.inl ⟨fail,fun more => by dsimp only; rw [headers,read]; rfl⟩⟩
    | some line =>
      have good : ProtectedPath c d 0x1c69 := pd
      have data := (r.data line rfl).same good.mem
      obtain ⟨e,pe,ge⟩ := headerBlankCert good.toAt data
      have step := good.join pe
      have regs := ge.trans gd
      have prev := r.step.later step (congrFun regs 4) (congrFun regs 5)
      have frame := a.move q r.delta.change (Nat.le_refl _) r.kept
      have current := frame.move r.step.here
        (Binary.Change.still (hi := 0) (lo := 0) step.mem) (Nat.zero_le _)
        (fun j _ => congrFun regs j)
      have fieldData := data.same pe.mem
      by_cases empty : line = []
      · rw [ite_eq_left empty] at prev
        refine ⟨e,bs,.inr ⟨h,ys,count,prev,
          ⟨current.slots,current.valid,fieldData.ahead,fieldData.count,fieldData.limit⟩,r.clean rfl,?_⟩⟩
        intro more
        dsimp only
        rw [headers,read,empty]
        rfl
      rw [ite_eq_right empty] at prev
      obtain ⟨u,result⟩ := nonblank (env := env.more bs) prev.here current fieldData
      rcases result with ⟨fail,bad⟩|⟨next,run,pending,ok,rest,ct⟩
      · have rej := fail.prepend prev
        rw [List.append_nil] at rej
        exact ⟨u,bs,.inl ⟨rej,fun more => by dsimp only; rw [headerContinue read empty,bad]; rfl⟩⟩
      obtain ⟨t,pt,top⟩ := advanceHeaderCert run.here pending (by omega)
      have iter := (prev.after run).after pt.step
      first
      | rw [ite_eq_left (show n+1 = 128 by omega)] at iter
        obtain ⟨z,fail⟩ := headerLimitCert iter
        exact ⟨z,bs,.inl ⟨fail,fun more => by dsimp only; rw [headerContinue read empty,ok]; rfl⟩⟩
      | skip
        rw [ite_eq_right (show n+1 ≠ 128 by omega)] at iter
        have tail := ih iter.here top (by omega) (pt.ahead rest) (pt.count.trans ct) fieldData.limit
          (reader.move iter (r.clean rfl))
        exact tail.before iter (r.clean rfl) (fun more => by rw [headerContinue read empty,ok]; rfl)

theorem acceptedHeadersCert (nonblank : FieldWalk) (status : StatusAcceptedCert env s t xs k bs) (reader : Ready env s) :
    HeaderExitCert env s (fun blocks => readHead ⟨[],blocks,0⟩) := by
  obtain ⟨u,init,slots⟩ := initHeadersCert status.step.here status.output
  have step := status.step.after init.step
  have exit := headersMachineCert nonblank 127 init.here slots rfl (init.ahead status.ahead)
    (init.count.trans status.count) status.bound (reader.move step status.clean)
  exact exit.before step status.clean status.model

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
