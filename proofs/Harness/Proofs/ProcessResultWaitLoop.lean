import Harness.Proofs.ProcessResultWaitFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open WaitReplay

variable {r : KernelRun} {k n i j : Nat} {s t : CPU} {a : Tools.Action} {f : Frame}
  {live : Live} {stop : Prop} {es : List ResultIO.Event} {child : Int} {out : Bytes}

private theorem attempts (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (positive : 0 < child) (now : live es j t)
    (start : Prepared a s t 0x1d20 child out) (fuel : Nat) (bound : k+n-j ≤ fuel) :
    stop ∨ ∃ (retries : List ResultIO.Event) (w : ResultIO.Event) (u : CPU),
      j ≤ w.resume ∧ live (es ++ retries ++ [w]) w.resume u ∧ Prepared a s u 0x1d2f child out ∧
      (∀ e ∈ retries, ResultIO.Wait r child.toNat e ∧ e.code r = -11 ∧ e.buf r ≠ 0) ∧
      ResultIO.Wait r child.toNat w ∧ w.code r ≠ -11 ∧ w.buf r ≠ 0 ∧
      (gpr u 0).toInt = w.code r ∧ w.buf r = (gpr u 5 + (-128#64)).toNat := by
  induction fuel using Nat.strongRecOn generalizing es j t with
  | ind fuel ih =>
    obtain ⟨q,path,call⟩ := issue entry start
    rcases session.route now (pumpRoute path.route) with cut | ⟨l,jl,here⟩
    · exact .inl cut
    rcases session.resume here (call.request entry) call.call (waitPrefix call.nr) with
        cut | ⟨e,v,le,_,res,back⟩
    · exact .inl cut
    obtain ⟨receipt,nonzero,buf⟩ := call.receipt entry positive res
    have later := call.returned entry res
    have progress : j < e.resume := Nat.lt_of_le_of_lt (Nat.le_trans jl le) res.next.order
    by_cases again : e.code r = -11
    · obtain ⟨z,cursor,ready⟩ := retry later (res.result.trans again)
      rcases session.route back (pumpRoute cursor.route) with cut | ⟨m,em,more⟩
      · exact .inl cut
      have smaller : k+n-m < fuel := by have := session.bound more; omega
      rcases ih _ smaller more ready (Nat.le_refl _) with cut |
          ⟨retries,w,u,mw,done,p,history,last,different,ptr,result,addr⟩
      · exact .inl cut
      refine .inr ⟨e :: retries,w,u,Nat.le_trans (Nat.le_of_lt progress) (Nat.le_trans em mw),
        ?_,p,?_,last,different,ptr,result,addr⟩
      · rw [List.append_assoc es [e] retries] at done
        exact done
      · intro x hit
        rcases List.mem_cons.mp hit with rfl | tail
        · exact ⟨receipt,again,nonzero⟩
        · exact history x tail
    · exact .inr ⟨[],e,v,Nat.le_of_lt progress,by rw [List.append_nil]; exact back,
        later,by simp,receipt,again,nonzero,res.result,buf⟩

theorem partialWait : PartialWait r k n := by
  intro i f a live stop es j s t child out session entry now p positive pid bound count bytes
  obtain ⟨u,path,start⟩ := beginWait entry (child := child) (out := out) ⟨p,pid,count,bound,bytes⟩
  rcases session.route now path with cut | ⟨l,jl,here⟩
  · exact .inl cut
  rcases attempts session entry positive here start _ (Nat.le_refl _) with cut |
      ⟨retries,w,v,lw,done,last,history,wait,different,ptr,result,addr⟩
  · exact .inl cut
  exact .inr ⟨retries,w,v,Nat.le_trans jl lw,done,last.parent,history,wait,different,ptr,result,
    last.pid,addr,last.count,last.bytes⟩

theorem waitLoop_of_partial (wait : PartialWait r k n) : WaitLoop r k n := by
  intro pump i f a live j s t row first fork shut session tool entry now p opened pid fd
  obtain ⟨reads,close,all,eof,u,jc,back,parent,window,drain,child,count,bytes⟩ :=
    pump session tool entry now p opened pid fd
  obtain ⟨retries,w,v,cw,done,last,history,receipt,different,_,result,kept,ptr,len,out⟩ :=
    (wait (out := all.take ResultIO.captureLimit) (.ofSession session) entry back parent
      opened.positive child (List.length_take_le _ _) count bytes).resolve_left id
  refine ⟨reads,close,all,eof,retries,w,v,Nat.le_trans jc cw,done,last,window,drain,?_,receipt,
    different,result,kept,ptr,len,out⟩
  intro e hit
  exact ⟨(history e hit).1,(history e hit).2.1⟩

theorem waitLoop : WaitLoop r k n := waitLoop_of_partial partialWait

end JobChannel.HTTPS.Agent.ProcessResults.Run
