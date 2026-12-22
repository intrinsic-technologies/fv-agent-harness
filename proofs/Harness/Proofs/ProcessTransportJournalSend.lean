import Harness.Proofs.ProcessTransportJournalSendSpec
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorJournalNetwork

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {start : Nat}

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

theorem JournalLinked.sendCheck (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (q : TxFrame root s 0x6d6 d vs f) (v : TxProgress root s cfg) :
    JournalCut r start t ∨ ∃ m u, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ TxProgress root u cfg ∧
      (TxFrame root u 0x6e4 d vs f ∨ (n < m ∧ TxFrame root u 0x751 d vs f)) := by
  rcases q.check (physicalEnv r k t) with ⟨u,path,mem,qu⟩ | ⟨x,y,a,path,req,back⟩
  · rcases h.walkQuiet p run path (by rw [qu.frame.rip]; decide) with done | ⟨m,le,last,quiet⟩
    · exact .inl done
    exact .inr ⟨m,u,le,last,quiet,v.scratch q (.still mem),.inl qu⟩
  rcases h.walkQuiet p run (path.join req.cert) (by rw [req.request.pos.ip]; decide) with done | ⟨i,le,atCall,before⟩
  · exact .inl done
  rcases atCall.clockQuiet p view dispatch req with done | ⟨l,b,value,lt,atReply,edge,reply,gap⟩
  · exact .inl done
  obtain ⟨u,walk,qu,change⟩ := back b value edge reply
  rcases atReply.walkQuiet p run walk (by rw [qu.frame.rip]; split <;> decide) with done | ⟨m,more,last,after⟩
  · exact .inl done
  refine .inr ⟨m,u,by omega,last,(before.join gap).join after,v.scratch q change,?_⟩
  cases test : txAllowed s value <;> rw [test] at qu
  · exact .inr ⟨by omega,qu⟩
  · exact .inl qu

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action}

theorem JournalLinked.sendAttempt (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (seg : Segment cfg z act f)
    (q : TxFrame root s 0x6e4 d vs f) (v : TxProgress root s cfg) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ NoSend r (k+n) (k+m) ∧ TxProgress root u cfg ∧
      ((JournalLinked start r k m t cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z act) u ∧
        TxFrame root u 0x722 d vs f) ∨
       (JournalLinked start r k m t cfg z u ∧
        (TxFrame root u 0x709 d vs f ∨ TxFrame root u 0x6d6 d vs f))) := by
  obtain ⟨a,issue,atCall,num,addr,len,data⟩ := q.issued
  rcases h.walkQuiet p run issue.path (by rw [atCall.ip]; decide) with done | ⟨i,le,next,prior⟩
  · exact .inl done
  rcases next.transmitQuiet p view dispatch atCall num addr len data seg with done |
      ⟨l,b,lt,edge,ready,ip,sp,kept,mem,res,gap⟩
  · exact .inl done
  obtain ⟨u,walk,qu,_,change,_⟩ := q.attempt issue edge ready ip sp kept mem
  have progress := v.scratch q change
  unfold txTarget at qu
  have dest : JournalTarget u.RIP := by
    rw [qu.frame.rip]
    split
    · decide
    · split <;> decide
  rcases res with ⟨failed,atReply⟩ | ⟨sent,atReply⟩
  · rcases atReply.walkQuiet p run walk dest with done | ⟨m,more,last,after⟩
    · exact .inl done
    refine .inr ⟨m,u,by omega,(prior.join gap).join after,progress,.inr ⟨last,?_⟩⟩
    rw [ite_eq_right failed] at qu
    by_cases again : (dword s 3).toNat < 1000000 ∧ gpr b 0 = -11
    · rw [ite_eq_left again] at qu
      exact .inr qu
    · rw [ite_eq_right again] at qu
      exact .inl qu
  · rcases atReply.walkQuiet p run walk dest with done | ⟨m,more,last,after⟩
    · exact .inl done
    rw [ite_eq_left sent] at qu
    exact .inr ⟨m,u,by omega,(prior.join gap).join after,progress,.inl ⟨last,qu⟩⟩

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action} {i j : Nat}

private theorem finishJournalSend {ok : Bool} (h : JournalLinked start r k i t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (lt : n < i) (prior : NoSend r (k+n) (k+i))
    (target : JournalTarget (pcAt j))
    (result : ∃ u, CertWalk s u ∧ SendResult root u j vs cfg ok) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      SendResult root u j vs cfg ok := by
  obtain ⟨u,path,out⟩ := result
  rcases h.walkQuiet p run path (by rw [out.frame.rip]; exact target) with done | ⟨m,le,last,quiet⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,prior.join quiet,out⟩

theorem JournalLinked.sendLoop (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (seg : Segment cfg z act f)
    (q : TxFrame root s 0x6d6 d (pcAt j :: vs) f) (v : TxProgress root s cfg)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (target : JournalTarget (pcAt j)) :
    JournalCut r start t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ JournalLinked start r k m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      NoSend r (k+n) (k+m) ∧ SendResult root u j vs cfg ok := by
  suffices go : ∀ fuel l : Nat, n ≤ l → t ≤ k+l+fuel → ∀ x : Slot.CPU,
      JournalLinked start r k l t cfg z x → NoSend r (k+n) (k+l) →
      TxFrame root x 0x6d6 d (pcAt j :: vs) f → TxProgress root x cfg →
      JournalCut r start t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ JournalLinked start r k m t cfg
        (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
        NoSend r (k+n) (k+m) ∧ SendResult root u j vs cfg ok from
    go t n (Nat.le_refl n) (by omega) s h .empty q v
  intro fuel
  induction fuel with
  | zero =>
    intro l _ bound x link _ _ _
    exact .inl (link.finishCut (by have := link.bound; omega))
  | succ fuel ih =>
    intro l le bound x link prior frame progress
    rcases link.sendCheck p run view dispatch frame progress with done |
        ⟨a,y,la,atTest,quiet,va,checked⟩
    · exact .inl done
    rcases checked with call | ⟨lt,timeout⟩
    · rcases atTest.sendAttempt p run view dispatch seg call va with done |
          ⟨b,w,ab,gap,vb,next⟩
      · exact .inl done
      have prefixQuiet := (prior.join quiet).join gap
      have lt : n < b := by omega
      rcases next with ⟨sent,success⟩ | ⟨miss,errorOrRetry⟩
      · rcases finishJournalSend sent p run lt prefixQuiet target (vb.success success limit safe) with done |
            ⟨m,u,ord,last,qs,answer⟩
        · exact .inl done
        exact .inr ⟨m,u,true,ord,last,qs,answer⟩
      · rcases errorOrRetry with failed | retry
        · rcases finishJournalSend miss p run lt prefixQuiet target (vb.failure failed (.inl rfl) limit safe)
            with done | ⟨m,u,ord,last,qs,answer⟩
          · exact .inl done
          exact .inr ⟨m,u,false,ord,last,qs,answer⟩
        exact ih b (by omega) (by omega) w miss prefixQuiet retry vb
    · rcases finishJournalSend atTest p run (show n < a by omega) (prior.join quiet) target
          (va.failure timeout (.inr rfl) limit safe) with done | ⟨m,u,ord,last,qs,answer⟩
      · exact .inl done
      exact .inr ⟨m,u,false,ord,last,qs,answer⟩

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {f : ByteArray}

variable {act : _root_.Harness.Proofs.Headline.Transport.Action} {i j : Nat}

theorem JournalLinked.sendSegment {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes}
    (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (frame : Launch.Machine.Frame s 0x3f4 (d+19) (pcAt j :: vs))
    (access : GlobalAccess s) (route : SendRoute s cfg) (fields : StampAt s stamp)
    (args : SendArgs s stamp bs) (seg : Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp bs))
    (limit : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (target : JournalTarget (pcAt j) := by decide) :
    JournalCut r start t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ JournalLinked start r k m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      NoSend r (k+n) (k+m) ∧ SendResult s u j vs cfg ok := by
  obtain ⟨a,ready,path,built⟩ := TxProgress.start frame access route fields args
  rcases h.walkQuiet p run path (by rw [ready.frame.rip]; decide) with done | ⟨l,le,atLoop,quiet⟩
  · exact .inl done
  rcases atLoop.sendLoop p run view dispatch seg ready built limit safe target with done |
      ⟨m,u,ok,lt,last,after,res⟩
  · exact .inl done
  exact .inr ⟨m,u,ok,by omega,last,quiet.join after,res⟩

end

theorem journalSendSegment : JournalSendSegment := by
  intro start r k n t d j s vs cfg z act stamp bs h p run view dispatch frame access route fields
    args seg limit safe target
  exact h.sendSegment (d := d) p run view dispatch frame access route fields args seg
    limit safe target

end JobChannel.HTTPS.Agent.ServiceElf.Transport
