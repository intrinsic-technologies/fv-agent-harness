import Harness.Proofs.ProcessTransportJournalSend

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
  {cfg : FilterConfig} {z : Socket} {j : Nat}

private theorem Push.Head.journalTarget {old : Socket}
    {params : Peer} (h : Push.Head root s cfg old z params d vs) :
    JournalTarget s.RIP := by
  rcases h.branch with exit | ⟨next,_⟩
  · rw [exit.frame.rip]
    decide
  · rw [next.frame.rip]
    decide

theorem JournalLinked.pushIdle (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t)
    (frame : Launch.Machine.Frame s 0xceb (d+5) (pcAt j :: vs))
    (rd : DataReadable s netState 4)
    (skip : memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (target : JournalTarget (pcAt j) := by decide) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      Launch.Machine.Frame u j 0 vs ∧ Kept s u ∧ stackPtr u = stackPtr s + 8 ∧
      gpr u 0 = 0 ∧ Binary.Change s u ((stackPtr s).toNat-40) (stackPtr s).toNat := by
  obtain ⟨u,fr,path,saved,sp,zero,delta⟩ := certPushIdle frame rd skip limit safe
  have dest : JournalTarget u.RIP := by rw [fr.rip]; exact target
  cases path with
  | nil =>
    have impossible := congrArg BitVec.toNat sp
    rw [BitVec.toNat_add,show (8 : CoreTransfer.Word).toNat = 8 by rfl] at impossible
    have := (stackPtr s).isLt
    omega
  | cons edge tail =>
    rcases h.stepQuiet p run edge (tail.source dest) with done | ⟨i,lt,first,before⟩
    · exact .inl done
    rcases first.walkQuiet p run tail dest with done | ⟨m,le,last,after⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,before.join after,fr,saved,sp,zero,delta⟩

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {old z : Socket} {params : Peer}

local notation "advance" => _root_.Harness.Proofs.Headline.Transport.push

theorem JournalLinked.pushTimer (h : JournalLinked start r k n t cfg (advance cfg z params) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (q : Push.Published root s cfg old z params 0xd79 d vs) :
    JournalCut r start t ∨ ∃ m u, n ≤ m ∧ JournalLinked start r k m t cfg (advance cfg z params) u ∧
      NoSend r (k+n) (k+m) ∧ Push.Head root u cfg old (advance cfg z params) params d vs := by
  rcases q.timer (physicalEnv r k t) with ⟨a,path,qa,regs⟩ | ⟨x,y,a,path,req,back⟩
  · obtain ⟨u,tail,result⟩ := qa.next regs
    rcases h.walkQuiet p run (path.join tail) result.journalTarget with done | ⟨m,le,last,quiet⟩
    · exact .inl done
    exact .inr ⟨m,u,le,last,quiet,result⟩
  rcases h.walkQuiet p run (path.join req.cert) (by rw [req.request.pos.ip]; decide) with done | ⟨i,le,atCall,before⟩
  · exact .inl done
  rcases atCall.clockQuiet p view dispatch req with done | ⟨l,b,value,lt,atReply,edge,reply,gap⟩
  · exact .inl done
  obtain ⟨w,walk,qw,regs⟩ := back b value edge reply
  obtain ⟨u,tail,result⟩ := qw.next regs
  rcases atReply.walkQuiet p run (walk.join tail) result.journalTarget with done | ⟨m,more,last,after⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,(before.join gap).join after,result⟩

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {old z : Socket} {params : Peer}

local notation "advance" => _root_.Harness.Proofs.Headline.Transport.push

variable {j : Nat}

theorem JournalLinked.pushSend (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t)
    (q : Push.Sending root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (target : JournalTarget (pcAt j)) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ NoSend r (k+n) (k+m) ∧
      ((JournalLinked start r k m t cfg z u ∧ Push.Online root u j vs cfg old z) ∨
       (JournalLinked start r k m t cfg (advance cfg z params) u ∧
        Push.Head root u cfg old (advance cfg z params) params d (pcAt j :: vs))) := by
  obtain ⟨a,call,access,route,_,_,args,fields,seg⟩ :=
    pushCall q.frame q.ctx.access q.ctx.route q.ctx.socket q.ctx.peer h.reach q.ctx.online
      q.regs q.positive
  rcases h.stepQuiet p run call.cert (by rw [call.frame.rip]; decide) with done | ⟨i,lt,atCall,before⟩
  · exact .inl done
  rcases atCall.sendSegment (d := d) p run view dispatch call.frame access route
      fields args seg with done | ⟨l,b,ok,more,atReply,gap,ans⟩
  · exact .inl done
  cases ok with
  | false =>
    obtain ⟨u,path,result⟩ := q.failure call h.reach ans limit safe
    rcases atReply.walkQuiet p run path (by rw [result.frame.rip]; exact target) with done | ⟨m,le,last,after⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,(before.join gap).join after,.inl ⟨last,result⟩⟩
  | true =>
    obtain ⟨w,path,qw⟩ := q.success call h.reach ans
    rcases atReply.walkQuiet p run path (by rw [qw.frame.frame.rip]; decide) with done | ⟨e,le,atTimer,after⟩
    · exact .inl done
    change JournalLinked start r k e t cfg (advance cfg z params) w at atTimer
    rcases atTimer.pushTimer p run view dispatch qw with done | ⟨m,u,em,last,quiet,result⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,((before.join gap).join after).join quiet,.inr ⟨last,result⟩⟩

end

section
variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {old z : Socket} {params : Peer}

variable {j : Nat}

theorem JournalLinked.pushLoop (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t)
    (q : Push.Head root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (target : JournalTarget (pcAt j)) :
    JournalCut r start t ∨ ∃ m u z', n ≤ m ∧ JournalLinked start r k m t cfg z' u ∧
      Push.Online root u j vs cfg old z' ∧ NoSend r (k+n) (k+m) := by
  suffices go : ∀ fuel l : Nat, n ≤ l → t ≤ k+l+fuel → ∀ (x : Slot.CPU) (cur : Socket),
      JournalLinked start r k l t cfg cur x → NoSend r (k+n) (k+l) →
      Push.Head root x cfg old cur params d (pcAt j :: vs) →
      JournalCut r start t ∨ ∃ m u z', n ≤ m ∧ JournalLinked start r k m t cfg z' u ∧
        Push.Online root u j vs cfg old z' ∧ NoSend r (k+n) (k+m) from
    go t n (Nat.le_refl n) (by omega) s z h .empty q
  intro fuel
  induction fuel with
  | zero =>
    intro l _ bound x cur link _ _
    exact .inl (link.finishCut (by have := link.bound; omega))
  | succ fuel ih =>
    intro l le bound x cur link prior frame
    rcases frame.choose link.reach limit safe with ⟨y,path,answer⟩ | ⟨y,path,send⟩
    · rcases link.walkQuiet p run path (by rw [answer.frame.rip]; exact target) with done | ⟨m,lm,last,quiet⟩
      · exact .inl done
      exact .inr ⟨m,y,cur,by omega,last,answer,prior.join quiet⟩
    rcases link.walkQuiet p run path (by rw [send.frame.frame.rip]; decide) with done | ⟨a,la,atSend,quiet⟩
    · exact .inl done
    rcases atSend.pushSend p run view dispatch send limit safe target with done |
        ⟨m,u,am,gap,answer⟩
    · exact .inl done
    have soFar := (prior.join quiet).join gap
    rcases answer with ⟨last,result⟩ | ⟨last,next⟩
    · exact .inr ⟨m,u,cur,by omega,last,result,soFar⟩
    exact ih m (by omega) (by omega) u _ last soFar next

theorem JournalLinked.pushOnline (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t)
    (frame : Launch.Machine.Frame s 0xceb (d+25) (pcAt j :: vs)) (access : GlobalAccess s)
    (route : SendRoute s cfg) (socket : SocketAt s z)
    (peer : PeerAt s params) (online : z.phase = .online)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j))
    (target : JournalTarget (pcAt j) := by decide) :
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      Push.Online s u j vs cfg z z' ∧ NoSend r (k+n) (k+m) := by
  obtain ⟨a,path,head,diff⟩ := Push.Head.enter frame access route socket peer online h.reach
  cases path with
  | nil => exact False.elim (diff rfl)
  | cons edge tail =>
    rcases h.stepQuiet p run edge (tail.source head.journalTarget) with done | ⟨i,lt,first,before⟩
    · exact .inl done
    rcases first.walkQuiet p run tail head.journalTarget with done | ⟨l,le,atLoop,gap⟩
    · exact .inl done
    rcases atLoop.pushLoop p run view dispatch head limit safe target with done |
        ⟨m,u,z',lm,last,answer,after⟩
    · exact .inl done
    exact .inr ⟨m,u,z',by omega,last,answer,(before.join gap).join after⟩

end

theorem journalPushIdle : JournalPushIdle := by
  intro start r k n t d j s vs cfg z h p run frame rd skip limit safe target
  exact h.pushIdle (d := d) p run frame rd skip limit safe target

theorem journalPushOnline : JournalPushOnline := by
  intro start r k n t d j s vs cfg z params h p run view dispatch frame access route socket
    peer online limit safe target
  exact h.pushOnline (d := d) p run view dispatch frame access route socket peer online
    limit safe target

end JobChannel.HTTPS.Agent.ServiceElf.Transport
