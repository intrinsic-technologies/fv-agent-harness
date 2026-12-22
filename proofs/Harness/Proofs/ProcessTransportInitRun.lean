import Harness.Proofs.ProcessTransportInitRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v : Slot.CPU} {i f ra len : Nat} {arg : Word} {op : SetupOp}
    {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket}

theorem Caller.invokeJournal (p : Secure.Setup.State s i) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (entry : Arrival start r k n t cfg z s u f ra arg)
    (wrapper : Launch.Machine.Frame u f 1 [pcAt ra] → ∃ a, Tail u a len (pcAt ra))
    (target : Target i ra arg len) (kind : ObjectCall op f arg)
    (lo : 0x100160130 ≤ arg.toNat := by decide)
    (hi : arg.toNat + len ≤ 0x100160678 := by decide)
    (limit : (pcAt ra).toNat < memoryLimit Slot.Mem := by decide)
    (safe : SafeReturn (pcAt ra) := by decide)
    (quiet : JournalTarget (pcAt ra) := by decide) :
    JournalProgress start r k n t cfg z s ra [op] := by
  rcases entry with done | ⟨a,na,atCall,call,arrived⟩
  · exact .inl done
  obtain ⟨b,tail⟩ := wrapper call.frame
  have obj : Object u len := by unfold Object; rw [call.argEq]; exact ⟨lo,hi⟩
  rcases atCall.serviceWalk cut view forms tail.path.route with done | ⟨m,le,mid,same⟩
  · exact .inl done
  have moved : a < m := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    have different : pcAt f ≠ pcAt 0x82 := by cases kind <;> decide
    exact different (call.frame.rip.symm.trans ((congrArg (·.RIP) (same eq)).trans tail.frame.rip))
  obtain ⟨v,path,out⟩ := tail.complete call.frame call.high obj (atCall.backed view) limit safe
  have dest := out.ip.trans call.frame.bank.top
  rcases mid.walkLast cut (cut.simulates view forms) path (by rw [dest]; exact quiet) with
      done | ⟨l,ml,last,_,back⟩
  · exact .inl done
  have leave : b.RIP ≠ v.RIP := by rw [tail.frame.rip,dest]; cases target <;> decide
  exact .inr ⟨l,v,by omega,last,call.resume p out target,
    kind.observed call out na (by omega) atCall.toBoundary last.toBoundary arrived (back leave)⟩

theorem sslJournal (p : Secure.Setup.State s 0x13d4) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : JournalLinked start r k n t cfg z s) :
    JournalProgress start r k n t cfg z s 0x13e0 [.stream] := by
  obtain ⟨a,h⟩ := pointer p 0x13db 0x100160130 (op := op13d4 p.wide)
    (pinned13d4 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1ebaa 0x13e0 0x1d7ca
    (pinned13db p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13db q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13db q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invokeJournal p cut view forms (h.arrived c edge cut view forms link) ssl .stream .stream

theorem configJournal (p : Secure.Setup.State s 0x13e0) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : JournalLinked start r k n t cfg z s) :
    JournalProgress start r k n t cfg z s 0x13ec [.config] := by
  obtain ⟨a,h⟩ := pointer p 0x13e7 0x1001602c0 (op := op13e0 p.wide)
    (pinned13e0 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1f26f 0x13ec 0x1de83
    (pinned13e7 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13e7 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13e7 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invokeJournal p cut view forms (h.arrived c edge cut view forms link) config .config .config

theorem rootsJournal (p : Secure.Setup.State s 0x13ec) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (link : JournalLinked start r k n t cfg z s) :
    JournalProgress start r k n t cfg z s 0x13f8 [.roots] := by
  obtain ⟨a,h⟩ := pointer p 0x13f3 0x100160390 (op := op13ec p.wide)
    (pinned13ec p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x260f5 0x13f8 0x24cfd
    (pinned13f3 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13f3 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13f3 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact Caller.invokeJournal p cut view forms (h.arrived c edge cut view forms link) roots .roots .roots

theorem sequenceJournal : SequenceJournal := by
  intro start r k n t cfg z s p cut view forms link
  apply (sslJournal p cut view forms link).next (tail := [.config,.roots]) (j := 0x13f8)
  intro m a first atConfig
  apply (configJournal atConfig cut view forms first).next (tail := [.roots]) (j := 0x13f8)
  intro l b second atRoots
  exact rootsJournal atRoots cut view forms second

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
