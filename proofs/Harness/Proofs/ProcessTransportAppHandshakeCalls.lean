import Harness.Proofs.ProcessTransportAppHandshakeGuards
import Harness.Proofs.ProcessTransportCursorCalls

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

open Secure.Setup
local notation "Check" => _root_.Harness.Spec.ServiceSecurity.SetupOp

variable {s a u v : Slot.CPU} {i j : Nat} {op : Check}

structure Call (s a u : Slot.CPU) (i j : Nat) (op : Check) : Prop where
  move : AppSend.Path s a i
  sp : stackPtr a = stackPtr s
  point : Setup.State a i
  push : Pushed a u op.fn.pc (pcAt j)
  step : ServiceStep a u
  input : op.input u
  ordinary : op.fn ≠ .mbedtls_ssl_read
  tls : op.fn.transport = false
  caller : ¬ mbedCode (pcAt i)
  code : mbedCode (pcAt op.fn.pc)
  outer : ¬ CallbackSite (pcAt j)
  source : AppSend.BeforeClose s.RIP
  start : AppSend.BeforeClose (pcAt i)
  dest : AppSend.QuietSite (pcAt op.fn.pc)
  resumeSite : AppSend.QuietSite (pcAt j)
  sourceLow : s.RIP.toNat < 0x100004c6e
  before : ∃ src, Setup.State s src
  site : (op = .handshake ∧ i = 0x157e ∧ j = 0x1583) ∨
    (op = .verify ∧ i = 0x15b6 ∧ j = 0x15bb) ∨
    (op = .peer ∧ i = 0x15c6 ∧ j = 0x15cb) ∨
    (op = .negotiated ∧ i = 0x15d7 ∧ j = 0x15dc)

theorem Call.selected (c : Call s a u i j op) :
    op = .handshake ∨ op = .verify ∨ op = .peer ∨ op = .negotiated := by
  rcases c.site with h | h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr h.1))

theorem Call.stable (c : Call s a u i j op) : SameTransport s a ∧ SameTransport a u := by
  have m := Binary.store c.push.mem (Nat.le_trans c.point.bank.room.low MemoryLayout.limit_le)
  rw [← c.push.sp] at m
  obtain ⟨pt,_⟩ := c.point.toPoint.push c.push
  exact ⟨by intro x _; rw [c.move.mem],SameTransport.above m (Nat.le_trans (by decide) pt.top)⟩

theorem Call.resume (c : Call s a u i j op) (r : LibraryReturn op.fn u v) :
    Setup.State v j ∧ Saved s v := by
  obtain ⟨q,d,w,dist⟩ := c.point.toPoint.push c.push
  have below : (stackPtr u).toNat ≤ (stackPtr a).toNat := by
    rw [← dist]
    exact Nat.le_add_right _ _
  have delta := d.join ((r.ordinary c.ordinary).widen below)
  have sp : stackPtr v = stackPtr a := by
    have back : stackPtr v = stackPtr u + 8 := r.back.2
    rw [back,c.push.sp,pushAddr,BitVec.sub_add_cancel]
  have kept : Kept u v := r.result.1
  have k := thenKept (singleKept c.push.keep) kept
  have saved := Saved.stable delta sp (w.then r.flags)
  exact ⟨c.point.carry saved r.ready (r.back.1.trans q.bank.top)
    ((k 3 (by decide)).trans c.point.bx) (k 14 (by decide)) (k 5 (by decide)),
    (Saved.same c.move.mem c.sp).join saved⟩

theorem handshakeCall (p : Setup.State s 0x1577) :
    ∃ a u, Call s a u 0x157e 0x1583 .handshake := by
  obtain ⟨a,h,g⟩ := (AppSend.Path.start p.here).edit (op := op1577 p.wide) 0x157e 7
    0x100160130 (pinned1577 p.wide) p.rip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [g]; rfl
  have q := p.advance (asCpu h) sp (by rw [g]; exact p.bx) (by rw [g]; rfl) (by rw [g]; rfl)
  obtain ⟨u,c⟩ := q.here.call q.bank.room (_root_.Harness.Spec.ServiceSecurity.SetupOp.handshake.fn.pc)
    0x1583 0x1dbd0 (pinned157e p.wide) rfl rfl (by decide)
  have step := ServiceStep.ofStep q.here (op157e p.wide) ⟨q.rip,q.bank.room⟩
    (pinned157e p.wide) c.step (flow := by rw [c.rip]; decide)
  refine ⟨a,u,h,sp,q,c,step,?_,by decide,by decide,by unfold mbedCode; decide,
    by unfold mbedCode; decide,by decide,by rw [p.rip]; decide,by decide,by decide,
    by decide,by rw [p.rip]; decide,⟨_,p⟩,by decide⟩
  change gpr u 7 = _
  rw [c.keep 7 (by decide),g]; rfl

theorem verifyCall (p : Setup.State s 0x15af)
    (version : memLoad s.external versionAddr 32 = 0x304) :
    ∃ a u, Call s a u 0x15b6 0x15bb .verify := by
  obtain ⟨a,h,g⟩ := (AppSend.Path.start p.here).edit (op := op15af p.wide) 0x15b6 7
    0x100160130 (pinned15af p.wide) p.rip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [g]; rfl
  have q := p.advance (asCpu h) sp (by rw [g]; exact p.bx) (by rw [g]; rfl) (by rw [g]; rfl)
  obtain ⟨u,c⟩ := q.here.call q.bank.room (_root_.Harness.Spec.ServiceSecurity.SetupOp.verify.fn.pc)
    0x15bb 0x1da9d (pinned15b6 p.wide) rfl rfl (by decide)
  have step := ServiceStep.ofStep q.here (op15b6 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned15b6 p.wide) c.step (flow := by rw [c.rip]; decide)
  refine ⟨a,u,h,sp,q,c,step,?_,by decide,by decide,by unfold mbedCode; decide,
    by unfold mbedCode; decide,by decide,by rw [p.rip]; decide,by decide,by decide,
    by decide,by rw [p.rip]; decide,⟨_,p⟩,by decide⟩
  refine ⟨?_,?_⟩
  · change gpr u 7 = _
    rw [c.keep 7 (by decide),g]; rfl
  · obtain ⟨pt,_⟩ := q.toPoint.push c
    have ch := Binary.store c.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
    rw [← c.sp] at ch
    exact (loadBelow (x := versionAddr) (n := 32) ch (Nat.le_trans (by decide) pt.top)
      (Nat.le_of_lt (stackPtr u).isLt)).trans (by rw [h.mem]; exact version)

theorem peerCall (p : Setup.State s 0x15bf) :
    ∃ a u, Call s a u 0x15c6 0x15cb .peer := by
  obtain ⟨a,h,g⟩ := (AppSend.Path.start p.here).edit (op := op15bf p.wide) 0x15c6 7
    0x100160130 (pinned15bf p.wide) p.rip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [g]; rfl
  have q := p.advance (asCpu h) sp (by rw [g]; exact p.bx) (by rw [g]; rfl) (by rw [g]; rfl)
  obtain ⟨u,c⟩ := q.here.call q.bank.room (_root_.Harness.Spec.ServiceSecurity.SetupOp.peer.fn.pc)
    0x15cb 0x1dad4 (pinned15c6 p.wide) rfl rfl (by decide)
  have step := ServiceStep.ofStep q.here (op15c6 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned15c6 p.wide) c.step (flow := by rw [c.rip]; decide)
  refine ⟨a,u,h,sp,q,c,step,?_,by decide,by decide,by unfold mbedCode; decide,
    by unfold mbedCode; decide,by decide,by rw [p.rip]; decide,by decide,by decide,
    by decide,by rw [p.rip]; decide,⟨_,p⟩,by decide⟩
  change gpr u 7 = _
  rw [c.keep 7 (by decide),g]; rfl

theorem negotiatedCall (p : Setup.State s 0x15d0) :
    ∃ a u, Call s a u 0x15d7 0x15dc .negotiated := by
  obtain ⟨a,h,g⟩ := (AppSend.Path.start p.here).edit (op := op15d0 p.wide) 0x15d7 7
    0x100160130 (pinned15d0 p.wide) p.rip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [g]; rfl
  have q := p.advance (asCpu h) sp (by rw [g]; exact p.bx) (by rw [g]; rfl) (by rw [g]; rfl)
  obtain ⟨u,c⟩ := q.here.call q.bank.room (_root_.Harness.Spec.ServiceSecurity.SetupOp.negotiated.fn.pc)
    0x15dc 0x1da6f (pinned15d7 p.wide) rfl rfl (by decide)
  have step := ServiceStep.ofStep q.here (op15d7 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned15d7 p.wide) c.step (flow := by rw [c.rip]; decide)
  refine ⟨a,u,h,sp,q,c,step,?_,by decide,by decide,by unfold mbedCode; decide,
    by unfold mbedCode; decide,by decide,by rw [p.rip]; decide,by decide,by decide,
    by decide,by rw [p.rip]; decide,⟨_,p⟩,by decide⟩
  change gpr u 7 = _
  rw [c.keep 7 (by decide),g]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
