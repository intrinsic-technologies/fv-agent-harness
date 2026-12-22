import Harness.Proofs.ProcessTransportConnectResults
import Harness.Proofs.ServiceObservableNetwork
import Harness.Proofs.ServiceSecureSequence

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {cfg : FilterConfig} {z : Socket} {s c u v : Slot.CPU}

structure ConnectEntry (s c u : Slot.CPU) (cfg : FilterConfig) (z : Socket) : Prop where
  move : stepTo s c
  before : Setup.State c 0x1563
  same : Setup.Saved s c
  call : Pushed c u 0x2a3 (pcAt 0x1568)
  point : Point u 0x2a3 7 [pcAt 0x1568]
  stack : Retry.NetworkEntry u 0x2a3 41 (pcAt 0x1568)
  timeout : gpr u 7 = 0x2710
  data : ConnectionData u cfg z

theorem connectEntry (p : Setup.State s 0x155e) (live : Slot.Backed s.external.ram)
    (room : globalEnd + 336 ≤ (stackPtr s).toNat) (data : ConnectionData s cfg z) :
    ∃ c u, ConnectEntry s c u cfg z := by
  obtain ⟨c,step,ready,e,mem⟩ :=
    Ops.advance (i := op155e p.wide) (pinned155e p.wide) p.mapped p.ready p.rip
  have put : ((op155e p.wide).effect s).writes = [⟨.reg 7,0x2710⟩] := rfl
  rw [put] at mem
  have path : Http.Cpu.Path s c 0x1563 := p.here.start.next step ready (e.rip.trans rfl) mem
  have regs : gpr c = setReg (gpr s) 7 0x2710 := by
    apply written
    · have w := e.writes
      rw [put] at w
      exact w
    · intro j ne
      exact e.agrees.agree (.reg j) (by
        cases f : ((op155e p.wide).effect s).flags <;> simp [Effect.components,put,f] <;> exact ne) rfl
  have sp : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [regs]; rfl
  have q := p.advance path sp (by rw [regs]; exact p.bx)
    (by rw [regs]; rfl) (by rw [regs]; rfl)
  obtain ⟨u,call⟩ := q.here.call q.bank.room 0x2a3 0x1568 0xffffed3b
    (pinned1563 p.wide) rfl rfl (by decide)
  have backed : Slot.Backed c.external.ram := by rw [path.mem]; exact live
  have stack := Retry.networkEntry (n := 41) q.toPoint backed call (by rw [sp]; exact room)
  obtain ⟨point,_,_,dist⟩ := q.toPoint.push call
  have delta := Binary.store call.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at delta
  have lo : floor ≤ (stackPtr u).toNat := stack.frame.bank.free.low
  refine ⟨c,u,step,q,.same path.mem sp,call,point,stack,?_,
    data.stack ((Binary.Change.still path.mem).then delta) lo⟩
  rw [call.keep 7 (by decide),regs]
  rfl

theorem ConnectEntry.resume (h : ConnectEntry s c u cfg z) (back : DirectBack u v 0x1568) :
    Setup.Saved s v ∧ Setup.State v 0x1568 := by
  obtain ⟨_,d,flags,dist⟩ := h.before.toPoint.push h.call
  have sp : stackPtr v = stackPtr c := by
    rw [back.sp,h.call.sp,pushAddr,BitVec.sub_add_cancel]
  have saved := Setup.Saved.stable (d.join (back.writes.delta.widen (by omega))) sp
    (flags.then back.writes.flags)
  have regs := thenKept (singleKept h.call.keep) back.saved
  exact ⟨h.same.join saved,h.before.carry saved back.ready back.rip
    ((regs 3 (by decide)).trans h.before.bx) (regs 14 (by decide)) (regs 5 (by decide))⟩

variable {n : Nat} {vs : List Word}

structure CloseEntry (s u : Slot.CPU) (cfg : FilterConfig) (z : Socket) : Prop where
  call : Pushed s u 0xba6 (pcAt 0x1878)
  stack : Retry.NetworkEntry u 0xba6 39 (pcAt 0x1878)
  wait : CloseWait u cfg z

theorem closeEntry (p : Point s 0x1873 (n+1) vs) (live : Slot.Backed s.external.ram)
    (room : globalEnd + 320 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z) :
    ∃ u, CloseEntry s u cfg z := by
  obtain ⟨u,call⟩ := p.here.call p.bank.room 0xba6 0x1878 0xfffff32e
    (pinned1873 p.wide) rfl rfl (by decide)
  have stack := Retry.networkEntry (n := 39) p live call room
  have delta := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at delta
  exact ⟨u,call,stack,wait.stack delta stack.frame.bank.free.low⟩

theorem CloseEntry.resume (h : CloseEntry s u cfg z) (p : Point s 0x1873 (n+1) vs)
    (back : DirectBack u v 0x1878) :
    Point v 0x1878 (n+1) vs ∧ Delta s v (stackPtr s).toNat ∧ SameFlags s v ∧
      stackPtr v = stackPtr s ∧ Kept s v := by
  obtain ⟨_,d,flags,dist⟩ := p.push h.call
  have sp : stackPtr v = stackPtr s := by
    rw [back.sp,h.call.sp,pushAddr,BitVec.sub_add_cancel]
  have change := d.join (back.writes.delta.widen (by omega))
  exact ⟨p.after change back.ready back.rip sp,change,flags.then back.writes.flags,sp,
    thenKept (singleKept h.call.keep) back.saved⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
