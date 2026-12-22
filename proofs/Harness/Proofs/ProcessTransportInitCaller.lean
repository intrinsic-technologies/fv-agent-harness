import Harness.Proofs.ProcessTransportCursorOpen
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ServiceSecureSequence

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s a u : Slot.CPU} {i j f ra : Nat} {arg : Word}
    {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}

structure Pointer (s a : Slot.CPU) (j : Nat) (arg : Word) : Prop where
  point : Secure.Setup.State a j
  edge : ServiceStep s a
  argEq : gpr a 7 = arg
  mem : a.external = s.external
  sp : stackPtr a = stackPtr s
  saved : Kept s a

theorem pointer (p : Secure.Setup.State s i) (next : Nat) (v : Word)
    {op : ToolsArgs.Instruction Slot.Mem}
    (pin : Slice image op.off op.raw) (pre : op.pre s)
    (dest : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg 7,v⟩])
    (off : op.off = i := by rfl) (bound : i < 0x26d6b := by decide)
    (kind : siteAccess i = .plain := by rfl) (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by decide) (safe : SafeReturn (pcAt next) := by decide) :
    ∃ a, Pointer s a next v := by
  obtain ⟨a,step,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [put] at m
  have ip := e.rip.trans dest
  have g : gpr a = setReg (gpr s) 7 v := by
    apply written
    · have w := e.writes; rw [put] at w; exact w
    · intro x ne
      exact e.agrees.agree (.reg x) (by
        cases h : (op.effect s).flags <;> simp [Effect.components,put,h] <;> exact ne) rfl
  have sp : gpr a 4 = gpr s 4 := by rw [g]; rfl
  have q := p.advance (p.here.start.next step r ip m) sp (by rw [g]; exact p.bx)
    (by rw [g]; rfl) (by rw [g]; rfl)
  refine ⟨a,q,ServiceStep.ofStep p.here op pre pin step off bound
    (by rw [kind]; exact fun _ => True.intro) size pos
    (by rw [ip]; exact (safe.edge i).2.2),by rw [g]; rfl,m,sp,?_⟩
  intro x kept
  have disj : ∀ y ∈ preserved, y ≠ (7 : Reg) := by decide
  rw [g,setReg,ite_eq_right (disj x kept)]

structure Caller (s u : Slot.CPU) (f ra : Nat) (arg : Word) : Prop where
  frame : Launch.Machine.Frame u f 1 [pcAt ra]
  high : Secure.globalEnd + 8 ≤ (stackPtr u).toNat
  argEq : gpr u 7 = arg
  sp : stackPtr u + 8 = stackPtr s
  dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  saved : Kept s u
  delta : Secure.Delta s u (stackPtr s).toNat
  flags : Secure.SameFlags s u
  same : SameTransport s u
  below : ∀ {x : Word} {bs : JobChannel.Bytes}, Resident s.external x bs →
    x.toNat + bs.length ≤ Secure.globalEnd → Resident u.external x bs

theorem Pointer.call (h : Pointer s a j arg) (c : Pushed a u f (pcAt ra)) :
    Caller s u f ra arg := by
  obtain ⟨q,d,w,dist⟩ := h.point.toPoint.push c
  have room : Secure.globalEnd + 8 ≤ (stackPtr u).toNat := by have := q.high; omega
  have ch := Binary.store c.mem (Nat.le_trans h.point.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at ch
  have prior : SameTransport s a := fun x _ => by rw [h.mem]
  rw [h.sp] at d dist
  refine ⟨⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),q.bank.used⟩,
    room,(c.keep 7 (by decide)).trans h.argEq,
    by rw [c.sp,pushAddr,BitVec.sub_add_cancel,h.sp],dist,
    thenKept h.saved (singleKept c.keep),(Secure.Delta.same h.mem).join d,
    (Secure.flags_same h.mem).then w,prior.trans (.above ch (Nat.le_trans (by decide) q.top)),?_⟩
  intro x bs data low
  have before : Resident a.external x bs := by rw [h.mem]; exact data
  exact ch.resident before (Nat.le_trans low q.top) (Nat.le_of_lt (stackPtr u).isLt)

theorem Pointer.enter (h : Pointer s a j arg) (c : Pushed a u f (pcAt ra))
    (edge : ServiceStep a u)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : Linked r k n t cfg z s)
    (callOk : SafeReturn (pcAt j) := by decide) (targetOk : SafeReturn (pcAt f) := by decide) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧ Caller s u f ra arg := by
  rcases link.serviceStep cut view forms h.edge (by rw [h.point.rip]; exact callOk.1)
      (by rw [h.point.rip]; exact callOk.2.1) with done | ⟨b,lt,mid⟩
  · exact .inl done
  rcases mid.serviceStep cut view forms edge (by rw [c.rip]; exact targetOk.1)
      (by rw [c.rip]; exact targetOk.2.1) with done | ⟨m,more,last⟩
  · exact .inl done
  exact .inr ⟨m,Nat.lt_trans lt more,last,h.call c⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
