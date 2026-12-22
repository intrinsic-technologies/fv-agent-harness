import Harness.Proofs.ProcessTransportCursorOpen
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ServiceObservableNetworkSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

inductive SetupTrace : Slot.CPU → Slot.CPU → Prop
  | one {s t : Slot.CPU} {i : Nat} (edge : ServiceStep s t) (ip : t.RIP = pcAt i)
      (early : i ≤ 0x1559) (dest : pcAt i ≠ pcAt 0x2a3)
      (safe : pcAt i ≠ pcAt 0x1630) : SetupTrace s t
  | copy {s t : Slot.CPU} (walk : CertWalk s t) (ip : t.RIP = pcAt 0x1556) : SetupTrace s t
  | join {s t u : Slot.CPU} (left : SetupTrace s t) (right : SetupTrace t u) : SetupTrace s u

structure SetupLink (s u : Slot.CPU) : Prop where
  trace : SetupTrace s u
  stack : ∃ hi, Binary.Change s u globalEnd hi
  advance : ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket},
    Linked r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u

variable {root s t u : Slot.CPU} {i j lo hi : Nat}

theorem SetupLink.join (a : SetupLink s t) (b : SetupLink t u) : SetupLink s u := by
  obtain ⟨x,d⟩ := a.stack
  obtain ⟨y,e⟩ := b.stack
  refine ⟨a.trace.join b.trace,⟨max x y,(d.expand (Nat.le_refl _) (Nat.le_max_left _ _)).then
    (e.expand (Nat.le_refl _) (Nat.le_max_right _ _))⟩,?_⟩
  intro r k n endTime cfg z h p view forms
  rcases a.advance h p view forms with done|⟨l,le,next⟩
  · exact .inl done
  rcases b.advance next p view forms with done|⟨m,ge,last⟩
  · exact .inl done
  exact .inr ⟨m,Nat.le_trans le ge,last⟩

theorem SetupLink.one (edge : ServiceStep s t) (ip : t.RIP = pcAt j)
    (d : Binary.Change s t lo hi) (top : globalEnd ≤ lo)
    (dest : pcAt j ≠ pcAt 0x2a3 := by decide)
    (safe : pcAt j ≠ pcAt 0x1630 := by decide)
    (early : j ≤ 0x1559 := by decide) : SetupLink s t := by
  refine ⟨.one edge ip early dest safe,⟨hi,d.expand top (Nat.le_refl _)⟩,?_⟩
  intro r k n endTime cfg z h p view forms
  rcases h.serviceStep p view forms edge (by rw [ip]; exact dest)
      (by rw [ip]; exact safe) with done|⟨m,lt,last⟩
  · exact .inl done
  exact .inr ⟨m,Nat.le_of_lt lt,last⟩

theorem SetupLink.copy (walk : CertWalk s t) (d : Binary.Change s t globalEnd hi)
    (ip : t.RIP = pcAt 0x1556) : SetupLink s t :=
  ⟨.copy walk ip,⟨hi,d⟩,fun h p view forms => h.walk p (p.simulates view forms) walk⟩

theorem configEdit {op : ToolsArgs.Instruction Slot.Mem} (h : Http.Cpu.Path root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (small : i < 0x26d6b := by decide)
    (plain : op.pre s → (siteAccess i).Valid s i op.raw.length := by intro _; exact True.intro)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.succ_pos _)
    (flow : Enough (liveOut i) (needed (pcAt next)) := by decide)
    (dest : pcAt next ≠ pcAt 0x2a3 := by decide)
    (safe : pcAt next ≠ pcAt 0x1630 := by decide)
    (early : next ≤ 0x1559 := by decide) :
    ∃ t, Http.Cpu.Path root t next ∧ gpr t = setReg (gpr s) d v ∧ SetupLink s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have ip := e.rip.trans dst
  have edge := ServiceStep.ofStep h.toAt op pre pin step off small plain size pos
    (by rw [ip]; exact flow)
  have eq : t.external = s.external := m
  refine ⟨t,h.next step r ip eq,written ?_ ?_,
    .one edge ip (Binary.Change.still (hi := globalEnd) eq) (Nat.le_refl _) dest safe early⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
