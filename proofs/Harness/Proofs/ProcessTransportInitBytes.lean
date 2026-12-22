import Harness.Proofs.ProcessTransportInitCaller
import Harness.Proofs.ProcessTransportInitReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v : Slot.CPU} {i f ra len : Nat} {arg : Word}

def Stream (s : Slot.CPU) : Prop := Resident s.external 0x100160130 (List.replicate 0x190 0)
def Config (s : Slot.CPU) : Prop := Resident s.external 0x1001602c0 (List.replicate 0xd0 0)
def Roots (s : Slot.CPU) : Prop := Resident s.external 0x100160390 (List.replicate 0x2e8 0)

structure Initialized (s : Slot.CPU) : Prop where
  first : s.RIP = pcAt 0x13e0 → Stream s
  second : s.RIP = pcAt 0x13ec → Stream s ∧ Config s
  third : s.RIP = pcAt 0x13f8 → Stream s ∧ Config s ∧ Roots s

private theorem disjoint {a b : Word} {P : Prop} (ne : a ≠ b) : a = b → P :=
  fun eq => (ne eq).elim

inductive Target : Nat → Nat → Word → Nat → Prop where
  | stream : Target 0x13d4 0x13e0 0x100160130 0x190
  | config : Target 0x13e0 0x13ec 0x1001602c0 0xd0
  | roots : Target 0x13ec 0x13f8 0x100160390 0x2e8

theorem Target.advance (target : Target i ra arg len)
    (ip : s.RIP = pcAt i) (c : Caller s u f ra arg) (out : Complete u v len)
    (h : Initialized s) : Initialized v := by
  have last := out.ip.trans c.frame.bank.top
  have written := out.bytes
  rw [c.argEq] at written
  have low : arg.toNat ≤ Secure.globalEnd := by cases target <;> decide
  have earlier : ∀ {x : Word} {bs : JobChannel.Bytes}, Resident s.external x bs →
      x.toNat + bs.length ≤ arg.toNat → Resident v.external x bs := by
    intro x bs before le
    exact out.below (c.below before (Nat.le_trans le low)) (by rw [c.argEq]; exact le)
  cases target with
  | stream =>
    refine ⟨fun _ => written,?_,?_⟩
    all_goals rw [last]; exact disjoint (by decide)
  | config =>
    refine ⟨?_,fun _ => ⟨earlier (h.first ip) (by rw [List.length_replicate]; decide),written⟩,?_⟩
    all_goals rw [last]; exact disjoint (by decide)
  | roots =>
    obtain ⟨a,b⟩ := h.second ip
    refine ⟨?_,?_,fun _ => ⟨earlier a (by rw [List.length_replicate]; decide),
      earlier b (by rw [List.length_replicate]; decide),written⟩⟩
    all_goals rw [last]; exact disjoint (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
