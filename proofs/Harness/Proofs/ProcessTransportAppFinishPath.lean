import Harness.Proofs.ProcessTransportAppFinishRoute
import Harness.Proofs.ProcessAppSendPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open ToolsArgs (Instruction)
open AppSend (BeforeClose CleanWalk QuietSite Operand)

variable {i j : Nat} {op : Instruction Slot.Mem}

def Destination (pc : Word) : Prop :=
  pc ≠ pcAt 0x2a3 ∧ pc ≠ pcAt 0x1630 ∧
  pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x1e309 ∧ pc ≠ pcAt 0x1764 ∧ pc ≠ pcAt 0x17d9

inductive Write (s u : Slot.CPU) : Prop
  | same (mem : u.external = s.external)
  | stack {lo hi : Nat} (ch : Binary.Change s u lo hi) (high : globalEnd ≤ lo)
  | flag {a : Word} (ch : Binary.Change s u a.toNat (a.toNat+1)) (which : Flag a)

theorem Write.push {w : Word} (p : Point s i (n+1) vs) (h : Pushed s u j w) :
    Write s u := by
  have ch := Binary.store h.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← h.sp] at ch
  exact .stack ch (p.push h).1.top

abbrev Ordinary (pc : Word) : Prop :=
  pc ≠ pcAt 0x49b8 ∧ pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x18cc ∧ pc.toNat < 0x100004c6e

inductive Segment : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : Segment s s
  | step {s t : Slot.CPU} : ServiceStep s t → Destination t.RIP →
      Ordinary t.RIP → Write s t →
      (s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90) → Segment s t
  | join {s u t : Slot.CPU} : Segment s u → Segment u t → Segment s t

theorem Segment.service (path : Segment s u) : ServiceWalk s u := by
  induction path with
  | nil => exact .nil _
  | step edge target _ _ _ => exact .one edge target.1 target.2.1
  | join _ _ a b => exact a.join b

theorem single (h : At s i) (op : Instruction Slot.Mem)
    (pre : op.pre s) (pin : Slice image op.off op.raw) (step : stepTo s u)
    (rip : u.RIP = pcAt j) (write : Write s u)
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (low : (pcAt i).toNat < 0x100004c6e ∧ pcAt i ≠ pcAt 0x90 := by decide)
    (dest : SafeEdge i (pcAt j) := by decide)
    (valid : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (allow : Destination (pcAt j) := by unfold Destination; decide)
    (ordinary : Ordinary (pcAt j) := by decide) : Segment s u :=
  .step (.ofStep h op pre pin step off lo valid size pos (by rw [rip]; exact dest.2.2))
    (by rw [rip]; exact allow) (by rw [rip]; exact ordinary) write (by rw [h.ip]; exact low)

structure Route (s u : Slot.CPU) (i : Nat) : Prop extends At u i where
  clean : CleanWalk s u
  mem : u.external = s.external
  steps : Segment s u

theorem Route.walk (h : Route s u i) : ServiceWalk s u := h.clean.service

theorem Route.start (h : At s i) : Route s s i := ⟨h,.nil _,rfl,.nil _⟩

theorem Route.extend (h : Route s u i) (edge : ServiceStep u v)
    (ready : ReadyToStep v) (rip : v.RIP = pcAt j) (mem : v.external = u.external)
    (clean : QuietSite (pcAt j)) (ordinary : Ordinary (pcAt j))
    (low : (pcAt i).toNat < 0x100004c6e ∧ pcAt i ≠ pcAt 0x90) : Route s v j := by
  have safe : QuietSite v.RIP := by rw [rip]; exact clean
  have dest : Destination v.RIP := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1,
    safe.2.2.2.2.1,safe.2.2.2.2.2.1⟩
  refine ⟨⟨?_,ready,h.wide,rip⟩,h.clean.join (.one edge safe),mem.trans h.mem,
    h.steps.join (.step edge dest (by rw [rip]; exact ordinary) (.same mem)
      (by rw [h.ip]; exact low))⟩
  intro a lt
  rw [mem]
  exact h.mapped a lt

theorem Route.edit (h : Route s u i) (next : Nat) (d : Reg) (value : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre u)
    (dst : (op.effect u).rip = pcAt next)
    (put : (op.effect u).writes = [⟨.reg d,value⟩])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (low : (pcAt i).toNat < 0x100004c6e ∧ pcAt i ≠ pcAt 0x90 := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : Operand i op u := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt next) := by decide)
    (ordinary : Ordinary (pcAt next) := by decide) :
    ∃ v, Route s v next ∧ gpr v = setReg (gpr u) d value := by
  obtain ⟨v,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have ip := e.rip.trans dst
  have edge := ServiceStep.ofStep h.toAt op pre pin step off lo site size pos
    (by rw [ip]; exact endOk.2.2)
  refine ⟨v,h.extend edge r ip m clean ordinary low,written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect u).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem Route.plain (h : Route s u i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre u)
    (dst : (op.effect u).rip = pcAt next) (put : (op.effect u).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (low : (pcAt i).toNat < 0x100004c6e ∧ pcAt i ≠ pcAt 0x90 := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : Operand i op u := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt next) := by decide)
    (ordinary : Ordinary (pcAt next) := by decide) :
    ∃ v, Route s v next ∧ gpr v = gpr u ∧ (op.effect u).Holds u v := by
  obtain ⟨v,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have ip := e.rip.trans dst
  have edge := ServiceStep.ofStep h.toAt op pre pin step off lo site size pos
    (by rw [ip]; exact endOk.2.2)
  refine ⟨v,h.extend edge r ip m clean ordinary low,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect u).flags <;> simp [Effect.components,put,f]) rfl

structure Guard (s t : Slot.CPU) : Prop where
  path : Segment s t
  clean : BeforeClose t.RIP → CleanWalk s t

structure GuardedAt (s t : Slot.CPU) (j : Nat) : Prop extends At t j where
  guard : Guard s t
  mem : t.external = s.external

theorem branch (h : Route s u i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre u)
    (dst : (op.effect u).rip = if cond u cc then pcAt yes else pcAt no)
    (put : (op.effect u).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (low : (pcAt i).toNat < 0x100004c6e ∧ pcAt i ≠ pcAt 0x90 := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : Operand i op u := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (yesDest : Destination (pcAt yes) := by unfold Destination; decide)
    (noDest : Destination (pcAt no) := by unfold Destination; decide)
    (yesReg : Ordinary (pcAt yes) := by decide) (noReg : Ordinary (pcAt no) := by decide) :
    ∃ t, GuardedAt s t (if cond u cc then yes else no) ∧ gpr t = gpr u := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have ip := e.rip.trans dst
  have allow : Destination t.RIP := by rw [ip]; split <;> assumption
  have edge : ServiceStep u t := .ofStep h.toAt op pre pin step off lo site size pos (by
    rw [ip]; split
    · exact yesOk.2.2
    · exact noOk.2.2)
  have atEnd : At t (if cond u cc then yes else no) := by
    refine ⟨?_,r,h.wide,by rw [ip]; split <;> rfl⟩
    intro a lt
    rw [m]
    exact h.mapped a lt
  refine ⟨t,⟨atEnd,⟨h.steps.join (.step edge allow
    (by rw [ip]; split <;> assumption) (.same m) (by rw [h.ip]; exact low)),
    fun live => h.clean.join (.one edge ⟨allow.1,allow.2.1,allow.2.2.1,allow.2.2.2.1,
      allow.2.2.2.2.1,allow.2.2.2.2.2,live⟩)⟩,m.trans h.mem⟩,?_⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect u).flags <;> simp [Effect.components,put,f]) rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
