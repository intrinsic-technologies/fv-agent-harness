import Harness.Proofs.HighAdmitProtectedCall
import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.ServiceHistoryLocal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open JobChannel.Controller (word)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {x y : Word}
  {P : Nat → Prop} {n i j : Nat} {bs : Bytes} {c : Region}
  {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}

def ProtectedReturns (r : Routine) (s : X86.State σ) (v : History.State × Bytes) : Prop :=
  ∃ t, Body r s t v ∧ ProtectedWalk s t

structure ProtectedWork (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends Work r c s t pc where
  guard : ProtectedWalk s t
  safe : SafeReturn (stackTop s)
  away : PrivatePC (stackTop s)

theorem protectedEnter (args : Entry r s state bs) (pin : c.found image)
    (h : ProtectedSaving c s t i true 6) (p : PrivateCursor c t u pc)
    (sp : gpr u 4 = slotSP s r.slots) (bp : gpr u 5 = slotSP s 1)
    (safe : SafeReturn (stackTop s)) (away : PrivatePC (stackTop s)) : ProtectedWork r c s u pc :=
  ⟨enter args pin h.toSaving p.toCursor sp bp,h.guard.join p.secure,safe,away⟩

theorem ProtectedWork.move (h : ProtectedWork r c s t pc) (p : PrivateCursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) : ProtectedWork r c s u i :=
  ⟨h.toWork.move p.toCursor sp bp,h.guard.join p.secure,h.safe,h.away⟩

theorem ProtectedWork.call (h : ProtectedWork r c s t pc) (p : ProtectedCallResult c t u i P)
    (owner : ∀ j, P j → LocalWrite r s j) (keep : KeepsZero t.external u.external) :
    ProtectedWork r c s u i :=
  ⟨h.toWork.call p.toCallResult owner keep,h.guard.join p.guard,h.safe,h.away⟩

theorem ProtectedWork.lib (h : ProtectedWork r c s t pc) (p : ProtectedCallResult c t u i (Below t n))
    (bound : n ≤ 200) : ProtectedWork r c s u i :=
  ⟨h.toWork.lib p.toCallResult bound,h.guard.join p.guard,h.safe,h.away⟩

theorem ProtectedWork.store [Separate σ] (h : ProtectedWork r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l)
    (dest : PrivatePC (pcAt j) := by decide) :
    ProtectedWork r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  obtain ⟨work,rest⟩ := h.toWork.store w.toPutBlock ok owner
  exact ⟨⟨work,h.guard.join (w.secure ok dest),h.safe,h.away⟩,rest⟩

theorem ProtectedWork.exit (h : ProtectedWork r c s t pc) (p : PrivateCursor c t u i)
    (sp : gpr u 4 = slotSP s 6) (rax : gpr u 0 = x) (rdx : gpr u 2 = y) :
    ProtectedExit c s u i true 6 t.external x y :=
  ⟨h.toWork.exit p.toCursor sp rax rdx,h.guard.join p.secure,h.safe⟩

theorem ProtectedWork.result (h : ProtectedWork r c s t pc) (back : Back s u (r.pointer v.2) (word v.2.length))
    (e : u.external = t.external) (rep : Rep t.external v.1)
    (data : Resident t.external r.output v.2) (size : v.2.length ≤ r.outCap)
    (cert : ProtectedWalk s u) : ProtectedReturns r s v :=
  ⟨u,⟨back,e.symm ▸ h.delta,e.symm ▸ rep,e.symm ▸ data,size,e.symm ▸ h.keepZero⟩,cert⟩

structure ProtectedGuarded (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends ProtectedWork r c s t pc where
  stop : memLoad t.external statePtr 32 = 4

theorem ProtectedGuarded.toGuarded (h : ProtectedGuarded r c s t pc) : Guarded r c s t pc :=
  ⟨h.toWork,h.stop⟩

theorem ProtectedGuarded.free (h : ProtectedGuarded r c s t pc) (n : Nat) (lt : n ≤ 200 := by decide) :
    Space t n := h.toGuarded.free n lt

theorem ProtectedGuarded.limit (h : ProtectedGuarded r c s t pc) (j : Nat) (lt : (pcAt j).toNat < 0x100100000) :
    (pcAt j).toNat < memoryLimit σ := h.toGuarded.limit j lt

theorem ProtectedGuarded.move (h : ProtectedGuarded r c s t pc) (p : PrivateCursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) : ProtectedGuarded r c s u i :=
  ⟨h.toProtectedWork.move p sp bp,by rw [p.mem,h.stop]⟩

theorem ProtectedGuarded.same (h : ProtectedGuarded r c s t pc) (p : PrivateCursor c t u i)
    (g : gpr u = gpr t) : ProtectedGuarded r c s u i :=
  h.move p (by rw [g]) (by rw [g])

theorem ProtectedGuarded.later (h : ProtectedGuarded r c s t pc) (work : ProtectedWork r c s u i)
    (d : Delta t.external u.external P) (f : Free P 0x100166694 0x100166698) :
    ProtectedGuarded r c s u i := ⟨work,(h.toGuarded.later work.toWork d f).stop⟩

theorem ProtectedGuarded.lib (h : ProtectedGuarded r c s t pc) (p : ProtectedCallResult c t u i (Below t n))
    (bound : n ≤ 200) : ProtectedGuarded r c s u i :=
  ⟨h.toProtectedWork.lib p bound,(h.toGuarded.lib p.toCallResult bound).stop⟩

theorem ProtectedGuarded.store [Separate σ] (h : ProtectedGuarded r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l)
    (away : 0x100166698 ≤ x.toNat) (dest : PrivatePC (pcAt j) := by decide) :
    ProtectedGuarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  obtain ⟨next,rest⟩ := h.toGuarded.store w.toPutBlock ok owner away
  exact ⟨⟨⟨next.toWork,h.guard.join (w.secure ok dest),h.safe,h.away⟩,next.stop⟩,rest⟩

theorem ProtectedGuarded.localStore [Separate σ] (h : ProtectedGuarded r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (p : LocalSlot r s x (n/8))
    (whole : n % 8 = 0 := by decide) (size : n ≤ 128 := by decide)
    (dest : PrivatePC (pcAt j) := by decide) :
    ProtectedGuarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      memLoad u.external x n = value := by
  have ok := h.slot p
  obtain ⟨next,rest⟩ := h.toGuarded.localStore w.toPutBlock p whole size
  exact ⟨⟨⟨next.toWork,h.guard.join (w.secure ok dest),h.safe,h.away⟩,next.stop⟩,rest⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
