import Harness.Proofs.HighAdmitCall
import Harness.Proofs.HighTextFrame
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
open ServiceElf.Transport (CertWalk CertCursor SafeReturn)
open JobChannel.Controller (word)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {x y : Word}
  {P : Nat → Prop} {n i j : Nat} {bs : Bytes} {c : Region}
  {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}

def CertReturns (r : Routine) (s : X86.State σ) (v : History.State × Bytes) : Prop :=
  ∃ t, Body r s t v ∧ CertWalk s t

structure CertWork (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends Work r c s t pc where
  cert : CertWalk s t
  safe : SafeReturn (stackTop s)

theorem certEnter (args : Entry r s state bs) (pin : c.found image)
    (h : CertSaving c s t i true 6) (p : CertCursor c t u pc)
    (sp : gpr u 4 = slotSP s r.slots) (bp : gpr u 5 = slotSP s 1)
    (safe : SafeReturn (stackTop s)) : CertWork r c s u pc :=
  ⟨enter args pin h.toSaving p.toCursor sp bp,h.cert.join p.cert,safe⟩

theorem CertWork.move (h : CertWork r c s t pc) (p : CertCursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) : CertWork r c s u i :=
  ⟨h.toWork.move p.toCursor sp bp,h.cert.join p.cert,h.safe⟩

theorem CertWork.call (h : CertWork r c s t pc) (p : CertCallResult c t u i P)
    (owner : ∀ j, P j → LocalWrite r s j) (keep : KeepsZero t.external u.external) :
    CertWork r c s u i :=
  ⟨h.toWork.call p.toCallResult owner keep,h.cert.join p.cert,h.safe⟩

theorem CertWork.lib (h : CertWork r c s t pc) (p : CertCallResult c t u i (Below t n))
    (bound : n ≤ 200) : CertWork r c s u i :=
  ⟨h.toWork.lib p.toCallResult bound,h.cert.join p.cert,h.safe⟩

theorem CertWork.store [Separate σ] (h : CertWork r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l) :
    CertWork r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  obtain ⟨work,rest⟩ := h.toWork.store w.toPutBlock ok owner
  exact ⟨⟨work,h.cert.join (.one w.cert),h.safe⟩,rest⟩

theorem CertWork.exit (h : CertWork r c s t pc) (p : CertCursor c t u i)
    (sp : gpr u 4 = slotSP s 6) (rax : gpr u 0 = x) (rdx : gpr u 2 = y) :
    CertExit c s u i true 6 t.external x y :=
  ⟨h.toWork.exit p.toCursor sp rax rdx,h.cert.join p.cert,h.safe⟩

structure CertGuarded (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends CertWork r c s t pc where
  stop : memLoad t.external statePtr 32 = 4

theorem CertGuarded.toGuarded (h : CertGuarded r c s t pc) : Guarded r c s t pc :=
  ⟨h.toWork,h.stop⟩

theorem CertGuarded.free (h : CertGuarded r c s t pc) (n : Nat) (lt : n ≤ 200 := by decide) :
    Space t n := h.toGuarded.free n lt

theorem CertGuarded.limit (h : CertGuarded r c s t pc) (j : Nat) (lt : (pcAt j).toNat < 0x100100000) :
    (pcAt j).toNat < memoryLimit σ := h.toGuarded.limit j lt

theorem CertGuarded.move (h : CertGuarded r c s t pc) (p : CertCursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) : CertGuarded r c s u i :=
  ⟨h.toCertWork.move p sp bp,by rw [p.mem,h.stop]⟩

theorem CertGuarded.same (h : CertGuarded r c s t pc) (p : CertCursor c t u i)
    (g : gpr u = gpr t) : CertGuarded r c s u i :=
  h.move p (by rw [g]) (by rw [g])

theorem CertGuarded.later (h : CertGuarded r c s t pc) (work : CertWork r c s u i)
    (d : Delta t.external u.external P) (f : Free P 0x100166694 0x100166698) :
    CertGuarded r c s u i := ⟨work,(h.toGuarded.later work.toWork d f).stop⟩

theorem CertGuarded.lib (h : CertGuarded r c s t pc) (p : CertCallResult c t u i (Below t n))
    (bound : n ≤ 200) : CertGuarded r c s u i :=
  ⟨h.toCertWork.lib p bound,(h.toGuarded.lib p.toCallResult bound).stop⟩

theorem CertGuarded.store [Separate σ] (h : CertGuarded r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l)
    (away : 0x100166698 ≤ x.toNat) :
    CertGuarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  obtain ⟨next,rest⟩ := h.toGuarded.store w.toPutBlock ok owner away
  exact ⟨⟨⟨next.toWork,h.cert.join (.one w.cert),h.safe⟩,next.stop⟩,rest⟩

theorem CertGuarded.localStore [Separate σ] (h : CertGuarded r c s t pc) {value : BitVec n}
    (w : CertPut t u j x value) (p : LocalSlot r s x (n/8))
    (whole : n % 8 = 0 := by decide) (size : n ≤ 128 := by decide) :
    CertGuarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      memLoad u.external x n = value := by
  obtain ⟨next,rest⟩ := h.toGuarded.localStore w.toPutBlock p whole size
  exact ⟨⟨⟨next.toWork,h.cert.join (.one w.cert),h.safe⟩,next.stop⟩,rest⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
