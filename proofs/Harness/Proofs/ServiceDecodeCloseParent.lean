import Harness.Proofs.ServiceDecodeCloseFinish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

structure Parent (s t : X86.State σ) (pc n i j d : Nat) (xs : Bytes) : Prop
    extends Core s t pc n j xs where
  ctr : Counters s t.external n i
  depth : gpr t 15 = BitVec.ofNat 64 (d+1)
  more : d+1 < 64
  rawReg : gpr t 2 = rawBase

theorem Parent.later (p : Parent s t pc n i j d xs) (q : Cursor reduceCode t u next)
    (same : ∀ r, r = 5 ∨ r = 4 ∨ r = 3 ∨ r = 0 ∨ r = 9 ∨ r = 10 ∨ r = 14 ∨
      r = 13 ∨ r = 1 ∨ r = 11 ∨ r = 15 ∨ r = 2 → gpr u r = gpr t r) :
    Parent s u next n i j d xs := by
  refine ⟨p.toCore.later q ?_,by rw [q.mem]; exact p.ctr,
    (same 15 (by decide)).trans p.depth,p.more,(same 2 (by decide)).trans p.rawReg⟩
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide)

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
