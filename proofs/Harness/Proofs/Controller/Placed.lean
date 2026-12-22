import Harness.Proofs.Controller.Image
import Harness.Proofs.Broker.CopyState
import Harness.Proofs.Broker.Fill
import Harness.Proofs.Broker.Decode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}

structure Placed (img : ByteArray) (s : X86.State σ) (i : Nat) : Prop where
  image : EntryImage img
  small : fileSize img ≤ 4096
  mapped : Mapped img s
  wide : 0x100100000 ≤ memoryLimit σ
  ready : ReadyToStep s
  rip : s.RIP = pcAt i

theorem Placed.site (h : Placed img s i) (f : code.found img) : Site code s i :=
  found h.image h.mapped f h.ready h.rip h.wide

theorem Placed.advance (h : Placed img s i) (path : Compiled.Cursor code s t j) : Placed img t j := by
  refine ⟨h.image,h.small,?_,h.wide,path.ready,path.rip⟩
  intro k lt
  rw [path.mem]
  exact h.mapped k lt

theorem Placed.same (h : Placed img s i) (mem : t.external = s.external)
    (ready : ReadyToStep t) (ip : t.RIP = pcAt j) : Placed img t j := by
  refine ⟨h.image,h.small,?_,h.wide,ready,ip⟩
  intro k lt
  rw [mem]
  exact h.mapped k lt

variable [DataModel σ]

theorem Placed.modified [Separate σ] (h : Placed img s i) (ch : Binary.Change s t lo hi)
    (above : 0x100001000 ≤ lo) (ready : ReadyToStep t) (ip : t.RIP = pcAt j) :
    Placed img t j := by
  refine ⟨h.image,h.small,?_,h.wide,ready,ip⟩
  apply (ch.expand above (Nat.le_refl _)).mapped h.mapped _ (by decide)
  rw [h.image.2.2.2.2.1]
  have small := h.small
  change 0x100000000 + fileSize img ≤ 0x100001000
  omega

structure Span (s : X86.State σ) (x : Word) (n : Nat) : Prop where
  bound : x.toNat + n ≤ 2^64
  bytes : ∀ i, i < n → DataWritable s (bump x i) 1

theorem Span.move (h : Span s x n) (ch : Binary.Change s t lo hi) :
    Span t x n := ⟨h.bound,fun i ok => ch.write (h.bytes i ok)⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem bumpNat (h : x.toNat+i < 2^64) : (bump x i).toNat = x.toNat + i := by
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Span.part (h : Span s x n) (fit : i+j ≤ n) (valid : x.toNat+i < 2^64) :
    Span s (bump x i) j := by
  refine ⟨by rw [bumpNat valid]; have := h.bound; omega,?_⟩
  intro k lt
  rw [← bump_add]
  exact h.bytes _ (by omega)

end JobChannel.Controller
