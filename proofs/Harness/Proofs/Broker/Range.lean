import Harness.Proofs.Broker.MoveMemory
import Harness.Proofs.Broker.PutByte

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}

structure WritableRange (s : X86.State σ) (x : Word) (n : Nat) : Prop where
  start : endText ≤ x.toNat
  bound : x.toNat + n ≤ 2^64
  bytes : ∀ i, i < n → DataWritable s (bump x i) 1

theorem WritableRange.move (h : WritableRange s x n) (ch : Change s t lo hi) :
    WritableRange t x n := ⟨h.start,h.bound,fun i ok => ch.write (h.bytes i ok)⟩

theorem WritableRange.address (h : WritableRange s x n) (lt : i < n) :
    (bump x i).toNat = x.toNat + i := by
  have := h.bound
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem WritableRange.slice (h : WritableRange s x n) (fit : i+j ≤ n) (valid : x.toNat+i < 2^64) :
    WritableRange s (bump x i) j := by
  have addr : (bump x i).toNat = x.toNat+i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  refine ⟨by rw [addr]; have := h.start; omega,by rw [addr]; have := h.bound; omega,?_⟩
  intro k lt
  rw [← bump_add]
  exact h.bytes _ (by omega)

theorem Position.apart [Separate σ] (p : Position img s i n vs) (ch : Change s t lo hi)
    (base : endText ≤ lo) (apart : hi ≤ floor ∨ (stackPtr s).toNat + 8*vs.length ≤ lo)
    (ok : ReadyToStep t) (ip : t.RIP = pcAt j) (sp : stackPtr t = stackPtr s) :
    Position img t j n vs := by
  rcases apart with lower|above
  · exact p.restore ch base (Nat.le_trans lower p.bank.free.low) ok ip sp
  exact ⟨p.file,p.file.next p.mapped ch base,p.wide,ok,ip,⟨by rw [sp]; exact p.bank.free.move ch,by rw [sp]; exact Mover.upperBelow ch p.bank.used above⟩⟩

theorem afterByte [Separate σ] {v : BitVec 8} {k : Nat}
    (h : Position img s i n vs) (st : PutByte s t j (bump x k) v)
    (r : WritableRange s x hi) (lt : k < hi)
    (away : x.toNat+hi ≤ floor ∨ (stackPtr s).toNat+8*vs.length ≤ x.toNat) :
    Position img t j n vs := by
  have addr := r.address lt
  exact h.apart st.change (by have := r.start; omega) (by omega) st.ready st.rip (congrFun st.regs 4)

end Binary

end JobChannel.Broker.Linked
