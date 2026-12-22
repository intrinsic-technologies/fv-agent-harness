import Harness.Proofs.Controller.DriveSaved
import Harness.Proofs.Controller.DriveFixed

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem six (rbx : gpr t 3 = gpr s 3) (r12 : gpr t 12 = gpr s 12)
    (r13 : gpr t 13 = gpr s 13) (r14 : gpr t 14 = gpr s 14)
    (r15 : gpr t 15 = gpr s 15) (rbp : gpr t 5 = gpr s 5) : Fixed s t := by
  intro reg ok
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with h | h | h | h | h | h <;> subst reg <;> assumption

theorem prepareRestore (p : At img s i sp) (c : Compiled.Cursor code s t j)
    (depth : stackPtr t = sp+8) (saved : Upper s (sp+8) vs)
    (free : floor ≤ (sp+8).toNat := by decide) : FrameAt img t j 0 vs := by
  refine ⟨p.point.advance c,?_⟩
  constructor <;> rw [depth]
  · exact free
  · exact saved.move (Binary.Change.still (lo := 0) (hi := (sp+8).toNat) c.mem) (Nat.le_refl _)

structure Closed (img : ByteArray) (origin s t : X86.State σ) (j : Nat)
    (sp v : Word) : Prop where
  point : Placed img t j
  route : Compiled.incoming (pcAt j) = 0 → CheckedTravel s t
  eq : t.external = s.external
  depth : stackPtr t = sp
  regs : Fixed origin t
  value : gpr t 0 = v

end Writing

end JobChannel.Controller
