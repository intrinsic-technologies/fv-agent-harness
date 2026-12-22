import Harness.Proofs.ProcessResultsOutput
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (resultMax literal)

inductive Accum (s : CPU) (xs : Bytes) : Prop
  | fit : PartialReply s xs → Accum s xs
  | full : Descriptor s → memLoad s.external 0x10000c008 64 = 16384 →
      memLoad s.external 0x10000c018 32 ≠ 0 → resultMax < xs.length → Accum s xs

variable {s t : CPU} {xs : Bytes}

theorem Accum.partial (h : Accum s xs) (le : xs.length ≤ resultMax) : PartialReply s xs := by
  cases h with
  | fit buf => exact buf
  | full _ _ _ over => exact False.elim (Nat.not_lt.mpr le over)

theorem Accum.assembled (h : Accum s xs) (pos : 0 < xs.length) : Assembled s xs := by
  cases h with
  | fit buf => exact .fit buf pos
  | full d _ flag over => exact .overflow d flag over

theorem Accum.descriptor (h : Accum s xs) : Descriptor s := by
  cases h with
  | fit buf => exact buf.descriptor
  | full d _ _ _ => exact d

theorem Accum.same (h : Accum s xs) (eq : t.external = s.external) : Accum t xs := by
  cases h with
  | fit buf => exact .fit (buf.same eq)
  | full d count flag over =>
    exact .full ⟨by rw [eq]; exact d.image,by rw [eq]; exact d.ptr,by rw [eq]; exact d.cap⟩
      (by rw [eq]; exact count) (by rw [eq]; exact flag) over

def libraryWrites (s : CPU) (i : Nat) :=
  Spills s 6 i ∨ SpanAt replyBufferAddr 16384 i ∨ SpanAt 0x10000c008 8 i ∨ SpanAt 0x10000c018 4 i

structure LibraryReturn (s t : CPU) (ret : Nat) (xs : Bytes) : Prop where
  route : Route s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt ret
  buf : Accum t xs
  frame : Changed s.external t.external (libraryWrites s)
  keep : Keep s t [0,1,2,6,7,8,9,10,11]

def DecimalCall (pc : Nat) (digits : Word → Bytes) : Prop :=
  ∀ {s a : CPU} {xs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → ToolsTrace.Pushed s a pc (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ digits (gpr s 6))

def SignedDecimal := DecimalCall 0x1330 (fun v => literal (toString v.toInt))

end JobChannel.HTTPS.Agent.ProcessResults
