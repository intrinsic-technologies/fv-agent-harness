import Harness.Proofs.ProcessResultsValidate
import Harness.Proofs.ProcessResultsReset
import Harness.Proofs.ProcessResultsEpilogue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness Harness.Spec.Headline
open ToolsEffects (body2000)
open ToolsElf (utfCode)
variable {s t : CPU} {f : Frame} {xs : Bytes} {ok : Bool}

def rawReply (f : Frame) (o : ResultIO.Observation) : Bool × Bytes :=
  match Tools.prepare f with
  | some a => ResultIO.formatted a o
  | none => (false, literal "tools: invalid arguments or path denied")

theorem reply_eq (f : Frame) (o : ResultIO.Observation) :
    ResultIO.reply f o = ResultIO.finish (rawReply f o).1 (rawReply f o).2 := by
  unfold ResultIO.reply rawReply
  cases Tools.prepare f with
  | none =>
    change (⟨0x81, literal "tools: invalid arguments or path denied"⟩ : Frame) =
      ResultIO.finish false (literal "tools: invalid arguments or path denied")
    decide +kernel
  | some a => rfl

inductive Assembled (s : CPU) (xs : Bytes) : Prop
  | fit : PartialReply s xs → 0 < xs.length → Assembled s xs
  | overflow : Descriptor s → memLoad s.external 0x10000c018 32 ≠ 0 →
      resultMax < xs.length → Assembled s xs

theorem Assembled.same (h : Assembled s xs) (eq : t.external = s.external) :
    Assembled t xs := by
  cases h with
  | fit buf pos => exact .fit (buf.same eq) pos
  | overflow d flag over =>
    exact .overflow ⟨by rw [eq]; exact d.image,by rw [eq]; exact d.ptr,by rw [eq]; exact d.cap⟩
      (by rw [eq]; exact flag) over

theorem Assembled.descriptor (h : Assembled s xs) : Descriptor s := by
  cases h with
  | fit buf _ => exact buf.descriptor
  | overflow d _ _ => exact d

def SameArgv (s t : CPU) : Prop :=
  ∀ a ∈ [0xc0a0,0xc0a8,0xc0b0], memLoad t.external (pcAt a) 64 =
    memLoad s.external (pcAt a) 64

structure SavedSlots (s t : CPU) : Prop where
  sp : stackPtr t = stackPtr s
  slots : ∀ off : Nat, 0x98 ≤ off → off ≤ 0x108 →
    memLoad t.external (stackPtr t + BitVec.ofNat 64 off) 64 =
      memLoad s.external (stackPtr s + BitVec.ofNat 64 off) 64
  template : SameArgv s t

structure Output (s t : CPU) (result : Bool × Bytes) : Prop extends SavedSlots s t where
  site : Binary.Site body2000 t 0x2085
  buf : Assembled t result.2
  success : (dword t 15 != 0) = result.1

def InvalidText : Prop :=
  ∀ {s : CPU} {xs : Bytes}, Binary.Site utfCode s 0x2f5 → ReplyBuffer s xs → text xs = false →
    ∃ t, ToolsTrace.Cursor utfCode s t 0x1cb ∧ gpr t 5 = gpr s 5 ∧
      gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12

end JobChannel.HTTPS.Agent.ProcessResults
