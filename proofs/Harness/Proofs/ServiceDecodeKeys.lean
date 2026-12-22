import Harness.Proofs.ServiceDecodeUnpackOps
import Harness.Proofs.ServiceDecodeRemember

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields

def keys : List Bytes := [
    literal "status",literal "output",literal "error",literal "incomplete_details",
    literal "object",literal "id",literal "model",literal "usage",
    literal "latency_ms",literal "type",literal "role",literal "content",
    literal "summary",literal "encrypted_content",literal "call_id",literal "name",
    literal "arguments",literal "text",literal "annotations",literal "logprobs"]

def extra : List Bytes := [
    literal "created_at",literal "completed_at",literal "store",literal "background",
    literal "parallel_tool_calls",literal "billing",literal "conversation",literal "metadata",
    literal "instructions",literal "max_output_tokens",literal "max_tool_calls",literal "previous_response_id",
    literal "prompt",literal "prompt_cache_key",literal "prompt_cache_retention",literal "reasoning",
    literal "safety_identifier",literal "service_tier",literal "text",literal "temperature",
    literal "tool_choice",literal "top_logprobs",literal "top_p",literal "truncation",
    literal "user"]

def masks : List Nat := [
    32,48,128,400,
    384,2,18,18,
    28,48,48,24,
    18,24,24,18,
    24,24,2,112,
    10,48,112,24,
    24]

def key (i : Nat) := keys[i]?.getD []
def metadata (i : Nat) := extra[i]?.getD []
def mask (i : Nat) := masks[i]?.getD 0
def keyAt (i : Nat) := 0x292f0 + i*20
def extraAt (i : Nat) := 0x29480 + i*28

structure CName (a : Nat) (bs : Bytes) : Prop where
  pin : RoSlice a (bs ++ [0])
  clean : 0 ∉ bs

instance (a : Nat) (bs : Bytes) : Decidable (CName a bs) :=
  decidable_of_iff (RoSlice a (bs ++ [0]) ∧ 0 ∉ bs) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.pin,h.clean⟩⟩

omit [Bindings] in
theorem toolsName : CName 0x270fa (literal "tools") := by decide +kernel

omit [Bindings] in
theorem keyName (h : i < 20) : CName (keyAt i) (key i) := by
  exact (show ∀ j : Fin 20, CName (keyAt j.val) (key j.val) by decide +kernel) ⟨i,h⟩

omit [Bindings] in
theorem extraName (h : i < 25) : CName (extraAt i) (metadata i) := by
  exact (show ∀ j : Fin 25, CName (extraAt j.val) (metadata j.val) by decide +kernel) ⟨i,h⟩

omit [Bindings] in
theorem maskBytes (h : i < 25) : RoSlice (extraAt i + 24) (le32 (mask i)) ∧ mask i < 2^32 := by
  exact (show ∀ j : Fin 25, RoSlice (extraAt j.val + 24) (le32 (mask j.val)) ∧
    mask j.val < 2^32 by decide +kernel) ⟨i,h⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
