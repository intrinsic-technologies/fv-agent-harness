import Harness.Proofs.ServiceDecodeUtfScalar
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

variable {items : List Item} {item : Item} {num : Nat}

structure Input (s : X86.State σ) (raw : Bytes) : Prop where
  source : Resident s.external rawBase raw
  len : dword s 6 = BitVec.ofNat 32 raw.length
  positive : 0 < raw.length
  bound : raw.length ≤ 4194304
  utf : text raw = true

structure DocumentStart (s t : X86.State σ) (raw : Bytes) : Prop extends InReply s t 0x3173 0 where
  input : Input s raw
  reset : Cleared t.external
  zero : gpr t 15 = 0
  base : gpr t 14 = rawBase
  model : gpr t 13 = modelBase
  out : gpr t 1 = batchBase
  sizeReg : gpr t 11 = BitVec.ofNat 64 raw.length

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem InReply.rawBytes (p : InReply s t pc n) (src : Resident s.external rawBase raw)
    (le : raw.length ≤ 4194304) : ByteSource t rawBase raw := by
  have := p.args.depth
  have := p.size
  have base : rawBase.toNat = 0x100fe7db0 := rfl
  refine ⟨?_,p.total.bytes src (by omega) (by unfold ReplyWrites Spills; intros; omega)⟩
  intro i lt
  have := rawAt_nat (i := i) (by omega)
  exact p.loaded.read (.inl (by change 0x100fe7db0 ≤ (rawAt i).toNat ∧
    (rawAt i).toNat + 1 ≤ 0x1013e7db0; omega))

omit [StackModel σ] in
theorem InReply.constants (p : InReply s t pc n) (ro : Constants s.external) :
    Constants t.external := by
  have := p.args.depth
  exact ro.move p.total (by unfold ReplyWrites Spills; intros; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
