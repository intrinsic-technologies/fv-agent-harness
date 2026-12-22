import Harness.Proofs.ServiceDecodeUnpackFirst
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
variable {bits : BitVec 32} {ks : List Nat} {obj : Nat} {f : Index}
  {v : Member} {vs : List Member}

structure ObjectInput (m : σ) (obj kind : Nat) (vs : List Member) : Prop where
  small : obj ≤ 65536
  bound : kind < 32
  tag : field32 m (cell obj 0) kind
  object : kind = 1 → ∃ stop, Header m obj stop 1 ∧ Members m stop (obj+1) vs

def unpack (obj kind : Nat) (vs : List Member) : Option Index :=
  if kind = 1 then reduce obj empty vs else none

theorem unpack_run [Separate σ] [StackModel σ]
    (h : Binary.Site unpackCode s 0x43fb) (args : Args s)
    (arg : dword s 7 = BitVec.ofNat 32 obj)
    (data : ObjectInput s.external obj n vs) :
    ∃ t, Result s t (unpack obj n vs) := by
  have entry := start h args data.small arg data.tag data.bound
  unfold unpack
  split
  · next objTag =>
    rw [ite_eq_left objTag] at entry
    obtain ⟨a,pa⟩ := entry
    obtain ⟨stop,root,tail⟩ := data.object objTag
    obtain ⟨b,pb⟩ := initFields pa
    have guard := checkFirst pb root arg
    split at guard
    · next more =>
      obtain ⟨c,pc,base,pos⟩ := guard
      obtain ⟨d,pd⟩ := firstMember pc base pos
      exact outerLoop pd root arg tail more
    · next done =>
      have eq := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      rw [eq,reduce]
      exact guard
  · next ne =>
    rw [ite_eq_right ne] at entry
    exact entry

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
