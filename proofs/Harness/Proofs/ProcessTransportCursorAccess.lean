import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Broker.Linked

def NetRange (x : Word) (n : Nat) : Prop :=
  0x10002e000 ≤ x.toNat ∧ x.toNat + n ≤ 0x100060128

instance (x : Word) (n : Nat) : Decidable (NetRange x n) := by
  unfold NetRange
  infer_instance

theorem NetRange.part {x : Word} {n i k : Nat} (h : NetRange x n) (le : i+k ≤ n) :
    NetRange (bump x i) k := by
  unfold NetRange at *
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {lo hi : Nat}

structure GlobalAccess (s : X86.State σ) : Prop where
  read : ∀ {x n}, NetRange x n → DataReadable s x n
  write : ∀ {x n}, NetRange x n → DataWritable s x n
  rmw : ∀ {x n}, NetRange x n → DataModel.Accessible .Memory_Read_Modify_Write s.external x n
  rxRead : ∀ {x : Word} {n : Nat}, (0x10005f910 ≤ x.toNat ∧ x.toNat+n ≤ 0x100070000) →
    DataReadable s x n
  slice : ∀ {u : X86.State σ} {x n i k}, DataWritable u x n → i+k ≤ n →
    DataReadable u (bump x i) k ∧ DataWritable u (bump x i) k

theorem GlobalAccess.part (h : GlobalAccess s) {x : Word} {n i k : Nat}
    (w : DataWritable s x n) (le : i+k ≤ n) :
    DataReadable s (bump x i) k ∧ DataWritable s (bump x i) k :=
  h.slice w le

theorem GlobalAccess.keep (h : GlobalAccess s) (d : Binary.Change s t lo hi) :
    GlobalAccess t :=
  ⟨fun ok => d.read (h.read ok),fun ok => d.write (h.write ok),fun ok => d.rights (h.rmw ok),
    fun ok => d.read (h.rxRead ok),h.slice⟩

theorem GlobalAccess.same (h : GlobalAccess s) (eq : t.external = s.external) :
    GlobalAccess t :=
  h.keep (Binary.Change.still (lo := 0) (hi := 0) eq)

theorem GlobalAccess.sndbuf (h : GlobalAccess s) {i n : Nat}
    (le : i + n ≤ JobChannel.Network.TCP.capacity) :
    DataReadable s (bump Global.sndbuf i) n ∧ DataWritable s (bump Global.sndbuf i) n := by
  have a := (show NetRange Global.sndbuf JobChannel.Network.TCP.capacity by decide).part le
  exact ⟨h.read a,h.write a⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
