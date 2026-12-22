import Harness.Proofs.Broker.ReturnFrame
import Harness.Proofs.Broker.WriteCode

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

structure Offer where
  fd : Word32
  data : Bytes
  accepted : Bytes
  deriving Repr, DecidableEq

def offer (fd : Word32) (data : Bytes) (rs : List Harness.Outcome) : Offer :=
  ⟨fd,data,(Harness.transfer data rs).sent⟩

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n : Nat}
  {origin last : X86.State σ} {fd : Word32} {raw body : Bytes}
  {rs : List Harness.Outcome} {log : List Offer} {ra : Word}

structure Giving (s : X86.State σ) (fd : Word32) (raw : Bytes) : Prop where
  ip : s.RIP = pcAt 0x128
  port : dword s 7 = fd
  len : (dword s 2).toNat = raw.length
  resident : Resident s.external (gpr s 6) raw

structure Writer (s t : X86.State σ) (raw : Bytes) (rs : List Harness.Outcome) : Prop where
  ip : s.RIP = pcAt 0x128
  len : (dword s 2).toNat = raw.length
  resident : Resident s.external (gpr s 6) raw
  abi : Returned s t floor
  returned : (Harness.transfer raw rs).status ≠ .waiting
  status : dword t 0 = 1 ↔ (Harness.transfer raw rs).status = .complete

def IsWriter (code : Region) :=
  (pcAt 0x128).toNat < (pcAt code.base).toNat ∧
    (pcAt code.base).toNat + code.bytes.length ≤ 0x100000515

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem resident_eq {m : σ} {addr : Word} (a : Resident m addr raw) (b : Resident m addr body)
    (size : raw.length = body.length) : raw = body := by
  apply List.ext_getElem size
  intro i l r
  exact Option.some.inj ((a i l).symm.trans (b i r))

omit [PhysicalMemory σ] in
theorem IsWriter.external (valid : IsWriter code) (ip : s.RIP = pcAt 0x128) :
    ¬ Member code s := by
  rw [Member,ip]
  exact fun hit => Nat.not_lt_of_le hit.1 valid.1

omit [PhysicalMemory σ] in
theorem IsWriter.back (valid : IsWriter code) (toLoop : inside s) :
    ¬ Member code s :=
  fun hit => Nat.not_lt_of_le (Nat.le_trans valid.2 toLoop.1) hit.2

omit [PhysicalMemory σ] in
theorem noTransfer (toLoop : inside s) (ip : s.RIP = pcAt 0x128) : False := by
  rw [inside,ip] at toLoop
  exact (by decide : ¬ (0x100000515 ≤ (pcAt 0x128).toNat)) toLoop.1

end

end Binary

end JobChannel.Broker.Linked
