import Harness.Proofs.ServiceHttpKey
import Harness.Proofs.ServiceElfDecimalFrame
import Harness.Proofs.ServiceSecureFlow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Buffer (Appended)

theorem decimalPositive (n : Nat) : 0 < (decimal n).length := by
  rw [decimal]
  split
  · exact Nat.zero_lt_succ _
  · rw [List.length_append,List.length_singleton]; omega

theorem assemble (key : Bytes) (n : Nat) :
    ((((bearer ++ key) ++ lengthLabel) ++ decimal n) ++ separator) = header key n := by
  simp only [header,suffix,lengthLabel,separator,List.append_assoc]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v : X86.State σ} {pre xs key : Bytes}
    {i j k m n lo hi : Nat}

def Scratch (s : X86.State σ) : Prop :=
  ∀ x : Word, (stackPtr s).toNat ≤ x.toNat + 34 → x.toNat + 27 < (stackPtr s).toNat →
    DataReadable s x 1 ∧ DataWritable s x 1

theorem Scratch.move (r : Scratch s) (ch : Binary.Change s t lo hi)
    (sp : stackPtr t = stackPtr s) : Scratch t := by
  intro x a b
  rw [sp] at a b
  exact ⟨ch.read (r x a b).1,ch.write (r x a b).2⟩

structure KeyCopy (s u t : X86.State σ) (key : Bytes) : Prop where
  walk : Walk s u
  target : u.RIP = pcAt 0x190
  ptr : gpr u 6 = keyPtr
  length : (gpr u 2).toNat = key.length
  src : ByteSource u keyPtr key
  app : Appended u t (pcAt 0x1b28) (descriptor s) (stackPtr s) (used bearer) key

structure Built (s t : X86.State σ) (key : Bytes) (n : Nat) : Prop where
  step : HeaderStep s t 0x1b58 (header key n)
  desc : gpr t 13 = descriptor t
  length : gpr t 12 = BitVec.ofNat 64 n
  copy : ∃ a u b, HeaderStep s a 0x1b14 bearer ∧ KeyCopy a u b key ∧
    HeaderStep b t 0x1b58 (header key n)

variable [StackModel σ] [Separate σ]

structure SendingHeader (s t u : X86.State σ) (key : Bytes) (n : Nat) : Prop where
  built : Built s t key n
  walk : Walk s u
  point : Secure.Point u 0x16fd 13 [pcAt 0x1bbb]
  change : HeaderChange s u
  sp : stackPtr u + 8 = stackPtr s
  dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  fixed : ∀ r ∈ ([3,5,14,15] : List Reg), gpr u r = gpr s r
  count : gpr u 12 = BitVec.ofNat 64 n
  pointer : gpr u 7 = stackPtr s
  payload : ByteSource u (gpr u 7) (header key n)
  len : (gpr u 6).toNat = (header key n).length
  fit : (gpr u 7).toNat + (header key n).length ≤ 2^64
  off : (stackPtr u).toNat ≤ (gpr u 7).toNat

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
