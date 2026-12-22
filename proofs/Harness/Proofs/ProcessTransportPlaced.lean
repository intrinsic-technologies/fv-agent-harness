import Harness.Proofs.ProcessTransportStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

def little {n : Nat} (x : BitVec n) : Bytes :=
  List.ofFn fun i : Fin (n/8) => storedByte x i.val

@[simp] theorem little_length {n : Nat} (x : BitVec n) : (little x).length = n/8 :=
  List.length_ofFn

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ}
    {i j n : Nat} {x y : Word} {a b : Bytes} {v : BitVec n}

structure Placed (s t : X86.State σ) (x : Word) (bs : Bytes) : Prop where
  path : CertWalk s t
  delta : Binary.Change s t x.toNat (x.toNat+bs.length)
  data : Resident t.external x bs
  fits : x.toNat + bs.length ≤ 2^64

theorem placed [Separate σ] (w : PacketStore s t j x v) (small : n ≤ 128 := by decide) :
    Placed s t x (little v) := by
  refine ⟨CertWalk.one w.cert,by rw [little_length]; exact w.change,?_,?_⟩
  · exact w.bytes small (little_length v) (by intro i hi; simp [little])
  · rw [little_length]
    exact Nat.le_trans w.access.low MemoryLayout.limit_le

theorem Placed.before (h : Placed t u x a) (p : CertPath s t i) : Placed s u x a :=
  ⟨p.walk.join h.path,(Binary.Change.still p.mem).then h.delta,h.data,h.fits⟩

theorem Placed.after (h : Placed s t x a) (p : CertPath t u i) : Placed s u x a :=
  ⟨h.path.join p.walk,h.delta.then (.still p.mem),by rw [p.mem]; exact h.data,h.fits⟩

theorem Placed.append (fst : Placed s t x a) (snd : Placed t u y b)
    (adj : y.toNat = x.toNat + a.length) : Placed s u x (a ++ b) := by
  have small := y.isLt
  have fit := snd.fits
  have addr : bump x a.length = y := by
    apply BitVec.eq_of_toNat_eq
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  refine ⟨fst.path.join snd.path,?_,?_,by rw [List.length_append]; omega⟩
  · rw [List.length_append]
    exact (fst.delta.expand (Nat.le_refl _) (by omega)).then
      (snd.delta.expand (by omega) (by omega))
  · apply (snd.delta.resident fst.data (by omega) (Nat.le_of_lt small)).append
    rw [addr]
    exact snd.data

end JobChannel.HTTPS.Agent.ServiceElf.Transport
