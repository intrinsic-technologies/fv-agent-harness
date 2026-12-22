import Harness.Proofs.ServiceSecureAvailable
import Harness.Proofs.Broker.FillSuffix
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {xs : Bytes} {x : Word} {top used : Nat} {ok : Bool} {es : List (Event σ)}

structure Payload (s : X86.State σ) (x : Word) (xs : Bytes) : Prop where
  bytes : ByteSource s x xs
  fit : x.toNat+xs.length ≤ 2^64
  off : (stackPtr s).toNat ≤ x.toNat ∨
    (0x10016067c ≤ x.toNat ∧ x.toNat + xs.length ≤ 0x1013e7db0)

theorem Payload.move (r : Payload s x xs) (d : Delta s t (stackPtr s).toNat)
    (sp : (stackPtr t).toNat ≤ (stackPtr s).toNat) : Payload t x xs := by
  refine ⟨?_,r.fit,?_⟩
  · rcases r.off with high|buf
    · exact r.bytes.higher d.change high r.fit
    exact ⟨fun i lt => d.change.read (r.bytes.read i lt),d.resident r.bytes.data buf.1 buf.2⟩
  · exact r.off.imp_left (Nat.le_trans sp)

theorem Payload.drop (r : Payload s x xs) (lt : used < xs.length) :
    Payload s (bump x used) (xs.drop used) := by
  have fit := r.fit
  have addr : (bump x used).toNat = x.toNat + used := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have off := r.off
  exact ⟨r.bytes.drop (Nat.le_of_lt lt),by rw [addr,List.length_drop]; omega,
    by rw [addr,List.length_drop]; omega⟩

def part (xs : Bytes) := min xs.length 16384
def writeOK (n : BitVec 32) (xs : Bytes) : Prop := 0 < n.toInt ∧ n.toNat ≤ part xs

structure WriteArgs (s : X86.State σ) (chunk : Bytes) : Prop where
  stream : gpr s 7 = streamAddr
  bytes : ByteSource s (gpr s 6) chunk
  size : (gpr s 2).toNat = chunk.length
  bound : 0 < chunk.length ∧ chunk.length ≤ 16384

structure MbedTlsContract.Write (env : Environment σ) : Prop where
  write : ∀ s chunk, Entry s .mbedtls_ssl_write → WriteArgs s chunk →
    ∃ t, ForeignReturn env .mbedtls_ssl_write s t

structure Attempt (xs : Bytes) (a b s : X86.State σ) : Prop where
  args : WriteArgs s (xs.take (part xs))
  verified : memLoad s.external verifiedAddr 8 = 1
  live : ∃ value, Clock.Response a b value ∧ inTime value.ns (memLoad s.external deadlineAddr 64)
      (memLoad s.external finishByAddr 64) = true

inductive SendTrace : Bytes → List (Event σ) → Nat → Bool → Prop
  | denied (xs : Bytes) : SendTrace xs [] 0 false
  | empty : SendTrace [] [] 0 true
  | expired (xs : Bytes) (a b : X86.State σ) : SendTrace xs [.syscall a b] 0 false
  | failed {xs : Bytes} (a b s t : X86.State σ) (attempt : Attempt xs a b s)
      (failure : ¬writeOK (dword t 0) xs) :
      SendTrace xs [.syscall a b,.external .mbedtls_ssl_write s t] 0 false
  | wrote {xs : Bytes} (a b s t : X86.State σ) {es : List (Event σ)}
      {used : Nat} {ok : Bool} (attempt : Attempt xs a b s) (success : writeOK (dword t 0) xs)
      (rest : SendTrace (xs.drop (dword t 0).toNat) es used ok) :
      SendTrace xs (.syscall a b :: .external .mbedtls_ssl_write s t :: es)
        ((dword t 0).toNat + used) ok

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem SameFlags.byte (h : SameFlags s t) (f : Flag a) :
    memLoad t.external a 8 = memLoad s.external a 8 := by
  apply memLoad_congr
  intro i lt
  have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
  rw [z,BitVec.add_zero,memByte,memByte,h a f]

theorem SendTrace.verified (h : SendTrace xs es used ok) (a b : X86.State σ)
    (mem : Event.external .mbedtls_ssl_write a b ∈ es) :
    memLoad a.external verifiedAddr 8 = 1 := by
  induction h with
  | denied | empty | expired => simp at mem
  | failed _ _ _ _ attempt _ =>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Event.external.injEq] at mem
    rcases mem with h|⟨_,rfl,rfl⟩
    · contradiction
    exact attempt.verified
  | wrote _ _ _ _ attempt _ _ ih =>
    simp only [List.mem_cons,Event.external.injEq] at mem
    rcases mem with h|⟨_,rfl,rfl⟩|more
    · contradiction
    · exact attempt.verified
    · exact ih more

structure Sent (env : Environment σ) (s t : X86.State σ) (xs : Bytes) (ok : Bool) : Prop where
  path : ∃ es used, Mixed env s t es ∧ SendTrace xs es used ok
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : Delta s t (stackPtr s).toNat
  flags : SameFlags s t
  answer : gpr t 0 = if ok then 1 else 0
  gated : ok = true → memLoad s.external verifiedAddr 8 = 1
  denied : memLoad s.external verifiedAddr 8 ≠ 1 → Walk s t

end JobChannel.HTTPS.Agent.ServiceElf.Secure
