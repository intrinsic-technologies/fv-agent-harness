import Harness.Proofs.ServiceSecureSend
import Harness.Proofs.ServiceSecureReadStack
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

abbrev inBuf : Word := 0x10016067c
abbrev inEnd : Nat := 0x10016467c

def ReadProtected (a : Word) := (inEnd ≤ a.toNat ∧ a.toNat < 0x1013e7db0) ∨
  (0x10002e010 ≤ a.toNat ∧ a.toNat < 0x10002e078) ∨
  (0x100060118 ≤ a.toNat ∧ a.toNat < 0x100060128) ∨
  (0x103ef0000 ≤ a.toNat ∧ a.toNat < 0x103ef1000)

structure ReadDelta (s t : X86.State σ) (high : Nat) : Prop where
  change : Binary.Change s t dataStart high
  keep : ∀ a, ReadProtected a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

variable {xs : Bytes} {high : Nat} {ra : Word}

theorem Delta.forRead (h : Delta s t high) : ReadDelta s t high :=
  ⟨h.change,fun a ok => h.keep a (by unfold ReadProtected inEnd at ok; unfold Protected; omega)⟩

theorem ReadDelta.join (h : ReadDelta s t high) (k : ReadDelta t u high) : ReadDelta s u high :=
  ⟨h.change.then k.change,fun a ok => (k.keep a ok).trans (h.keep a ok)⟩

theorem ReadDelta.widen {top : Nat} (h : ReadDelta s t high) (le : high ≤ top) :
    ReadDelta s t top := ⟨h.change.expand (Nat.le_refl _) le,h.keep⟩

theorem ReadDelta.resident {x : Word} (h : ReadDelta s t high)
    (src : Resident s.external x xs) (lo : inEnd ≤ x.toNat)
    (hi : x.toNat+xs.length ≤ 0x1013e7db0) : Resident t.external x xs := by
  intro i lt
  have addr : (bump x i).toNat = x.toNat+i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [h.keep _ (.inl (by omega))]
  exact src _ lt

theorem Point.afterRead [Separate σ] (p : Point s i n vs) (d : ReadDelta s t (stackPtr s).toNat)
    (r : ReadyToStep t) (ip : t.RIP = pcAt j) (sp : stackPtr t = stackPtr s) :
    Point t j n vs :=
  ⟨⟨p.toFrame.next d.change (by decide),p.wide,r,ip,p.bank.next sp d.change (Nat.le_refl _)⟩,
    by rw [sp]; exact p.high,p.acc.next d.change⟩

def countOK (n : BitVec 32) := 0 < n.toInt ∧ n.toNat ≤ 16384

structure ReadArgs (s : X86.State σ) : Prop where
  stream : gpr s 7 = streamAddr
  out : gpr s 6 = inBuf
  len : gpr s 2 = 16384
  space : WritableRange s inBuf 16384

structure ReadReturn (env : Environment σ) (s t : X86.State σ) : Prop where
  event : env.external .mbedtls_ssl_read s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : ReadDelta s t (stackPtr s).toNat
  flags : SameFlags s t
  bytes : countOK (dword t 0) → ∃ xs, Resident t.external inBuf xs ∧ xs.length = (dword t 0).toNat

structure MbedTlsContract.Read (env : Environment σ) : Prop where
  read : ∀ s, Entry s .mbedtls_ssl_read → ReadArgs s → ∃ t, ReadReturn env s t

def LiveSample (a b s : X86.State σ) : Prop :=
  ∃ value, Clock.Response a b value ∧ inTime value.ns (memLoad s.external deadlineAddr 64)
    (memLoad s.external finishByAddr 64) = true

inductive ReadTrace : List (Event σ) → Bytes → Prop
  | denied : ReadTrace [] []
  | expired (a b : X86.State σ) : ReadTrace [.syscall a b] []
  | failed (a b s t : X86.State σ) (args : ReadArgs s) (live : LiveSample a b s)
      (bad : ¬countOK (dword t 0)) :
      ReadTrace [.syscall a b,.external .mbedtls_ssl_read s t] []
  | checked (a b s t c d : X86.State σ) (args : ReadArgs s) (live : LiveSample a b s)
      (raw : Bytes) (valid : countOK (dword t 0)) (resident : Resident t.external inBuf raw)
      (size : raw.length = (dword t 0).toNat)
      (value : Clock.Reading) (clock : Clock.Response c d value) :
      ReadTrace [.syscall a b,.external .mbedtls_ssl_read s t,.syscall c d]
        (if inTime value.ns (memLoad t.external deadlineAddr 64)
          (memLoad t.external finishByAddr 64) then raw else [])

end JobChannel.HTTPS.Agent.ServiceElf.Secure
