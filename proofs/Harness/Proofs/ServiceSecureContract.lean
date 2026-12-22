import Harness.Proofs.ServiceSecureTrace
import Harness.Proofs.ServiceLaunchFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

abbrev deadlineAddr : Word := 0x100060118
abbrev finishByAddr : Word := 0x100060120
abbrev verifiedAddr : Word := 0x100060128
abbrev startedAddr : Word := 0x10006012c
abbrev arenaAddr : Word := 0x100060130
abbrev arenaSize : Nat := 0x100000
abbrev streamAddr : Word := 0x100160130
abbrev configAddr : Word := 0x1001602c0
abbrev rootsAddr : Word := 0x100160390
abbrev connectedAddr : Word := 0x100160678
abbrev dataStart : Nat := 0x10002e000
abbrev globalEnd : Nat := 0x103ef1000

def Protected (a : Word) : Prop :=
  (0x10016067c ≤ a.toNat ∧ a.toNat < 0x1013e7db0) ∨
  (0x10002e010 ≤ a.toNat ∧ a.toNat < 0x10002e078) ∨
  (0x100060118 ≤ a.toNat ∧ a.toNat < 0x100060128) ∨
  (0x103ef0000 ≤ a.toNat ∧ a.toNat < 0x103ef1000)

def Flag (a : Word) : Prop := a = verifiedAddr ∨ a = connectedAddr ∨ a = startedAddr

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {high : Nat}

def ZeroArena (m : σ) : Prop :=
  ∀ i, i < arenaSize → PhysicalMemory.read m (bump arenaAddr i) = some 0

structure Delta (s t : X86.State σ) (high : Nat) : Prop where
  change : Binary.Change s t dataStart high
  keep : ∀ a, Protected a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

theorem Delta.same (e : t.external = s.external) : Delta s t high :=
  ⟨.still e,fun a _ => by rw [e]⟩

theorem Delta.join (h : Delta s t high) (k : Delta t u high) : Delta s u high :=
  ⟨h.change.then k.change,fun a ok => (k.keep a ok).trans (h.keep a ok)⟩

theorem Delta.widen {larger : Nat} (h : Delta s t high) (le : high ≤ larger) :
    Delta s t larger := ⟨h.change.expand (Nat.le_refl _) le,h.keep⟩

theorem Delta.stack {lo hi : Nat} (ch : Binary.Change s t lo hi)
    (away : globalEnd ≤ lo) (under : hi ≤ high) : Delta s t high := by
  refine ⟨ch.expand (Nat.le_trans (by decide : dataStart ≤ globalEnd) away) under,?_⟩
  intro a ok
  unfold Protected at ok
  unfold globalEnd at away
  exact ch.other a (by omega)

theorem Delta.flag {a : Word} (ch : Binary.Change s t a.toNat (a.toNat+1))
    (flag : Flag a) (above : globalEnd ≤ high) : Delta s t high := by
  have bounds : dataStart ≤ a.toNat ∧ a.toNat+1 ≤ globalEnd ∧ ¬Protected a := by
    rcases flag with rfl|rfl|rfl <;> unfold Protected <;> decide
  refine ⟨ch.expand bounds.1 (Nat.le_trans bounds.2.1 above),?_⟩
  intro b ok
  have ne : b.toNat ≠ a.toNat := fun eq => bounds.2.2 ((BitVec.eq_of_toNat_eq eq) ▸ ok)
  exact ch.other _ (by omega)

theorem Delta.resident {x : Word} {bs : Bytes} (h : Delta s t high)
    (src : Resident s.external x bs) (lo : 0x10016067c ≤ x.toNat)
    (hi : x.toNat+bs.length ≤ 0x1013e7db0) : Resident t.external x bs := by
  intro i lt
  have addr : (bump x i).toNat = x.toNat+i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [h.keep _ (.inl (by omega))]
  exact src _ lt

structure Entry (s : X86.State σ) (f : Foreign) : Prop where
  ready : ReadyToStep s
  rip : s.RIP = pcAt f.pc
  read : DataReadable s (stackPtr s) 8
  valid : (stackTop s).toNat < memoryLimit σ
  stack : globalEnd ≤ (stackPtr s).toNat

structure ForeignReturn (env : Environment σ) (f : Foreign) (s t : X86.State σ) : Prop where
  event : env.external f s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : Delta s t (stackPtr s).toNat
  flags : ∀ a, Flag a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

def CleanupArgs (f : Foreign) (s : X86.State σ) : Prop :=
  match f with
  | .mbedtls_ssl_close_notify | .mbedtls_ssl_free => gpr s 7 = streamAddr
  | .mbedtls_ssl_config_free => gpr s 7 = configAddr
  | .mbedtls_x509_crt_free => gpr s 7 = rootsAddr
  | .mbedtls_psa_crypto_free | .mbedtls_memory_buffer_alloc_free | .net_close => True
  | .mbedtls_platform_zeroize => gpr s 7 = arenaAddr ∧ gpr s 6 = BitVec.ofNat 64 arenaSize
  | _ => False

structure MbedTlsContract (env : Environment σ) : Prop where
  cleanup : ∀ (f : Foreign) (s : X86.State σ), f.transport = false →
    Entry s f → CleanupArgs f s →
    ∃ t, ForeignReturn env f s t ∧ (f = .mbedtls_platform_zeroize → ZeroArena t.external)

structure NetTransportContract (env : Environment σ) : Prop where
  close : ∀ s, Entry s .net_close → ∃ t, ForeignReturn env .net_close s t

end JobChannel.HTTPS.Agent.ServiceElf.Secure
