import Harness.Proofs.FamilyChoice
import Harness.Proofs.ServiceSecurePolicy
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open _root_.Harness.Spec.Deployment (middleWord lastWord routerPrefix)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

inductive SetupOp where
  | arena | stream | config | roots | crypto | defaults | r1 | r4 | auth | chain | rng | protocols
  | setup | hostname | bio | network | connect | handshake | verify | peer | negotiated

def SetupOp.fn : SetupOp → Foreign
  | .arena => .mbedtls_memory_buffer_alloc_init
  | .stream => .mbedtls_ssl_init
  | .config => .mbedtls_ssl_config_init
  | .roots => .mbedtls_x509_crt_init
  | .crypto => .psa_crypto_init
  | .defaults => .mbedtls_ssl_config_defaults
  | .r1 | .r4 => .mbedtls_x509_crt_parse_der_nocopy
  | .auth => .mbedtls_ssl_conf_authmode
  | .chain => .mbedtls_ssl_conf_ca_chain
  | .rng => .mbedtls_ssl_conf_rng
  | .protocols => .mbedtls_ssl_conf_alpn_protocols
  | .setup => .mbedtls_ssl_setup
  | .hostname => .mbedtls_ssl_set_hostname
  | .bio => .mbedtls_ssl_set_bio
  | .network => .net_setup
  | .connect => .net_connect
  | .handshake => .mbedtls_ssl_handshake
  | .verify => .mbedtls_ssl_get_verify_result
  | .peer => .mbedtls_ssl_get_peer_cert
  | .negotiated => .mbedtls_ssl_get_alpn_protocol

def Destination (s : X86.State σ) : Prop :=
  let x := gpr s 7
  (∃ mac, ByteSource s accessAddr mac ∧ mac.length = 6 ∧ Resident s.external x mac) ∧
  memLoad s.external (x + 6) 16 = routerPrefix ∧
  memLoad s.external (x + 8) 64 = middleWord ∧
  memLoad s.external (x + 16) 64 = lastWord

def SetupOp.input (op : SetupOp) (s : X86.State σ) : Prop :=
  match op with
  | .arena => gpr s 7 = arenaAddr ∧ gpr s 6 = 0x100000
  | .stream | .handshake | .peer | .negotiated => gpr s 7 = streamAddr
  | .config => gpr s 7 = configAddr
  | .roots => gpr s 7 = rootsAddr
  | .crypto => True
  | .defaults => gpr s 7 = configAddr ∧ gpr s 6 = 0 ∧ gpr s 2 = 0 ∧ gpr s 1 = 0
  | .r1 => gpr s 7 = rootsAddr ∧ gpr s 6 = 0x100027900 ∧
      gpr s 2 = BitVec.ofNat 64 root1.length ∧ ByteSource s 0x100027900 root1
  | .r4 => gpr s 7 = rootsAddr ∧ gpr s 6 = 0x100027e60 ∧
      gpr s 2 = BitVec.ofNat 64 root4.length ∧ ByteSource s 0x100027e60 root4
  | .auth => gpr s 7 = configAddr ∧ gpr s 6 = 2 ∧ memLoad s.external configAddr 64 = 0x30400000304
  | .chain => gpr s 7 = configAddr ∧ gpr s 6 = rootsAddr ∧ gpr s 2 = 0
  | .rng => gpr s 7 = configAddr ∧ gpr s 6 = pcAt 0x1615 ∧ gpr s 2 = 0
  | .protocols => gpr s 7 = configAddr ∧ gpr s 6 = Secure.protocols ∧
      TableWord s Secure.protocols alpnAddr ∧ TableWord s (Secure.protocols+8) 0 ∧
      ByteSource s alpnAddr alpn
  | .setup => gpr s 7 = streamAddr ∧ gpr s 6 = configAddr
  | .hostname => gpr s 7 = streamAddr ∧ gpr s 6 = hostAddr ∧ ByteSource s hostAddr host
  | .bio => gpr s 7 = streamAddr ∧ gpr s 6 = 0 ∧ gpr s 2 = pcAt 0x1630 ∧
      gpr s 1 = pcAt 0x1685 ∧ gpr s 8 = 0
  | .network => Destination s
  | .connect => gpr s 7 = 10000
  | .verify => gpr s 7 = streamAddr ∧ memLoad s.external versionAddr 32 = 0x304

def SetupOp.success (op : SetupOp) (t : X86.State σ) : Prop :=
  match op with
  | .crypto | .defaults | .r1 | .r4 | .protocols | .setup | .hostname | .connect
  | .handshake | .verify => dword t 0 = 0
  | .peer => gpr t 0 ≠ 0
  | .negotiated => gpr t 0 ≠ 0 ∧ ByteSource t (gpr t 0) alpn
  | _ => True

def ReturnedName (t : X86.State σ) : Prop :=
  gpr t 0 ≠ 0 → ∃ name, ToolsArgs.CStringAt t (gpr t 0) name ∧
    (gpr t 0).toNat + (name ++ [0]).length ≤ globalEnd

structure NetTransportContract.Connect (env : Environment σ) : Prop where
  invoke : ∀ (op : SetupOp) s, op.fn.transport = true → Entry s op.fn → op.input s →
    ∃ t, ForeignReturn env op.fn s t

inductive Matched : List SetupOp → List (Event σ) → Prop
  | nil : Matched [] []
  | cons (op : SetupOp) (s t : X86.State σ) {ops : List SetupOp} {es : List (Event σ)}
      (args : op.input s) (ok : op.success t) (tail : Matched ops es) :
      Matched (op :: ops) (.external op.fn s t :: es)

def setupOrder : List SetupOp :=
  [.arena,.stream,.config,.roots,.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,.protocols,
    .setup,.hostname,.bio,.network,.connect,.handshake]

def confirmation : List SetupOp := [.verify,.peer,.negotiated]

/-- Largest representable deadline allowing nanosecond waits to be rounded up to
milliseconds without overflow. The limit depends only on the clock representation. -/
abbrev clockMax : Word := ~~~(999999 : Word)

def VerifiedTrace (s t : X86.State σ) (es : List (Event σ)) : Prop :=
  ∃ a b c d e f init final first wall last,
    es = [.syscall a b,.syscall c d] ++ init ++ [.syscall e f] ++ final ∧
    Clock.Response a b first ∧ Wall.Response c d wall ∧ Clock.Response e f last ∧
    Matched setupOrder init ∧ Matched confirmation final ∧
    memLoad s.external startedAddr 8 = 0 ∧ first.ns ≠ 0 ∧
    (Wall.seconds wall).msb = false ∧ first.ns.toNat + 30000000000 + 999999 < 2^64 ∧
    memLoad t.external finishByAddr 64 =
      (if memLoad s.external finishByAddr 64 = 0 then clockMax
        else memLoad s.external finishByAddr 64) ∧
    first.ns.toNat < (memLoad t.external finishByAddr 64).toNat ∧
    memLoad t.external deadlineAddr 64 = first.ns + 30000000000 ∧
    inTime last.ns (memLoad t.external deadlineAddr 64) (memLoad t.external finishByAddr 64) = true

structure Started (env : Environment σ) (s t : X86.State σ) (ok : Bool) : Prop where
  path : ∃ es, Mixed env s t es ∧ es ≠ [] ∧ (ok = true → VerifiedTrace s t es)
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : StartDelta s t (stackPtr s).toNat
  answer : gpr t 0 = if ok then 1 else 0
  verified : memLoad t.external verifiedAddr 8 = if ok then 1 else memLoad s.external verifiedAddr 8
  started : ok = true → memLoad t.external startedAddr 8 = 1
  connected : ok = true → memLoad t.external connectedAddr 8 = 1
  arena : ZeroArena s.external → memLoad t.external startedAddr 8 = 1 ∨ ZeroArena t.external
  clockMaxKept : memLoad s.external finishByAddr 64 ≠ 0 →
    memLoad t.external finishByAddr 64 = memLoad s.external finishByAddr 64

end JobChannel.HTTPS.Agent.ServiceElf.Secure
