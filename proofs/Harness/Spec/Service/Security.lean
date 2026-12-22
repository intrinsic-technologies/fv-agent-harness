import Harness.Spec.Images.Service
import Harness.Spec.Service.Slot
import Harness.Spec.Service.Http
import Harness.Spec.Controller.Slot
import Harness.Spec.Channel.Wire
import Harness.Spec.Agent.ControllerConfig

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Spec.ServiceSecurity

open X86 X86.Machine X86.Helpers
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.Machine
open JobChannel (Bytes le32)
open JobChannel.Startup
open JobChannel.HTTPS.Agent
open Harness.Spec.ServiceSlot
open Harness.Spec.Controller (Usable SlotReadyToStep SlotChange)
open scoped Harness.Spec.Controller JobChannel.Startup.Virtual

abbrev deadlineAddr : Word := 0x100060118
abbrev finishByAddr : Word := 0x100060120
abbrev verifiedAddr : Word := 0x100060128
abbrev startedAddr : Word := 0x10006012c
abbrev arenaAddr : Word := 0x100060130
abbrev arenaSize : Nat := 0x100000
abbrev streamAddr : Word := 0x100160130
abbrev versionAddr : Word := 0x10016013c
abbrev configAddr : Word := 0x1001602c0
abbrev rootsAddr : Word := 0x100160390
abbrev connectedAddr : Word := 0x100160678
abbrev inBuf : Word := 0x10016067c
abbrev inEnd : Nat := 0x10016467c
abbrev lineBuf : Word := 0x100164690
abbrev hostAddr : Word := 0x100027156
abbrev alpnAddr : Word := 0x1000271ea
abbrev protocolsAddr : Word := 0x10002e030
abbrev dataStart : Nat := 0x10002e000
abbrev globalEnd : Nat := 0x103ef1000
abbrev endText : Nat := 0x100003000
abbrev sizeAddr : Word := dstAddr + 8
abbrev keyAddr : Word := bump dstAddr 12

def hostBytes : Bytes := deployment.host ++ [0]

def alpnBytes : Bytes := "http/1.1".toUTF8.data.toList ++ [0]

/-- GTS Root R1 DER certificate at `.rodata` offset `0x27900`. -/
def root1Bytes : Bytes :=
  (List.range 1371).map fun i => Harness.Spec.Images.Service.atOffset (0x28900 + i)

/-- The selected second trust anchor occupies the 525-byte slot at offset `0x27e60`. -/
def root4Bytes : Bytes :=
  deployment.anchor

def slotCpu (r : KernelRun) (k : Nat) : SlotCPU :=
  lifted (Window.view SlotHome SlotPages) (r.state k).cpu

/-- Callee-saved registers `RBX, RBP, R12..R15`. -/
def preservedRegs : List Reg := [3, 5, 12, 13, 14, 15]

def Kept (s t : SlotCPU) : Prop :=
  ∀ r ∈ preservedRegs, gpr t r = gpr s r

def SlotReadable (s : SlotCPU) (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ Virtual.ceiling ∧ Usable s.external x n

def SlotWritable (s : SlotCPU) (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ Virtual.ceiling ∧ Usable s.external x n

structure ByteSource (s : SlotCPU) (x : Word) (bs : Bytes) : Prop where
  read : ∀ i, i < bs.length → SlotReadable s (bump x i) 1
  data : Resident s.external x bs

/-- `endText` is the end of the executable segment. -/
structure WritableRange (s : SlotCPU) (x : Word) (n : Nat) : Prop where
  start : endText ≤ x.toNat
  bound : x.toNat + n ≤ 2 ^ 64
  bytes : ∀ i, i < n → SlotWritable s (bump x i) 1

def TableWord (s : SlotCPU) (x val : Word) : Prop :=
  SlotReadable s x 8 ∧ memLoad s.external x 64 = val

structure CStringAt (s : SlotCPU) (x : Word) (bs : Bytes) : Prop where
  src : ByteSource s x (bs ++ [0])
  clean : 0 ∉ bs

def inTime (now deadline finishBy : Word) : Bool :=
  now != 0 && now.toNat < deadline.toNat && now.toNat < finishBy.toNat

/-- Application buffers, pinned policy tables, deadline words, and launch page. -/
def Protected (a : Word) : Prop :=
  (0x10016067c ≤ a.toNat ∧ a.toNat < 0x1013e7db0) ∨
  (0x10002e010 ≤ a.toNat ∧ a.toNat < 0x10002e078) ∨
  (0x100060118 ≤ a.toNat ∧ a.toNat < 0x100060128) ∨
  (0x103ef0000 ≤ a.toNat ∧ a.toNat < 0x103ef1000)

def ReadProtected (a : Word) : Prop :=
  (inEnd ≤ a.toNat ∧ a.toNat < 0x1013e7db0) ∨
  (0x10002e010 ≤ a.toNat ∧ a.toNat < 0x10002e078) ∨
  (0x100060118 ≤ a.toNat ∧ a.toNat < 0x100060128) ∨
  (0x103ef0000 ≤ a.toNat ∧ a.toNat < 0x103ef1000)

/-- Flags owned by `service.elf` rather than Mbed TLS. -/
def ServiceFlag (a : Word) : Prop :=
  a = verifiedAddr ∨ a = connectedAddr ∨ a = startedAddr

/-- `arenaAddr` is the 1 MiB Mbed TLS memory-buffer heap arena. -/
def ZeroArena (m : SlotMem) : Prop :=
  ∀ i, i < arenaSize → PhysicalMemory.read m (bump arenaAddr i) = some 0

structure ServiceDelta (s t : SlotCPU) (high : Nat) : Prop where
  change : SlotChange s t dataStart high
  keep : ∀ a, Protected a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

structure ServiceReadDelta (s t : SlotCPU) (high : Nat) : Prop where
  change : SlotChange s t dataStart high
  keep : ∀ a, ReadProtected a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

def CleanupArgs (f : SecureForeign) (s : SlotCPU) : Prop :=
  match f with
  | .mbedtls_ssl_close_notify | .mbedtls_ssl_free => gpr s 7 = streamAddr
  | .mbedtls_ssl_config_free => gpr s 7 = configAddr
  | .mbedtls_x509_crt_free => gpr s 7 = rootsAddr
  | .mbedtls_psa_crypto_free | .mbedtls_memory_buffer_alloc_free | .net_close => True
  | .mbedtls_platform_zeroize => gpr s 7 = arenaAddr ∧ gpr s 6 = BitVec.ofNat 64 arenaSize
  | _ => False

inductive SetupOp where
  | arena | stream | config | roots | crypto | defaults | r1 | r4 | auth | chain | rng | protocols
  | setup | hostname | bio | network | connect | handshake | verify | peer | negotiated
  deriving DecidableEq, Repr

def SetupOp.fn : SetupOp → SecureForeign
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

/-- Destination structure passed to `net_setup`: 6-byte NIC MAC from the access record plus
configured local and peer addresses, gateway MAC, and physical TCP port. -/
def NetDestination (s : SlotCPU) : Prop :=
  let x := gpr s 7
  (∃ mac, ByteSource s dstAddr mac ∧ mac.length = 6 ∧ Resident s.external x mac) ∧
  memLoad s.external (x + 6) 16 = Harness.Spec.Deployment.routerPrefix ∧
  memLoad s.external (x + 8) 64 = Harness.Spec.Deployment.middleWord ∧
  memLoad s.external (x + 16) 64 = Harness.Spec.Deployment.lastWord

def SetupOp.input (op : SetupOp) (s : SlotCPU) : Prop :=
  match op with
  | .arena => gpr s 7 = arenaAddr ∧ gpr s 6 = 0x100000
  | .stream | .handshake | .peer | .negotiated => gpr s 7 = streamAddr
  | .config => gpr s 7 = configAddr
  | .roots => gpr s 7 = rootsAddr
  | .crypto => True
  | .defaults => gpr s 7 = configAddr ∧ gpr s 6 = 0 ∧ gpr s 2 = 0 ∧ gpr s 1 = 0
  | .r1 => gpr s 7 = rootsAddr ∧ gpr s 6 = 0x100027900 ∧
      gpr s 2 = BitVec.ofNat 64 root1Bytes.length ∧ ByteSource s 0x100027900 root1Bytes
  | .r4 => gpr s 7 = rootsAddr ∧ gpr s 6 = 0x100027e60 ∧
      gpr s 2 = BitVec.ofNat 64 root4Bytes.length ∧ ByteSource s 0x100027e60 root4Bytes
  | .auth => gpr s 7 = configAddr ∧ gpr s 6 = 2 ∧ memLoad s.external configAddr 64 = 0x30400000304
  | .chain => gpr s 7 = configAddr ∧ gpr s 6 = rootsAddr ∧ gpr s 2 = 0
  | .rng => gpr s 7 = configAddr ∧ gpr s 6 = pcAt 0x1615 ∧ gpr s 2 = 0
  | .protocols => gpr s 7 = configAddr ∧ gpr s 6 = protocolsAddr ∧
      TableWord s protocolsAddr alpnAddr ∧ TableWord s (protocolsAddr + 8) 0 ∧
      ByteSource s alpnAddr alpnBytes
  | .setup => gpr s 7 = streamAddr ∧ gpr s 6 = configAddr
  | .hostname => gpr s 7 = streamAddr ∧ gpr s 6 = hostAddr ∧ ByteSource s hostAddr hostBytes
  | .bio => gpr s 7 = streamAddr ∧ gpr s 6 = 0 ∧ gpr s 2 = pcAt 0x1630 ∧
      gpr s 1 = pcAt 0x1685 ∧ gpr s 8 = 0
  | .network => NetDestination s
  | .connect => gpr s 7 = 10000
  | .verify => gpr s 7 = streamAddr ∧ memLoad s.external versionAddr 32 = 0x304

/-- The return condition that `service.elf` checks for success. -/
def SetupOp.success (op : SetupOp) (t : SlotCPU) : Prop :=
  match op with
  | .crypto | .defaults | .r1 | .r4 | .protocols | .setup | .hostname | .connect
  | .handshake | .verify => dword t 0 = 0
  | .peer => gpr t 0 ≠ 0
  | .negotiated => gpr t 0 ≠ 0 ∧ ByteSource t (gpr t 0) alpnBytes
  | _ => True

def ReturnedName (t : SlotCPU) : Prop :=
  gpr t 0 ≠ 0 → ∃ name, CStringAt t (gpr t 0) name ∧
    (gpr t 0).toNat + (name ++ [0]).length ≤ globalEnd

structure WriteArgs (s : SlotCPU) (chunk : Bytes) : Prop where
  stream : gpr s 7 = streamAddr
  bytes : ByteSource s (gpr s 6) chunk
  size : (gpr s 2).toNat = chunk.length
  bound : 0 < chunk.length ∧ chunk.length ≤ 16384

structure ReadArgs (s : SlotCPU) : Prop where
  stream : gpr s 7 = streamAddr
  out : gpr s 6 = inBuf
  len : gpr s 2 = 16384
  space : WritableRange s inBuf 16384

def readCountOK (n : BitVec 32) : Prop :=
  0 < n.toInt ∧ n.toNat ≤ 16384

/-- Call order enforced by `secure_start`. -/
def setupOrder : List SetupOp :=
  [.arena, .stream, .config, .roots, .crypto, .defaults, .r1, .r4, .auth, .chain, .rng, .protocols,
   .setup, .hostname, .bio, .network, .connect, .handshake]

def confirmation : List SetupOp := [.verify, .peer, .negotiated]

def sensitive (i : Nat) : Prop :=
  (dstAddr.toNat ≤ i ∧ i < dstEnd) ∨ (srcAddr.toNat ≤ i ∧ i < srcEnd)

structure KeyLive (s : SlotCPU) (key : Option Bytes) : Prop where
  page : Contains s.external srcAddr 4096 (fun _ => 0)
  rejected : key = none → Contains s.external dstAddr 1036 (fun _ => 0)
  active : ∀ bs, key = some bs → 1 ≤ bs.length ∧ bs.length ≤ 1024 ∧
    Resident s.external sizeAddr (le32 bs.length) ∧ Resident s.external keyAddr bs ∧
    ∃ mac, Resident s.external dstAddr mac ∧ mac.length = 6

/-- Base of `post`'s 1408-byte local stack buffer. -/
def localBase (s : SlotCPU) : Word := stackPtr s - 1496

end Harness.Spec.ServiceSecurity
