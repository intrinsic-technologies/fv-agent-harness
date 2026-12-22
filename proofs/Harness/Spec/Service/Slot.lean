import Kernel.Spec.PageTable
import Kernel.Spec.Machine.Virtual
import Harness.Spec.Platform.UserFrame
import Harness.Spec.Service.Main

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace Harness.Spec.ServiceSlot

open X86.Machine (PhysicalMemory Ram)
open Kernel.Spec.Layout (c6iMetalLayout)
open Kernel.Spec.PageTable (privatePage)
open Kernel.Spec.Machine (gpr)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent

abbrev Word := BitVec 64

abbrev Reg := BitVec 5

def bump (a : Word) (n : Nat) : Word :=
  a + BitVec.ofNat 64 n

/-- `JobChannel.Startup.entry` is `0x100000000`. -/
def pcAt (n : Nat) : Word :=
  JobChannel.Startup.entry + BitVec.ofNat 64 n

/-- Launch page in slot zero (`4096` bytes). -/
abbrev srcAddr : Word := 0x103ef0000

/-- Service access record in slot zero (`1036` bytes). -/
abbrev dstAddr : Word := 0x100de79a4

abbrev srcEnd : Nat := 0x103ef1000

abbrev dstEnd : Nat := 0x100de7db0

abbrev access : Word := 0x100de79a4

abbrev accessSize : Nat := 0x40c

def Contains {σ : Type} [PhysicalMemory σ] (mem : σ) (x : Word) (n : Nat) (f : Nat → UInt8) :
    Prop :=
  ∀ i, i < n → PhysicalMemory.read mem (bump x i) = some (f i)

def Resident {σ : Type} [PhysicalMemory σ] (m : σ) (a : Word) (b : Bytes) : Prop :=
  ∀ i (h : i < b.length), PhysicalMemory.read m (bump a i) = some b[i]

inductive SecureForeign where
  | net_setup
  | net_connect
  | net_close
  | xport_send
  | xport_recv
  | mbedtls_memory_buffer_alloc_init
  | mbedtls_memory_buffer_alloc_free
  | mbedtls_platform_zeroize
  | psa_generate_random
  | mbedtls_psa_crypto_free
  | psa_crypto_init
  | mbedtls_ssl_read
  | mbedtls_ssl_write
  | mbedtls_ssl_close_notify
  | mbedtls_ssl_init
  | mbedtls_ssl_setup
  | mbedtls_ssl_conf_authmode
  | mbedtls_ssl_conf_rng
  | mbedtls_ssl_set_bio
  | mbedtls_ssl_conf_ca_chain
  | mbedtls_ssl_set_hostname
  | mbedtls_ssl_conf_alpn_protocols
  | mbedtls_ssl_get_alpn_protocol
  | mbedtls_ssl_get_verify_result
  | mbedtls_ssl_get_peer_cert
  | mbedtls_ssl_handshake
  | mbedtls_ssl_free
  | mbedtls_ssl_config_init
  | mbedtls_ssl_config_defaults
  | mbedtls_ssl_config_free
  | mbedtls_x509_crt_parse_der_nocopy
  | mbedtls_x509_crt_init
  | mbedtls_x509_crt_free
  deriving DecidableEq, Repr

/-- Relative PCs in the linked `service.elf`. -/
def SecureForeign.pc : SecureForeign → Nat
  | .net_setup => 0x27d
  | .net_connect => 0x2a3
  | .net_close => 0xba6
  | .xport_send => 0xc22
  | .xport_recv => 0xddc
  | .mbedtls_memory_buffer_alloc_init => 0x10f7b
  | .mbedtls_memory_buffer_alloc_free => 0x11390
  | .mbedtls_platform_zeroize => 0x122c4
  | .psa_generate_random => 0x153ff
  | .mbedtls_psa_crypto_free => 0x15737
  | .psa_crypto_init => 0x157a5
  | .mbedtls_ssl_read => 0x1e105
  | .mbedtls_ssl_write => 0x1e309
  | .mbedtls_ssl_close_notify => 0x1e3b3
  | .mbedtls_ssl_init => 0x1ebaa
  | .mbedtls_ssl_setup => 0x1ebbb
  | .mbedtls_ssl_conf_authmode => 0x1ee09
  | .mbedtls_ssl_conf_rng => 0x1ee13
  | .mbedtls_ssl_set_bio => 0x1ee21
  | .mbedtls_ssl_conf_ca_chain => 0x1ee37
  | .mbedtls_ssl_set_hostname => 0x1ef09
  | .mbedtls_ssl_conf_alpn_protocols => 0x1efe4
  | .mbedtls_ssl_get_alpn_protocol => 0x1f04b
  | .mbedtls_ssl_get_verify_result => 0x1f058
  | .mbedtls_ssl_get_peer_cert => 0x1f09f
  | .mbedtls_ssl_handshake => 0x1f153
  | .mbedtls_ssl_free => 0x1f189
  | .mbedtls_ssl_config_init => 0x1f26f
  | .mbedtls_ssl_config_defaults => 0x1f280
  | .mbedtls_ssl_config_free => 0x1f324
  | .mbedtls_x509_crt_parse_der_nocopy => 0x2504b
  | .mbedtls_x509_crt_init => 0x260f5
  | .mbedtls_x509_crt_free => 0x26106

def SecureForeign.transport : SecureForeign → Bool
  | .net_close | .net_connect | .net_setup | .xport_send | .xport_recv => true
  | _ => false

inductive CodePort where
  | requestHead
  | requestData
  | replyHead
  | replyData
  | failure
  deriving DecidableEq, Repr

/-- Relative PCs of the pipe `SYSCALL` instructions in `service.elf`. -/
def CodePort.site : CodePort → Nat
  | .requestHead => 0x4a03
  | .requestData => 0x4a66
  | .replyHead => 0x4b54
  | .replyData => 0x4b89
  | .failure => 0x4c53

def apart (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ 2 ^ 64 ∧ (x.toNat + n ≤ dstAddr.toNat ∨ dstEnd ≤ x.toNat) ∧
    (x.toNat + n ≤ srcAddr.toNat ∨ srcEnd ≤ x.toNat)

def ClearPage {σ : Type} [PhysicalMemory σ] (s : X86.State σ) : Prop :=
  Contains s.external srcAddr 4096 (fun _ => 0)

omit deployment in
private theorem slotHome_before :
    JobChannel.Startup.RingThree.rootFrame c6iMetalLayout 0 + 35 ≤
      JobChannel.Startup.RingThree.firstFrame c6iMetalLayout 0 := by
  decide

omit deployment in
private theorem slotHome_small :
    JobChannel.Startup.RingThree.firstFrame c6iMetalLayout 0 +
      JobChannel.Startup.Window.pages ≤ 2 ^ 36 := by
  decide

abbrev SlotHome : JobChannel.Startup.Window.Home :=
  ⟨JobChannel.Startup.RingThree.rootFrame c6iMetalLayout 0,
   JobChannel.Startup.RingThree.firstFrame c6iMetalLayout 0,
   slotHome_before, slotHome_small⟩

/-- Pages below 0x13e9 hold the ELF load segments; 0x3ef0 to 0x3ff0 is the 1 MiB stack. -/
def SlotPages (i : Nat) : Bool :=
  decide (i < 0x13e9 ∨ 0x3ef0 ≤ i ∧ i < 0x3ff0)

abbrev SlotMem : Type := JobChannel.Startup.Virtual.Slot SlotHome SlotPages

abbrev SlotCPU : Type := X86.State SlotMem

end Harness.Spec.ServiceSlot
