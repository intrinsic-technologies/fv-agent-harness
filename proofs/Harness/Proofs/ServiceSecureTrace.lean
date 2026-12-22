import Harness.Proofs.Service.ElfBytes
import Harness.Proofs.Broker.Region

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked.Binary JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

inductive Foreign where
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

def Foreign.pc : Foreign → Nat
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

def Foreign.transport : Foreign → Bool
  | .net_close | .net_connect | .net_setup | .xport_send | .xport_recv => true
  | _ => false

inductive Event (σ : Type) where
  | external (which : Foreign) (before after : X86.State σ)
  | syscall (before after : X86.State σ)

structure Environment (σ : Type) where
  external : Foreign → X86.State σ → X86.State σ → Prop
  syscall : X86.State σ → X86.State σ → Prop

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {env : Environment σ} {evs : List (Event σ)}

inductive Mixed (env : Environment σ) :
    X86.State σ → X86.State σ → List (Event σ) → Prop
  | walk {s t : X86.State σ} (h : Walk s t) : Mixed env s t []
  | external {s t : X86.State σ} {f : Foreign} (ip : s.RIP = pcAt f.pc)
      (step : env.external f s t) : Mixed env s t [.external f s t]
  | syscall {s t : X86.State σ} {i : Nat} (ip : s.RIP = pcAt i) (ready : ReadyToStep s)
      (mapping : Mapped ServiceElf.image s) (pin : Slice ServiceElf.image i [0x0f,0x05])
      (step : env.syscall s t) : Mixed env s t [.syscall s t]
  | join {s t u : X86.State σ} {xs ys : List (Event σ)} (first : Mixed env s t xs) (last : Mixed env t u ys) :
      Mixed env s u (xs ++ ys)

theorem Mixed.prepend (h : Walk s t) (k : Mixed env t u evs) : Mixed env s u evs :=
  Mixed.join (.walk h) k

theorem Mixed.append (h : Mixed env s t evs) (k : Walk t u) : Mixed env s u evs := by
  simpa only [List.append_nil] using h.join (.walk k)

end JobChannel.HTTPS.Agent.ServiceElf.Secure
