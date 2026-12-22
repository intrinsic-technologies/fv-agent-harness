import Harness.Proofs.ServiceSecureFlow
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ServiceHttpCpu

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

theorem Point.here (p : Point s i n vs) : At s i := ⟨p.mapped,p.ready,p.wide,p.rip⟩

variable [Separate σ]

theorem afterPath (p : Point s i n vs) (h : Http.Cpu.Path s t j) (sp : stackPtr t = stackPtr s)
    (keep : Kept s t) : Point t j n vs ∧ Stable env s t :=
  ⟨p.after (.same h.mem) h.ready h.ip sp,
    ⟨⟨⟨[],.walk h.walk⟩,sp,.same h.mem⟩,keep,flags_same h.mem⟩⟩

variable [StackModel σ] (tls : MbedTlsContract env) (net : NetTransportContract env)
include tls net

theorem notify (p : Point s 0x1857 (n+1) vs) :
    ∃ u, Point u 0x1863 (n+1) vs ∧ Stable env s u := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op1857 p.wide) 0x185e 7 streamAddr
    (pinned1857 p.wide) p.rip rfl rfl
  obtain ⟨q,pre⟩ := afterPath (env := env) p pa
    (by change gpr a 4 = gpr s 4; rw [ga]; rfl) (by
      intro r hr
      have safe : ∀ j ∈ preserved, j ≠ 7 := by decide
      have h := safe r hr
      rw [ga]
      simp only [setReg,h,ite_false])
  obtain ⟨t,call⟩ := q.here.call q.bank.room Foreign.mbedtls_ssl_close_notify.pc
    0x1863 0x1cb50 (pinned185e p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_ssl_close_notify) q call (by decide) tls net (by
    change gpr t 7 = streamAddr
    rw [call.keep 7 (by decide),ga]; rfl)
  exact ⟨u,post,pre.join run⟩

theorem disconnect (p : Point s 0x1873 (n+1) vs) :
    ∃ u, Point u 0x1878 (n+1) vs ∧ Stable env s u := by
  obtain ⟨t,call⟩ := p.here.call p.bank.room Foreign.net_close.pc
    0x1878 0xfffff32e (pinned1873 p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .net_close) p call (by decide) tls net trivial
  exact ⟨u,post,run⟩

theorem freeStream (p : Point s 0x1880 (n+1) vs) :
    ∃ u, Point u 0x188c (n+1) vs ∧ Stable env s u := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op1880 p.wide) 0x1887 7 streamAddr
    (pinned1880 p.wide) p.rip rfl rfl
  obtain ⟨q,pre⟩ := afterPath (env := env) p pa
    (by change gpr a 4 = gpr s 4; rw [ga]; rfl) (by
      intro r hr
      have safe : ∀ j ∈ preserved, j ≠ 7 := by decide
      have h := safe r hr
      rw [ga]
      simp only [setReg,h,ite_false])
  obtain ⟨t,call⟩ := q.here.call q.bank.room Foreign.mbedtls_ssl_free.pc
    0x188c 0x1d8fd (pinned1887 p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_ssl_free) q call (by decide) tls net (by
    change gpr t 7 = streamAddr
    rw [call.keep 7 (by decide),ga]; rfl)
  exact ⟨u,post,pre.join run⟩

theorem freeConfig (p : Point s 0x188c (n+1) vs) :
    ∃ u, Point u 0x1898 (n+1) vs ∧ Stable env s u := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op188c p.wide) 0x1893 7 configAddr
    (pinned188c p.wide) p.rip rfl rfl
  obtain ⟨q,pre⟩ := afterPath (env := env) p pa
    (by change gpr a 4 = gpr s 4; rw [ga]; rfl) (by
      intro r hr
      have safe : ∀ j ∈ preserved, j ≠ 7 := by decide
      have h := safe r hr
      rw [ga]
      simp only [setReg,h,ite_false])
  obtain ⟨t,call⟩ := q.here.call q.bank.room Foreign.mbedtls_ssl_config_free.pc
    0x1898 0x1da8c (pinned1893 p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_ssl_config_free) q call (by decide) tls net (by
    change gpr t 7 = configAddr
    rw [call.keep 7 (by decide),ga]; rfl)
  exact ⟨u,post,pre.join run⟩

theorem freeRoots (p : Point s 0x1898 (n+1) vs) :
    ∃ u, Point u 0x18a4 (n+1) vs ∧ Stable env s u := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op1898 p.wide) 0x189f 7 rootsAddr
    (pinned1898 p.wide) p.rip rfl rfl
  obtain ⟨q,pre⟩ := afterPath (env := env) p pa
    (by change gpr a 4 = gpr s 4; rw [ga]; rfl) (by
      intro r hr
      have safe : ∀ j ∈ preserved, j ≠ 7 := by decide
      have h := safe r hr
      rw [ga]
      simp only [setReg,h,ite_false])
  obtain ⟨t,call⟩ := q.here.call q.bank.room Foreign.mbedtls_x509_crt_free.pc
    0x18a4 0x24862 (pinned189f p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_x509_crt_free) q call (by decide) tls net (by
    change gpr t 7 = rootsAddr
    rw [call.keep 7 (by decide),ga]; rfl)
  exact ⟨u,post,pre.join run⟩

theorem freePsa (p : Point s 0x18a4 (n+1) vs) :
    ∃ u, Point u 0x18a9 (n+1) vs ∧ Stable env s u := by
  obtain ⟨t,call⟩ := p.here.call p.bank.room Foreign.mbedtls_psa_crypto_free.pc
    0x18a9 0x13e8e (pinned18a4 p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_psa_crypto_free) p call (by decide) tls net trivial
  exact ⟨u,post,run⟩

theorem freeAllocator (p : Point s 0x18a9 (n+1) vs) :
    ∃ u, Point u 0x18ae (n+1) vs ∧ Stable env s u := by
  obtain ⟨t,call⟩ := p.here.call p.bank.room Foreign.mbedtls_memory_buffer_alloc_free.pc
    0x18ae 0xfae2 (pinned18a9 p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,_⟩ := invoke (f := .mbedtls_memory_buffer_alloc_free) p call (by decide) tls net trivial
  exact ⟨u,post,run⟩

theorem zeroize (p : Point s 0x18ae (n+1) vs) :
    ∃ u, Point u 0x18bf (n+1) vs ∧ Stable env s u ∧ ZeroArena u.external := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op18ae p.wide) 0x18b5 7 arenaAddr
    (pinned18ae p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op18b5 p.wide) 0x18ba 6 0x100000
    (pinned18b5 p.wide) pa.ip rfl rfl
  obtain ⟨q,pre⟩ := afterPath (env := env) p pb
    (by change gpr b 4 = gpr s 4; rw [gb,ga]; rfl) (by
      intro r hr
      have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
      have h := safe r hr
      rw [gb,ga]
      simp only [setReg,h.1,h.2,ite_false])
  obtain ⟨t,call⟩ := q.here.call q.bank.room Foreign.mbedtls_platform_zeroize.pc
    0x18bf 0x10a05 (pinned18ba p.wide) rfl rfl (by decide)
  obtain ⟨u,post,run,zero⟩ := invoke (f := .mbedtls_platform_zeroize) q call (by decide) tls net (by
    change gpr t 7 = arenaAddr ∧ gpr t 6 = 0x100000
    rw [call.keep 7 (by decide),call.keep 6 (by decide),gb,ga]
    exact ⟨rfl,rfl⟩)
  exact ⟨u,post,pre.join run,zero rfl⟩

theorem freeAll (p : Point s 0x1880 (n+1) vs) :
    ∃ t, Point t 0x18bf (n+1) vs ∧ Stable env s t ∧ ZeroArena t.external := by
  obtain ⟨_,a,ha⟩ := freeStream tls net p
  obtain ⟨_,b,hb⟩ := freeConfig tls net a
  obtain ⟨_,c,hc⟩ := freeRoots tls net b
  obtain ⟨_,d,hd⟩ := freePsa tls net c
  obtain ⟨_,e,he⟩ := freeAllocator tls net d
  obtain ⟨t,q,last,zero⟩ := zeroize tls net e
  exact ⟨t,q,ha.join (hb.join (hc.join (hd.join (he.join last)))),zero⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure
