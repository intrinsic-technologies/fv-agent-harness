import Harness.Proofs.ProcessTransportCursorApp
import Harness.Proofs.ProcessTransportAppFinishPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

variable {start call back : Nat} {f : SecureForeign}

inductive FinishCall : Nat → Nat → SecureForeign → Prop
  | notify : FinishCall 0x185e 0x1863 .mbedtls_ssl_close_notify
  | stream : FinishCall 0x1887 0x188c .mbedtls_ssl_free
  | config : FinishCall 0x1893 0x1898 .mbedtls_ssl_config_free
  | roots : FinishCall 0x189f 0x18a4 .mbedtls_x509_crt_free
  | psa : FinishCall 0x18a4 0x18a9 .mbedtls_psa_crypto_free
  | allocator : FinishCall 0x18a9 0x18ae .mbedtls_memory_buffer_alloc_free
  | zero : FinishCall 0x18ba 0x18bf .mbedtls_platform_zeroize

structure Prepared (s u v : Slot.CPU) (vs : List Word) (call back : Nat)
    (f : SecureForeign) : Prop where
  path : Route s u call
  point : Point u call 6 vs
  sp : stackPtr u = stackPtr s
  kept : Kept s u
  push : Pushed u v f.pc (pcAt back)
  edge : ServiceStep u v
  caller : ¬ mbedCode (pcAt call)
  target : mbedCode (pcAt f.pc)
  outer : ¬ CallbackSite (pcAt back)
  prior : AppSend.BeforeClose (pcAt call)
  dest : AppSend.QuietSite (pcAt f.pc)
  safeBack : Destination (pcAt back)
  site : FinishCall call back f
  args : ∀ w : Slot.CPU, gpr w 7 = gpr v 7 → gpr w 6 = gpr v 6 → mbedArguments f w

def Prepare (start call back : Nat) (f : SecureForeign) : Prop :=
  ∀ {s : Slot.CPU} {vs : List Word}, Point s start 6 vs →
    ∃ u v, Prepared s u v vs call back f

theorem notify : Prepare 0x1857 0x185e 0x1863 .mbedtls_ssl_close_notify := by
  intro s vs p
  obtain ⟨u,path,g⟩ := (Route.start p.here).edit (op := op1857 p.wide) 0x185e 7
    streamAddr (pinned1857 p.wide) p.rip rfl rfl
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [g]; rfl
  have keep : Kept s u := by
    intro r hr
    have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
    have a := (safe r hr).1
    rw [g]
    simp only [setReg,a,ite_false]
  have q := p.after (.same path.mem) path.ready path.ip sp
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_ssl_close_notify.pc
    0x1863 0x1cb50 (pinned185e p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op185e p.wide) ⟨q.rip,q.bank.room⟩
    (pinned185e p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.notify,?_⟩
  intro w rdi rsi
  refine ⟨rfl,.inl ?_⟩
  change gpr w 7 = streamAddr
  rw [rdi,push.keep 7 (by decide),g]
  rfl

theorem stream : Prepare 0x1880 0x1887 0x188c .mbedtls_ssl_free := by
  intro s vs p
  obtain ⟨u,path,g⟩ := (Route.start p.here).edit (op := op1880 p.wide) 0x1887 7
    streamAddr (pinned1880 p.wide) p.rip rfl rfl
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [g]; rfl
  have keep : Kept s u := by
    intro r hr
    have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
    have a := (safe r hr).1
    rw [g]
    simp only [setReg,a,ite_false]
  have q := p.after (.same path.mem) path.ready path.ip sp
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_ssl_free.pc
    0x188c 0x1d8fd (pinned1887 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op1887 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1887 p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.stream,?_⟩
  intro w rdi rsi
  refine ⟨rfl,.inl ?_⟩
  change gpr w 7 = streamAddr
  rw [rdi,push.keep 7 (by decide),g]
  rfl

theorem config : Prepare 0x188c 0x1893 0x1898 .mbedtls_ssl_config_free := by
  intro s vs p
  obtain ⟨u,path,g⟩ := (Route.start p.here).edit (op := op188c p.wide) 0x1893 7
    configAddr (pinned188c p.wide) p.rip rfl rfl
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [g]; rfl
  have keep : Kept s u := by
    intro r hr
    have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
    have a := (safe r hr).1
    rw [g]
    simp only [setReg,a,ite_false]
  have q := p.after (.same path.mem) path.ready path.ip sp
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_ssl_config_free.pc
    0x1898 0x1da8c (pinned1893 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op1893 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1893 p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.config,?_⟩
  intro w rdi rsi
  refine ⟨rfl,.inl ?_⟩
  change gpr w 7 = configAddr
  rw [rdi,push.keep 7 (by decide),g]
  rfl

theorem roots : Prepare 0x1898 0x189f 0x18a4 .mbedtls_x509_crt_free := by
  intro s vs p
  obtain ⟨u,path,g⟩ := (Route.start p.here).edit (op := op1898 p.wide) 0x189f 7
    rootsAddr (pinned1898 p.wide) p.rip rfl rfl
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [g]; rfl
  have keep : Kept s u := by
    intro r hr
    have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
    have a := (safe r hr).1
    rw [g]
    simp only [setReg,a,ite_false]
  have q := p.after (.same path.mem) path.ready path.ip sp
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_x509_crt_free.pc
    0x18a4 0x24862 (pinned189f p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op189f p.wide) ⟨q.rip,q.bank.room⟩
    (pinned189f p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.roots,?_⟩
  intro w rdi rsi
  refine ⟨rfl,.inl ?_⟩
  change gpr w 7 = rootsAddr
  rw [rdi,push.keep 7 (by decide),g]
  rfl

theorem psa : Prepare 0x18a4 0x18a4 0x18a9 .mbedtls_psa_crypto_free := by
  intro s vs p
  have q := p
  have path := Route.start p.here
  have sp : stackPtr s = stackPtr s := rfl
  have keep : Kept s s := fun _ _ => rfl
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_psa_crypto_free.pc
    0x18a9 0x13e8e (pinned18a4 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op18a4 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned18a4 p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.psa,?_⟩
  exact fun _ _ _ => ⟨rfl,.inl trivial⟩

theorem allocator : Prepare 0x18a9 0x18a9 0x18ae .mbedtls_memory_buffer_alloc_free := by
  intro s vs p
  have q := p
  have path := Route.start p.here
  have sp : stackPtr s = stackPtr s := rfl
  have keep : Kept s s := fun _ _ => rfl
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_memory_buffer_alloc_free.pc
    0x18ae 0xfae2 (pinned18a9 p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op18a9 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned18a9 p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.allocator,?_⟩
  exact fun _ _ _ => ⟨rfl,.inl trivial⟩

theorem zero : Prepare 0x18ae 0x18ba 0x18bf .mbedtls_platform_zeroize := by
  intro s vs p
  obtain ⟨a,pa,ga⟩ := (Route.start p.here).edit (op := op18ae p.wide) 0x18b5 7
    arenaAddr (pinned18ae p.wide) p.rip rfl rfl
  obtain ⟨u,path,g⟩ := pa.edit (op := op18b5 p.wide) 0x18ba 6 0x100000
    (pinned18b5 p.wide) pa.ip rfl rfl
  rw [ga] at g
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [g]; rfl
  have keep : Kept s u := by
    intro r hr
    have safe : ∀ j ∈ preserved, j ≠ 7 ∧ j ≠ 6 := by decide
    obtain ⟨a,b⟩ := safe r hr
    rw [g]
    simp only [setReg,a,b,ite_false]
  have q := p.after (.same path.mem) path.ready path.ip sp
  obtain ⟨v,push⟩ := q.here.call q.bank.room SecureForeign.mbedtls_platform_zeroize.pc
    0x18bf 0x10a05 (pinned18ba p.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op18ba p.wide) ⟨q.rip,q.bank.room⟩
    (pinned18ba p.wide) push.step (flow := by rw [push.rip]; decide)
  refine ⟨_,v,path,q,sp,keep,push,edge,by unfold mbedCode; decide,rfl,by decide,
    by decide,by decide,by unfold Destination; decide,.zero,?_⟩
  intro w rdi rsi
  refine ⟨rfl,.inl ?_⟩
  change gpr w 7 = arenaAddr ∧ gpr w 6 = 0x100000
  rw [rdi,rsi,push.keep 7 (by decide),push.keep 6 (by decide),g]
  exact ⟨rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
