import Harness.Proofs.ServiceHttpTurn
import Harness.Proofs.ServiceSecureSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Delta Point globalEnd MbedTlsContract SendTrace verifiedAddr)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v root : X86.State σ} {key body xs : Bytes}
    {i j k n : Nat} {ra : Word} {env : Environment σ} {ok : Bool}

structure AfterSend (root s : X86.State σ) (ra : Word) (i : Nat) (body : Bytes) : Prop where
  frame : PostFrame root s ra i
  payload : BodyAt s (gpr s 15) body
  length : gpr s 12 = BitVec.ofNat 64 body.length
  output : gpr s 14 = rawPtr
  zero : gpr s 3 = 0

structure Transmission (env : Environment σ) (s t : X86.State σ) (xs : Bytes) (ok : Bool) : Prop where
  trace : ∃ es n, Mixed env s t es ∧ SendTrace xs es n ok ∧
    (es ≠ [] → memLoad s.external verifiedAddr 8 = 1)
  delta : Delta s t ((stackPtr s).toNat + 1448)
  flags : Secure.SameFlags s t
  sp : stackPtr t = stackPtr s
  result : gpr t 0 = if ok then 1 else 0
  gated : ok = true → memLoad s.external verifiedAddr 8 = 1

theorem Transmission.check (h : Transmission env s t xs ok) :
    (dword t 0 = 0 ↔ ok = false) := by
  rw [dword,h.result]
  cases ok <;> decide

theorem transmission (w : Walk s u) (d : Delta s u ((stackPtr s).toNat+1448))
    (flags : Secure.SameFlags s u) (dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat)
    (sp : stackPtr u + 8 = stackPtr s) (r : Secure.Sent env u t xs ok) :
    Transmission env s t xs ok := by
  obtain ⟨es,n,mix,trace,gate⟩ := r.trace_gated
  have eq := flags.byte (a := verifiedAddr) (.inl rfl)
  exact ⟨⟨es,n,mix.prepend w,trace,fun h => eq.symm.trans (gate h)⟩,
    d.join (r.delta.widen (by omega)),flags.then r.flags,r.sp.trans sp,
    r.answer,fun h => eq.symm.trans (r.gated h)⟩

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
