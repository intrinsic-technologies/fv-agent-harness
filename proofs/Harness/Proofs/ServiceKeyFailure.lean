import Harness.Proofs.ServiceKeyReadAccess
import Harness.Proofs.ServiceMainUnavailable

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Slot (CPU Mem)
open Secure Code

namespace Ordinary
abbrev Below (s : CPU) (x : Word) (n : Nat) := Lower s x n
abbrev FailureEntry (s : CPU) (ra : Word) := Http.Cpu.Saved s 0x4c0f 5 [ra]
abbrev ZeroSpace (s : CPU) := WritableRange s access accessSize
abbrev Resumes (env : Environment Mem) := Failure.Resumes env
abbrev Trap (env : Environment Mem) (a b : CPU) (bs : Bytes) := Port.Trap env a b bs
abbrev At (s : CPU) (i : Nat) := Http.Cpu.At s i
theorem belowStep {s : CPU} {x : Word} {n : Nat} (h : Below s x (n+1)) :
    floor+8 ≤ x.toNat ∧ Write s (x-8) 8 ∧ Read s (x-8) 8 ∧ Below s (x-8) n := h
theorem hereFrom {s : CPU} {i : Nat} (image : Mapped ServiceElf.image s)
    (cpu : CpuReady s) (ok : Prelude.ExecutionReady s) (features : DecoderFeatures s)
    (model : Virtual.Ok s) (wide : 0x100100000 ≤ memoryLimit Mem)
    (ip : s.RIP = pcAt i) : At s i := ⟨image,⟨cpu,ok,features,model⟩,wide,ip⟩
end Ordinary

namespace Monitor
variable {s t a b : CPU} {n i : Nat} {x ra : Word} {env : Environment Mem} {bs : Bytes}

theorem lower (h : Ordinary.Below s x n)
    (high : 0x103ef1000+8*n ≤ x.toNat) (top : x.toNat ≤ 0x103ff0000) :
    Lower s x n := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    have h := Ordinary.belowStep h
    have eq : (x-8).toNat = x.toNat - 8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ x.toNat; omega)
    exact ⟨h.1,write h.2.1,read h.2.2.1 (by unfold Public; omega),
      ih h.2.2.2 (by omega) (by omega)⟩

theorem failureEntry (h : Ordinary.FailureEntry s ra)
    (high : 0x103ef1000+40 ≤ (stackPtr s).toNat)
    (top : (stackPtr s).toNat+8 ≤ 0x103ff0000) : Http.Cpu.Saved s 0x4c0f 5 [ra] := by
  rcases h with ⟨mapped,wide,ok,rip,free,used⟩
  exact ⟨mapped,wide,ready ok,rip,lower free high (by omega),
    read used.1 (by unfold Public; omega),used.2.1,trivial⟩

theorem originalAt (h : Http.Cpu.At s i) : Ordinary.At s i :=
  Ordinary.hereFrom h.mapped h.ready.cpu h.ready.ready h.ready.features h.ready.model h.wide h.ip

theorem trap (h : Ordinary.Trap env a b bs) : Port.Trap env a b bs := by
  rcases h with ⟨step,⟨ok,ip,result,saved,⟨rights,other⟩,supplied⟩,image,len,sent⟩
  refine ⟨step,⟨ready ok,ip,result,saved,⟨?_,other⟩,supplied⟩,image,len,sent⟩
  intro ty x n val
  exact ⟨rights (ty := ty) val.1,val.2⟩

theorem responds (h : Ordinary.Resumes env) : Failure.Resumes env := by
  intro a site nr fd pos size
  obtain ⟨b,data,call⟩ := h a (originalAt site) nr fd pos size
  exact ⟨b,data,trap call⟩

theorem unavailable (resume : Ordinary.Resumes env)
    (h : Ordinary.FailureEntry s ra) (target : ra.toNat < memoryLimit Mem)
    (high : 0x103ef1000+40 ≤ (stackPtr s).toNat)
    (top : (stackPtr s).toNat+8 ≤ 0x103ff0000)
    (space : Ordinary.ZeroSpace s)
    (last : Ordinary.Write s (pushAddr s + (-4#64)) 1)
    (tag : Ordinary.Write s (pushAddr s + (-8#64)) 4) :
    ∃ t es out, Mixed env s t es ∧ Failure.Writes env es out ∧ out <+: [0x12,0,0,0,0] ∧
      t.RIP = ra ∧ ReadyToStep t ∧ stackPtr t = stackPtr s + 8 ∧ Kept s t ∧
      Resident t.external access (List.replicate accessSize 0) := by
  have above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat := by
    change 0x100de79a4 + 1036 + 32 ≤ (stackPtr s - 8).toNat
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat - 8
    omega
  rcases space with ⟨start,bound,bytes⟩
  exact Failure.unavailable (responds resume) (failureEntry h high top) target above
    ⟨start,bound,fun i lt => write (bytes i lt)⟩ (write last) (write tag)

end Monitor
end JobChannel.HTTPS.Agent.ServiceElf
