import Harness.Proofs.ServiceMainFailure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Secure
namespace Failure

variable [DataModel σ] {a b o : X86.State σ} {env : Environment σ} {ra : Word}

def Resumes (env : Environment σ) : Prop :=
  ∀ a : X86.State σ, At a 0x4c53 → gpr a 0 = 1 → gpr a 7 = 1 →
    0 < (gpr a 2).toNat → (gpr a 2).toNat ≤ 5 → ∃ b bs, Port.Trap env a b bs

inductive Writes (env : Environment σ) : List (Secure.Event σ) → Bytes → Prop
  | nil : Writes env [] []
  | cons {a b : X86.State σ} {bs rest : Bytes} {es : List (Secure.Event σ)}
      (site : At a 0x4c53) (nr : gpr a 0 = 1) (fd : gpr a 7 = 1)
      (size : (gpr a 2).toNat ≤ 5)
      (zero : Resident a.external access (List.replicate accessSize 0))
      (step : Port.Trap env a b bs) (tail : Writes env es rest) :
      Writes env (.syscall a b :: es) (bs ++ rest)

structure Sent (env : Environment σ) (o s t : X86.State σ) (ra : Word) : Prop where
  here : At t 0x4c68
  pending : Pending o t ra
  trace : ∃ es out, Mixed env s t es ∧ Writes env es out ∧
    out ++ bytes.drop (Port.failure.used t) = bytes.drop (Port.failure.used s)

theorem send {s : X86.State σ} (respond : Resumes env)
    (h : At s Port.failure.top) (p : Pending o s ra) (ready : Port.failure.ready s)
    (lt : Port.failure.used s < 5) : ∃ t, Sent env o s t ra := by
  obtain ⟨a,pa,args⟩ := Port.toSyscall h ready lt
  have size : (gpr a 2).toNat = 5 - Port.failure.used s := by
    rw [args.count,BitVec.toNat_ofNat,Port.want]
    change min (5 - Port.failure.used s) 4096 % 2^64 = _
    omega
  obtain ⟨b,bs,trap⟩ := respond a pa.toAt args.syscall args.descriptor
    (by omega) (by omega)
  obtain ⟨t,r⟩ := Port.step pa args ready lt trap
  obtain ⟨pending,eq⟩ := p.next r
  have zero : Resident a.external access (List.replicate accessSize 0) := by
    rw [pa.mem]; exact p.zero
  have data : bs ++ bytes.drop (Port.failure.used t) = bytes.drop (Port.failure.used s) := by
    rw [r.used,←List.drop_drop]
    exact (congrArg (· ++ _) eq).trans (List.take_append_drop _ _)
  have act {es rest} (tail : Writes env es rest) := Writes.cons pa.toAt args.syscall args.descriptor (by omega) zero trap tail
  by_cases more : bs.length ≠ 0 ∧ Port.failure.used t < 5
  · have top := r.atNext
    rw [Port.next,ite_eq_right more.1,ite_eq_left (by rw [←r.used]; exact more.2)] at top
    have decrease : 5 - Port.failure.used t < 5 - Port.failure.used s := by
      rw [r.used]; have := more.1; omega
    obtain ⟨u,tail⟩ := send respond top pending r.ready more.2
    obtain ⟨es,out,path,rest,concat⟩ := tail.trace
    exact ⟨u,tail.here,tail.pending,_,_,r.mixed.join path,act rest,
      by rw [List.append_assoc,concat,data]⟩
  · have finish : At t 0x4c68 := by
      by_cases pos : bs.length = 0
      · exact (r.error pos).1
      · apply r.complete pos
        change _ = 5
        have := pending.le
        omega
    exact ⟨t,finish,pending,_,_,r.mixed,act .nil,by rw [List.append_nil]; exact data⟩
termination_by 5 - Port.failure.used s
decreasing_by exact decrease

theorem unavailable [Separate σ] [StackModel σ] (respond : Resumes env)
    (h : Saved s 0x4c0f 5 [ra]) (target : ra.toNat < memoryLimit σ)
    (above : access.toNat + accessSize + 32 ≤ (pushAddr s).toNat)
    (space : WritableRange s access accessSize)
    (last : DataWritable s (pushAddr s + (-4#64)) 1)
    (tag : DataWritable s (pushAddr s + (-8#64)) 4) :
    ∃ t es out, Mixed env s t es ∧ Writes env es out ∧ out <+: bytes ∧
      t.RIP = ra ∧ ReadyToStep t ∧ stackPtr t = stackPtr s + 8 ∧ Kept s t ∧
      Resident t.external access (List.replicate accessSize 0) := by
  obtain ⟨a,entry,here,p,ready,zero⟩ := prepare h above space last tag
  obtain ⟨u,sent⟩ := send respond here p ready (by rw [zero]; decide)
  obtain ⟨t,back,ip,r,sp,k,m⟩ := epilogue sent.here sent.pending.toStack target
  obtain ⟨es,out,path,writes,data⟩ := sent.trace
  rw [zero,List.drop_zero] at data
  exact ⟨t,es,out,(Mixed.prepend entry path).append back,writes,⟨_,data⟩,ip,r,sp,k,
    by rw [m]; exact sent.pending.zero⟩

end Failure
end JobChannel.HTTPS.Agent.ServiceElf.Code
