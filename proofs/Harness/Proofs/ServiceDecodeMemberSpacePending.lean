import Harness.Proofs.ServiceDecodeMemberSpace
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc.Member

structure Pending (s t : X86.State σ) (pc j : Nat) (xs : Bytes) : Prop
    extends InReply s t pc 0 where
  rows : gpr t 10 = values
  fit : j + xs.length ≤ 4194304
  src : Resident t.external (rawAt j) xs
  here : gpr t 0 = rawAt j
  last : gpr t 9 = rawAt (j+xs.length)

theorem pending (p : InReply s t pc 0) (r : Scan s t j xs)
    (rows : gpr t 10 = values) : Pending s t pc j xs :=
  ⟨p,rows,r.fit,r.src,r.here,r.last⟩

theorem Pending.next (p : Pending s t pc j (b::xs)) (q : Cursor memberCode t u i)
    (inc : gpr u 0 = gpr t 0 + 1) (same : Stable t u 2 1) : Pending s u i (j+1) xs := by
  have rest : Resident t.external (rawAt (j+1)) xs := by
    rw [rawAt_next]
    exact (show Resident t.external (rawAt j) ([b] ++ xs) from p.src).tail
  have count : j+(b::xs).length = j+1+xs.length := by rw [List.length_cons]; omega
  refine ⟨p.later q (same 5 (by decide) (by decide) (by decide))
    (same 4 (by decide) (by decide) (by decide)) (same 3 (by decide) (by decide) (by decide)),
    (same 10 (by decide) (by decide) (by decide)).trans p.rows,
    count ▸ p.fit,q.mem.symm ▸ rest,by rw [inc,p.here,rawAt_next],?_⟩
  rw [same 9 (by decide) (by decide) (by decide),p.last,count]

theorem Pending.same (p : Pending s t pc j xs) (q : Cursor memberCode t u i)
    (head : gpr u 0 = gpr t 0) (same : Stable t u 2 1) : Pending s u i j xs :=
  ⟨p.later q (same 5 (by decide) (by decide) (by decide))
    (same 4 (by decide) (by decide) (by decide)) (same 3 (by decide) (by decide) (by decide)),
    (same 10 (by decide) (by decide) (by decide)).trans p.rows,
    p.fit,q.mem.symm ▸ p.src,head.trans p.here,
    (same 9 (by decide) (by decide) (by decide)).trans p.last⟩

variable [Separate σ]

theorem Pending.byteAt (p : Pending s t pc j (b::xs)) :
    DataReadable t (gpr t 0 + 0) 1 ∧ memLoad t.external (gpr t 0 + 0) 8 = b.toBitVec := by
  have := p.fit
  rw [List.length_cons] at this
  have := rawAt_nat (i := j) (by omega)
  rw [p.here,show rawAt j + 0 = rawAt j from BitVec.add_zero _]
  have val := resident8 p.src 0 (by simp)
  rw [bump_zero] at val
  exact ⟨p.loaded.read (.inl (by omega)),val⟩

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
