import Harness.Proofs.ServiceHistoryTextSites

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

def Stable (s t : X86.State σ) := Keep s t [2,6,7,8]

section
omit [Bindings] translation events [MemoryModel σ]

theorem Stable.refl (s : X86.State σ) : Stable s s := fun _ _ => rfl

theorem Stable.same (h : Stable s t) (e : gpr u = gpr t) : Stable s u :=
  fun j free => by rw [e]; exact h j free

theorem Stable.write (h : Stable s t) {r : Reg} {v : Word} (e : gpr u = setReg (gpr t) r v)
    (ok : r ∈ ([2,6,7,8] : List Reg) := by decide) : Stable s u := by
  intro j free
  have ne : j ≠ r := fun eq => free (eq.symm ▸ ok)
  rw [e,setReg,ite_eq_right ne]
  exact h j free

theorem Stable.then (h : Stable s t) (k : Stable t u) : Stable s u :=
  fun r ok => (k r ok).trans (h r ok)

theorem Stable.keep (h : Stable s t) : ∀ r ∈ Ulib.libFixed, gpr t r = gpr s r :=
  fun r mem => h r ((show ∀ j ∈ Ulib.libFixed, j ∉ ([2,6,7,8] : List Reg) by decide) r mem)

end

variable [DataModel σ]

structure Scan (s : X86.State σ) (bs : Bytes) : Prop where
  len : dword s 6 = word32 bs.length
  size : bs.length < 2^32
  src : ByteSource s (gpr s 7) bs

theorem Scan.same (h : Scan s bs) (mem : t.external = s.external)
    (eq : gpr t = gpr s) : Scan t bs :=
  ⟨by rw [dword,eq]; exact h.len,h.size,by rw [eq]; exact sameBytes h.src mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Text
