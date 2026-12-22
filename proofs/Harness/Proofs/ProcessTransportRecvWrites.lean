import Harness.Proofs.ProcessTransportRecvData

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u root : X86.State σ} {top depth lo hi dst cap : Nat}

def Guarded (s t : X86.State σ) : Prop :=
  ∀ x : Word, ((0x10002e010 ≤ x.toNat ∧ x.toNat < 0x10002e078) ∨
    (0x100060118 ≤ x.toNat ∧ x.toNat < 0x100060128)) →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

def Modified (top depth dst cap x : Nat) : Prop :=
  (0x10002e000 ≤ x ∧ x < 0x10002e010) ∨
  (0x10002e078 ≤ x ∧ x < 0x100060118) ∨
  (top ≤ x + depth ∧ x < top) ∨
  (dst ≤ x ∧ x < dst + cap)

structure Writes (s t : X86.State σ) (top depth dst cap : Nat) : Prop where
  rights : ∀ {ty a n}, DataModel.Accessible ty s.external a n →
    DataModel.Accessible ty t.external a n
  other : ∀ x : Word, ¬ Modified top depth dst cap x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

abbrev Output (root s t : X86.State σ) :=
  Writes s t (stackPtr root).toNat 328 (gpr root 7).toNat (gpr root 6).toNat

abbrev CallbackOutput (root s t : X86.State σ) :=
  Writes s t (stackPtr root).toNat 360 (gpr root 6).toNat (gpr root 2).toNat

theorem Writes.join (a : Writes s t top depth dst cap) (b : Writes t u top depth dst cap) :
    Writes s u top depth dst cap :=
  ⟨fun v => b.rights (a.rights v),fun x out => (b.other x out).trans (a.other x out)⟩

theorem Writes.same (mem : t.external = s.external) : Writes s t top depth dst cap :=
  ⟨by rw [mem]; exact fun a => a,by intro x _; rw [mem]⟩

theorem Writes.change (d : Binary.Change s t lo hi)
    (inside : ∀ x, lo ≤ x → x < hi → Modified top depth dst cap x) :
    Writes s t top depth dst cap := by
  refine ⟨d.rights,?_⟩
  intro x off
  apply d.other
  by_cases h : x.toNat < lo ∨ hi ≤ x.toNat
  · exact h
  exact False.elim (off (inside x.toNat (by omega) (by omega)))

theorem Writes.stack (d : Binary.Change s t lo hi)
    (base : top ≤ lo + depth) (bound : hi ≤ top) : Writes s t top depth dst cap :=
  .change d (fun _ _ _ => by unfold Modified; omega)

theorem Writes.network (d : Binary.Change s t lo hi)
    (range : (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e010) ∨
             (0x10002e078 ≤ lo ∧ hi ≤ 0x100060118)) : Writes s t top depth dst cap :=
  .change d (fun _ _ _ => by unfold Modified; omega)

theorem Writes.buffer (d : Binary.Change s t lo hi)
    (base : dst ≤ lo) (bound : hi ≤ dst + cap) : Writes s t top depth dst cap :=
  .change d (fun _ _ _ => by unfold Modified; omega)

theorem Writes.callee {sp size : Nat}
    (d : Binary.Change s t 0x10002e000 sp)
    (gap : ∀ x : Word, 0x100060128 ≤ x.toNat → x.toNat + size < sp →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x)
    (guard : Guarded s t)
    (base : top + size ≤ sp + depth) (bound : sp ≤ top) : Writes s t top depth dst cap := by
  refine ⟨d.rights,?_⟩
  intro x off
  by_cases net : x.toNat < 0x10002e000 ∨ sp ≤ x.toNat
  · exact d.other x net
  unfold Modified at off
  by_cases above : 0x100060128 ≤ x.toNat
  · exact gap x above (by omega)
  exact guard x (by omega)

theorem Writes.callback {callee : X86.State σ} (w : Output callee s t)
    (dist : (stackPtr callee).toNat + 32 = (stackPtr root).toNat)
    (ptr : gpr callee 7 = gpr root 6) (len : gpr callee 6 = gpr root 2) :
    CallbackOutput root s t := by
  refine ⟨w.rights,fun x outside => w.other x ?_⟩
  rw [ptr,len]
  unfold Modified at *
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
