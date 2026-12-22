import Harness.Proofs.CopyBridge
import Harness.Proofs.UaccessFault
import Harness.Proofs.HybridProbe

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}

def bytes (pa : Word) (i : Nat) := pa + num i

theorem bytes_zero (pa : Word) : bytes pa 0 = pa := BitVec.add_zero pa

structure Span (m : Ram) (who : Fin 16) (buf : Word) (n : Nat) (d : Bool) (pa : Word) : Prop where
  table : ∀ i < n, Backed m (Hybrid.entryAddr who (buf.toNat+i)) 8
  leaf : ∀ i < n, Hybrid.translate_leaf m who (buf.toNat+i) = some (bytes pa i)
  write : ∀ i < n, d = true → Hybrid.writable (ramReadU64 m (Hybrid.entryAddr who (buf.toNat+i))) = true

def Resident (m : Ram) (pa : Word) (n : Nat) := ∀ i < n, (m[bytes pa i]?).isSome

structure Context (r : KernelRun) (k : Nat) (root : Word) (who : Fin 16)
    (buf : Word) (n : Nat) (d : Bool) (pa : Word) : Prop where
  map : Direct.Mapped r k root
  words : BulkRow who (r.state k).cpu.external
  span : Span (r.state k).cpu.external who buf n d pa
  resident : Resident (r.state k).cpu.external pa n

theorem Span.allow (a : Span mem who buf n d pa) :
    Hybrid.uaccess_ok mem who d buf.toNat n := by
  apply Hybrid.uaccess_ok_iff.mpr
  intro j hj
  obtain ⟨hw,perm,_⟩ := Hybrid.translate_leaf_iff.mp (a.leaf j hj)
  exact ⟨hw,perm,a.write j hj⟩

theorem Span.noWrap (a : Span mem who buf n d pa) : buf.toNat+n < 2^64 := by
  rcases a.allow with e|h
  · rw [e,Nat.add_zero]; exact buf.isLt
  · exact h.1

theorem Span.advance (a : Span mem who buf n d pa) (le : i ≤ n) :
    (buf + num i).toNat = buf.toNat+i := by
  have := a.noWrap
  rw [BitVec.toNat_add,wordNat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Span.first (a : Span mem who buf n d pa) (pos : 0 < n) :
    Backed mem (Hybrid.entryAddr who buf.toNat) 8 ∧ Hybrid.translate_leaf mem who buf.toNat = some pa :=
  ⟨a.table 0 pos,by simpa only [Nat.add_zero,bytes_zero] using a.leaf 0 pos⟩

theorem Span.take (a : Span mem who buf n d pa) (le : i ≤ n) :
    Span mem who buf i d pa :=
  ⟨fun j hj => a.table j (by omega),fun j hj => a.leaf j (by omega),fun j hj => a.write j (by omega)⟩

theorem Span.drop (a : Span mem who buf n d pa) (le : i ≤ n) :
    Span mem who (buf+num i) (n-i) d (pa+num i) := by
  refine ⟨?_,?_,?_⟩ <;> intro j hj <;> rw [a.advance le,Nat.add_assoc]
  · exact a.table _ (by omega)
  · rw [a.leaf _ (by omega),bytes,bytes,BitVec.add_assoc,num_add]
  · exact a.write _ (by omega)

theorem Span.bounds (a : Span mem who buf n d pa) (lt : i < n) :
    2^32 ≤ (bytes pa i).toNat ∧ (bytes pa i).toNat < 2^38 := by
  obtain ⟨lo,hi⟩ := Hybrid.translate_leaf_in_slot (a.leaf i lt)
  obtain ⟨lb,ub,_⟩ := c6iMetalLayout_slotBounds who
  omega

theorem Span.base (a : Span mem who buf n d pa) (pos : 0 < n) :
    2^32 ≤ pa.toNat ∧ pa.toNat < 2^38 := by
  simpa only [bytes_zero] using a.bounds pos

theorem Span.transport (a : Span mem who buf n d pa)
    (eq : ∀ x : Word, TableBytes c6iMetalLayout x → mem'[x]? = mem[x]?) :
    Span mem' who buf n d pa := by
  have moved (j : Nat) (hj : j < n) :
      ramReadU64 mem' (Hybrid.entryAddr who (buf.toNat+j)) =
        ramReadU64 mem (Hybrid.entryAddr who (buf.toNat+j)) ∧
      Backed mem' (Hybrid.entryAddr who (buf.toNat+j)) 8 := by
    have hw := (Hybrid.translate_leaf_iff.mp (a.leaf j hj)).1
    have b := Hybrid.entryAddr_bounds hw
    have here (z : Nat) (hz : z < 8) :
        mem'[Hybrid.entryAddr who (buf.toNat+j) + BitVec.ofNat 64 z]? =
          mem[Hybrid.entryAddr who (buf.toNat+j) + BitVec.ofNat 64 z]? := by
      apply eq
      change 0x1a00000 ≤ _ ∧ _ < 0x21a00000
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have t := a.table j hj
    refine ⟨?_,t.lo,t.hi,fun z hz => by rw [here z hz]; exact t.live z hz⟩
    rw [ramReadU64_eq_memLoad,ramReadU64_eq_memLoad]
    apply memLoad_congr
    intro z hz
    simp only [memByte,PhysicalMemory.read]
    rw [here z hz]
  refine ⟨fun j hj => (moved j hj).2,?_,?_⟩
  · intro j hj
    exact (Hybrid.translate_leaf_congr (fun _ => (moved j hj).1)).trans (a.leaf j hj)
  · intro j hj
    rw [(moved j hj).1]
    exact a.write j hj

theorem Span.keep (a : Span mem who buf n d pa) (eq : High mem' mem) :
    Span mem' who buf n d pa :=
  a.transport fun x hx => eq x (.inl hx)

theorem Context.take (a : Context r k root who buf n d pa) (le : i ≤ n) :
    Context r k root who buf i d pa :=
  ⟨a.map,a.words,a.span.take le,fun j hj => a.resident j (by omega)⟩

theorem Context.move (a : Context r k root who buf n d pa)
    (low : ∀ x : Word, x.toNat < 0x220000 → (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]?)
    (hi : Held r k l) : Context r l root who buf n d pa := by
  refine ⟨a.map.keep hi,a.words.preserve low,a.span.keep hi.ram,?_⟩
  intro j hj
  rw [hi.ram _ (.inr (a.span.bounds hj).1)]
  exact a.resident j hj

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
