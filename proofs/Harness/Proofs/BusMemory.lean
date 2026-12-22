import Harness.Proofs.BusWindow

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}

def Regular (a : BitVec 64) := 4096 ≤ a.toNat ∧ a.toNat < ceiling

theorem away (h : a.toNat < ceiling) : a ≠ Uart.page.base + 5 := by
  rintro rfl
  exact (by decide : ¬(Uart.page.base + 5).toNat < ceiling) h

theorem low_read (m : Uart.Bus) (h : a.toNat < ceiling) :
    PhysicalMemory.read m a = m.ram[a]? := by
  simp only [PhysicalMemory.read,beq_iff_eq,away h,ite_false]

theorem present (m : Uart.Bus) (a : BitVec 64) :
    (PhysicalMemory.read m a).isSome = (m.ram[a]?).isSome := by
  simp only [PhysicalMemory.read]
  split
  · cases m.ram[a]? <;> rfl
  · rfl

theorem byte_ram (m : Uart.Bus) (a : BitVec 64) (v : UInt8) :
    (PhysicalMemory.write m a v).ram = m.ram.insert a v := by
  simp only [PhysicalMemory.write]
  split <;> rfl

theorem byte_status (m : Uart.Bus) (a : BitVec 64) (v : UInt8) :
    (PhysicalMemory.write m a v).status = m.status := by
  simp only [PhysicalMemory.write]
  split <;> rfl

theorem byte_quiet (m : Uart.Bus) (v : UInt8) (h : a.toNat < ceiling) :
    (PhysicalMemory.write m a v).writesRev = m.writesRev ∧
    (PhysicalMemory.write m a v).storesRev = (a,v) :: m.storesRev := by
  have le : ceiling ≤ Uart.page.base.toNat := by decide
  have lt := Nat.not_le_of_gt (Nat.lt_of_lt_of_le h le)
  simp only [PhysicalMemory.write,decide_eq_false lt,Bool.false_and,Bool.false_eq_true,
    ite_false,true_and]

theorem insert_other (m : Uart.Bus) (b : UInt8) (h : a ≠ x) :
    (PhysicalMemory.write m a b).ram[x]? = m.ram[x]? := by
  rw [byte_ram,Std.ExtHashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp h)]

theorem read_other (m : Uart.Bus) (b : UInt8) (h : a ≠ x) :
    PhysicalMemory.read (PhysicalMemory.write m a b) x = PhysicalMemory.read m x := by
  simp only [PhysicalMemory.read,insert_other m b h,byte_status]

theorem store_ram (m : Uart.Bus) (a : BitVec 64) (v : BitVec n) :
    (memStore m a v).ram = memStore m.ram a v := by
  unfold memStore
  induction List.range (n / 8) generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons,ih,byte_ram]
    rfl

theorem store_quiet (m : Uart.Bus) (a : BitVec 64) (v : BitVec n)
    (low : ∀ i < n / 8, (a + BitVec.ofNat 64 i).toNat < ceiling) :
    (memStore m a v).writesRev = m.writesRev := by
  unfold memStore
  have all : ∀ i ∈ List.range (n/8), (a + BitVec.ofNat 64 i).toNat < ceiling :=
    fun i mem => low i (List.mem_range.mp mem)
  revert all
  induction List.range (n/8) generalizing m with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,ih _ (fun j mem => all j (List.mem_cons_of_mem _ mem))]
    exact (byte_quiet _ _ (all _ List.mem_cons_self)).1

theorem grows (m : Uart.Bus) (a x : BitVec 64) (v : UInt8) (h : (m.ram[x]?).isSome) :
    ((PhysicalMemory.write m a v).ram[x]?).isSome := by
  rw [byte_ram,Std.ExtHashMap.getElem?_insert]
  split
  · rfl
  · exact h

@[instance_reducible] def layout : MemoryLayout Uart.Bus where
  limit := 2 ^ 32
  limit_le := by decide
  limit_room := by decide
  CodeByte m x v := m.ram[x]? = some v ∧ Regular x
  write_present m a x b h := by rw [present] at h ⊢; exact grows m a x b h
  Cell := BitVec 64
  cellByte m x := m.ram[x]?
  Touches _ f x := f x
  Grows m u := ∀ x : BitVec 64, (m.ram[x]?).isSome → (u.ram[x]?).isSome
  grows_refl _ := fun _ h => h
  grows_trans h g := fun x k => g x (h x k)
  touches_of_grows _ _ _ h := h
  touches_mono h ht := h _ ht
  grows_write m a b x := grows m a x b
  cellByte_write m a b x h := insert_other m b (Ne.symm h)
  touches_empty h := h
  codeByte_of_cells _ h ok := ⟨(h _ rfl).trans ok.1,ok.2⟩

variable [b : Bindings]

scoped instance walk : Translate_Linear_To_Physical.Semantics Uart.Bus :=
  Translate_Linear_To_Physical.defaultSemantics

scoped instance deliver : Handle_Vectored_Event.Semantics Uart.Bus :=
  Handle_Vectored_Event.defaultSemantics

theorem Active.change (h : Active root s) (f : fixedPart t = fixedPart s)
    (eq : t.external = s.external) : Active root t := by
  apply h.of_fixedPart f
  rw [eq]
  exact h.tables

@[instance_reducible] def fetch (root : BitVec 64) : MemoryModel Uart.Bus where
  toMemoryLayout := layout
  ModelReady s := Active root s
  FetchReady s := Active root s
  modelReady_of_fixedPart h f mem := h.change f mem
  modelReady_fetchReady h := h.change rfl rfl
  fetchReady_afterFetches h _ := h.change rfl rfl
  fetchReady_cs h := h.cpu.cs
  fetchReady_lma h := h.cpu.efer.lma
  fetchReady_cr0 h := h.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h _ hm seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    have h : Active root s := h
    obtain ⟨byteAt,lo,hi⟩ : s.external.ram[ip]? = some byte ∧ Regular ip := hm
    exact h.fetchByte k ip byte lo hi ((low_read _ hi).trans byteAt)

end JobChannel.HTTPS.Agent.Low
