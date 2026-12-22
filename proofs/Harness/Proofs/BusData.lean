import Harness.Proofs.BusMemory

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}

structure Backed (m : Ram) (a : BitVec 64) (n : Nat) : Prop where
  lo : 4096 ≤ a.toNat
  hi : a.toNat + n ≤ ceiling
  live : ∀ i < n, (m[a + BitVec.ofNat 64 i]?).isSome

def Safe (a : BitVec 64) (n : Nat) :=
  ∀ i < n, ¬ TableBytes c6iMetalLayout (a + BitVec.ofNat 64 i)

theorem Backed.addr {mem : Ram} (h : Backed mem a n) {i : Nat} (lt : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have hi := h.hi
  unfold ceiling at hi
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Backed.low {mem : Ram} (h : Backed mem a n) {i : Nat} (lt : i < n) :
    (a + BitVec.ofNat 64 i).toNat < ceiling := by
  rw [h.addr lt]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) h.hi

theorem Backed.limit {mem : Ram} (h : Backed mem a n) :
    a.toNat + n ≤ 2^32 := Nat.le_trans h.hi (by decide)

theorem Backed.load (h : Backed m.ram a (n/8)) :
    memLoad m a n = memLoad m.ram a n := by
  have each : ∀ i ∈ List.range (n/8), memByte m (a + BitVec.ofNat 64 i) =
      memByte m.ram (a + BitVec.ofNat 64 i) := by
    intro i mem
    simp only [memByte,low_read _ (h.low (List.mem_range.mp mem))]
    rfl
  unfold memLoad
  generalize (0 : BitVec n) = init
  revert each
  induction List.range (n/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

variable [b : Bindings]

theorem Active.afterStore (h : Active root s) (v : BitVec n) (safe : Safe a (n/8))
    (f : fixedPart t = fixedPart s) (eq : t.external = memStore s.external a v) :
    Active root t := by
  refine h.of_fixedPart f (h.tables.of_agree fun x hx => ?_)
  rw [eq,store_ram]
  exact memStore_getElem?_of_ne _ _ _ _ fun i hi he => (safe i hi) (he ▸ hx)

@[instance_reducible] def data (root : BitVec 64) :
    @DataModel Uart.Bus _ _ _ _ (fetch root) :=
  letI := fetch root
  { DataReady := Active root
    Accessible := fun _ m a n => Backed m.ram a n
    dataReady_cs := fun h => h.cpu.cs
    dataReady_lma := fun h => h.cpu.efer.lma
    dataReady_debug := fun h => h.cpu.debug
    dataReady_cpl := fun h => by rw [h.kernel]; decide
    dataReady_smrr := fun h => h.smrr
    dataReady_oracle := fun h _ => h.change rfl rfl
    modelReady_dataReady := fun h => h
    dataReady_of_fixedPart := fun h f eq => h.change f eq
    modelReady_segments := fun h useStack => by
      have h : Active root _ := h
      cases useStack
      · exact ⟨h.dsCode,h.dsData⟩
      · exact ⟨h.ssCode,h.ssData⟩
    StoreSafe := Safe
    modelReady_memStore := fun _ _ v h _ safe f eq => Active.afterStore h v safe f eq
    alignmentOff := fun h => alignment _ h.cr0
    canonical := fun h lin count pos low ignoreLAM => by
      have low : lin.toNat + count ≤ 2^32 := low
      exact h.canonical lin count (by omega) low ignoreLAM
    lass := fun h => h.checkLASS
    accessible_present := fun h i hi => by rw [present]; exact h.live i hi
    accessible_write := fun a b h =>
      ⟨h.lo,h.hi,fun i hi => grows _ a _ b (h.live i hi)⟩
    read_write_self := fun m _ _ b h _ i lt => by
      rw [low_read _ (h.low lt),byte_ram,Std.ExtHashMap.getElem?_insert]
      simp
    read_write_offset := fun m _ _ b h =>
      read_other m b fun eq => h (congrArg (fun x : BitVec 64 => x.toNat % 4096) eq)
    translate := fun h linear access count num pos _ shadow _ cpl _ mem =>
      h.translateAccess linear access count num pos shadow (cpl.trans h.kernel) mem.lo mem.hi }

abbrev Ready (root : BitVec 64) (s : Cpu) := @ReadyToStep Uart.Bus _ _ _ _ (fetch root) s

theorem Active.toReady (h : Active root s) : Ready root s :=
  letI := fetch root
  ⟨h.cpu,h.running,h.decoder,h⟩

theorem Ready.active (h : Ready root s) : Active root s :=
  letI := fetch root
  h.model

end JobChannel.HTTPS.Agent.Low
