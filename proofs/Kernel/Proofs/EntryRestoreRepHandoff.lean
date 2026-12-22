import Kernel.Proofs.EntryRestoreRepBus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Wipe where
  | page
  | boot

namespace Wipe

def pc : Wipe → Addr
  | .page => 0x208bf1
  | .boot => 0x208c30

def count : Wipe → Nat
  | .page => 512
  | .boot => 2048

def base : Wipe → Addr
  | .page => privatePage.base
  | .boot => 0x800000

def linear : Wipe → Addr
  | .page => 0xffff800000000000 + privatePage.base
  | .boot => 0x800000

def ptr (j : Wipe) (i : Nat) := j.base + BitVec.ofNat 64 (8*i)
def addr (j : Wipe) (i : Nat) := j.linear + BitVec.ofNat 64 (8*i)

def area (j : Wipe) (p : Addr) :=
  j.base.toNat ≤ p.toNat ∧ p.toNat < j.base.toNat + 8*j.count

def backed (j : Wipe) (m : Ram) := ∀ p, j.area p → (peek m p).isSome

omit [Kernel.Proofs.NetworkConfig] in
theorem page_area (p : Addr) : page.area p ↔ privatePage.contains p := Iff.rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_area (p : Addr) : boot.area p ↔ 0x800000 ≤ p.toNat ∧ p.toNat < 0x804000 :=
  Iff.rfl

variable {j : Wipe} {p : Addr} {i : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds (h : j.area p) :
    (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000) ∨
    (0x800000 ≤ p.toNat ∧ p.toNat < 0x804000) := by
  cases j
  · exact .inl h
  · exact .inr h

omit [Kernel.Proofs.NetworkConfig] in
theorem separated (h : j.area p) (hw : valid w) :
    ¬ Fixed w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p ∧ ¬ BootPT.area p ∧
      ¬ Descriptors.Area p ∧ ¬ NmiFrameBytes awsInterruptProfile p := by
  have b := bounds h
  have decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    rcases b with high|low
    · refine .inr (.inr (.inr (.inr (.inl ⟨0,?_⟩))))
      change 0xbc0000000 ≤ p.toNat ∧ p.toNat < 0xcc0000000
      omega
    · left
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have len := (key_length hw).2.1
    rintro (code|key|out)
    · unfold imm inText inRO at code
      omega
    · rw [payload_iff hw] at key
      omega
    · exact out decl
  · unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    omega
  · unfold MmioMemory
    rw [nic_addr hw]
    change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
      (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
    omega
  · unfold BootPT.area
    omega
  · unfold Descriptors.Area
    omega
  · rw [InterruptFrame.inside]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem limit (j : Wipe) : j.base.toNat + 8*j.count ≤ 2^38 ∧ j.count ≤ 2048 := by
  cases j <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem ptr_nat (hi : i < j.count) : (j.ptr i).toNat = j.base.toNat + 8*i := by
  have := j.limit
  exact addr_sum _ _ (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem byte (hi : i < j.count) (u : Nat) (hu : u < 8) :
    j.area (j.ptr i + BitVec.ofNat 64 u) := by
  have := j.limit
  unfold area
  rw [addr_sum _ _ (by rw [ptr_nat hi]; omega),ptr_nat hi]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem target (hi : i < j.count) (rdi : regRdi a.cpu = j.addr i)
    (root : a.cpu.CR3 = 0x1a00000) (pt : BootPT.Ready a.cpu.external)
    (mem : j.backed a.cpu.external) : Target .q (j.ptr i) (input e a) := by
  refine ⟨?_,fun u hu => mem _ (byte hi u hu)⟩
  cases j
  · have region : BusMemory.High page.linear page.base 4096 := by
      constructor <;> decide
    have h : BusMemory.High (regRdi a.cpu) (page.ptr i) 8 := by
      rw [rdi]
      apply region.sub
      change i < 512 at hi
      omega
    exact .inr ⟨h,root,pt⟩
  · left
    refine ⟨rdi,?_⟩
    change 0x100000 ≤ (boot.ptr i).toNat ∧ (boot.ptr i).toNat + 8 ≤ 2^30
    rw [ptr_nat hi]
    change i < 2048 at hi
    change 0x100000 ≤ 0x800000 + 8*i ∧ 0x800000 + 8*i + 8 ≤ 2^30
    omega

structure Cursor (j : Wipe) (i : Nat) (a : PlatformState) : Prop where
  left : i < j.count
  ip : a.cpu.RIP = j.pc
  dst : regRdi a.cpu = j.addr i
  zero : regRax a.cpu = 0
  remaining : regRcx a.cpu = BitVec.ofNat 64 (j.count-i)
  es : a.cpu.ES.is_code.isSome ∧ a.cpu.ES.is_64bit_mode_data_segment.isSome
  df : DirectionFlagClear a.cpu.RFLAGS
  root : a.cpu.CR3 = 0x1a00000
  pt : BootPT.Ready a.cpu.external
  mem : j.backed a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.nz (h : Cursor j i a) : regRcx a.cpu ≠ 0 := by
  intro eq
  have cnt := congrArg BitVec.toNat (h.remaining.symm.trans eq)
  have := j.limit
  have := h.left
  rw [addr_nat (by omega)] at cnt
  change j.count-i = 0 at cnt
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.site (h : Cursor j i a) : a.cpu.RIP.toNat ∈ Op.q.pcs := by
  rw [h.ip]
  cases j <;> decide

def postCpu (j : Wipe) (i : Nat) (e : PlatformEnv) (a : PlatformState) :=
  result .q (j.ptr i) (input e a)

theorem Cursor.issue (h : Cursor j i a) (ready : Live.Ready w e (normalized a))
    (clear : ¬ Resume.Pending a) : BusStep e a (j.postCpu i e a) :=
  bus ready clear h.es h.df h.site h.nz (target h.left h.dst h.root h.pt h.mem)

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.store (h : Cursor j i a) (e : PlatformEnv) :
    (j.postCpu i e a).external = memStore (input e a).external (j.ptr i) (0#64) := by
  have z : value .q (input e a) = 0#64 := by
    change (regRax a.cpu).setWidth 64 = _
    rw [h.zero]
    rfl
  change memStore _ _ (value .q (input e a)) = _
  rw [z] <;> rfl

theorem Cursor.journal (h : Cursor j i a) (ready : Live.Ready w e (normalized a))
    (clear : ¬ Resume.Pending a) : storesAt e a = BusMemory.entries (j.ptr i) (0#64) := by
  rw [(h.issue ready clear).stores, h.store, BusMemory.stores]
  change ((BusMemory.entries (j.ptr i) (0#64)).reverse ++ []).reverse = _
  simp

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.frame (h : Cursor j i a) (e : PlatformEnv) :
    Frame (fun p => ¬ j.area p) a.cpu.external (j.postCpu i e a).external.ram := by
  rw [h.store, bus_store_ram]
  intro p hp
  exact memStore_getElem?_of_ne _ _ _ p fun u hu eq => hp (eq ▸ byte h.left u hu)

end Wipe
end Kernel.Proofs.Direct.EntryRestore.Rep
