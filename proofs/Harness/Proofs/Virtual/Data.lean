import Harness.Proofs.Virtual.Fetch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

def Usable (m : Slot a live) (v : Address) (n : Nat) :=
  Span live v.toNat n ∧ ∀ i < n, (PhysicalMemory.read m (v + BitVec.ofNat 64 i)).isSome

theorem read_written (m : Slot a live) (x : Address) (b : UInt8) (ok : IsMapped live x.toNat) :
    PhysicalMemory.read (PhysicalMemory.write m x b) x = some b := by
  have map : (view a live).vaToPa x = some (Window.base a x.toNat) := translates.mpr ⟨ok,rfl⟩
  rw [mapped_read _ map,mapped_write _ map]
  simp

theorem read_other (m : Slot a live) (x y : Address) (b : UInt8) (ne : x ≠ y) :
    PhysicalMemory.read (PhysicalMemory.write m x b) y = PhysicalMemory.read m y := by
  cases hx : (view a live).vaToPa x with
  | none => simp [PhysicalMemory.write,hx]
  | some pa =>
    cases hy : (view a live).vaToPa y with
    | none => simp [PhysicalMemory.read,hy]
    | some pb =>
      have different : pa ≠ pb := fun eq => ne (unique_byte (eq ▸ hx) hy)
      rw [mapped_read _ hy,mapped_read _ hy,mapped_write _ hx]
      simp [Std.ExtHashMap.getElem?_insert,different]

variable [b : Bindings]

scoped instance dataModel : DataModel (Slot a live) where
  DataReady := Ok
  Accessible _ := Usable
  dataReady_cs h := h.window.ctl.cpu.cs
  dataReady_lma h := h.window.ctl.cpu.efer.lma
  dataReady_debug h := h.window.ctl.cpu.debug
  dataReady_cpl {s} h := by
    have eq : s.CPL = 3 := h.window.ctl.user
    rw [eq]
    decide
  dataReady_smrr h := h.window.ctl.smrr
  dataReady_oracle h _ := h.other rfl rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h f eq := h.other f eq
  modelReady_segments h := h.segments
  StoreSafe v := Span live v.toNat
  modelReady_memStore _ _ x h _ safe f m := h.store f x m safe
  alignmentOff h := h.align_ok
  canonical h := h.canonical
  lass h := h.lass_ok
  accessible_present h := h.2
  accessible_write {_ m _ _} x b h :=
    ⟨h.1,fun i hi => MemoryLayout.write_present m x _ b (h.2 i hi)⟩
  read_write_self m v _ x h _ i hi := by
    apply read_written
    exact (translates.mp (reaches_byte a h.1 hi)).1
  read_write_offset m x y b diff := read_other m x y b (fun eq => diff (eq ▸ rfl))
  translate h l mode n size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := translate h.window l mode n size pos bound shadow
      (cpl.trans h.window.ctl.user) explicit ok.1
    exact ⟨_,tr,id⟩

scoped instance stackModel : StackModel (Slot a live) where
  modelReady_stack h := h.stack
  dataReady_cet h := h.window.ctl.cr4.toControlFlowEnforcementDisabled
  translateStack h l n size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := translate h.window l .Memory_Write n size pos bound shadow
      (cpl.trans h.rpl) explicit ok.1
    exact ⟨_,tr,id⟩

end JobChannel.Startup.Virtual
