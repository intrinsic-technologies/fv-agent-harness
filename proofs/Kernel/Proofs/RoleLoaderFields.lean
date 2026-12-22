import Kernel.Proofs.RoleLoaderImage
import Kernel.Proofs.AllocationMaps
import Kernel.Proofs.Checked.FirstUser
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev proc (i : Fin 16) := Transport.proc KernelLinkMap.pinned i
abbrev field (m : Ram) (i : Fin 16) (off : Nat) :=
  ramReadU32 m (proc i + BitVec.ofNat 64 off)

structure Fields (m : Ram) (i : Fin 16) : Prop where
  state : field m i 688 = 1
  pid : field m i 692 = (i.val + 1).toUInt32
  ppid : field m i 696 = 0
  uid : field m i 700 = (i.val + 1).toUInt32
  net : field m i 704 = (if i.val = 0 then 1 else 0)
  fs : field m i 708 = (if i.val = 1 then 1 else 0)
  fork : field m i 712 = (if i.val = 1 then 1 else 0)

def IdentityRange (i : Fin 16) (p : Addr) :=
  Window ((proc i).toNat + 688) 28 p

def setFields (m : Ram) (i : Fin 16) (uid net fs fork : BitVec 32) : Ram :=
  let p := proc i
  let m := memStore m (p + 688) 1#32
  let pid := memLoad m 0x20d1f4 32
  let m := memStore m 0x20d1f4 (pid + 1)
  let m := memStore m (p + 692) pid
  let m := memStore m (p + 700) uid
  let m := memStore m (p + 704) net
  let m := memStore m (p + 708) fs
  memStore m (p + 712) fork

variable {i : Fin 16} {m t : Ram} {s : TraceStates} {k : Nat}

theorem proc_nat (i : Fin 16) : (proc i).toNat = 0x20d210 + 912 * i.val :=
  addr_nat (n := 0x20d210 + 912 * i.val) (by omega)

theorem field_read (m : Ram) (i : Fin 16) {off : Nat} (hi : off + 4 ≤ 912) :
    (field m i off).toBitVec = memLoad m (proc i + BitVec.ofNat 64 off) 32 := by
  let a := proc i + BitVec.ofNat 64 off
  let u : Uart.Bus := ⟨m,0,[],[]⟩
  have bound : a.toNat + 4 ≤ 2^30 := by
    have := proc_nat i
    unfold a
    rw [addr_sum _ _ (by omega)]
    omega
  exact (BusMemory.load_dword u a bound).symm.trans (BusMemory.load_ram u a 32 bound)

theorem Fields.frame (h : Fields m i) (hf : Frame (IdentityRange i) m t) : Fields t i := by
  have same (off : Nat) (lo : 688 ≤ off) (hi : off + 4 ≤ 716) :
      field t i off = field m i off := by
    apply UInt32.toBitVec_inj.mp
    rw [field_read t i (by omega),field_read m i (by omega)]
    apply hf.load
    have := proc_nat i
    unfold Inside
    rw [addr_sum _ _ (by omega)]
    refine ⟨by omega,by omega,?_⟩
    intro p hp hq
    unfold IdentityRange Window
    omega
  constructor
  · exact (same _ (by decide) (by decide)).trans h.state
  · exact (same _ (by decide) (by decide)).trans h.pid
  · exact (same _ (by decide) (by decide)).trans h.ppid
  · exact (same _ (by decide) (by decide)).trans h.uid
  · exact (same _ (by decide) (by decide)).trans h.net
  · exact (same _ (by decide) (by decide)).trans h.fs
  · exact (same _ (by decide) (by decide)).trans h.fork

theorem setFields_initial (r : Role) (m : Ram)
    (clear : Bytes m (proc r.slot).toNat 912 (fun _ => 0))
    (next : memLoad m 0x20d1f4 32 = BitVec.ofNat 32 (r.slot.val + 1)) :
    let t := setFields m r.slot (BitVec.ofNat 32 (r.slot.val + 1))
      (if r.slot.val = 0 then 1 else 0) (if r.slot.val = 1 then 1 else 0)
      (if r.slot.val = 1 then 1 else 0)
    Fields t r.slot ∧ memLoad t 0x20d1f4 32 = BitVec.ofNat 32 (r.slot.val + 2) := by
  have parent : memLoad m (proc r.slot + 696) 32 = 0 := by
    have zero := Allocation.zero_field (width := 32) (offset := 696) clear (by decide)
    rw [bump,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at zero
    exact zero.ram rfl
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try
    apply UInt32.toBitVec_inj.mp
    rw [field_read _ _ (by decide)]
  all_goals
    revert next parent
    cases r <;> intro nx pp <;>
      simp (disch := decide +kernel) only [setFields,BitVec.ofNat_eq_ofNat,read_past,read_back] <;>
      first | rfl | exact nx | exact pp | exact congrArg (fun v : BitVec 32 => v + 1) nx

theorem Fields.original (first : Kernel.Proofs.Checked.FirstUser s k) (hi : i.val < 3)
    (h : Fields (s k).cpu.external i) : Transport.original KernelLinkMap.pinned s k i := by
  refine ⟨hi,k,Nat.le_refl _,first,?_⟩
  intro j lo up
  have eq : j = k := by omega
  subst j
  exact ⟨.inl h.state,h.pid,h.uid,h.net,h.fs,h.fork⟩

end Kernel.Proofs.Direct.RoleLoader
