import Kernel.Proofs.ProcessRunPublish
import Kernel.Proofs.ProcessRunInheritSites
import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (PidBound)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip2014f0
slot_rule ProcessRun.ip2014f8
slot_rule ProcessRun.ip2014fe
slot_rule ProcessRun.ip201506
slot_rule ProcessRun.ip20150c
slot_rule ProcessRun.ip201514
slot_rule ProcessRun.ip201520
slot_rule ProcessRun.ip201526
slot_rule ProcessRun.ip20152e
slot_rule ProcessRun.ip201534

structure InheritSource (m : Ram) (p c : Fin 16) : Prop where
  diff : p ≠ c
  big : 3 ≤ c.val
  free : memLoad m (fieldAddr c 688) 32 = 0
  uid : memLoad m (fieldAddr p 700) 32 = 2
  fs : memLoad m (fieldAddr p 708) 32 = 1
  fork : memLoad m (fieldAddr p 712) 32 = 1

variable {p c : Fin 16} {m n : Ram} {s : TraceStates} {k : Nat} {pid : BitVec 32} {x : View}

theorem InheritSource.of_roles (r : Roles s k) (h : live lm (s k) p)
    (can : memLoad (s k).cpu.external (fieldAddr p 712) 32 ≠ 0)
    (big : 3 ≤ c.val) (free : memLoad (s k).cpu.external (fieldAddr c 688) 32 = 0) :
    InheritSource (s k).cpu.external p c := by
  have f : field (s k) c lm.procStateOff = 0 :=
    UInt32.toBitVec_inj.mp ((field_load (s k) c (off := 688) (by decide)).symm.trans free)
  have diff : p ≠ c := by
    rintro rfl
    exact free_not_live f h
  have cap : field (s k) p lm.procCanForkOff ≠ 0 := by
    intro bad
    exact can ((field_load _ p (off := 712) (by decide)).trans (congrArg UInt32.toBitVec bad))
  obtain ⟨uid,fs,fork⟩ := r.fork_source h cap
  exact ⟨diff,big,free,
    (field_load _ p (off := 700) (by decide)).trans (congrArg UInt32.toBitVec uid),
    (field_load _ p (off := 708) (by decide)).trans (congrArg UInt32.toBitVec fs),
    (field_load _ p (off := 712) (by decide)).trans (congrArg UInt32.toBitVec fork)⟩

theorem InheritSource.frame (h : InheritSource m p c) (fr : Frame RoleBytes m n) :
    InheritSource n p c := by
  have read (i : Fin 16) (off : Nat) (lo : 688 ≤ off) (hi : off ≤ 712) :
      memLoad n (fieldAddr i off) 32 = memLoad m (fieldAddr i off) 32 :=
    fr.load (role_inside i lo hi)
  exact ⟨h.diff,h.big,(read c 688 (by decide) (by decide)).trans h.free,
    (read p 700 (by decide) (by decide)).trans h.uid,
    (read p 708 (by decide) (by decide)).trans h.fs,
    (read p 712 (by decide) (by decide)).trans h.fork⟩

def inheritRam (m : Ram) (p c : Fin 16) (pid : BitVec 32) :=
  let t := memStore m (fieldAddr c 692) pid
  let t := memStore t (fieldAddr c 696) (memLoad t (fieldAddr p 692) 32)
  let t := memStore t (fieldAddr c 700) (memLoad t (fieldAddr p 700) 32)
  let t := memStore t (fieldAddr c 704) 0#32
  let t := memStore t (fieldAddr c 708) (memLoad t (fieldAddr p 708) 32)
  memStore t (fieldAddr c 712) (memLoad t (fieldAddr p 712) 32)

theorem InheritSource.prepared (h : InheritSource m p c) (nz : pid ≠ 0) :
    Prepared (inheritRam m p c pid) c pid ∧
      memLoad (inheritRam m p c pid) (fieldAddr c 696) 32 =
        memLoad m (fieldAddr p 692) 32 := by
  have diff := h.diff
  refine ⟨⟨h.big,nz,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp (disch := first | decide +kernel |
      (unfold Separate; rw [field_nat _ (by decide),field_nat _ (by decide)]; omega))
      only [inheritRam,read_back,read_past]
  · exact h.free
  · exact h.uid
  · rfl
  · exact h.fs
  · exact h.fork

def offIdentity (c : Fin 16) (a : Addr) : Prop :=
  ¬ Window (0x20d210 + 912*c.val + 692) 24 a

theorem inherit_frame (m : Ram) (p c : Fin 16) (pid : BitVec 32) :
    Frame (offIdentity c) m (inheritRam m p c pid) := by
  unfold inheritRam
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => rw [field_nat _ (by decide)]; omega
       case refine_3 =>
         intro q h lo hi
         rw [field_nat _ (by decide)] at lo hi
         unfold offIdentity Window at h
         omega)

theorem inherit_bound (h : PidBound m) (p c : Fin 16) (pid : BitVec 32) :
    PidBound (inheritRam m p c pid) := by
  apply h.frame
  apply (inherit_frame m p c pid).mono
  intro a hp
  unfold offIdentity Window
  unfold Window at hp
  omega

theorem pid_roles (m : Ram) (pid : BitVec 32) :
    Frame RoleBytes m (memStore m 0x20d1f4 pid) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  rintro a ⟨i,h⟩ _ hi
  change a.toNat < 0x20d1f4 + 4 at hi
  unfold Window at h
  omega

structure Inherited (x : View) (p c : Fin 16) (pid : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x20153c
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = inheritRam x.ram p c pid
  prepared : Prepared y.ram c pid
  ppid : memLoad y.ram (fieldAddr c 696) 32 = memLoad x.ram (fieldAddr p 692) 32

def allocatedRam (m : Ram) := memStore m 0x20d1f4 (memLoad m 0x20d1f4 32 + 1)

structure ChildFields (x : View) (p c : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x20153c
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = inheritRam (allocatedRam x.ram) p c (memLoad x.ram 0x20d1f4 32)
  prepared : Prepared y.ram c (memLoad x.ram 0x20d1f4 32)
  ppid : memLoad y.ram (fieldAddr c 696) 32 = memLoad x.ram (fieldAddr p 692) 32
  bound : PidBound y.ram

end Kernel.Proofs.Direct.SlotModel.ProcessRun
