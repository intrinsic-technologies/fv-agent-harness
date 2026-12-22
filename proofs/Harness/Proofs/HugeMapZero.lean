import Harness.Proofs.HugeMapStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

theorem hugeZeroMapped (map : Direct.Mapped r k root)
    (tr : Trail r k l (fun y => localStack sp y ∨ area a n y))
    (hi : sp.toNat ≤ 0x1600000) (lo : 2^32 ≤ a.toNat) : Direct.Mapped r l root := by
  letI := binding r k
  have update : Direct.Enabled root (stage r l) := by
    refine ⟨map.width,fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 (stage r l) tr.ctrl.1).trans
      (map.typed pa hp),map.high.of_agree ?_⟩
    intro x hx
    rw [stage_ram,stage_ram]
    have sep : 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := hx
    exact tr.byte x (.inr (.inl hx)) (by unfold localStack area; omega)
  exact @Direct.Enabled.mk (binding r l) root _ update.width update.typed update.high

theorem hugeZeroPage (pg : PhysPage (M r k) (a + num n))
    (tr : Trail r k l (fun y => localStack sp y ∨ area a n y))
    (hi : sp.toNat ≤ 0x1600000) (pos : (a + num n).toNat = a.toNat+n) :
    PhysPage (M r l) (a + num n) := by
  refine ⟨pg.lo,pg.hi,pg.align,?_⟩
  intro j hj
  have := pg.lo
  have addr := pg.addr hj
  rw [tr.byte _ (.inr (.inr (by omega))) (by unfold localStack area; omega)]
  exact pg.live j hj

theorem hugeZeroAppend (lt : i < Hybrid.hugePages slot) (bd : n < 512)
    (hi : sp.toNat ≤ 0x1600000)
    (tr : Trail r k l (fun y => localStack sp y ∨ area (hugePhys slot i + num (4096*n)) 4096 y))
    (z : Zeroed (M r k) (hugePhys slot i) (4096*n))
    (cell : Zeroed (M r l) (hugePhys slot i + num (4096*n)) 4096) :
    Zeroed (M r l) (hugePhys slot i) (4096*(n+1)) := by
  intro j hj
  by_cases early : j < 4096*n
  · have loc := hugePhysByte lt j (by unfold hugePageSize; omega)
    have pos := (hugePhysByte lt (4096*n) (by unfold hugePageSize; omega)).1
    have lo := (hugePhysBounds lt).2.2.1
    rw [tr.byte _ (.inr loc.2) (by unfold localStack area; have := loc.1; omega)]
    exact z j early
  · have eq : hugePhys slot i + num j =
        hugePhys slot i + num (4096*n) + num (j-4096*n) := by
      rw [BitVec.add_assoc,Transfer.num_add,show 4096*n + (j-4096*n) = j by omega]
    rw [eq]
    exact cell _ (by omega)

theorem hugeZeroLoop (o : Ordinary r) (h : Here r k root 0x207a20) (room : Room sp 16)
    (data : HugeMapData r k root slot i) (regs : HugeZeroRegs r k slot i sp 0)
    (n : Nat) (bd : n ≤ 512) :
    ∃ l, l = k+2066*n ∧ Walk r k l root (if n < 512 then 0x207a20 else 0x207a40)
      (fun y => localStack sp y ∨ area (hugePhys slot i) (4096*n) y) ∧
    HugeZeroRegs r l slot i sp n ∧ Zeroed (M r l) (hugePhys slot i) (4096*n) := by
  induction n with
  | zero =>
    exact ⟨k,rfl,⟨h,Trail.refl⟩,regs,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ n ih =>
    have lt : n < 512 := by omega
    obtain ⟨l,len,run,pre,z⟩ := ih (by omega)
    rw [ite_eq_left lt] at run
    have hi : sp.toNat ≤ 0x1600000 := by have := room.hi; omega
    have pos := (hugePhysByte data.lt (4096*n) (by unfold hugePageSize; omega)).1
    have pg := hugeZeroPage (data.page n lt) run.trail hi pos
    have map := hugeZeroMapped data.direct run.trail hi (hugePhysBounds data.lt).2.2.1
    obtain ⟨m,ticks,step,post,cell⟩ := hugeZeroStep o run.atEnd map pg room lt pre
    refine ⟨m,by omega,⟨step.atEnd,(run.trail.widen ?_).trans (step.trail.widen ?_)⟩,post,
      hugeZeroAppend data.lt lt hi step.trail z cell⟩
    · unfold localStack area; omega
    · unfold localStack area; omega

theorem hugeZero (o : Ordinary r) (h : Here r k root 0x207a20) (room : Room sp 16)
    (data : HugeMapData r k root slot i) (regs : HugeZeroRegs r k slot i sp 0) :
    ∃ l, l = k+2066*512 ∧ Walk r k l root 0x207a40
      (fun y => localStack sp y ∨ area (hugePhys slot i) hugePageSize y) ∧
    HugeZeroRegs r l slot i sp 512 ∧ Zeroed (M r l) (hugePhys slot i) hugePageSize := by
  exact hugeZeroLoop o h room data regs 512 (by decide)

end VmClock
end JobChannel.HTTPS.Agent.Low
