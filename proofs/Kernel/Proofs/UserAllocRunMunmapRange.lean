import Kernel.Proofs.UserAllocRunRangeExit
import Kernel.Proofs.UserAllocRunHugeCall
import Kernel.Proofs.UserAllocRunSpan

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (current LayoutWords layoutArea cr3Addr cr3_nat)
open Kernel.Proofs.Direct.UserAlloc (pageUp hugeUp indexOf4K indexOf2M munmapSpan4K munmapSpan2M)
open Kernel.Proofs.Direct.UserAlloc.Unmap (Call stack stack_frame fits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Arena (s : Fin 16) (m : Ram) : Prop where
  layout : LayoutWords m
  root : current m s → memLoad m (cr3Addr s) 64 = c6iMetalLayout.slotPml4 s

variable {s : Fin 16} {x y : View} {pc ret len : Addr} {m n : Ram}

theorem Arena.scratch (a : Arena s m) (h : Frame (fun p => ¬ Window 0x123fe18 256 p) m n) :
    Arena s n := by
  have cur : current n s = current m s := by
    have win : Inside (fun p => ¬ Window 0x123fe18 256 p) 0x20d1f0 4 := by
      refine ⟨by decide,by decide,?_⟩
      intro p l u
      simp only [BitVec.reduceToNat] at l u
      unfold Window
      omega
    unfold current
    rw [h.load (n := 32) win]
  constructor
  · apply a.layout.frame
    apply h.mono
    intro p area
    unfold layoutArea Window at area
    unfold Window
    omega
  · intro same
    rw [cur] at same
    refine Eq.trans (h.load ?_) (a.root same)
    have pos := cr3_nat s
    exact ⟨by omega,by omega,fun p l u => by unfold Window; omega⟩

theorem callScratch (c : Call x pc ret len y) :
    Frame (fun p => ¬ Window 0x123fe18 256 p) x.ram y.ram := by
  refine ((stack_frame x).mono ?_).trans (c.frame.mono ?_)
  all_goals
    intro p hp
    unfold Window at hp ⊢
    omega

theorem munmapCaller (a : Arena s x.ram) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (c : Call x pc ret len y) (low : ret.toNat < 2^30) : RangeCall s 0x123fed8 ret y := by
  have inner := a.scratch (callScratch c)
  exact ⟨c.proc.trans proc,inner.layout,⟨by decide,by decide⟩,c.sp,c.ra,low,inner.root⟩

def costSmall (s : Fin 16) (x y : View) : Nat :=
  unmapCost4K s 0x123fed8 (indexOf4K x.regs[6]) (indexOf4K (pageUp x.regs[2]+x.regs[6])) y

def costHuge (s : Fin 16) (x y : View) : Nat :=
  unmapCost2M s 0x123fed8 (indexOf2M x.regs[6]) (indexOf2M (hugeUp x.regs[2]+x.regs[6])) y

theorem munmap4K (a : Arena s x.ram) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (c : Call x 0x205520 0x20bacc (pageUp x.regs[2]) y) (fit : fits x.regs[6] x.regs[2])
    (al : x.regs[6].toNat % 4096 = 0) (nz : x.regs[2] ≠ 0) :
    Cert (costSmall s x y) y (RangeExit s 0x123fed8 0x20bacc y) := by
  have span := munmapSpan4K fit.1 al nz fit.2
  refine user_unmap_range (munmapCaller a proc c (by decide)) span.le span.bound c.pc_eq
    (c.va.trans span.va) ?_
  rw [c.size,c.va]
  exact span.finish

theorem munmap2M (a : Arena s x.ram) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (c : Call x 0x207a70 0x20bb2f (hugeUp x.regs[2]) y)
    (lo : 0x200000000 ≤ x.regs[6].toNat) (al : x.regs[6].toNat % 0x200000 = 0)
    (nz : x.regs[2] ≠ 0) (hi : x.regs[6].toNat + x.regs[2].toNat ≤ 0x200000000 + hugeBytes s) :
    Cert (costHuge s x y) y (RangeExit s 0x123fed8 0x20bb2f y) := by
  have span := munmapSpan2M lo al nz hi
  refine user_unmap_huge_range (munmapCaller a proc c (by decide)) span.le span.bound c.pc_eq
    (c.va.trans span.va) ?_
  rw [c.size,c.va]
  exact span.finish

end Kernel.Proofs.Direct.SlotModel.UserAlloc
