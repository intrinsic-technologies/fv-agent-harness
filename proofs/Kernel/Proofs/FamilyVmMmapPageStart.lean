import Kernel.Proofs.FamilyVmMmapPageMap

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K kept brkArea pageUp_nat)
open Kernel.Proofs.Direct.UserMap (layoutArea)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
open Kernel.Proofs.Direct.Schedule (cell procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem setupFrame (m : Ram) (v1 : BitVec 32) (v2 v3 v4 : Addr) :
    Frame (fun p => ¬ Window 0x123feb8 40 p) m
      (memStore (memStore (memStore (memStore m 0x123fedc v1) 0x123fed0 v2) 0x123fec8 v3) 0x123feb8 v4) := by
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_) (by decide) ?_
  all_goals
    intro p hp lo hi
    try simp only [BitVec.reduceToNat] at lo hi
    unfold Window at hp
    omega

theorem savedSetup {u y z : View} (h : MmapPageAt u y) (c : PageFirstCall u y z) : SavedPage u z.ram := by
  rw [c.ram]
  refine ⟨?_,?_,?_⟩
  · rw [read_past _ _ _ _ _ (by decide)]
    exact (word64_at _ _ _).trans h.len
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]
    exact (word64_at _ _ _).trans h.addr
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]
    exact (memLoad_memStore_of_le _ _ (n := 32) rfl (by decide) _).trans h.fixed

theorem pageFix {s : Fin 16} {x u y : View} (r : Started s 19 x u) (a : Arena s x.ram)
    (h : MmapPageAt u y) : FixInv s u y.ram := by
  have sl := s.isLt
  refine ⟨(r.arena a).layout.frame (h.frame.mono fun p hp => by unfold layoutArea Window at hp; unfold Window; omega),
    h.frame.mono fun p hp => hp.1.1,h.frame.mono fun p hp => by unfold brkArea Window at hp; unfold Window; omega,
    ⟨h.proc,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩⟩

theorem pageNz {n : Addr} (h0 : n ≠ 0) (hs : n.toNat ≤ 0x1fffff) : 0#64 ≠ Direct.UserAlloc.pageUp n := by
  have hn : n.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have e := pageUp_nat n (by omega)
  intro h
  rw [← h] at e
  have z : (0#64 : Addr).toNat = 0 := rfl
  rw [z] at e
  omega

def StartOut (u : View) (z : View) : Prop :=
  (∃ c, c ≤ 1 ∧ PageHead u 8192 c z) ∨
    ((0x1000#64 : Addr) = Direct.UserAlloc.pageUp u.regs[2] ∧ PageFound u 8192 z)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
