import Kernel.Proofs.FamilyVmMmapHugeCall
import Kernel.Proofs.FamilyVmTick

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (HugeCaller HugeReturned)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {u y : View}

theorem pushFrame (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window 0x123feb8 8 p) m (memStore m 0x123feb8 v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem hugeBackJ (h : MmapHugeAt u y)
    (procE : u.regs[7] = entryAddr s) (lay : LayoutWords u.ram) :
    JRun s (3 + 17) y (HugeBack u (bump (hugeBytes s))) := by
  refine (JRun.cert s (Registry.PC.Journal.Checked.Vm.hugeCall h)).bind fun z c => ?_
  obtain ⟨pc,sp,bx,di,_,r12,r13,r14,ram⟩ := c
  have push := pushFrame y.ram (0x20b903 : Addr)
  rw [← ram] at push
  have layZ : LayoutWords z.ram := by
    refine lay.frame ((h.frame.mono fun p hp => ?_).trans (push.mono fun p hp => ?_)) <;>
      (unfold layoutArea Window at hp; unfold Window; omega)
  have hc : HugeCaller s 0x123feb0 0x20b903 z := by
    refine ⟨⟨by rw [sp]; decide,⟨by decide,by decide,fun q lo hi => ?_⟩,by decide,?_⟩,pc,di.trans procE,
      by decide,layZ.size s⟩
    · simp only [BitVec.reduceToNat] at lo hi
      exact .inr (.inl ⟨by omega,by omega⟩)
    · rw [ram]
      exact word64_at _ _ _
  refine (JRun.cert s (Registry.PC.Journal.Checked.SlotModel.UserAlloc.user_huge_bytes hc (by decide))).weaken
    fun w hr => ?_
  have keep (k : Nat) (hk : k < 32) (no : k ∉ [0,1,4,7]) : w.regs[k] = z.regs[k] := hr.regs k hk no
  have back : Frame (fun p => ¬ Window 0x123feb0 16 p) y.ram w.ram :=
    (push.mono fun p hp hw => hp (by unfold Window at hw ⊢; omega)).trans
      (hr.frame.mono fun p hp hw => hp (by simp only [BitVec.reduceToNat] at hw ⊢; unfold Window at hw ⊢; omega))
  have word (a : Addr) (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad w.ram a 64 = memLoad y.ram a 64 :=
    back.load ⟨by omega,by omega,fun q l2 h2 => by unfold Window; omega⟩
  refine ⟨hr.pc,by rw [hr.sp]; decide,hr.bytes,(keep 3 (by decide) (by decide)).trans bx,
    (keep 14 (by decide) (by decide)).trans (r14.trans h.addr),
    (keep 13 (by decide) (by decide)).trans (r13.trans h.len),?_,
    h.frame.trans (back.mono fun p hp hw => hp (by unfold Window at hw ⊢; omega)),
    (word _ (by decide) (by decide)).trans h.bx,(word _ (by decide) (by decide)).trans h.r12,
    (word _ (by decide) (by decide)).trans h.r13,(word _ (by decide) (by decide)).trans h.r14,
    (word _ (by decide) (by decide)).trans h.r15,(word _ (by decide) (by decide)).trans h.bp,
    (word _ (by decide) (by decide)).trans h.ret⟩
  rw [keep 12 (by decide) (by decide),r12]
  exact h.fixed

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
