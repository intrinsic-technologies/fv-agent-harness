import Kernel.Proofs.FamilyVmPhysReturned
import Kernel.Proofs.FamilyVmMmapHugeRows
import Kernel.Proofs.FamilyVmMmapFreeHuge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (HugeCaller HugeReturned)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {x u y : View} {v : Addr}

theorem pearlyJ {cost : Nat} (r : Started s 19 x u) (f : FixedLow x)
    (br : ∀ {y : View}, MmapAt u y → Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v)) :
    PRRun s (29 + (cost + 8)) u (Unmap.Returned s u v) := by
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have pre := Registry.PC.PhysicalJournal.Checked.Vm.mmapFixed pc r.sp r.ret
    (by rw [r.second]; exact f.len) (by rw [more.1]; exact f.anon) (by rw [more.1]; exact f.fixed)
    (by rw [r.first]; exact f.low)
  refine (PRRun.cert s pre).bind fun y h => ?_
  refine (PRRun.cert s (br h)).bind fun y2 ex => ?_
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapEpilogue ex)).weaken fun y3 ep => ?_
  obtain ⟨pc3,sp3,v3,bx3,bp3,r12,r13,r14,r15,ram3⟩ := ep
  exact ⟨pc3,sp3,v3,bx3,bp3,r12,r13,r14,r15,Unmap.EffectOn.scratch (by rw [ram3]; exact ex.frame)⟩

theorem phugeBackJ (h : MmapHugeAt u y)
    (procE : u.regs[7] = entryAddr s) (lay : LayoutWords u.ram) :
    PRRun s (3 + 17) y (HugeBack u (bump (hugeBytes s))) := by
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.hugeCall h)).bind fun z c => ?_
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
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.user_huge_bytes hc (by decide))).weaken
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

theorem phugeJ {ec cost : Nat} (r : Started s 19 x u)
    (ar : Arena s x.ram) (len : x.regs[6] ≠ 0) (anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0)
    (entry : ∀ {y : View}, MmapPro u y → Registry.PC.PhysicalJournal.Cert ec y (MmapHugeAt u))
    (br : ∀ {y : View}, HugeBack u (bump (hugeBytes s)) y →
      Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v)) :
    PRRun s (26 + (ec + ((3 + 17) + (cost + 8)))) u (Unmap.Returned s u v) := by
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have pre := Registry.PC.PhysicalJournal.Checked.Vm.mmapPro pc r.sp r.ret
    (by rw [r.second]; exact len) (by rw [more.1]; exact anon)
  refine (PRRun.cert s pre).bind fun y h => ?_
  refine (PRRun.cert s (entry h)).bind fun y1 h1 => ?_
  refine (phugeBackJ h1 r.proc (r.arena ar).layout).bind fun y2 h2 => ?_
  refine (PRRun.cert s (br h2)).bind fun y3 ex => ?_
  refine (PRRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapEpilogue ex)).weaken fun y4 ep => ?_
  obtain ⟨pc4,sp4,v4,bx4,bp4,r12,r13,r14,r15,ram4⟩ := ep
  exact ⟨pc4,sp4,v4,bx4,bp4,r12,r13,r14,r15,Unmap.EffectOn.scratch (by rw [ram4]; exact ex.frame)⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
