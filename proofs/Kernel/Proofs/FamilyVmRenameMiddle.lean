import Kernel.Proofs.FamilyVmRenameTail

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
open Paths (PathEffect PathEffectF PathResultF pathScratch)
open Paths.Remove (Kind)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x y : View} {o t d : Nat}

theorem callFrame (n : Ram) : Frame (fun p => ¬ Window 0x123fed0 16 p) n (Child.callRam n) := by
  unfold Child.callRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_) ?_ ?_
  all_goals first
    | (simp only [BitVec.reduceToNat]; omega)
    | (intro p hp l u; simp only [BitVec.reduceToNat] at l u; exact hp ⟨by omega,by omega⟩)

theorem Live.call (h : Live rs m x) (hn : x.ram = n) (sp : y.regs[4] = 0x123fee0)
    (bp : y.regs[5] = 0x123ff10) (ram : y.ram = Child.callRam n) : Live rs m y := by
  have fr := callFrame n
  refine ⟨sp,bp,?_,?_,?_⟩
  · rw [ram]
    exact (hn ▸ h.saved).frame (fr.mono fun p hp => by unfold Window at *; omega)
  · rw [ram,fr.load (n := 64) ⟨by decide,by decide,fun p lo hi => by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega⟩]
    exact hn ▸ h.ret
  · rw [ram]
    refine (hn ▸ h.effect).trans (PathEffectF.scratch (fr.mono ?_))
    intro p hp
    have outside := hp.2
    unfold pathScratch Window at outside
    unfold Window
    omega

theorem callTables (rt : RuntimeTables w n) : RuntimeTables w (Child.callRam n) := by
  refine (PathEffect.scratch ((callFrame n).mono ?_)).tables rt
  intro p hp
  have outside := hp.2
  unfold pathScratch Window at outside
  unfold Window
  omega

theorem childStage (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (PathResultF rs m) := by
  obtain ⟨scan,flag,hf,run⟩ := Child.children (Child.callRam n) t 255 (n := 1) rfl (by decide)
  obtain ⟨rest,tail⟩ := putThenMove (rs := rs) (m := m) (Child.callRam n) lo ht lo' ho hd
    (callTables rt)
  refine ⟨1+(3+(4+(scan+(8+(if flag = 0 then rest else 7))))),
    fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (Child.arg pc h.sp h.bp bx).bind ?_
  rintro v ⟨arg,vkeep⟩
  refine arg.call.bind ?_
  rintro u ⟨upc,inner⟩
  rw [ram] at inner
  refine (inner.start upc).bind ?_
  rintro c ⟨cpc,cl,cur⟩
  refine (run v.regs c cur cpc cl).bind ?_
  rintro z ⟨zpc,zcl,zin⟩
  refine (zin.leave zpc hf zcl).bind ?_
  rintro y ⟨ypc,yax,ysp,ybp,ykeep,yram⟩
  have keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs :=
    (vkeep.mono (by intro j hj; simp at hj ⊢; omega)).trans ykeep
  have live : Live rs m y := h.call ram ysp ybp yram
  by_cases empty : flag = 0
  · simp only [empty,ite_true] at ypc ⊢
    exact tail y live yram ypc ((keep 12 (by decide) (by decide)).trans r12)
      ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
      ((keep 14 (by decide) (by decide)).trans r14)
  · simp only [empty,ite_false] at ypc ⊢
    exact live.exit ypc (by rw [yax empty]; decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
