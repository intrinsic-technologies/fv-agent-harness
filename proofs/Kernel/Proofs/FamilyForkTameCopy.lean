import Kernel.Proofs.FamilyForkTamePage
import Kernel.Proofs.FamilyForkCopySlot

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage.Page (Loop Post)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK ForkKT)
variable {world : InitialWorld} {D : Addr → Prop} {C : Prop}
variable {s ret dst d src a : Addr} {x y : View} {J : Addr → UInt8 → Prop}

theorem kcopy_page_forkK (h : Kernel.Proofs.Direct.UserImage.Page.Caller s ret dst d src a x)
    (hs : Caller s ret dst d src a x) (lo : 0x1220000 ≤ s.toNat) (hiS : s.toNat + 8 ≤ 0x1240000)
    (source : HighCert.OffKey world a 4096) (dest : HighCert.OffKey world d 4096)
    (sourceOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (a + bump k))
    (destOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v)
    (destK : ∀ k, k < 4096 → ¬ ForkKT (d + bump k)) :
    FTrackK world C D J 2577 x (Post s ret d a x) := by
  refine (FTrackK.ofAvoid (enterK hs lo hiS)).bind (k := 2562) fun y entry => ?_
  have body : FTrackK world C D J (5*512) y (Loop s dst d src a x 512) :=
    FTrackK.iterate (Loop s dst d src a x)
      (fun hi => cycle_forkK h hs source dest sourceOff destOff log destK hi) 512 rfl entry.start
  exact body.bind (k := 2) fun _ l =>
    FTrackK.ofAvoid (Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Page.restore hs l)

end UserImage.Page

namespace UserImage
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.UserImage (Invoked Slice journal Returned)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK ForkKT)
open UserRun (SlotBacked)
variable {world : InitialWorld} {D : Addr → Prop}
variable {s d : Fin 16} {x y : View} {ret a b : Addr}

theorem slotNotKT {p : Addr} (h : (c6iMetalLayout.slotRange d).contains p) : ¬ ForkKT p := by
  have lo := (c6iMetalLayout_slotBounds d).1
  unfold PhysRange.contains at h
  rintro (((role | files) | pid | passive) | mac | flag)
  · have := Kernel.Proofs.Registry.role_below role
    omega
  · have := Kernel.Proofs.Registry.file_bounds files
    omega
  · unfold Window at pid
    omega
  · have := passive.zone
    omega
  · unfold Window at mac
    omega
  · unfold Window at flag
    omega

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Invoked.copy_fork (h : Invoked ret b a x y) (hw : valid world) (target : ret.toNat < 2^30)
    (src : Slice s a 4096) (dst : Slice d b 4096) (ne : s ≠ d) (dz : d ≠ 0)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    FTrackK world (s ≠ 0) D (journal d) 2577 y (Kernel.Proofs.Direct.UserImage.Returned ret b a x) := by
  have caller : Kernel.Proofs.Direct.UserImage.Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b
      (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by direct_bounds,target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  have callerS : Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by slot_guard [],target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  refine (Page.kcopy_page_forkK caller callerS (by decide) (by decide) (J := journal d) (D := D)
    (Direct.HighCert.safeSlot hw src.lo src.hi).offKey
    (Direct.HighCert.safeSlot hw dst.lo dst.hi).offKey
    (fun hc _ hk => ForkTame.offService hc (src.byte hk))
    (fun _ _ hk => ForkTame.offService dz (dst.byte hk))
    (fun _ hj _ _ => dst.byte hj) (fun _ hk => slotNotKT (dst.byte hk))).weaken fun z q => ?_
  refine ⟨q.pc,q.sp,(h.regs.mono ?_).trans (q.regs.mono ?_),⟨?_,?_⟩⟩
  · simp
  · simp
  · intro j hj
    exact (q.copied j hj).trans (h.high _ (src.high.byte hj).1)
  · refine Frame.trans ?_ (q.frame.mono ?_)
    · rw [h.mem]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
        fun _ hp lo hi => hp.1 (by simp only [BitVec.reduceToNat] at lo hi; unfold Window; omega)
    · intro p hp
      exact ⟨hp.2,fun hit => hp.1 (by simp only [Window,BitVec.reduceToNat] at hit ⊢; omega)⟩

end UserImage
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel
namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
section
open Kernel.Proofs.Direct.UserImage (SmallRegs ChunkRegs Invoked small large subpage mask_small)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}
variable {j : Nat}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.SmallRegs.call (r : SmallRegs s d i x) (hi : i < 16384)
    (pc : x.pc = 0x20bc86) (word : x.regs[6] = small s i ||| 0x67#64) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 4 x (Invoked 0x20bc9b (small d i) (small s i) x) := by
  apply AvoidCert.atPc pc
  tame_step ip20bc86 with [word]
  tame_step ip20bc90 with [UserMap.and64,UserMap.and_value,word,mask_small s hi]
  tame_step ip20bc93 with []
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bc96 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x206f90 0x20bc9b (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [r.sp]
  · first
    | (direct_regs [r.sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [r.sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp [r.base]
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.ChunkRegs.call (r : ChunkRegs s d i j y) (pc : y.pc = 0x20bd40) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 y (Invoked 0x20bd4d (subpage d i j) (subpage s i j) y) := by
  have dst : bump (4096*j) + large d i = subpage d i j := BitVec.add_comm _ _
  apply AvoidCert.atPc pc
  tame_step ip20bd40 with [r.src,r.dst,r.off,dst]
  tame_step ip20bd44 with [r.src,r.dst,r.off,dst]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bd48 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x206f90 0x20bd4d (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [r.sp]
  · first
    | (direct_regs [r.sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [r.sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp
  · simp [subpage]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

end

section
open Kernel.Proofs.Direct.UserImage (Pushed Counted savedArgs counter counter_nat size_input args_frame mapped regMem64 size_address tooMany noMem Passing nested restores Restoring countedRam counted_stack)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}
open Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
variable {z : View}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Counted.invoke (h : Counted s d x y) (ok : tooMany x.ram s d = false) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 7 y (Passing s d x) := by
  have pc : y.pc = 0x2057a9 := h.pc.trans (by simp [ok])
  have cx : y.regs[1] = 0x20d210#64 := h.cx
  have sp : y.regs[4] = 0x123fec0#64 := h.sp
  apply AvoidCert.atPc pc
  tame_step ip2057a9 with []
  tame_step ip2057ac with []
  tame_step ip2057af with []
  tame_step ip2057b2 with [UserMap.sub64,UserMap.sub_value,h.src,cx,h.ax]
  tame_step ip2057b5 with [h.src]
  tame_step ip2057b9 with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip2057bf rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20bb40 0x2057c4 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · first
    | (direct_regs [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,h.bp,h.bx,h.dst,h.r12,h.r13,h.mem,nested,entryAddr,ProcessRun.lm]

end
end UserImage
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
fork_tame SlotModel.UserImage.copy_image_fork
end Kernel.Proofs.Direct.SlotModel.ForkTame
