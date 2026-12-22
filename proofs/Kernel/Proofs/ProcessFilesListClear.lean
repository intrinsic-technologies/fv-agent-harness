import Kernel.Proofs.ProcessFilesListOutput
import Kernel.Proofs.ProcessFilesListRecord

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (ofNat_shl3)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open SysTransition.Driver.Framed.FilePC (stamp)
open Direct.ProcessFiles.Listing (Plan Staged Padded pad stagedInput)
open Kernel.Spec.World Kernel.Spec.Execution
open RunGuardCold.Fresh (SegEnd)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j i : Nat} {x : View}

theorem DentsCount.listCall (a : DentsCount j x) (pc : x.pc = 0x2044ea)
    (room : j < 56) (idx : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 9 x (fun y => DentsFill j i x.ram y ∧ y.regs[14] = x.regs[14] ∧
      y.regs[6] = 0 ∧ Frame (Window 0x629980 4096) x.ram y.ram) := by
  have sp := a.sp
  have bp := a.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044ea rfl sameMx rfl) with [bp,a.count]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2044ee rfl sameMx rfl) with [a.count,ofNat_shl3]
  slot_avoid_step (stamp _ _ ip2044f6 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip2044fe rfl sameMx rfl) with [dentsStride]
  slot_avoid_step (stamp _ _ ip204501 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204509 rfl sameMx rfl) with [dentsDest]
  slot_avoid_step (stamp _ _ ip20450c rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204511 rfl sameMx rfl) with []
  refine AvoidCert.call (stamp _ _ ip204513 rfl sameMx rfl) 0x206ef0 0x204518
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  have dst := dentsAddrNat room
  refine ⟨?_,by simp,by simp,?_⟩
  · refine ⟨⟨rfl,by simp,?_,by simp [bump],?_,?_,?_,by decide,word64_at _ _ _⟩,
      by simpa using a.bp,?_,?_,by simpa using idx,?_,?_⟩
    · first | (simp; done) | simp [dentsDest]
    · intro _
      exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
    · slot_guard []
    · intro _
      unfold Separate
      simp only [BitVec.reduceToNat]
      omega
    · first | (simp; done) | simp [dentsStride]
    · first | (simp; done) | simp [ofNat_shl3]
    · exact (read_past _ _ _ _ _ (by decide)).trans (word64_at _ _ _)
    · refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
      all_goals
        intro p hp lo hi
        apply hp.2.1
        unfold Window
        first
        | change 0x123feb8 ≤ p.toNat at lo
          change p.toNat < 0x123fec0 at hi
        | change 0x123fec0 ≤ p.toNat at lo
          change p.toNat < 0x123fec8 at hi
        omega

  · refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
    all_goals
      intro p hp lo hi
      unfold Window at hp
      first
      | change 0x123feb8 ≤ p.toNat at lo
      | change 0x123fec0 ≤ p.toNat at lo
      omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {slot : Fin 16} {l k : Nat} {n : BitVec 16}
    {bytes : List UInt8}

variable [Kernel.Proofs.NetworkConfig]

theorem clearRecord (handler : KernelHandler w e sig) (fd : DentsInput w e slot h)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k a)
    (base : DentsBase (view h).regs (view h).ram n (view a).ram)
    (count : DentsCount j (view a)) (pc : (view a).pc = 0x2044ea) (room : j < 56)
    (idx : (view a).regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (data : Staged (view a).ram bytes) (length : bytes.length = 72*j) :
    Plan w e sig b (9 + Direct.Fill.cost 72) k a fun t c =>
      SegEnd w e sig b k a t c ∧ DentsCleared j i (view a).ram (view c) ∧
      (view c).regs[14] = (view a).regs[14] ∧ Padded (view c).ram j bytes := by
  apply Resume.PlanCost.bind (m := Direct.Fill.cost 72) (Direct.ProcessFiles.Listing.follow (k := k) (b := b) handler seg.ready seg.kernel
    (count.listCall pc room idx))
  rintro u d ⟨front,x,⟨fill,dir,arg,buf⟩,mt⟩
  have call := fill.transfer mt
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before (base.after call.frame).frame
  have run := listOutput (b := b) (k := u) handler ctx.ready front.kernel
    (filesRestricted before ctx.ready.world hm) fd.entry.slot (call.trackBefore room w slot)
  refine Resume.PlanCost.weaken run ?_
  rintro t c ⟨body,y,post,rel⟩
  refine ⟨front.trans body,call.cleared room post rel.direct,?_,?_⟩
  · rw [rel.regs,post.regs 14 (by decide) (by decide),mt.regs,dir]
  · have staged := (data.before (by omega) buf).frame (by omega) mt.mem
    refine pad staged length room ?_ post rel.direct
    unfold Direct.Fill.value
    rw [mt.regs,arg]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
