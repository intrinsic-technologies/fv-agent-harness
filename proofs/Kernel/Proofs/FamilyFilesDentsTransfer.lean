import Kernel.Proofs.FamilyFilesDentsCopy
import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.FamilyFilesDentsBuffer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat} {x y z : View}

abbrev DentsResult (i : Fin 16) (va : Addr) (j : Nat) (x : View) :=
  Direct.UserCopy.Bulk.Result true i va 0x629980 (BitVec.ofNat 64 (72*j)) 0x123fe70 0x2045ba x

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCopy.request (a : DentsCopy rs m n j x)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i)
    (data : Direct.UserMap.LayoutWords x.ram) :
    UserCopy.Bulk.Request x.ram true i rs[2] (BitVec.ofNat 64 (72*j)) 0x123fe70 0x2045ba x := by
  refine ⟨⟨a.pc,a.sp,?_,a.fetch,by decide⟩,a.caller.trans caller,?_,a.len,data,.refl _,
    by decide,by decide⟩
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    unfold Workspace
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · simp [Direct.UserCopy.Bulk.user,a.dest]

omit [Kernel.Proofs.NetworkConfig] in
theorem dentsByte (bound : j ≤ 56) (t : Nat) (ht : t < (BitVec.ofNat 64 (72*j)).toNat) :
    0x629980 ≤ ((0x629980 : Addr) + bump t).toNat ∧
      ((0x629980 : Addr) + bump t).toNat < 0x62a980 := by
  rw [addr_nat (by omega)] at ht
  unfold bump
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem dentsLow (bound : j ≤ 56) (tree : UserState.Tree m i) (backed : UserRun.SlotBacked m i)
    (present : Present m) :
    UserCopy.Bulk.Low i 0x629980 (BitVec.ofNat 64 (72*j)) 0x123fe70 m := by
  have len := addr_nat (n := 72*j) (by omega)
  refine UserCopy.Bulk.Low.ofPresent tree backed (DentsRange.area ?_) ?_ ?_ present
  · unfold DentsRange
    simp only [BitVec.reduceToNat]
    omega
  · simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    rw [show ((0x123fe70 : Addr) - 16).toNat = 0x123fe60 from rfl]
    simp only [BitVec.reduceToNat]
    omega

theorem DentsCopy.track (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, HighCert.ATrackC w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨cost,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw (view c).ram i rs[2]
    (BitVec.ofNat 64 (72*j))
  refine ⟨cost,?_⟩
  have low := dentsLow bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x629980 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  have outside : StackCopy.RxOutAt (view c).regs[2] := by
    rw [a.src]
    unfold StackCopy.RxOutAt
    decide
  apply HighCert.ATrackC.journal_outside
  refine run (a.request caller ctx.resident.layout) ?_ ?_ id ?_
    SysTransition.phys_kstack (fun _ hp => hp.lt32) ?_ (fun _ _ => low.offKey hw) outside
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · intro _ t ht hit
    have hi := (dentsByte bound t ht).2
    have lo := (UserState.slot_high (UserRun.private_slot hit)).1
    omega
  · intro t ht
    obtain ⟨lo,hi⟩ := dentsByte bound t ht
    exact SysTransition.PhysKeep.not_buffer lo hi

omit [Kernel.Proofs.NetworkConfig] in
theorem dentsCopyFrame {va : Addr} (res : DentsResult i va j x y) :
    Frame dentsHold x.ram y.ram := by
  apply res.frame.mono
  rintro p ⟨inp,out,_⟩
  constructor
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe70 : Addr) - 16).toNat = 0x123fe60 from rfl]
    unfold Window at out
    omega
  · intro d
    have hit : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high hit
    unfold Inputs InitialArg Direct.Workspace inData BootPT.area inBSS ModuleInput at inp
    omega

structure DentsCopied (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (j : Nat)
    (x : View) : Prop where
  pc : x.pc = 0x2045ba
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  len : x.regs[15] = BitVec.ofNat 64 (72*j)
  base : DentsBase rs m n x.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCopy.copied (a : DentsCopy rs m n j x)
    (res : DentsResult i rs[2] j x y) (mt : Matches y z) : DentsCopied rs m n j z :=
  ⟨mt.pc.trans res.pc,by rw [mt.regs,res.sp]; rfl,by rw [mt.regs,res.bp,a.bp],
    by rw [mt.regs,res.r15,a.r15],a.base.after ((dentsCopyFrame res).trans
      (mt.mem.mono fun _ hp => hp.1))⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
