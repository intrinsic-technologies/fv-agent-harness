import Kernel.Proofs.FamilyWait4SlotCode
import Kernel.Proofs.FamilyWait4NoChild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie anySelected noneResult
  AtZombie AtFree Saved saved_push freeRam pidAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {k : Nat} {i : Fin 16}

theorem freeShadowS {C : Prop} {z : View} (hk : k < 16) (sh : Direct.HighCert.Shadow w z x)
    (hw : valid w) (safe : Direct.HighCert.Protects w J) (pc0 : z.pc = 0x201ced)
    (bx : z.regs[3] = Direct.FamilyWait4.slot k)
    (z3 : memLoad z.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3#32) :
    TrapCodeX D J w e sig (ReleaseKcS C D J w e sig ⟨k,hk⟩) 2 x (fun y => ∃ z' : View, z'.pc = 0x201cfb ∧
      z'.regs = z.regs ∧ z'.flags = z.flags ∧ z'.ram = Direct.FamilyWait4.freeRam z.ram k ∧
      Direct.HighCert.Shadow w z' y) := by
  refine (freeCodeS hk (sh.pc.trans pc0) (by rw [sh.regs]; exact bx) (by
    have fn := Direct.ProcessRun.field_nat ⟨k,hk⟩ (off := 688) (by decide)
    refine ((sh.mem.load ⟨by rw [fn]; omega,by rw [fn]; omega,fun p lo hi key => ?_⟩).trans z3)
    rw [payload_iff hw] at key
    rw [fn] at hi
    omega)).weaken ?_
  rintro y ⟨ypc,yregs,yflags,yram⟩
  refine ⟨⟨0x201cfb,z.regs,z.flags,Direct.FamilyWait4.freeRam z.ram k⟩,rfl,rfl,rfl,rfl,
    ypc,yregs.trans sh.regs,yflags.trans sh.flags,?_,?_⟩
  · rw [yram]
    unfold Direct.FamilyWait4.freeRam
    exact Frame.storeBoth (Frame.storeBoth sh.mem _ _) _ _
  · intro p hp
    change peek (Direct.FamilyWait4.freeRam z.ram k) p = none
    unfold Direct.FamilyWait4.freeRam
    rw [slot_parent' hk,slot_field hk]
    have f1 := (Direct.HighCert.Journal.frame (roleJournal (J := J) ⟨k,hk⟩ (0 : Addr)
      (off := 688) (by decide) (by decide)) hw safe z.ram) p (.inr (.inl hp))
    have f2 := (Direct.HighCert.Journal.frame (roleJournal (J := J) ⟨k,hk⟩ (0 : BitVec 32)
      (off := 696) (by decide) (by decide)) hw safe
      (memStore z.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) (0 : Addr))) p (.inr (.inl hp))
    exact f2.trans (f1.trans (sh.absent p hp))

theorem codeNoneS (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (none : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = none) :
    ∃ n, TrapCodeX D J w e sig (WaitKcS C D J w e sig) n x (fun y => ∃ z : View,
      Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x)
        (noneResult (false || anySelected (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6]
          16 0) x.regs[1]) (pushRam S (Direct.HighCert.mask w x)) z ∧
      Direct.HighCert.Shadow w z y) :=
  ⟨_,stackCodeS hw safe (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.bodyNone
    (x := Direct.HighCert.mask w x) stack ip sp caller low none) (Direct.HighCert.Shadow.masked w x)⟩

theorem codeQuietS (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (hk : k < 16) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (some : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = .some k)
    (quiet : x.regs[2] = 0) :
    ∃ n, TrapCodeX D J w e sig (WaitKcS C D J w e sig) n x (fun y => ∃ z : View,
      Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x)
        ((pidAt (pushRam S (Direct.HighCert.mask w x)) k).setWidth 64)
        (freeRam (pushRam S (Direct.HighCert.mask w x)) k) z ∧
      Direct.HighCert.Shadow w z y) := by
  have head := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.bind
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.bodyZombie
      (x := Direct.HighCert.mask w x) stack ip sp caller some)
    fun _ a => StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.quietFree hk a quiet
  refine ⟨_,(stackCodeS hw safe head (Direct.HighCert.Shadow.masked w x)).bind (m := 2 + 15)
    fun y ⟨z,af,sh⟩ => ?_⟩
  have z3z : memLoad z.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3#32 := by
    obtain ⟨_,_,_,z3⟩ := Direct.FamilyWait4.firstZombie_spec 16 0 k some
    rw [af.ram,← slot_field hk]
    exact z3
  refine ((freeShadowS (C := C) hk sh hw safe af.pc af.bx z3z).mono fun h => .inr ⟨_,h⟩).bind (m := 15) fun y2 ⟨z2,pc2,regs2,_,ram2,sh2⟩ => ?_
  have sp2 : z2.regs[4] = S - 88 := by rw [regs2]; exact af.sp
  have r14 : z2.regs[14] = 0 := by rw [regs2]; exact af.r14
  have di : z2.regs[7] = (pidAt (pushRam S (Direct.HighCert.mask w x)) k).setWidth 64 := by
    rw [regs2]; exact af.di
  have ram : z2.ram = freeRam (pushRam S (Direct.HighCert.mask w x)) k := by rw [ram2,af.ram]
  exact stackCodeS hw safe (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterFree
    stack hk pc2 sp2 r14 di ram (saved_push stack _) low) sh2

end Kernel.Proofs.Direct.SlotModel.SysTransition
