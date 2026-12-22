import Kernel.Proofs.FamilyWait4PhysicalWhole
import Kernel.Proofs.FamilyWait4WholeCopy

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie AtZombie AtFree AtCopy Saved saved_push
  freeRam pidAt Below)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {k : Nat} {i : Fin 16}

theorem stack_phys (stack : Stack S) (n : Nat) (hn : n < 4) : ¬ PhysKeep (S - 52 + bump n) := by
  intro hp
  have := hp.bounds
  rcases stack with rfl | rfl | rfl <;>
  · unfold bump at this
    rw [addr_sum _ _ (by simp; omega)] at this
    simp at this
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem codeFailP (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (hk : k < 16) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (some : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = .some k)
    (nz : x.regs[2] ≠ 0) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (bad : Direct.UserCopy.Access.result (Direct.HighCert.mask w x).ram true i x.regs[2] 4 ≠ 0)
    (ci : C → i ≠ 0) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcP C e sig) n x (fun y => ∃ z : View,
      (∃ m, Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x) 0xfffffffffffffff2 m z ∧
        Frame (fun p => ¬ Below S p) (Direct.HighCert.mask w x).ram m) ∧
      Direct.HighCert.Shadow w z y) := by
  obtain ⟨nc,run⟩ := SlotModel.FamilyWait4.copyOutWait (S := S) (k := k) (i := i) (C := C) (K := PhysKeep)
    (J := J) (m := (Direct.HighCert.mask w x).ram) (va := x.regs[2]) hw
  have head := (HighCert.ATrackX.ofStack (w := w) (C := C) (D := fun _ => False) (J := J) (K := PhysKeep)
    (atCopyX (x := Direct.HighCert.mask w x) stack hk ip sp caller some nz) phys_kstack).toC
  refine ⟨_,(ATrackC.trapCodeXR (head.bind (k := nc + 1 + 22) fun z ⟨w',a,atc⟩ => ?_)
    (Direct.HighCert.Shadow.masked w x) hw safe).mono .inl⟩
  obtain ⟨fr,sv,_⟩ := copyFacts stack a atc
  have lay : Direct.UserMap.LayoutWords z.ram :=
    layout.frame (fr.mono fun _ hp => Direct.FamilyWait4.layout_away stack hp)
  have pages : Frame (SlotInit.pages i) (Direct.HighCert.mask w x).ram z.ram :=
    fr.mono fun _ hp => Direct.FamilyWait4.pages_away stack hp
  have badz : Direct.UserCopy.Access.result z.ram true i x.regs[2] 4 ≠ 0 := by
    rw [Direct.UserCopy.Access.result_frame pages]
    exact bad
  refine ((run stack atc a.r15 (a.r12.trans proc) lay pages (fun g => absurd g bad)
    (fun g => absurd g bad) ci phys_kstack (fun p hp => PhysKeep.lt32 hp) (stack_phys stack)).weaken
      fun _ r => r.refused badz).bind (k := 22) fun y post => ?_
  have keep (j : Nat) (hj : j < 32) (ne : j ∉ [0,1,2,4,6,7]) : z.regs[j] = w'.regs[j] :=
    atc.keep j hj ne
  have sv' : Saved S (Direct.HighCert.mask w x) y.ram :=
    Direct.FamilyWait4.saved_away (i := i) stack sv (post.frame.mono fun _ h => ⟨h.1,id⟩)
  have fy : Frame (fun p => ¬ Below S p) (Direct.HighCert.mask w x).ram y.ram :=
    fr.trans (post.frame.mono fun _ h => ⟨fun s => h (scratch_below stack s),id⟩)
  refine (HighCert.ATrackX.ofStack (w := w) (K := PhysKeep)
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterFail stack post.pc
      (post.sp.trans (copy_sp stack)) (post.bp.trans ((keep 5 (by decide) (by decide)).trans a.bp))
      (post.r14.trans ((keep 14 (by decide) (by decide)).trans a.r14))
      (by rw [post.result]; decide) sv' low) phys_kstack).toC.weaken fun z' r => ⟨y.ram,r,fy⟩

theorem codeOkP (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (hk : k < 16) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (some : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = .some k)
    (nz : x.regs[2] ≠ 0) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w x).ram i)
    (backed : UserRun.SlotBacked (Direct.HighCert.mask w x).ram i)
    (present : Direct.Present (Direct.HighCert.mask w x).ram)
    (good : Direct.UserCopy.Access.result (Direct.HighCert.mask w x).ram true i x.regs[2] 4 = 0)
    (logJ : ∀ m a v, HighCopy.RxLog m i x.regs[2] (S - 52) 4 a v → J a v) (ci : C → i ≠ 0) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcP C e sig) n x (fun y => ∃ z : View,
      (∃ m, Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x) ((pidAt m k).setWidth 64)
          (freeRam m k) z ∧
        Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
          (Direct.HighCert.mask w x).ram m ∧ UserRun.SlotBacked m i) ∧
      Direct.HighCert.Shadow w z y) := by
  obtain ⟨nc,run⟩ := SlotModel.FamilyWait4.copyOutWait (S := S) (k := k) (i := i) (C := C) (K := PhysKeep)
    (J := J) (m := (Direct.HighCert.mask w x).ram) (va := x.regs[2]) hw
  have head := (HighCert.ATrackX.ofStack (w := w) (C := C) (D := fun _ => False) (J := J) (K := PhysKeep)
    (atCopyX (x := Direct.HighCert.mask w x) stack hk ip sp caller some nz) phys_kstack).toC
  have seg := head.bind (k := nc + 1 + 8) (R := fun z' => ∃ m, AtFree S k m z' ∧
      Saved S (Direct.HighCert.mask w x) m ∧
      Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.HighCert.mask w x).ram m ∧ UserRun.SlotBacked m i) fun z ⟨w',a,atc⟩ => by
    obtain ⟨fr,sv,pres⟩ := copyFacts stack a atc
    have lay : Direct.UserMap.LayoutWords z.ram :=
      layout.frame (fr.mono fun _ hp => Direct.FamilyWait4.layout_away stack hp)
    have pages : Frame (SlotInit.pages i) (Direct.HighCert.mask w x).ram z.ram :=
      fr.mono fun _ hp => Direct.FamilyWait4.pages_away stack hp
    have tz : UserState.Tree z.ram i := tree.frame pages
    have bz : UserRun.SlotBacked z.ram i :=
      backed.frame (fr.mono fun _ hp => Direct.FamilyWait4.range_away stack hp)
    have goodz : Direct.UserCopy.Access.result z.ram true i x.regs[2] 4 = 0 := by
      rw [Direct.UserCopy.Access.result_frame pages]
      exact good
    refine ((run stack atc a.r15 (a.r12.trans proc) lay pages (fun _ => ⟨tz,bz,pres present⟩)
      (fun _ a v h => logJ _ a v h) ci phys_kstack (fun p hp => PhysKeep.lt32 hp) (stack_phys stack)).weaken
        fun _ r => r.success goodz (SlotModel.FamilyWait4.copySpace stack) bz).bind (k := 8)
      fun y post => ?_
    have keep (j : Nat) (hj : j < 32) (ne : j ∉ [0,1,2,4,6,7]) : z.regs[j] = w'.regs[j] :=
      atc.keep j hj ne
    have sv' : Saved S (Direct.HighCert.mask w x) y.ram :=
      Direct.FamilyWait4.saved_away (i := i) stack sv (post.frame.mono fun _ h => ⟨h.1,h.2⟩)
    have fy : Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.HighCert.mask w x).ram y.ram :=
      (fr.mono fun _ h => h.1).trans (post.frame.mono fun _ h => ⟨fun s => h.1 (scratch_below stack s),h.2⟩)
    exact (HighCert.ATrackX.ofStack (w := w) (K := PhysKeep)
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterOk stack hk post.pc
        (post.sp.trans (copy_sp stack)) (post.bp.trans ((keep 5 (by decide) (by decide)).trans a.bp))
        (post.bx.trans ((keep 3 (by decide) (by decide)).trans a.bx))
        (post.r14.trans ((keep 14 (by decide) (by decide)).trans a.r14)) post.result) phys_kstack).toC.weaken
      fun z' af => ⟨y.ram,af,sv',fy,post.backed⟩
  refine ⟨_,((ATrackC.trapCodeXR seg (Direct.HighCert.Shadow.masked w x) hw safe).mono .inl).bind
    (m := 2 + 15) fun y ⟨z,⟨m,af,sv,fm,bm⟩,sh⟩ => ?_⟩
  have z3z : memLoad z.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3#32 := by
    obtain ⟨_,_,_,z3⟩ := Direct.FamilyWait4.firstZombie_spec 16 0 k some
    have pfr := Direct.FamilyWait4.push_frame stack (Direct.HighCert.mask w x)
    have st : memLoad (Direct.HighCert.mask w x).ram (Direct.FamilyWait4.slot k) 32 = 3 :=
      (pfr.load (slot_notBelow stack hk)).symm.trans z3
    have sn := slot_notBelow stack hk
    have inside : Inside (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.FamilyWait4.slot k) (32/8) :=
      ⟨sn.1,sn.2.1,fun p lo hi => ⟨sn.2.2 p lo hi,fun hit => by
        have h1 := UserCopy.Bulk.slot_high hit
        rw [Direct.FamilyWait4.slot_toNat hk] at hi
        omega⟩⟩
    rw [af.ram,← slot_field hk]
    exact (fm.load inside).trans st
  refine ((freeShadowP (C := C) hk sh hw safe af.pc af.bx z3z).mono fun h => .inr ⟨_,h⟩).bind (m := 15)
    fun y2 ⟨z2,pc2,regs2,_,ram2,sh2⟩ => ?_
  have sp2 : z2.regs[4] = S - 88 := by rw [regs2]; exact af.sp
  have r14 : z2.regs[14] = 0 := by rw [regs2]; exact af.r14
  have di : z2.regs[7] = (pidAt m k).setWidth 64 := by rw [regs2]; exact af.di
  have ram : z2.ram = freeRam m k := by rw [ram2,af.ram]
  exact (stackCodeP hw safe (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterFree
    stack hk pc2 sp2 r14 di ram sv low) sh2).weaken fun y3 ⟨z3,r,sh3⟩ => ⟨z3,⟨m,r,fm,bm⟩,sh3⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
