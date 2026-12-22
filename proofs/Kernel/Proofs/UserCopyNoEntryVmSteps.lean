import Kernel.Proofs.UserCopyNoEntryVmTrack
import Kernel.Proofs.UserCopyOtherOpcode

namespace Kernel.Proofs.Registry.PC.MapJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
set_option autoImplicit false
set_option maxRecDepth 8192

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.popBX {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite pc (Direct.Form.pop 0x5b) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBX h,Direct.CopyGuard.awayOfFirst h.popBX (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop12 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 1) (Direct.Form.popX 0x41 0x5c) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop12 h,Direct.CopyGuard.awayOfFirst h.pop12 (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop13 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 3) (Direct.Form.popX 0x41 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop13 h,Direct.CopyGuard.awayOfFirst h.pop13 (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop14 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 5) (Direct.Form.popX 0x41 0x5e) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop14 h,Direct.CopyGuard.awayOfFirst h.pop14 (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop15 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 7) (Direct.Form.popX 0x41 0x5f) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop15 h,Direct.CopyGuard.awayOfFirst h.pop15 (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.popBP {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 9) (Direct.Form.pop 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBP h,Direct.CopyGuard.awayOfFirst h.popBP (by decide)⟩

theorem _root_.Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.returnSite {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Direct.CopyGuard.OtherSite (pc + 10) (Direct.Form.ret) :=
  ⟨Journal.Checked.SlotModel.UserCopy.returnSite h,Direct.CopyGuard.awayOfFirst h.returnSite (by decide)⟩

end Kernel.Proofs.Registry.PC.MapJournal

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap
open Kernel.Proofs.Direct.HighCopy (ZeroLoop ZeroPost zero_log high_stable HugeLoop HugePost kva)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n : Nat} {x : View} {Q : View → Prop}

abbrev UMapCert := CopyGuard.OtherCert Kernel.Proofs.Registry.PC.MapJournal.kept

copy_other_replay Kernel.Proofs.CopyVM [
  Kernel.Proofs.Registry.PC.MapJournal.Cert => Kernel.Proofs.Direct.SlotModel.HighCert.UMapCert
] in Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_tail

theorem FTrackLU.ofMapJournal (h : UMapCert n x Q) :
    FTrackLU w C D J physKeep n x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip g av _ ih =>
    refine .issue site.1.original.site site.1.skip site.2 site.1.original.stable ip g ?_ ih
    rintro q p v mem (k | mac | flag)
    · exact (av q).2 p v mem k
    · exact ((av q).1 p v mem).1 mac
    · exact ((av q).1 p v mem).2 flag

section generalM
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    UMapCert n x Q → FTrackLU w C D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackLU.zeroCycleKS {s ret dst d : Addr} {x y : View} {i : Nat}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (slotOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    FTrackLU w C D J K 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable := high_stable (D := D) (h.high.sub (8*i) 8 (by omega))
  apply FTrackLU.atPc pc
  refine FTrackLU.memory (ip206f70 (ZeroPage.offset d i) stable)
    (Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.storeImm_private _ _ _ _ _
      fun j hj => by
        rw [Kernel.Proofs.Direct.HighCert.zoffset_add]
        exact destOff hc (8*i+j) (by omega))
    (fun hc y => storeImmSlot _ _ _ _ y fun j hj => by
      rw [Kernel.Proofs.Direct.HighCert.zoffset_add]
      exact slotOff hc (8*i+j) (by omega))
    (fun hc _ q v mem => by
      obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
      exact slotOff hc k hk)
    (by decide +kernel) (by unfold CopyGuard.Away; decide) (fun _ => rfl) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · intro _ p v mem
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    have top := h.high.hi
    have bot := h.high.lo
    have e : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
    exact high _ (by omega)
  · exact lift (Kernel.Proofs.CopyVM.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_tail h hi loop)

end generalM

copy_other_replay Kernel.Proofs.CopyVM [
  Kernel.Proofs.Registry.PC.MapJournal.Cert => Kernel.Proofs.Direct.SlotModel.HighCert.UMapCert,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.bind => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.weaken => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.iterate => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.iterate,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.recast => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.recast,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.ofMapJournal => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.ofMapJournal,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.zeroCycleKS => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.zeroCycleKS
] in
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapHugePhys

end Kernel.Proofs.Direct.SlotModel.HighCert
