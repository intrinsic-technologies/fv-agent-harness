import Kernel.Proofs.ProcessFilesWriteSites

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld} {K : Addr → Prop} {i : Fin 16}

def CountOrFull (v : Addr) : Prop := v.toNat ≤ 4096 ∨ v = noSpace

theorem CountOrFull.noRetry {v : Addr} (h : CountOrFull v) :
    v ≠ 0xfffffffffffffff5 := by
  intro retry
  subst v
  exact (by decide : ¬ ((0xfffffffffffffff5#64).toNat ≤ 4096 ∨ 0xfffffffffffffff5#64 = noSpace)) h

theorem boundedWrite (hw : valid w) (safe : Away w K) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ ∀ x, Start w s i m off len x →
      Track w C K n x (ColdGuardWrite.Exit w x s i v) := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · refine ⟨_,0,pos,.inl (by decide),fun x h => ?_⟩
    have check := h.check (C := C) safe
    rw [ite_eq_left empty] at check
    exact check
  by_cases large : 0x800000 < off.toNat + len.toNat
  · refine ⟨_,noSpace,pos,.inr rfl,fun x h => ?_⟩
    have check := h.check (C := C) safe
    rw [ite_eq_right empty,ite_eq_left large] at check
    exact check
  obtain ⟨r,k,n,fit,path⟩ := rounds i off len m 0 (Nat.zero_le _)
  have count : CountOrFull (endValue k) := by
    unfold endValue
    split
    · exact .inr rfl
    left
    rw [bump,addr_nat (by omega)]
    omega
  refine ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,count,fun x h => ?_⟩
  have check := h.check (C := C) safe
  rw [ite_eq_right empty,ite_eq_right large] at check
  exact check.bind fun _ limited => writeWithin hw safe h limited (Nat.le_of_not_lt large) path fit

theorem fileCountTracks (hw : valid w) (safe : Away w K) (C : Prop)
    {x : View} {s ret : Addr} (src : DwordCompare.Write.Source w i s ret x)
    (k : Fin 128) (reg : DwordCompare.Write.Regular x i k) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ ∀ y, DwordCompare.Write.FileEntry x i s ret k y →
      Track w C K n y (ColdGuardWrite.Exit w y (s-64) (DwordCompare.Write.fileIndex x k) v) := by
  obtain ⟨n,v,pos,bounded,run⟩ := boundedWrite hw safe C (s-64) (DwordCompare.Write.fileIndex x k) x.ram
    (DwordCompare.Write.filePos x.ram k) (DwordCompare.Write.size x) (DwordCompare.Write.sizeBound x)
  exact ⟨n,v,pos,bounded,fun y e => run y (fileStart src reg e)⟩

ramfs_expand fileCountTracks

tamex_read SlotModel.RamfsWrite.Expanded.fileCountTracks

theorem fileCountX (hw : valid w) (C : Prop)
    {x : View} {s ret : Addr} (src : DwordCompare.Write.Source w i s ret x)
    (k : Fin 128) (reg : DwordCompare.Write.Regular x i k) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ ∀ y, DwordCompare.Write.FileEntry x i s ret k y →
      HighCert.ATrackX w C SysTransition.PhysKeep (fun _ => False) (HighCopy.PoolLog w) n y
        (ColdGuardWrite.Exit w y (s-64) (DwordCompare.Write.fileIndex x k) v) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded.fileCountTracks
    hw (physAway w) C src k reg

tames_read SlotModel.RamfsWrite.fileCountX

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
