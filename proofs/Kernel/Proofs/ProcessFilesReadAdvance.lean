import Kernel.Proofs.ProcessFilesReadDelivery
import Kernel.Proofs.ProcessFilesReadSites

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessFiles (Delivered BufferData copyDelivered)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
open Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysTransition (advance_tameP)
open Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure (copyTC)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {s ret : Addr} {x y z : View} {i : Fin 16} {j : Fin 128}

abbrev ReadTrack (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  HighCert.FileTrack (CopyGuard.Entry i) w C PhysKeep (fun _ => False)
    (UserCopy.Bulk.slotStores true i)

theorem advanceWithData (h : Caller s ret x) (st : Stack s)
    (b : FileBuffer i s ret j x y)
    (c : CopyPost true x.ram i s x.regs[2] (bump (actual x j)) y z)
    (ok : permitted x i (actual x j) = 0) (written : Delivered x j i z.ram) :
    ReadTrack w C i 11 z (fun u => Advanced i j s ret (bump (actual x j)) x u ∧
      Delivered x j i u.ram) := by
  have pc : z.pc = 0x2026f6 := c.pc.trans (ite_eq_left ok)
  refine (advance_tameP (j := j) h st pc c.sp (b.words_after h st c)
    (c.r12.trans b.ptrReg)).weaken ?_
  rintro u ⟨back,mem⟩
  have addr := Direct.FsRecovery.reference_nat j.isLt
  have field : (openFileAddr lm j.val+16).toNat =
      (openFileAddr lm j.val).toNat+16 := addr_sum _ 16 (by omega)
  have frame := b.outside st c
  have old : memLoad z.ram (openFileAddr lm j.val+16) 64 = offset x.ram j :=
    frame.load (a := openFileAddr lm j.val+16) (n := 64) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  rw [c.bx,b.bx] at back mem
  refine ⟨⟨back,?_,?_⟩,written.frame ?_⟩
  · rw [mem]
    refine Frame.afterWrite _ _ _ (frame.mono fun _ ha => ha.1) (by omega) ?_
    intro a ha lo hi
    exact ha.2 ⟨lo,hi⟩
  · rw [offset,mem,read_back _ _ _ (by decide) (by decide),old]
  · rw [mem]
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro p hp lo hi
    have := UserState.slot_high hp
    omega

def ReadCopy (i : Fin 16) (j : Fin 128) (s ret : Addr) (x t : View) : Prop :=
  FileCopyResult i j s ret x t ∧ (0 ≤ t.regs[0].toInt → Delivered x j i t.ram)

theorem copyWithData (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x)
    (st : Stack s) (ctx : Resident x.ram i) (j : Fin 128) :
    ∃ k, ∀ {y}, FileBuffer i s ret j x y → BufferData x j y.ram →
      ReadTrack w C i k y (ReadCopy i j s ret x) := by
  have le := actual_le x j
  have size : (bump (actual x j)).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨n,run⟩ := copyTC hw Ci true st ctx x.regs[2] (bump (actual x j)) size
  by_cases ok : permitted x i (actual x j) = 0
  · refine ⟨n+11,?_⟩
    intro y b data
    refine HighCert.FileTrack.bind (run b.pc b.src) ?_
    intro z c
    refine (advanceWithData h st b (c.post st b.src) ok (copyDelivered st ctx.tree b data c ok)).weaken ?_
    rintro u ⟨r,out⟩
    exact ⟨by rw [FileCopyResult,ite_eq_left ok]; exact r,fun _ => out⟩
  · refine ⟨n+8,?_⟩
    intro y b _
    refine HighCert.FileTrack.bind (run b.pc b.src) ?_
    intro z c
    refine (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.fault b h st (c.post st b.src) ok) phys_kstack).weaken ?_
    intro u r
    refine ⟨by rw [FileCopyResult,ite_eq_right ok]; exact r,?_⟩
    rw [r.back.result]
    exact fun bad => False.elim ((by decide : ¬ 0 ≤ Direct.UserCopy.Leaf.fault.toInt) bad)

end Kernel.Proofs.Direct.SlotModel.SysRead
