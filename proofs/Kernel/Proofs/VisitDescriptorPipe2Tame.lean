import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.FsSyscallPipe2Front

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
tamex_read SlotModel.FsRun.Pipe2.accessK
tamex_read SlotModel.FsRun.Pipe2.accessFailK
tamex_read SlotModel.FsRun.Pipe2.epilogueK
tamex_read SlotModel.FsRun.Pipe2.callCopyK
tamex_read SlotModel.FsRun.Pipe2.jumpEpilogueK
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2 (AtCopy copyCalled copyRequestA copyLowA copy_frameA
  outs_nat words_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {i : Fin 16} {x u : View} {w : InitialWorld}

theorem outs_phys (k : Nat) (hk : k < (8 : Addr).toNat) :
    ¬ SysTransition.PhysKeep ((0x123fed8 : Addr) + bump k) := by
  have hk8 : k < 8 := by simpa using hk
  have bk := outs_nat k hk8
  intro hp
  have := hp.bounds
  omega

theorem copyTrackS (hw : valid w) (h : AtCopy i x) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackS w C SysTransition.PhysKeep (fun _ => False)
        (UserCopy.Bulk.slotStores true i) (1 + (n+1)) x
        (Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x)) := by
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry hw x.ram i x.regs[6] 8
  refine ⟨n,?_⟩
  intro C ci
  refine (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.callCopyK h)
    SysTransition.phys_kstack).bind fun y hy => ?_
  subst hy
  have low := copyLowA h tree backed present
  have hu : Direct.UserCopy.Bulk.user (!true) (copyCalled x) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,copyCalled,View.put]
    exact h.src
  have dx : (copyCalled x).regs[2] = 0x123fed8 := by
    simp [copyCalled,View.put]
    exact h.src
  apply HighCert.ATrackS.journal_outside
  refine run (copyRequestA h data) ?_ ?_ ci ?_ SysTransition.phys_kstack
    (fun _ hp => SysTransition.PhysKeep.lt32 hp) outs_phys (fun _ _ => low.offKey hw) ?_
  · intro _ _
    rw [hu]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ a v c => ⟨rfl,c⟩
  · intro _ k hk hit
    have hk8 : k < 8 := by simpa using hk
    have bk := outs_nat k hk8
    have hi := Kernel.Proofs.Direct.UserCopy.Bulk.slot_high hit
    omega
  · rw [dx]
    exact SysTransition.rxOut_low (by decide)

theorem copyReturnS (hw : valid w) (h : AtCopy i x) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackS w C SysTransition.PhysKeep (fun _ => False)
        (UserCopy.Bulk.slotStores true i) n x (fun z => ∃ y v,
          Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x) y ∧
          KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram ∧
          Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  obtain ⟨n,run⟩ := copyTrackS hw h data tree backed present
  refine ⟨1 + (n+1) + 9,fun ci => (run ci).bind fun y r => ?_⟩
  have sp : y.regs[4] = 0x123fed0 := r.sp.trans (by decide)
  have fr : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
      ¬ Direct.UserCopy.Bulk.dest true i 0x123fed8 (8 : Addr).toNat p) x.ram y.ram :=
    ((copy_frameA h).mono fun _ hp => hp.1).trans (r.frame.mono fun _ hp => hp.2)
  have wy := words_frame words fr fun p lo hi => ⟨fun w => by unfold Window at w; omega,
    fun s => by
      unfold Direct.UserCopy.Bulk.scratch Window at s
      rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl] at s
      omega,
    fun d => by
      have c : (c6iMetalLayout.slotRange i).contains p := by
        simpa [Direct.UserCopy.Bulk.dest] using d
      have := Direct.UserCopy.Bulk.slot_high c
      omega⟩
  exact (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.jumpEpilogueK r.pc sp wy)
    SysTransition.phys_kstack).weaken fun z ⟨v,keep,ram,ret⟩ => ⟨y,v,r,keep,ram,ret⟩

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
