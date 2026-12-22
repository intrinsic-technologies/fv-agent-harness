import Kernel.Proofs.NicAdminMacFollowSlot
import Kernel.Proofs.NicAdminMacTrackSRead
import Kernel.Proofs.FamilyPathsSlotGuard
import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.SlotClockCopy
import Kernel.Proofs.SlotClockInvalid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx RxEdge)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b d : PlatformState} {i l : Nat} {J : Addr → UInt8 → Prop} {C : Prop}
variable {u : Fin 16} {s ret tick : Addr} {x y : View}

abbrev PhysTickS (C : Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  WithRx (WithControl (HighCert.KernelCode.Checked (fun _ => False) J w e sig
    (HighCert.TameCheckS C PhysKeep (fun _ => False) J w e sig)))

theorem PhysTickS.plain {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : PhysTickS C J w e sig k a c o) : PhysTick C J w e sig k a c o :=
  ⟨⟨⟨h.1.1.1,h.1.1.2.1⟩,h.1.2⟩,h.2⟩

theorem PhysTickS.slot {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : PhysTickS C J w e sig k a c o) :
    HighCert.SlotEdgeK C (fun _ => False) J w e sig k a c o := h.1.1.2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem copyTrackS (hw : valid w) (r : Request u s ret x tick y) (low : ret.toNat < 2^30)
    (cu : C → u ≠ 0)
    (log : ∀ p v, Direct.UserCopy.Bulk.journal true y.ram u (destination x) (s+16)
      (16 : Addr).toNat p v → J p v) :
    ∃ n, HighCert.ATrackS w C PhysKeep (fun _ => False) J n y (CopyOutcome u s ret x tick) := by
  have lo := r.stack.lo
  have hi := r.stack.hi
  obtain ⟨n,copy⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry hw x.ram u (destination x) 16
  have away : ∀ p, PhysKeep p → ¬ StackCopy.KStack p := fun p hp => StackCopy.PhysKeep.awayStack p hp
  have req := r.slot
  have src : y.regs[2] = s+16 := r.args.2.2.2.2.1
  have n16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have run := copy (C := C) (K := PhysKeep) (D := fun _ => False) (J := J) (q := s+16) req
    (fun _ _ => by rw [r.pointer]; exact r.buffers) (fun _ _ => log) cu
    (fun _ k hk hit => by
      have hk' : k < 16 := by simpa using hk
      have up := Kernel.Proofs.Direct.UserCopy.Bulk.slot_high hit
      have num : (s + 16 + bump k).toNat = s.toNat + 16 + k := by
        unfold bump; rw [BitVec.toNat_add,n16]; simp; omega
      omega) away
    (fun _ hp => HighCert.stackPhysKeep_low hp)
    (fun k hk hp => by
      have hk' : k < 16 := by simpa using hk
      have num : (s + 16 + bump k).toNat = s.toNat + 16 + k := by
        unfold bump; rw [BitVec.toNat_add,n16]; simp; omega
      exact StackCopy.PhysKeep.stack_off ⟨by omega,by omega⟩ hp)
    (fun _ _ => Direct.HighCert.OffKey.low hw (by simp; omega))
    (by rw [src]; exact SysTransition.rxOut_low (by omega))
  have eq := Direct.UserCopy.Access.result_frame req.frame true (destination x) 16
  refine ⟨(n+1)+6,?_⟩
  refine run.bind ?_
  intro z res
  by_cases good : Writable u x
  · have ok := eq.trans (writable_iff.mp good)
    have done := copied (res.success ok req.space r.backed)
    exact (HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.Request.deliver
        r low done) away).weaken fun _ out => .inl ⟨good,out⟩
  · have bad : Direct.UserCopy.Access.result y.ram true u (destination x) 16 ≠ 0 :=
      fun zz => good (writable_iff.mpr (eq.symm.trans zz))
    have post := res.refused bad
    have fault : Fault s y z := by
      refine ⟨post.pc,post.sp.trans (return_addr s),post.result,post.r12,post.r13,
        post.frame.mono ?_⟩
      intro p hp
      unfold Direct.UserCopy.Bulk.scratch
      rw [scratch_addr]
      exact ⟨hp,id⟩
    exact (HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.Request.failTail
        r low fault) away).weaken fun _ out => .inr ⟨good,out⟩

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
