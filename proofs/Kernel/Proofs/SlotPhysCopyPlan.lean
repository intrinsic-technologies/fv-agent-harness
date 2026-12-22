import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.RandomRunSource
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.NicAdminMacTrapRxCheck
import Kernel.Proofs.SlotPhysRxCheck

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep TimeKeep)
open Kernel.Proofs.Direct.RandomRun (capped permission AtCopy Answer)
open Kernel.Proofs.Direct.SlotModel.RandomRun (UserWrite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {y : View} {Q : View → Prop}

theorem ATrackX.withPresent (run : ATrackX w C K D J n y Q) (p : Direct.Present y.ram) :
    ATrackX w C K D J n y (fun z => Q z ∧ Direct.Present z.ram) := by
  induction run with
  | done a => exact .done ⟨a,p⟩
  | @issue _ u _ _ op site pc guard st tm _ ih =>
    exact .issue site pc guard st tm fun sample => ih sample ((op.eval u sample).write.present p)
  | @memory _ u _ _ op site pub priv pc guard log st tm _ ih =>
    exact .memory site pub priv pc guard log st tm fun sample =>
      ih sample ((op.eval u sample).write.present p)

theorem stackPhysKeep_low {p : Addr} (h : PhysKeep p) : p.toNat < 2^32 := by
  rcases h.region with (t | c) | r | r
  · rcases TimeKeep.region t with h | h <;> omega
  · rcases c with c | c <;> unfold Window at c <;> omega
  all_goals omega

theorem stackPhysKeep_buffer {k : Nat} (hk : k < 4096) : ¬ PhysKeep (0x629980 + bump k) := by
  intro h
  have num : (0x629980 + bump k).toNat = 0x629980 + k := by
    unfold bump; rw [BitVec.toNat_add]; simp; omega
  rcases h.region with (t | c) | r | r
  · rcases TimeKeep.region t with h | h <;> omega
  · rcases c with c | c <;> unfold Window at c <;> omega
  all_goals omega

variable {m : Ram} {i : Fin 16} {va raw : Addr}

theorem randomGrantedTrack (hw : valid w) (ok : permission m i va raw = 0) :
    ∃ n, ∀ {x : View}, Direct.RandomRun.Args m i va raw x → Direct.Present x.ram →
      UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      ATrackC w (i ≠ 0) PhysKeep (fun _ => False) (UserWrite i) n x (Answer i x) := by
  obtain ⟨n1,acc⟩ :=
    StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessGranted
      (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserWrite i) ok
  obtain ⟨n2,copy⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va (bump (capped raw))
  refine ⟨n1 + ((n2+1) + 11),?_⟩
  intro x args present tree backed
  refine ((ATrackX.withPresent (acc args) present).toC).bind ?_
  rintro y ⟨a,p⟩
  have src := RandomRun.source i a p
  have req := RandomRun.AtCopy.request args a
  obtain ⟨_,_,tree',backed'⟩ := a.resources args.proc args.layout tree backed
  have len : capped x.regs[2] = capped raw := by rw [args.len]
  have kern : Direct.UserCopy.Bulk.user (!true) y = 0x629980 := a.src
  have bound := Direct.RandomRun.capped_bound raw
  refine (copy (C := i ≠ 0) (K := PhysKeep) (D := fun _ => False) (J := UserWrite i)
    (q := 0x629980) req ?_ ?_ id ?_ (fun p hp => StackCopy.PhysKeep.awayStack p hp)
    (fun _ hp => stackPhysKeep_low hp) ?_ ?_ ?_).bind ?_
  · intro _ _
    rw [kern]
    have read := src.read
    rw [a.src,len] at read
    have stack := src.stack
    have slot := src.slot
    rw [len] at stack slot
    refine ⟨tree',backed',?_,RandomRun.bufferStable raw,?_,?_,fun h => by contradiction⟩
    · rw [RandomRun.countNat]; exact read
    · rw [RandomRun.countNat]; exact stack
    · rw [RandomRun.countNat]; exact slot
  · intro _ _ q v log
    exact RandomRun.copyLog log
  · intro _ k hk
    apply SysTransition.low_private
    rw [RandomRun.countNat] at hk
    unfold bump
    bv_omega
  · intro k hk
    rw [RandomRun.countNat] at hk
    exact stackPhysKeep_buffer (by omega)
  · intro _ _
    rw [RandomRun.countNat]
    exact Direct.HighCert.OffKey.low hw (by rw [show (6461824 : Addr).toNat = 6461824 from rfl]; omega)
  · rw [a.src]
    exact SysTransition.rxOut_low (by decide)
  intro z r
  exact (StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.fromCopy
    (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserWrite i) a r.pc
    (r.sp.trans (by decide)) r.bx r.frame).toC

end Kernel.Proofs.Direct.SlotModel.HighCert
