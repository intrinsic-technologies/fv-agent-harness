import Kernel.Proofs.VisitTxSendPassive
import Kernel.Proofs.HighCopyIngressNetRxTxRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.StackOnly.HighCert (Early EarlyExit offline)
open Direct.SlotModel.NetRun.Send (Exit)
open Direct.SlotModel.DwordCompare (txStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k n : Nat} {ip q r : Addr} {x y z : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem stackJournal {op : Write} (allow : StackOnly.Allowed op) :
    Direct.LoaderBoundary.Avoids (Widen Registry.PC.Journal.kept) op.journal := by
  constructor
  · intro q v mem
    have loc := allow.dest mem
    unfold StackOnly.Workspace at loc
    unfold Window
    omega
  intro q v mem hit
  have loc := allow.dest mem
  unfold StackOnly.Workspace at loc
  rcases hit with (role | files) | passive
  · have := Registry.role_below role
    omega
  · have := Registry.file_bounds files
    omega
  · have := passive.bounds
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stackLeaf (run : StackOnly.RxRoute.Cert n x Q) :
    Registry.PC.PhysicalJournal.Cert n x Q := by
  induction run with
  | done result => exact .done result
  | step site pc guard allow _ ih =>
    refine .issue (Registry.PC.Avoid.markOther _ _ site.site ?_ site.other.mx ?_)
      pc guard (fun s => stackJournal (allow s)) ih
    · exact beq_eq_false_iff_ne.mpr site.other.close
    · exact beq_eq_false_iff_ne.mpr site.other.copy

omit [Kernel.Proofs.NetworkConfig] in
theorem earlyStack (x : View) : Frame CopyKeep x.ram (txStack x 0x123ff00) := by
  unfold txStack
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_
  all_goals
    rintro q ⟨_,out⟩ lo hi
    simp only [BitVec.reduceAdd,BitVec.reduceToNat] at lo hi
    unfold Window at out
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem matchedExit (ret : Exit x r y) (mt : Matches y z) : Exit x r z := by
  refine ⟨mt.pc.trans ret.pc,?_,?_,?_,?_,?_⟩ <;> rw [mt.regs]
  · exact ret.sp
  · exact ret.bx
  · exact ret.bp
  · exact ret.r15
  · exact ret.value

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  cur : Calling w e sig b j k c
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  frame : Frame ReplyBytes a.cpu.external c.cpu.external
  exit : ∃ r, Exit (view a) r (view c) ∧ r ≠ KernelObjects.Dispatch.kBlock
  down : Tx.nicOffline FsRun.lm a → Tx.nicOffline FsRun.lm c

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
