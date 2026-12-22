import Kernel.Proofs.VisitTxSendBalance
import Kernel.Proofs.VisitTxSendDecision
import Kernel.Proofs.VisitTxSendStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.EgressRun (Holds Decision Point Filtered decisionCost)
open Direct.NetRun (BudgetBytes)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalTick PhysicalPlan)
open Direct.SlotModel.NetRun.Send (Caller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d root : PlatformState} {i j k h p l n : Nat} {f : ByteArray}
  {x y : View} {Q : Resume.Post}

def Keep (q : Addr) : Prop := CopyKeep q ∧ ¬ BudgetBytes q

omit [Kernel.Proofs.NetworkConfig] in
theorem stackFrame (x : View) :
    Frame Keep x.ram (EgressRun.entry x 0x123fef0).ram := by
  unfold EgressRun.entry
  dsimp only
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
  all_goals
    rintro q ⟨⟨_,out⟩,_⟩ lo hi
    simp only [BitVec.reduceAdd,BitVec.reduceToNat] at lo hi
    unfold Window at out
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outputFrame (x : View) :
    Frame Keep x.ram (EgressRun.output (EgressRun.entry x 0x123fef0)) := by
  unfold EgressRun.output
  split
  · exact stackFrame x
  unfold EgressRun.charged
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (stackFrame x) (by decide) ?_) (by decide) ?_
  all_goals
    rintro q ⟨_,out⟩ lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold BudgetBytes Window at out
    omega

theorem decisionFrame (pt : Point w e sig b root x i a)
    (run : Decision w e sig b root x 0x123fef0 i k c) :
    Frame Keep a.cpu.external c.cpu.external := by
  have beginFrame : Frame Keep a.cpu.external x.ram := fun q hp => (pt.mt.mem q hp.1.1).symm
  unfold Decision at run
  split at run
  · obtain ⟨z,_,_,eq,last⟩ := run
    have fr : Frame Keep z.ram c.cpu.external := last.mt.mem.mono fun _ hp => hp.1.1
    rw [eq] at fr
    exact beginFrame.trans fr
  · obtain ⟨z,out,last,_⟩ := run
    have fr : Frame Keep z.ram c.cpu.external := last.mt.mem.mono fun _ hp => hp.1.1
    rw [out.ram] at fr
    exact beginFrame.trans ((outputFrame x).trans fr)

structure Decided (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p h : Nat) (a : PlatformState) (i : Nat) (root : PlatformState)
    (f : ByteArray) (l : Nat) (first : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  idle : Idle w e sig b j p h k c
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept root c
  data : DataKept root c
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c
  frame : Frame Keep a.cpu.external c.cpu.external
  held : Span e sig (Holds f) i root k c
  order : i < l
  out : ∃ y, Point w e sig b root y l first ∧ Filtered (effectiveCfg pin w.deviceMac) f y ∧
    Caller (view a) y ∧ Decision w e sig b root y 0x123fef0 l k c

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
