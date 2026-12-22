import Kernel.Proofs.HighCopyIngressNetRxFinish
import Kernel.Proofs.HighCopyIngressNetRxMiss

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (RxSaved rxArea)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (spillFrame Spilled FilterStart)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {p : Addr} {m r : Ram} {x y z u : View} {h : Nat} {pkt : RxCompletion}

theorem rxBodyRecord (hp : Direct.FsRun.Records p) : RxBodyBytes p := by
  refine ⟨⟨hp.input,?_⟩,?_⟩ <;> unfold Direct.FsRun.Records at hp
  · unfold RunService.CounterBytes Window
    omega
  · unfold Window
    omega

theorem rxBodyKeep (hp : RxKeep p) : RxBodyBytes p := by
  have away := hp.2.2
  unfold rxScratch at away
  refine ⟨⟨hp.1,?_⟩,?_⟩
  · unfold RunService.CounterBytes Window
    omega
  · unfold Window
    omega

theorem TxKept.rxBody (old : TxKept u m) (fr : Frame RxBodyBytes m r) : TxKept u r := by
  constructor
  · intro k hk
    apply (old.words k hk).frame fr
    intro i hi
    have tf := tf0
    have off : (cell (procTF 0) k).toNat = (procTF 0).toNat + 8*k :=
      addr_sum _ _ (by omega)
    apply rxBodyRecord
    unfold Direct.FsRun.Records
    rw [addr_sum _ _ (by omega)]
    omega
  · apply old.ret.frame fr
    intro i hi
    refine ⟨⟨retInside.byte i hi,?_⟩,?_⟩
    · unfold RunService.CounterBytes Window
      rw [addr_sum _ _ (by simp; omega)]
      simp only [BitVec.reduceToNat]
      omega
    · unfold Window
      rw [addr_sum _ _ (by simp; omega)]
      simp only [BitVec.reduceToNat]
      omega
  · refine (fr.load (n := 32) (a := 0x20d4c0) ?_).trans old.state
    refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact rxBodyRecord ⟨by omega,by omega⟩

theorem rxBodySaved (old : RxSaved x.regs 0x123fed0 0x200cae m)
    (fr : Frame RxBodyBytes m r) : RxSaved x.regs 0x123fed0 0x200cae r := by
  apply old.frame rxArea
  refine fr.mono ?_
  intro q hq
  change Window 0x123fee8 56 q at hq
  unfold Window at hq
  refine ⟨⟨SlotModel.Workspace.input (.inr (.inl (by omega))),?_⟩,?_⟩
  · unfold RunService.CounterBytes Window
    omega
  · unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.NetRow
