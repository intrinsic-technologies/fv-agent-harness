import Kernel.Proofs.HighCopyIngressNetRxTrack
import Kernel.Proofs.FamilyForkPeers

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.Assembly.Slice (LaterUser UserResources CheckedTick StrongTick AnswerStop)
open Kernel.Proofs.Direct.RunGuardCold (AnswerReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l n : Nat} {ip r p : Addr} {m : Ram} {x : View}

def rxScratch (p : Addr) : Prop :=
  0x629300 ≤ p.toNat ∧ p.toNat < 0x1a00000 ∧
    ¬ ((0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9d6) ∨
       (0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9dc) ∨
       (0x62a9e4 ≤ p.toNat ∧ p.toNat < 0x62a9e8))

abbrev RxKeep := OutsideS 0 rxScratch

theorem rxApart : ScratchAway rxScratch := by
  constructor
  · intro q _ hi
    unfold rxScratch
    omega
  · intro q pt
    unfold BootPT.area at pt
    unfold rxScratch
    omega

theorem rxRecord (hp : Direct.FsRun.Records p) (out : OutsideCall 0 p) : RxKeep p :=
  ⟨hp.input,out,fun bad => (Nat.not_le_of_lt hp.2) bad.1⟩

theorem rxGuards (hp : GuardBytes p) : RxKeep p := by
  apply rxRecord _ (hp.outside 0)
  unfold Direct.FsRun.Records
  rcases hp with cur | ⟨v,slot⟩
  · unfold Window at cur
    omega
  · unfold Window at slot
    have := v.isLt
    omega

theorem rxTables (old : Direct.FsRun.RuntimeTables w a.cpu.external)
    (keep : Frame RxKeep a.cpu.external d.cpu.external)
    (words : AnswerWords 0 x r d.cpu.external) : Direct.FsRun.RuntimeTables w d.cpu.external := by
  refine old.fields (keep.mono fun _ hp =>
    rxRecord (Direct.FsRun.TableBytes.records hp) (table_keep hp).2.1) ?_
  intro q lo hi hq
  by_cases win : 0x20d410 ≤ q.toNat ∧ q.toNat < 0x20d4c0
  · exact answer_present words win.1 win.2
  · have kept : RxKeep q := by
      refine rxRecord ⟨by omega,by omega⟩ ?_
      unfold OutsideCall OutsideTF Window
      rw [tf0]
      omega
    rw [keep q kept]
    exact hq

end Kernel.Proofs.Direct.SlotModel.NetRow
