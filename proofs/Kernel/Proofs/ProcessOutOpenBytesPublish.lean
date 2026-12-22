import Kernel.Proofs.ProcessOutOpenBytesHead
import Kernel.Proofs.ProcessOutOpenBytesClear
import Kernel.Proofs.ProcessOutOpenAbsent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i n d : Nat} {x y : View} {m : Ram}
  {Q : View → Prop} {S : Resume.Post}

theorem continueStage (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (hi : i < 256) (hd : d ≤ 28) (cert : Registry.PC.Avoid.OtherCert (Stage i d) n x Q)
    (empty : ∀ {y}, Q y → inoSize y.ram i = 0)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ cost, Tracked e sig Step cost l c S) :
    ∃ cost, Tracked e sig Step cost k a S := by
  have path := Bytes.follow (k := k) (b := b) handler rd kc mt cert (Stage.input hi hd)
    (fun _ h => .inl h) (by
      intro z ok j hj live q hq
      have ne : j ≠ i := by rintro rfl; exact live (empty ok)
      exact .inr (.inl (dataOther hj hi ne hq)))
  obtain ⟨p,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,u,facts,rel⟩
    exact next l c u seg (hc hm) facts rel)
  exact ⟨n+p,total⟩

theorem prepend {l : Nat} {c : PlatformState} {R : Resume.Post}
    (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨cost,plan⟩ := h
  exact ⟨cost,plan.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

theorem publishPlan {b3 b12 b13 b14 b15 : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (h : OpenCleared m i y) (_lo : 4 ≤ i) (hi : i < 256)
    (_safe : 3 ≤ (memLoad m 0x123fe94#64 32).toNat)
    (saved : OpenSaved m b3 b12 b13 b14 b15 0x123ff10) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
  have size : inoSize (openIdRam y.ram i) i = 0 := by
    have z : inoSize (openHeadRam y.ram i) i = 0 :=
      (h.zeros hi (openWrites hi (Frame.refl _))).1
    have bounds := inodeAddr_bounds hi
    have off : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
      fieldAddr_toNat hi (c := 8) (by decide)
    have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
      fieldAddr_toNat hi (c := 28) (by decide)
    unfold openHeadRam inoSize at z
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)] at z
    exact z
  refine Bytes.continueStage (b := b) handler rd kc hm mt hi (d := 28) (by decide)
    (Outside.identify h hi) (fun result => by rw [result.2.ram]; exact size) ?_
  rintro l c u seg hc ⟨pc,writing⟩ rel
  apply Bytes.prepend seg
  obtain ⟨cost,r,fr,cert⟩ := Outside.publish writing pc hi
  have empty : inoSize r i = 0 := (h.zeros hi (openWrites hi fr)).1
  refine Bytes.continueStage (b := b) handler seg.ready seg.kernel hc rel hi (d := 24) (by decide)
    cert (fun result => by rw [result.2.ram]; exact empty) ?_
  rintro l' c' u' seg' hc' named rel'
  apply Bytes.prepend seg'
  have sn : OpenSaved r b3 b12 b13 b14 b15 0x123ff10 :=
    nameSaved hi (headSaved hi (h.keepSaved hi saved)) fr
  have ret := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenNamed.ret
    named sn
  refine Bytes.relStepRP (b := b) handler seg'.ready seg'.kernel hc' rel' (ret.mono widen) ?_
  rintro l2 c2 v s2 h2 ⟨vp,v0,v4,_,v12,_,v14,_,v5,vm⟩ rv
  apply Bytes.prepend s2
  obtain ⟨cost2,pl⟩ :=
    Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.afterAllocPlanP
      (b := b) (k := l2) handler s2.ready s2.kernel h2 rv vp v4 v5
  exact ⟨cost2,pl.weaken fun ⟨s,r,t,out,tm⟩ => ⟨s,r,v,t,v12,v14,v0,by rw [vm]; exact fr,out,tm⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

copy_replay Kernel.Proofs.OutOpenBytes [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.bindVariable,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Release,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Journal,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.area,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.widen,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.guardStore =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.guardStore,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.inc =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.inc,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Step,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepRP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload.bounds,
  Kernel.Proofs.Direct.ProcessOutside.ClearPrefix =>
    Kernel.Proofs.Direct.ProcessOutside.ClearFrames,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.clearPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.clearPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.publishPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.publishPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.prepend =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.prepend
] in
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.absentPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.splitPlan
