import Kernel.Proofs.ProcessOutOpenHead
import Kernel.Proofs.ProcessOutOpenIdentify

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
open ProcessFiles (Update)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i n d : Nat} {x y : View} {m : Ram}
  {Q : View → Prop} {S : Resume.Post}

theorem continueStage (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (hi : i < 256) (hd : d ≤ 28) (cert : Registry.PC.Avoid.OtherCert (Stage i d) n x Q)
    (safe : ∀ {r u}, Frame (Stage i d) x.ram r → Frame (Stage i d) r u → Update r u)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ cost, Resume.PlanCost e sig Step cost l c S) :
    ∃ cost, Resume.PlanCost e sig Step cost k a S := by
  have path := follow (k := k) (b := b) handler rd kc mt cert (Stage.input hi hd)
    (fun _ h => .inl h) safe
  obtain ⟨p,total⟩ := RunGuardCold.Cost.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,u,facts,rel⟩
    exact next l c u seg (hc hm) facts rel)
  exact ⟨n+p,total⟩

theorem prepend {l : Nat} {c : PlatformState} {R : Resume.Post}
    (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Resume.PlanCost e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Resume.PlanCost e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨cost,plan⟩ := h
  exact ⟨cost,plan.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem parentBeforeLink (h : OpenCleared m i y) (hi : i < 256) :
    inoParent (openIdRam y.ram i) i = memLoad m 0x123fe94#64 32 := by
  have same := h.parent hi (Frame.refl _)
  have bounds := inodeAddr_bounds hi
  have parent : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  unfold openHeadRam inoParent at same
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)] at same
  exact same

theorem publishPlan {b3 b12 b13 b14 b15 : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (h : OpenCleared m i y) (lo : 4 ≤ i) (hi : i < 256)
    (safe : 3 ≤ (memLoad m 0x123fe94#64 32).toNat)
    (saved : OpenSaved m b3 b12 b13 b14 b15 0x123ff10) :
    ∃ cost, Resume.PlanCost e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
  have zero : inoNlink y.ram i = 0 := by
    have pos : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
      fieldAddr_toNat hi (c := 28) (by decide)
    exact h.zeroWord (a := inodeAddr i + 28) (k := 32) hi (by decide) (by omega) (by omega)
  refine continueStage (b := b) handler rd kc hm mt hi (d := 28) (by decide)
    (Outside.identify h hi) (Stage.unlinked lo hi zero) ?_
  rintro l c u seg hc ⟨pc,writing⟩ rel
  apply prepend seg
  have parent : 3 ≤ (inoParent u.ram i).toNat := by
    rw [writing.ram,parentBeforeLink h hi]
    exact safe
  obtain ⟨cost,r,fr,cert⟩ := Outside.publish writing pc hi
  refine continueStage (b := b) handler seg.ready seg.kernel hc rel hi (d := 24) (by decide)
    cert (Stage.published lo hi parent) ?_
  rintro l' c' u' seg' hc' named rel'
  apply prepend seg'
  have sn : OpenSaved r b3 b12 b13 b14 b15 0x123ff10 :=
    nameSaved hi (headSaved hi (h.keepSaved hi saved)) fr
  have ret := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenNamed.ret
    named sn
  refine OpenVisit.relStepRP (b := b) handler seg'.ready seg'.kernel hc' rel' (ret.mono widen) ?_
  rintro l2 c2 v s2 h2 ⟨vp,v0,v4,_,v12,_,v14,_,v5,vm⟩ rv
  apply prepend s2
  obtain ⟨cost2,pl⟩ :=
    Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.afterAllocPlanP
      (b := b) (k := l2) handler s2.ready s2.kernel h2 rv vp v4 v5
  exact ⟨cost2,pl.weaken fun ⟨s,r,t,out,tm⟩ => ⟨s,r,v,t,v12,v14,v0,by rw [vm]; exact fr,out,tm⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
