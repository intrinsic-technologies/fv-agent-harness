import Kernel.Proofs.ProcessFilePoolOpenHead
import Kernel.Proofs.ProcessFilePoolOpenClear
import Kernel.Proofs.ProcessOutOpenPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
open NetRun.DenialVisit (Leaf)
open SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i n d : Nat} {x y : View} {m : Ram}
  {Q : View → Prop} {S : Resume.Post}

theorem stagePlan (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (hi : i < 256) (hd : d ≤ 28) (cert : Registry.PC.Avoid.OtherCert (Stage i d) n x Q) :
    Resume.PlanCost e sig Step n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ Held e sig k a l c ∧
      (∀ v : ProcessView.Files.Inode, v.val ≠ i → Span e sig (Gen v) k a l c) ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (Stage.input hi hd) handler rd kc cert mt
  refine (path.history.map (Q := Step) (fun _ _ _ _ _ hit => hit.1.1.kernel.priv.1)).weaken ?_
  rintro l c ⟨route,_,post,seg,keep,data,_,out⟩
  have leaves : Span e sig (Leaf ReleaseAll w e sig) k a l c := by
    apply route.map
    rintro _ _ _ _ _ ⟨⟨log,skip⟩,other⟩
    exact ⟨⟨log.mono (fun _ h => .inl h),skip⟩,other⟩
  refine ⟨segOfLeaves rd.world leaves rd post seg keep data,?_,?_,?_,out⟩
  · exact leaves.fold (fun _ z => restricted w z.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.1.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))
  · exact Held.headers route fun hit => hit.1.1.frame.mono fun _ h => .inr (.inl (otherHeader hi h))
  intro v ne
  exact route.map fun _ _ _ _ _ hit =>
    sameField (hit.1.1.frame.mono fun _ h => .inr (.inl (otherField hi ne h)))

theorem namePlan (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (h : OpenCleared m i y) (lo : 4 ≤ i) (hi : i < 256) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ r v,
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) r ∧ OpenNamed r i v ∧ Matches v (view c)) := by
  have vacant : inoId a.cpu.external i = 0 := by
    have := inodeAddr_bounds hi
    have area : Inside Inputs (inodeAddr i) 8 :=
      ⟨by omega,by omega,fun _ _ _ => Direct.FsRun.Records.input ⟨by omega,by omega⟩⟩
    exact (mt.mem.load (n := 64) area).trans (h.zeroWord hi (by decide) (by omega) (by omega))
  have start := stagePlan (b := b) (k := k) handler rd kc hm mt hi (d := 28) (by decide)
    (Outside.identify h hi)
  suffices ∃ cost, Tracked e sig Step (11+cost) k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ r v,
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) r ∧ OpenNamed r i v ∧ Matches v (view c)) by
    obtain ⟨cost,run⟩ := this
    exact ⟨11+cost,run⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro l c ⟨s,mem,files,nodes,u,⟨pc,writing⟩,rel⟩
  obtain ⟨cost,r,fr,cert⟩ := Outside.publish writing pc hi
  have tail := stagePlan (b := b) (k := l) handler s.ready s.kernel mem rel hi (d := 24) (by decide) cert
  refine ⟨3+cost,tail.weaken ?_⟩
  rintro t z ⟨s',mem',files',nodes',v,ok,rel'⟩
  refine ⟨⟨s.trans s',mem',r,v,fr,ok,rel'⟩,Held.trans files files',?_⟩
  intro inode live
  have ne := apart lo vacant live
  exact (nodes inode ne).trans (nodes' inode ne)

theorem publishPlan {b3 b12 b13 b14 b15 : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (h : OpenCleared m i y) (lo : 4 ≤ i) (hi : i < 256)
    (_safe : 3 ≤ (memLoad m 0x123fe94#64 32).toNat)
    (saved : OpenSaved m b3 b12 b13 b14 b15 0x123ff10) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
  obtain ⟨cost,plan⟩ := namePlan (k := k) (b := b) handler rd kc hm mt h lo hi
  suffices ∃ n, Tracked e sig Step (cost+n) k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) by
    obtain ⟨n,run⟩ := this
    exact ⟨cost+n,run⟩
  apply Tracked.bindVariable plan
  rintro l' c' ⟨seg',hc',r,u',fr,named,rel'⟩
  apply Pool.prepend seg'
  have sn : OpenSaved r b3 b12 b13 b14 b15 0x123ff10 :=
    nameSaved hi (headSaved hi (h.keepSaved hi saved)) fr
  have ret := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenNamed.ret
    named sn
  refine Pool.relStepRP (b := b) handler seg'.ready seg'.kernel hc' rel' ret ?_
  rintro l2 c2 v s2 h2 ⟨vp,v0,v4,_,v12,_,v14,_,v5,vm⟩ rv
  apply Pool.prepend s2
  obtain ⟨cost2,pl⟩ :=
    Kernel.Proofs.FilePoolOpen.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.afterAllocPlanP
      (b := b) (k := l2) handler s2.ready s2.kernel h2 rv vp v4 v5
  exact ⟨cost2,pl.weaken fun ⟨s,r,t,out,tm⟩ => ⟨s,r,v,t,v12,v14,v0,by rw [vm]; exact fr,out,tm⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
