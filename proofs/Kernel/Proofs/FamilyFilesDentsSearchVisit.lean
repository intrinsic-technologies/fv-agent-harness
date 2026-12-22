import Kernel.Proofs.FamilyFilesDentsProbeVisit
import Kernel.Proofs.FamilyFilesDentsLoop
import Kernel.Proofs.VisitChmodBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat}

theorem dentsScanV {i k : Nat} {a : PlatformState} (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : KernelState a) (cur : DentsCursor j i (view a)) (pc : (view a).pc = 0x20449a)
    (hi : i < 256) :
    ∃ cost, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost k a (DentsScanned w e sig b j k a) := by
  obtain ⟨n,path⟩ := dentsRoundV (b := b) (j := j) handler hi (k := k) rd kc cur pc
  by_cases last : i = 255
  · subst i
    refine ⟨n,path.weaken ?_⟩
    rintro t c ⟨seg,mem,cursor,next⟩
    exact ⟨seg,mem,cursor,next⟩
  suffices ∃ m, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (n+m) k a
      (DentsScanned w e sig b j k a) by
    obtain ⟨m,full⟩ := this
    exact ⟨n+m,full⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t c ⟨seg,mem,cursor,next⟩
  rw [ite_eq_right last] at next
  obtain ⟨m,tail⟩ := dentsScanV (i := i+1) (a := c) (k := t) handler seg.ready seg.kernel
    cursor next (by omega)
  refine ⟨m,tail.weaken ?_⟩
  rintro u d ⟨more,fr,done⟩
  exact ⟨seg.trans more,mem.trans fr,done⟩
termination_by 256 - i
decreasing_by omega

variable {a : PlatformState} {k : Nat} {m : Ram} {rs : Direct.ProcessRun.Regs} {n : BitVec 16}

theorem DentsCount.searchV (h : DentsCount j (view a)) (pc : (view a).pc = 0x20446b)
    (room : j < 56) (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : KernelState a) :
    ∃ cost, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost k a (DentsFound w e sig b j k a) := by
  have first := VisitChmod.followLeafV (k := k) b handler rd kc (h.begin pc)
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (4+len) k a
      (DentsFound w e sig b j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨4+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨_,front,y,⟨cur,mem,next⟩,mt⟩
  have fr : Frame Inputs (view a).ram (view c).ram := mem ▸ mt.mem
  obtain ⟨cost,scan⟩ := dentsScanV (b := b) (k := t) handler front.ready front.kernel
    (cur.transfer mt) (mt.pc.trans next) (by decide)
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (cost+len) t c
      (DentsFound w e sig b j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨cost+len,path⟩
  apply RunGuardCold.Cost.bindVariable scan
  rintro u d ⟨middle,keep,atEnd,ip⟩
  obtain ⟨len,exit⟩ := atEnd.exit ip room
  refine ⟨len,(VisitChmod.followLeafV (k := u) b handler middle.ready
    middle.kernel exit).weaken ?_⟩
  rintro v f ⟨_,last,z,⟨out,ram⟩,rel⟩
  exact ⟨(front.trans middle).trans last,(fr.trans keep).trans (ram ▸ rel.mem),out.transfer rel⟩

theorem DentsLoop.findV (h : DentsLoop rs m n j (view a)) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost k a
      (DentsFound w e sig b j k a) := by
  have first := VisitChmod.followLeafV (k := k) b handler rd kc h.check
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (2+len) k a
      (DentsFound w e sig b j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨2+len,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨_,seg,y,⟨count,mem,pc⟩,mt⟩
  have fr : Frame Inputs (view a).ram (view c).ram := mem ▸ mt.mem
  rcases pc with full | ⟨next,room⟩
  · exact ⟨0,.here ⟨seg,fr,count.transfer mt,.inl (mt.pc.trans full)⟩⟩
  obtain ⟨len,path⟩ := (count.transfer mt).searchV (b := b) (k := t)
    (mt.pc.trans next) room handler seg.ready seg.kernel
  refine ⟨len,path.weaken ?_⟩
  rintro u d ⟨last,keep,out⟩
  exact ⟨seg.trans last,fr.trans keep,out⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
