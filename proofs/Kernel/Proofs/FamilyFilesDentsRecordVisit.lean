import Kernel.Proofs.FamilyFilesDentsNames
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
    {b : PlatformState} {j i : Nat} {r m : Ram} {rs : Direct.ProcessRun.Regs} {n : BitVec 16}

theorem dentsNamesV {t k : Nat} {a : PlatformState} (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a) (h : DentsName j i t r (view a))
    (pc : (view a).pc = 0x204570) (room : j < 56) (hi : i < 256) (limit : t < 60) :
    ∃ cost, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost k a
      (DentsNamed w e sig b j i r k a) := by
  have first := VisitChmod.followLeafV (k := k) b handler rd kc (h.read pc hi limit)
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (3+len) k a
      (DentsNamed w e sig b j i r k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨3+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro u c ⟨_,front,y,⟨cur,ip⟩,mt⟩
  have read := cur.transfer mt
  rcases ip with zero | copy
  · exact ⟨0,.here ⟨front,read.toDentsLine,mt.pc.trans zero⟩⟩
  have put := VisitChmod.followLeafV (k := u) b handler front.ready front.kernel (read.append (mt.pc.trans copy) room limit)
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (4+len) u c
      (DentsNamed w e sig b j i r k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨4+len,path⟩
  apply RunGuardCold.Cost.bindVariable put
  rintro v d ⟨_,middle,z,⟨written,next⟩,rel⟩
  have saved := written.transfer rel
  rcases next with full | ⟨back,more⟩
  · have jump := VisitChmod.followLeafV (k := v) b handler
      middle.ready middle.kernel (saved.toDentsLine.full (rel.pc.trans full))
    refine ⟨1,jump.weaken ?_⟩
    rintro l f ⟨_,last,x,⟨line,done⟩,matchX⟩
    exact ⟨(front.trans middle).trans last,line.transfer matchX,matchX.pc.trans done⟩
  obtain ⟨cost,tail⟩ := dentsNamesV (t := t+1) (k := v) (a := d) handler middle.ready middle.kernel
    saved (rel.pc.trans back) room hi more
  refine ⟨cost,tail.weaken ?_⟩
  rintro l f ⟨last,line,done⟩
  exact ⟨(front.trans middle).trans last,line,done⟩
termination_by 60 - t
decreasing_by omega

theorem DentsCleared.recordV {k : Nat} {a : PlatformState} (h : DentsCleared j i r (view a))
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (base : DentsBase rs m n r) (room : j < 56) (hi : i < 256) :
    ∃ cost, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost k a
      (DentsMore w e sig b rs m n j k a) := by
  have first := VisitChmod.followLeafV (k := k) b handler rd kc (h.header room hi)
  suffices ∃ len, Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) (15+len) k a
      (DentsMore w e sig b rs m n j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨15+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro u c ⟨_,front,y,⟨cur,ip⟩,mt⟩
  obtain ⟨len,path⟩ := dentsNamesV (b := b) (k := u) handler front.ready front.kernel
    (cur.transfer mt) (mt.pc.trans ip) room hi (by decide)
  refine ⟨len+4,path.bind ?_⟩
  rintro v d ⟨middle,line,pc⟩
  have last := VisitChmod.followLeafV (k := v) b handler middle.ready
    middle.kernel (line.advance pc base room hi)
  apply last.weaken
  rintro l f ⟨_,seg,x,loop,matchX⟩
  exact ⟨(front.trans middle).trans seg,loop.transfer matchX⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
