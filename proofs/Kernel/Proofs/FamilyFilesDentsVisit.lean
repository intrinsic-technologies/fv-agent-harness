import Kernel.Proofs.FamilyFilesDentsSlotTrack
import Kernel.Proofs.FamilyFilesDentsEarly
import Kernel.Proofs.FamilyFilesDentsSearchVisit
import Kernel.Proofs.FamilyFilesDentsRecordVisit
import Kernel.Proofs.VisitStatPathTick
import Kernel.Proofs.FamilyFilesDentsBuild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open VisitStatPath (VTick OutStepS vFollowLeaf vOutPlanS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def DentsVisitStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t a c o ∨ DentsLeaf w e sig t a c o ∨
    ∃ i, OutStepS w e sig i t a c o

abbrev DentsVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  VTick (DentsVisitStep w e sig) w e sig b

structure DentsInput (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (h : PlatformState) : Prop where
  ctx : CopyContext w e i h
  entry : AllowedEntry i (view h)
  small : (view h).regs[6].toNat < 32
  valid : Fcntl.Valid (fstatNumber h i)
  dir : memLoad (view h).ram (ofilePointer (fstatNumber h i) + 4) 32 = 2
  space : 72 ≤ (view h).regs[1].toNat

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c : PlatformState} {slot : Fin 16} {j i l k : Nat} {n : BitVec 16} {o : StepObs}

theorem dentsOrdinary (hw : valid w) (s : Direct.NetRun.DenialVisit.Leaf HistKept w e sig k a c o) :
    DentsVisit w e sig b k a c o := by
  have tick : RunGuardCold.Fresh.Tick w e sig b k a c o := .inr (.inl (leafHistory s))
  exact ⟨.inl s,tick.park hw,tick.strong.2⟩

theorem DentsCount.emitV (count : DentsCount j (view a)) (pc : (view a).pc = 0x2044ea)
    (room : j < 56) (hi : i < 256) (idx : (view a).regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (fd : DentsInput w e slot h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external)
    (seg : SegEnd w e sig b l h k a)
    (base : DentsBase (view h).regs (view h).ram n (view a).ram) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k a
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) := by
  have start := vFollowLeaf (B := DentsVisitStep w e sig) (base := b) (k := k) handler seg.ready
    seg.kernel (fun hit => .inl hit) (count.call pc room idx)
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (9+len) k a
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨9+len,path⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro u d ⟨_,front,x,fill,mt⟩
  have call := fill.transfer mt
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before (base.after call.frame).frame
  have run := vOutPlanS (B := DentsVisitStep w e sig) (base := b) (k := u) handler ctx.ready
    front.kernel (filesRestricted before ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr ⟨slot,hit⟩)) (call.trackS room w slot)
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (Direct.Fill.cost 72+len) u d
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨Direct.Fill.cost 72+len,path⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro v f ⟨memset,y,post,rel⟩
  have clear := call.cleared room post rel
  obtain ⟨cost,path⟩ := clear.recordV (b := b) (k := v) handler memset.ready memset.kernel base room hi
  refine ⟨cost,(path.map (Q := DentsVisit w e sig b)
    fun _ _ _ _ _ hit => dentsOrdinary ctx.ready.world hit).weaken ?_⟩
  rintro t g ⟨tail,loop⟩
  exact ⟨(front.trans memset).trans tail,loop⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
