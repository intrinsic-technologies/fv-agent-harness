import Kernel.Proofs.VisitFstatLiftSlot
import Kernel.Proofs.VisitFstatFillSlot
import Kernel.Proofs.VisitStatPathTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick vFollowLeaf vOutPlan
  vOutPlanS copy32TrackS)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def FstatStepK (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun t u v o => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t u v o ∨ OutStepK w e sig i t u v o

abbrev FstatV (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (b : PlatformState) := VTick (FstatStepK w e sig i) w e sig b

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h c : PlatformState} {i : Fin 16} {l k : Nat} {rs : Direct.ProcessRun.Regs}
    {m : Ram} {n : BitVec 16}

theorem inspectV (a : FstatKind rs m n (view c)) (valid : Fcntl.Valid n)
    (proc : rs[7] = Direct.ProcessRun.entryAddr i)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e c) (kc : KernelState c) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (fun t d =>
      SegEnd w e sig b k c t d ∧ FstatBuffer rs m (view d)) := by
  rcases a.pc with pipe | inode
  · have pack := (a.pipe pipe proc).bind (k := 4) (R := FstatBuffer rs m) fun _ h => h.call
    refine ⟨5+4,(vFollowLeaf (B := FstatStepK w e sig i) (k := k) (base := b) handler rd kc
      (fun hit => .inl hit) pack).weaken ?_⟩
    rintro t d ⟨_,seg,z,buf,mt⟩
    exact ⟨seg,buf.transfer mt⟩
  let idx := (memLoad (view c).ram (ofilePointer n + 8) 32).toNat
  have fields : Framed.Proof (3+14) (view c) (FstatMode rs m idx) :=
    (a.inode inode valid).bind (k := 14) fun _ h => h.fields a.bound
  have first := vFollowLeaf (B := FstatStepK w e sig i) (k := k) (base := b) handler rd kc
    (fun hit => .inl hit) fields
  suffices ∃ len, Resume.PlanCost e sig (FstatV w e sig i b) (17+len) k c (fun t d =>
      SegEnd w e sig b k c t d ∧ FstatBuffer rs m (view d)) by
    obtain ⟨len,path⟩ := this
    exact ⟨17+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t d ⟨_,seg,z,mode,mt⟩
  obtain ⟨len,build⟩ := (mode.transfer mt).built a.bound
  have pack := build.bind (k := 4) (R := FstatBuffer rs m) fun _ h => h.call
  refine ⟨len+4,(vFollowLeaf (B := FstatStepK w e sig i) (k := t) (base := b) handler seg.ready
    seg.kernel (fun hit => .inl hit) pack).weaken ?_⟩
  rintro u f ⟨_,last,v,buf,rel⟩
  exact ⟨seg.trans last,buf.transfer rel⟩

theorem testV (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c)
    (fill : FstatFill (view h).regs (view h).ram (fstatNumber h i) (view c)) :
    Resume.PlanCost e sig (FstatV w e sig i b) (Direct.Fill.cost 32 + 4) k c
      (FstatTested w e sig b i l h) := by
  have ctx := fd.ctx.after seg (fstatFrame fill.frame)
  have run : Resume.PlanCost e sig (FstatV w e sig i b) (Direct.Fill.cost 32) k c (fun t a =>
      SegEnd w e sig b k c t a ∧ ∃ z, Direct.Fill.Post 0x123fec0 0x202c62 0x123fed8 32 (view c) z ∧
        Matches z (view a)) := by
    by_cases zero : i = 0
    · exact vOutPlan (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept)
        (fun hit => .inr ⟨hit,fun ne => (ne zero).elim⟩) (fill.track w i).toC
    · exact vOutPlanS (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) zero
        (fun hit => .inr ⟨hit.1,fun _ => hit.2.2⟩)
        (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatFill.track fill w i)
  apply run.bind
  rintro t a ⟨memset,y,post,mt⟩
  have clear := fill.cleared post mt
  have bound := clear.object fd.tables fd.small fd.slot
  have cert := clear.kind fd.slot bound
  refine (vFollowLeaf (B := FstatStepK w e sig i) (k := t) (base := b) handler memset.ready
    memset.kernel (fun hit => .inl hit) cert).weaken ?_
  rintro u d ⟨_,last,z,kind,matchZ⟩
  exact ⟨(seg.trans memset).trans last,kind.transfer fd.slot matchZ⟩

theorem prepareV (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    Resume.PlanCost e sig (FstatV w e sig i b) (26 + (Direct.Fill.cost 32 + 4)) l h
      (FstatTested w e sig b i l h) := by
  have first := vFollowLeaf (B := FstatStepK w e sig i) (k := l) (base := b) handler
    fd.ctx.ready.toReady kc (fun hit => .inl hit) (fd.fill pc)
  apply first.bind
  rintro k c ⟨_,seg,x,fill,mt⟩
  exact testV fd handler hm seg (fill.transfer mt)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
