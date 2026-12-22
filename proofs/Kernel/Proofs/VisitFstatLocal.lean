import Kernel.Proofs.VisitFstat
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.VisitStatPathLocalReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalPlan PhysicalEntry VisitInvariant ServiceVisits
  LocalRow transferHeld Transfer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd FreshKeep FreshKeepW)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick vFollowLeaf vOutPlan
  vOutPlanS copy32TrackS)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h c : PlatformState} {i : Fin 16} {l k j n : Nat} {ip : Addr} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_inputs (hp : Window 0x62a9c0 22 p) : Inputs p := by
  unfold Window at hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_files (hp : Window 0x62a9c0 22 p) (i : Fin 16) : outsideFiles i p ∧ Inputs p := by
  refine ⟨⟨?_,fun sc => ?_⟩,filter_inputs hp⟩
  · unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window at *
    rw [Direct.Schedule.procTF_nat]
    have := i.isLt
    omega
  · rcases sc with sc | sc <;> unfold Window at * <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keepW_files (hp : FreshKeepW i p) : outsideFiles i p ∧ Inputs p := by
  obtain ⟨⟨inp,out,range⟩,_⟩ := hp
  refine ⟨⟨out,fun sc => ?_⟩,inp⟩
  rcases sc with sc | sc <;> rcases range with r | r | r <;>
    unfold Window at * <;> (try unfold BootPT.area at r) <;> omega

def EndF (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (l : Nat) (h : PlatformState) : Resume.Post := fun t d =>
  StatEnd w e sig b l h t d ∧ Frame (Window 0x62a9c0 22) h.cpu.external d.cpu.external

theorem finishFstatF (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : RunGuardCold.Fresh.SegEnd w e sig b l h k c)
    (buf : FstatBuffer (view h).regs (view h).ram (view c)) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (EndF w e sig b l h) := by
  have ctx := fd.ctx.after seg (fstatFrame buf.2)
  have copy : ∃ n, Resume.PlanCost e sig (FstatV w e sig i b) (n+1) k c (fun t a =>
      SegEnd w e sig b k c t a ∧ ∃ z, Copy32Result i (view h).regs[2] 0x202cac (view c) z ∧
        Matches z (view a)) := by
    by_cases zero : i = 0
    · obtain ⟨n,track⟩ := buf.1.track fd.proc ctx (by decide)
      exact ⟨n,vOutPlan (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept)
        (fun hit => .inr ⟨hit,fun ne => (ne zero).elim⟩) track⟩
    · obtain ⟨n,track⟩ := copy32TrackS buf.1 fd.proc ctx (by decide)
      exact ⟨n,vOutPlanS (B := FstatStepK w e sig i) (k := k) (base := b) handler ctx.ready
        seg.kernel (filesRestricted seg ctx.ready.world hm) zero
        (fun hit => .inr ⟨hit.1,fun _ => hit.2.2⟩) track⟩
  obtain ⟨n,copy⟩ := copy
  refine ⟨n+1+6,copy.bind ?_⟩
  rintro t d ⟨middle,y,res,mt⟩
  have back := buf.1.copied (.refl _) res mt.mem mt.pc mt.regs
  have saved := (fstatSaves (view h).regs (view h).ram fd.ret).frame buf.2
  have ep := back.finishFstat saved
  refine (vFollowLeaf (B := FstatStepK w e sig i) (k := t) (base := b) handler middle.ready
    middle.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro u f ⟨_,last,z,out,rel⟩
  have total : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram (view f).ram :=
    (fstatFrame (buf.2.trans back.frame)).trans ((out.ram ▸ rel.mem).mono fun _ hp => hp.1)
  exact ⟨out.endAt rel ((seg.trans middle).trans last) (fstatFrame (buf.2.trans back.frame))
    back.nonblocking,total.mono fun _ hp => ⟨filter_inputs hp,(filter_files hp i).1.2⟩⟩

theorem finishF (test : FstatTested w e sig b i l h k c) (fd : FdContext w e i h)
    (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig i b) cost k c (EndF w e sig b l h) := by
  obtain ⟨n,path⟩ := inspectV (b := b) (k := k) test.2 fd.slot fd.proc handler
    test.1.ready test.1.kernel
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path (S := EndF w e sig b l h)
    fun out => finishFstatF fd handler hm (test.1.trans out.1) out.2
  exact ⟨n+m,full⟩

theorem fstatBodyF (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (FstatV w e sig i b) cost l h
      (EndF w e sig b l h) := by
  have path := prepareV (b := b) (l := l) fd handler pc kc hm
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path (S := EndF w e sig b l h)
    fun out => finishF out fd handler hm
  exact ⟨26+(Direct.Fill.cost 32+4)+m,by omega,full⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
