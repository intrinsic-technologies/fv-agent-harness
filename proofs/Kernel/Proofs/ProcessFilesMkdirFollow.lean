import Kernel.Proofs.ProcessFilesMkdirScan
import Kernel.Proofs.ProcessFilesMkdirNameRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {j k l n : Nat} {ip : Addr} {x y : View}
  {m r t : Ram} {rs : Regs}

def Returned (i : Fin 16) (rs : Regs) (m : Ram) (x u : View) : Prop :=
  ∃ y, Matches y u ∧ ((∃ v, MkdirEarly x v ∧ PathReturn rs v x.ram y) ∨
    (MkdirMissing x ∧ ((∃ s v, ScratchPrep rs m s ∧ PathReturn rs v s y ∧
      v.msb = true ∧ v ≠ 0xffffffffffffffef ∧ ¬ Room i rs x) ∨
      ∃ s p z q, ScratchPrep rs m s ∧ mkdirParentOk s ∧ 0 < p ∧ p < 256 ∧ inoId s p = 0 ∧
        CreatedFrom i rs x s ∧ MkdirCleared s p z ∧ NameRun p 0 (mkdirHeader z.ram p) q ∧
        PathReturn rs (mkdirCode (bump p)) q y)))

theorem follow {i : Fin 16} (hr : MkdirResolved i rs m x)
    (bad : x.regs[0] ≠ 0 → x.regs[0].msb = true) (ne : x.regs[0] ≠ 0xffffffffffffffef) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : HighCert.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Returned i rs m x (view c)) := by
  obtain ⟨n,plan⟩ := route hr
  have path := pathWalkS (k := k) base handler rd.toReady ks hm mt plan
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Returned i rs m x (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro j b ⟨_,first,mem,y,stop,rel⟩
  rcases stop with ⟨v,early,ret⟩ | ⟨missing,⟨s,v,prep,ret,neg,away,blocked⟩ | ⟨s,p,prep,par,pos,hi,free,fill,record⟩⟩
  · have signed := (early.code bad ne).1
    have nb : v ≠ 0x4000000000000000 := by intro eq; rw [eq] at signed; contradiction
    exact ⟨0,.here ⟨first,resultActual (resultF ret nb (effectScratch hr.frame)) rel,
      y,rel,.inl ⟨v,early,ret⟩⟩⟩
  · have nb : v ≠ 0x4000000000000000 := by intro eq; rw [eq] at neg; contradiction
    exact ⟨0,.here ⟨first,resultActual (resultF ret nb prep.effect) rel,
      y,rel,.inr ⟨missing,.inl ⟨s,v,prep,ret,neg,away,blocked⟩⟩⟩⟩
  have clear := clearPlanS (k := j) fill rel hi handler (pathHighReady rd first) first.kernel
  have copy := pathCopyS base rd.world mem clear
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (Direct.Fill.cost 8296+r)
      j b (fun l c => SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Returned i rs m x (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨Direct.Fill.cost 8296+r,plan⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨second,mem',z,cleared,same⟩
  obtain ⟨cost,outRam,copied,code⟩ := cleared.namedRun hi
  have names := copied.frame hi
  have exit := cleared.exit hi (mkdirWrites hi names) prep.exit
  have effect := clearedEffectF cleared pos hi free par names
  have cert : PhysicalJournal.Cert (6+(7+cost)+15) z (PathReturn rs (mkdirCode (bump p)) outRam) :=
    code.bind fun _ named => named.returned exit
  refine ⟨6+(7+cost)+15,(pathWalkS (k := t) base handler second.ready second.kernel
    mem' same cert).weaken ?_⟩
  rintro l c ⟨_,last,_,u,out,matchC⟩
  exact ⟨(first.trans second).trans last,resultBefore
    (resultActual (resultF out (mkdirCode_nonblocking _) effect) matchC) prep.effect,
    u,matchC,.inr ⟨missing,.inr ⟨s,p,z,outRam,prep,par,pos,hi,free,record,cleared,copied,out⟩⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
