import Kernel.Proofs.FileExecPool
import Kernel.Proofs.ProcessOutExecInterfaces
import Kernel.Proofs.ProcessOutRenameResolve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Direct.ProcessRun (entryAddr)
open SlotModel.ProcessRun.ExecPre (resolveArgs)
open ProcessOutside (ResolvePrefix Between)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

theorem outsideResolver (resolve : ResolvePrefix) : Resolver False := by
  intro w e sig i k a u z handler inp seg hm h mt caller
  have args := (resolveArgs h).transfer mt
  have procAt : (view a).regs[7] = entryAddr i := by rw [mt.regs,h.proc,caller]
  obtain ⟨cost,_,plan⟩ := resolve (i := i) (k := k) (s := 0x123fdb0) (ret := 0x205039) handler
    inp.ready seg hm (mt.pc.trans h.pc) args.sp args.stack args.target procAt args.buf
    inp.layout inp.tree inp.back inp.slot args.name args.sep args.out args.low inp.cwd inp.parents
  refine ⟨cost,?_⟩
  apply (Resume.PlanCost.map plan (Q := CheckFor False (SlotModel.FsRun.Resolve.CallTickS w e sig))
    (fun _ _ _ _ _ hit => ⟨hit.1,fun no => no.elim,fun _ => hit.2⟩)).weaken
  exact fun out => ⟨out.original,fun no => no.elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem interval {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState} {j t : Nat}
    (cov : CoveredPrefix e sig b j)
    (path : Span e sig ProcessFilePool.Tick j (traceWith e sig b j) t c) :
    Between (traceWith e sig b) j t := by
  have fr : Frame FsRun.Metadata (traceWith e sig b j).cpu.external c.cpu.external :=
    path.fold (fun _ y => Frame FsRun.Metadata (traceWith e sig b j).cpu.external y.cpu.external)
      (.refl _) (fun _ _ _ _ old _ step => old.trans (step.2.1.mono fun _ hp => .inl hp))
  have eq := (path.traced rfl cov).2.1
  subst c
  exact Update.of_agree (KernelObjects.Ramfs.MetaAgree.of_agreeOn (FsRun.metadata_agreement fr)
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport]))

theorem frontOfPool (plan : PoolPlan) : ProcessOutside.Exec.Front := by
  intro w e sig b j i n ip t entry call nr _ lt
  rcases plan entry call nr t lt with ⟨l,c,path,le,done⟩ | ⟨c,path⟩
  · have lo := path.fold (fun m _ => j < m) (by omega)
      (fun _ _ _ _ old _ _ => Nat.lt_succ_of_lt old)
    have eq := (path.traced rfl call.covered).2.1
    subst c
    have same := interval call.covered path
    rcases done with answer | ⟨input,_,slot,inode,words,_⟩
    · exact .inl (.inr ⟨l,_,lo,le,rfl,same,.answer answer⟩)
    rcases Nat.lt_or_eq_of_le le with early | rfl
    · exact .inr ⟨l,lo,early,same,input,slot,inode,words⟩
    exact .inl (.inl same)
  exact .inl (.inl (interval call.covered path))

theorem outsideFront (resolve : ResolvePrefix) (validate : Validate) (safe : ProcessFilePool.SafeReply) :
    ProcessOutside.Exec.Front :=
  frontOfPool (poolPlan (outsideResolver resolve) validate safe)

end Kernel.Proofs.Direct.ProcessFiles.Exec
