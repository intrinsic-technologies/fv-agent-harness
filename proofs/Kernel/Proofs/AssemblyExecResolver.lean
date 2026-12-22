import Kernel.Proofs.FamilyPathsResolveCallerSlot
import Kernel.Proofs.FamilyExecPreResolveArgs
import Kernel.Proofs.FamilyExecPreResolveTail

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}

theorem ResolveArgs.transfer {z x : View} (args : ResolveArgs z)
    (mt : Direct.Matches z x) : ResolveArgs x := by
  have area : Inside Inputs 0x123fdb0 192 :=
    args.stack.area.mono fun _ => SlotModel.Workspace.input
  have word := mt.mem.load (n := 64) (area.sub 184 8 (by decide))
  refine ⟨?_,args.stack,word.trans args.target,?_,?_,?_,?_,args.low⟩
  · rw [mt.regs]
    exact args.sp
  · rw [mt.regs]
    exact args.buf
  · rw [mt.regs]
    exact args.name
  · rw [mt.regs]
    exact args.sep
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rw [mt.regs]
    · exact args.out.dirLo
    · exact args.out.dirHi
    · exact args.out.inoLo
    · exact args.out.inoHi
    · exact args.out.apart

theorem resolveActualReturn {rs : Direct.ProcessRun.Regs} {m : Ram} {z x y d : View}
    (h : AtResolveUser rs m z) (entry : Direct.Matches z x)
    (post : FsRun.Resolve.Post x 0x123fdb0 0x205039 y) (exit : Direct.Matches y d) :
    ResolveReturned rs d := by
  have keep (a : Addr) (lo : 0x123fe80 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fea0) :
      memLoad d.ram a 64 = memLoad z.ram a 64 := by
    have inside : Inside Inputs a (64 / 8) :=
      ⟨by omega,by omega,fun _ l u =>
        SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))⟩
    refine (exit.mem.load (n := 64) inside).trans (Eq.trans ?_ (entry.mem.load (n := 64) inside))
    refine post.frame.load ⟨by omega,by omega,fun p l u => ?_⟩
    unfold FsRun.Resolve.outside FsRun.Resolve.scratchSafe FsRun.Resolve.OutsideCopy Window
    simp only [entry.regs,h.dir,h.ino,h.name,h.buf,BitVec.reduceToNat]
    omega
  refine ⟨exit.pc.trans post.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [exit.regs,post.sp]
    decide
  · rw [exit.regs,post.bp,entry.regs,h.bp]
  · rw [exit.regs,post.bx,entry.regs,h.out]
  · rw [exit.regs,post.r14,entry.regs,h.caller]
  · rw [exit.regs,post.r12,entry.regs,h.argv]
  · rw [exit.regs,post.r13,entry.regs,h.envp]
  · rw [exit.regs,post.r15,entry.regs,h.r15]
  all_goals rw [keep _ (by decide) (by decide),h.ram]
  all_goals unfold resolveFrame
  all_goals direct_readback [h.sp]

variable [Kernel.Proofs.NetworkConfig]

theorem resolveActualPlan {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View}
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a) (seg : KernelState a)
    (hm : restricted w a.cpu.external) (h : AtResolveUser rs m z)
    (entry : Direct.Matches z (view a))
    (caller : rs[7] = proc lm i)
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (FsRun.Resolve.CallTickS w e sig) cost k a
      (fun l c => FsRun.Resolve.Linked.CallResult w e sig k a 0x123fdb0 0x205039 l c ∧
        ResolveReturned rs (view c)) := by
  have args := (resolveArgs h).transfer entry
  have procAt : (view a).regs[7] = proc lm i := by rw [entry.regs,h.proc,caller]
  obtain ⟨cost,pos,plan⟩ := FsRun.Resolve.Linked.resolvePlanS (k := k) handler ready seg hm
    (entry.pc.trans h.pc) args.sp args.stack args.target procAt args.buf layout tree back slot
    args.name args.sep args.out args.low cwdOk parents
  refine ⟨cost,pos,plan.weaken ?_⟩
  intro l c r
  obtain ⟨y,post,mt⟩ := r.result
  exact ⟨r,resolveActualReturn h entry post.original mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
