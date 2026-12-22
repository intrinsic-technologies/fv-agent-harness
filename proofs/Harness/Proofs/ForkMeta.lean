import Harness.Proofs.ForkIds
import Harness.Proofs.ForkVm

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem raiseRef (o : Ordinary r) (h : Reached r k root 0x20159f) (g : ForkRegs r k sp x y dst src)
    {cwd : BitVec 32} (ax : reg (stage r k) 0 = cwd.setWidth 64)
    (inode : InodeCell (M r k) (inodeRefsAddr cwd)) :
    Reached r (k+2) root 0x2015ac ∧ ForkRegs r (k+2) sp x y dst src ∧
      Flow r k (k+2) (RangeMask (inodeRefsAddr cwd) 4) ∧
      memLoad (M r (k+2)) (inodeRefsAddr cwd) 32 = memLoad (M r k) (inodeRefsAddr cwd) 32 + 1 := by
  have t : Changed r k root 0x2015a6 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (8296 : Word).toInt)) :=
    imul64Imm32Step o h 0x48 0xc0 (by decide) rfl 8296 b20159f
  have fl : Flow r k (k+1) (fun _ => False) := .plain t.still
  have := inode.hi
  have wr : Wrote r (k+1) root 0x2015ac (inodeRefsAddr cwd) (memLoad (M r (k+1)) (inodeRefsAddr cwd) 32 + 1) :=
    wrote (by omega) (by decide) (by decide)
      (incMem32Step o t.dest (.base 0 (.d32 0x222b00)) (by decide) rfl rfl b2015a6
        (by change reg (stage r (k+1)) 0 + 0x222b00 = _; rw [t.val,ax]; rfl)
        (inode.flow fl).wr inode.hi (by intro i hi; unfold RangeMask; rw [small_add (by omega)]; omega))
  exact ⟨wr.dest,(g.change t (by decide)).write wr,(Flow.plain t.still).trans wr.flow,
    wr.val.trans (congrArg (· + 1) (stillMemLoadEq t.still _ 32 (by omega)))⟩

def BuildMask (sp : Word) (dst : Fin 16) (a z : Word) :=
  StackPart sp z ∨ ProcRange dst 0 688 z ∨ ProcRange dst 692 760 z ∨ ProcRange dst 768 776 z ∨
    (0x20d1f4 ≤ z.toNat ∧ z.toNat < 0x20d1f8) ∨ RangeMask a 4 z

structure ChildFields (m m' : Ram) (dst src : Fin 16) (a : Word) : Prop where
  ids : ChildIds m m' dst src
  vm : ChildVm m m' dst src
  refs : memLoad m' a 32 = memLoad m a 32 + 1

theorem ChildFields.after (h : ChildFields m (M r k) dst src a) (fl : Flow r k l P)
    (hi : a.toNat+4 ≤ 0x1200000) (sep : ∀ z, BuildMask 0 dst a z → ¬ P z) :
    ChildFields m (M r l) dst src a := by
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := by decide
  refine ⟨h.ids.after fl ?_,h.vm.after (sp := 0) fl ?_,
    (keepLoad fl a 32 (by omega) ?_).trans h.refs⟩
  all_goals intro z hz; apply sep; simp only [BuildMask,ProcRange,IdMask,VmMask,StackPart,RangeMask] at *; omega

theorem ChildFields.before (h : ChildFields (M r l) m' dst src a) (fl : Flow r k l P)
    (hi : a.toNat+4 ≤ 0x1200000)
    (sep : ∀ z, (0x20d000 ≤ z.toNat ∧ z.toNat < 0x20d210) ∨ ProcRange src 688 760 z ∨ RangeMask a 4 z → ¬P z) :
    ChildFields (M r k) m' dst src a := by
  refine ⟨h.ids.before fl ?_,h.vm.before fl ?_,h.refs.trans (congrArg (·+1) (keepLoad fl a 32 (by omega) ?_))⟩
  all_goals intro z hz; apply sep; unfold ProcRange RangeMask at *; omega

theorem forkMeta (o : Ordinary r) (h : Reached r k root 0x2014a0)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k))
    (ne : dst ≠ src) (room : Space (M r k) sp 2) (inode : InodeCell (M r k) a)
    (addr : refsAddr (M r k) src = a) :
    ∃ l, Reached r l root 0x2015ac ∧ ForkRegs r l sp (childOffset dst) y dst src ∧
      Flow r k l (BuildMask sp dst a) ∧ ContextCopy (M r k) (M r l) dst src ∧
      ChildFields (M r k) (M r l) dst src a := by
  obtain ⟨u,d,gu,fl,ctx⟩ := forkContext o h g live ne room
  obtain ⟨d1,g1,f1,ids⟩ := forkChildIds o d gu (live.flow fl) ne
  have pre := fl.join f1
  obtain ⟨d2,g2,f2,vm,ax⟩ := forkChildVm o d1 g1 (live.flow pre) ne (flowSpace pre room)
  have mid := pre.join f2
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := by decide
  have diff : dst.val ≠ src.val := fun e => ne (Fin.ext e)
  have := fieldNat (i := 724) src (by decide)
  have cwd : cwdWord (M r (u+14)) src = cwdWord (M r k) src := keepLoad pre (fieldAt src 724) 32 (by omega)
    (by intro z hz; unfold ContextMask IdMask StackPart ProcRange RangeMask at *; omega)
  rw [cwd] at ax
  subst a
  obtain ⟨done,regs,f3,ref⟩ := raiseRef o d2 g2 ax (inode.flow mid)
  have := inode.hi; have := inode.lo
  have refEq : memLoad (M r (u+14+18)) (refsAddr (M r k) src) 32 = memLoad (M r k) (refsAddr (M r k) src) 32 :=
    keepLoad mid _ _ (by omega) (by intro z hz; unfold ContextMask VmMask IdMask StackPart ProcRange RangeMask at *; omega)
  change Flow r _ _ (RangeMask (refsAddr (M r k) src) 4) at f3
  refine ⟨_,done,regs,(mid.join f3).allow ?_,ctx.after ((f1.join f2).join f3) ?_,
    (ids.before fl ?_).after (f2.join f3) ?_,(vm.before pre ?_).after (sp := 0) f3 ?_,
    ref.trans (congrArg (·+1) refEq)⟩
  all_goals intro z hz; simp only [ContextMask,BuildMask,VmMask,IdMask,StackPart,ProcRange,RangeMask] at *; omega

end Channel
end JobChannel.HTTPS.Agent.Low
