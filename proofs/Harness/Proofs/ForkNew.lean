import Harness.Proofs.ForkFd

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

def NewMask (sp : Word) (dst : Fin 16) (a z : Word) := BuildMask sp dst a z ∨ PublishMask sp dst z

theorem newRange (hi : a.toNat + 4 ≤ 0x1200000) (hz : NewMask sp dst a x) :
    x.toNat < sp.toNat ∨ x.toNat < 0x1200000 := by
  unfold NewMask BuildMask PublishMask ProcRange StackPart RangeMask AllOfileBytes at hz; omega

structure NewChild (m m' : Ram) (dst src : Fin 16) (a : Word) : Prop where
  fields : ChildFields m m' dst src a
  context : ContextCopy m' m' dst src
  fds : ChildFds m m' dst src
  state : procState m' dst = 1

theorem ContextCopy.current (c : ContextCopy (M r k) m' dst src) (fl : Flow r k l P)
    (sep : ∀ z, ProcRange src 0 688 z → ¬ P z) : ContextCopy (M r l) m' dst src := by
  constructor
  · intro i hi; have := fieldNat (i := i) src (by omega)
    exact (c.fx i hi).trans (keepLoad fl _ _ (by omega) (by
      intro z hz; apply sep; unfold ProcRange; unfold RangeMask at hz; omega)).symm
  · intro i hi; have := tfWord_val src hi; have := tfBase_val src
    rw [c.tf i hi,keepLoad fl (tfWord src i) 64 (by omega) (by
      intro z hz; apply sep; unfold ProcRange; unfold RangeMask at hz; omega)]

theorem NewChild.still (c : NewChild m (M r k) dst src a) (st : Still r k l)
    (hi : a.toNat + 4 ≤ 0x1200000) : NewChild m (M r l) dst src a := by
  have fl : Flow r k l (fun _ => False) := .plain st
  have := stateAddr_val dst
  exact ⟨c.fields.after fl hi (fun _ _ => id),
    (c.context.after fl (fun _ _ => id)).current fl (fun _ _ => id),
    c.fds.after (sameFds_of_flow fl fun _ _ _ => id),
    (stillMemLoadEq st (stateAddr dst) 32 (by omega)).trans c.state⟩

theorem forkNew (o : Ordinary r) (h : Reached r k root 0x2014a0)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k))
    (ne : dst ≠ src) (room : Space (M r k) sp 2) (inode : InodeCell (M r k) a)
    (addr : refsAddr (M r k) src = a) (valid : FdValidTable (M r k) src) :
    ∃ l, Reached r l root 0x2015cb ∧ ForkRegs r l sp (childOffset dst) y dst src ∧
      Flow r k l (NewMask sp dst a) ∧ NewChild (M r k) (M r l) dst src a ∧
      reg (stage r l) 0 = (nextPid (M r k)).setWidth 64 := by
  obtain ⟨u,d,gu,fl,ctx,fields⟩ := forkMeta o h g live ne room inode addr
  have := inode.lo; have := inode.hi
  have fd := sameFds_of_flow fl (by
    intro s z hz; unfold BuildMask ProcRange StackPart RangeMask at *; omega)
  obtain ⟨l,done,gl,tail,fds,state,ax⟩ := publishChild o d gu (live.flow fl) ne (flowSpace fl room)
    (fd.valid valid)
  have data := fields.after tail inode.hi (by
    intro z hz; have : (0 : Word).toNat = 0 := rfl; unfold BuildMask PublishMask StackPart ProcRange AllOfileBytes RangeMask at *; omega)
  have full : Flow r k l (NewMask sp dst a) := fl.join tail
  refine ⟨_,done,gl,full,⟨data,(ctx.after tail ?_).current full ?_,fds.before fd,state⟩,
    ax.trans (congrArg (BitVec.setWidth 64) data.ids.pid)⟩
  · intro z hz; unfold PublishMask StackPart ProcRange AllOfileBytes at *; omega
  · intro z hz; have : dst.val ≠ src.val := fun e => ne (Fin.ext e)
    unfold NewMask BuildMask PublishMask StackPart ProcRange AllOfileBytes RangeMask at *; omega

theorem keepOtherAuthority (fl : Flow r k l P)
    (sep : ∀ s, s ≠ dst → ∀ z, ProcRange s 704 716 z → ¬ P z) :
    ∀ s, s ≠ dst → canNet (M r l) s = canNet (M r k) s ∧
      canFs (M r l) s = canFs (M r k) s ∧ canFork (M r l) s = canFork (M r k) s := by
  intro s ne
  have eq (i : Nat) (lo : 704 ≤ i) (hi : i ≤ 712) :
      memLoad (M r l) (fieldAt s i) 32 = memLoad (M r k) (fieldAt s i) 32 := by
    have := fieldNat (i := i) s (by omega)
    apply keepLoad fl _ _ (by omega)
    intro z hz; apply sep s ne; unfold ProcRange; unfold RangeMask at hz; omega
  exact ⟨eq 704 (by decide) (by decide),eq 708 (by decide) (by decide),eq 712 (by decide) (by decide)⟩

end Channel
end JobChannel.HTTPS.Agent.Low
