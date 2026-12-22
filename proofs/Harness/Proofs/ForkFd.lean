import Harness.Proofs.ForkMeta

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

def ChildFds (m m' : Ram) (dst src : Fin 16) : Prop :=
  (∀ j : Fin 32, if (fdFlags m src j &&& 2#8) ≠ 0#8 then
    fdOfile m' dst j = 0 ∧ fdFlags m' dst j = 0#8
  else fdOfile m' dst j = fdOfile m src j ∧ fdFlags m' dst j = fdFlags m src j) ∧
  (∀ s, s ≠ dst → ∀ j, fdOfile m' s j = fdOfile m s j ∧ fdFlags m' s j = fdFlags m s j)

theorem ChildFds.before {m0 : Ram} (fd : ChildFds m m' dst src) (same : SameFds m0 m) :
    ChildFds m0 m' dst src := by
  constructor
  · intro j; have h := fd.1 j
    rw [(same src j).2,(same src j).1] at h; exact h
  · intro s ne j; exact ⟨(fd.2 s ne j).1.trans (same s j).1,(fd.2 s ne j).2.trans (same s j).2⟩

theorem ChildFds.after {m0 : Ram} (fd : ChildFds m m' dst src) (same : SameFds m' m0) :
    ChildFds m m0 dst src := by
  constructor
  · intro j; rw [(same dst j).1,(same dst j).2]; exact fd.1 j
  · intro s ne j; exact ⟨(same s j).1.trans (fd.2 s ne j).1,(same s j).2.trans (fd.2 s ne j).2⟩

theorem ChildFds.clean (fd : ChildFds m m' dst src) (conf : ConfinedFds m) :
    NoBootPipes m' dst ∧ ConfinedFds m' := by
  have clear : NoBootPipes m' dst := by
    intro j d wr eq
    have h := fd.1 j
    by_cases bit : (fdFlags m src j &&& 2#8) ≠ 0#8
    · rw [ite_eq_left bit] at h; omega
    rw [ite_eq_right bit] at h
    exact bit (conf src j d wr (h.1.symm.trans eq)).2
  refine ⟨clear,?_⟩
  intro s j d wr hit
  by_cases e : s = dst
  · subst s; exact False.elim (clear j d wr hit)
  have old := fd.2 s e j
  rw [old.2]; exact conf s j d wr (old.1.symm.trans hit)

theorem copyFds (o : Ordinary r) (h : Reached r k root 0x2015ac)
    (g : ForkRegs r k sp x y dst src) (live : LiveTables (M r k)) (ne : dst ≠ src)
    (room : Space (M r k) sp 2) (valid : FdValidTable (M r k) src) :
    ∃ l, Reached r l root 0x2015b7 ∧ ForkRegs r l sp x y dst src ∧
      Flow r k l (ForkCopyMask sp dst) ∧ ChildFds (M r k) (M r l) dst src := by
  have t : Changed r k root 0x2015af 7 (reg (stage r k) 15) :=
    mov64RRStep o h 0x4c 0xff (by decide) rfl b2015ac
  have v : Changed r (k+1) root 0x2015b2 6 (reg (stage r (k+1)) 3) :=
    mov64RRStep o t.dest 0x48 0xde (by decide) rfl b2015af
  have g1 := g.change t (by decide)
  have g2 := g1.change v (by decide)
  have pre : Flow r k (k+2) (StackPart sp) := .plain (t.still.trans v.still)
  have c := call o v.dest (by rw [g2.sptr]) (pre.cell room.fst) 0x7069 b2015b2 (by decide)
  have bd := sub8Bound room.fst
  have fl := pre.trans (Flow.push c bd)
  have same := sameFds_of_flow fl (by intro s z hz hs; have := hs.1; unfold ProcRange at hz; omega)
  obtain ⟨l,res,child,other,_⟩ := fd_fork_copy o c.dest c.ptr ⟨c.keep (pre.cell room.fst),c.top⟩
    (flowSpace fl room.rest) (by decide) (live.flow fl) ne
    ((c.regs 7 (by decide)).trans ((v.other 7 (by decide)).trans (t.val.trans g.r15)))
    ((c.regs 6 (by decide)).trans (v.val.trans g1.bx)) (same.valid valid)
  exact ⟨_,res.dest,g2.call c res,(fl.allow fun _ => Or.inl).trans (res.flow.allow (by
    intro z hz; exact hz.imp_left fun hs => ⟨hs.1,by have := hs.2; omega⟩)),
    ChildFds.before ⟨child,other⟩ same⟩

def PublishMask (sp : Word) (dst : Fin 16) (z : Word) :=
  StackPart sp z ∨ ProcRange dst 688 692 z ∨ ProcRange dst 776 904 z ∨ AllOfileBytes z

theorem publishChild (o : Ordinary r) (h : Reached r k root 0x2015ac)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k)) (ne : dst ≠ src)
    (room : Space (M r k) sp 2) (valid : FdValidTable (M r k) src) :
    ∃ l, Reached r l root 0x2015cb ∧ ForkRegs r l sp (childOffset dst) y dst src ∧
      Flow r k l (PublishMask sp dst) ∧ ChildFds (M r k) (M r l) dst src ∧
      procState (M r l) dst = 1 ∧ reg (stage r l) 0 = (memLoad (M r l) (fieldAt dst 692) 32).setWidth 64 := by
  obtain ⟨l,d,gl,fl,fd⟩ := copyFds o h g live ne room valid
  have wr := publish o d (.sib 12 none 0 (.d32 0x20d4c0)) (by decide) rfl rfl b2015b7
    (a := fieldAt dst 688) (by change reg (stage r l) 12 + 0x20d4c0 = _; rw [gl.r12]; exact childAddr dst 688)
    (fieldWr (live.flow fl) dst 688 4 (by decide)) (fieldLow dst 688 4 (by decide))
  have g1 := gl.write wr
  have := fieldNat (i := 692) dst (by decide); have := fieldNat (i := 688) dst (by decide)
  have rd := readChild o wr.dest (a := fieldAt dst 692)
    (by change reg (stage r (l+1)) 12 + 0x20d4c4 = _; rw [g1.r12]; exact childAddr dst 692)
    ((live.flow (fl.join wr.flow)).backed (by omega) (by omega))
  have tail := wr.flow.trans (.plain rd.still)
  have addr : (Roles.procAddr dst + 0x308).toNat = _ := procOffset dst 776 (by decide)
  refine ⟨_,rd.dest,g1.change rd (by decide),(fl.join tail).allow ?_,fd.after (sameFds_of_flow tail ?_),
    (stillMemLoadEq rd.still (fieldAt dst 688) 32 (by omega)).trans wr.val,
    rd.val.trans (congrArg (BitVec.setWidth 64) (stillMemLoadEq rd.still (fieldAt dst 692) 32 (by omega)).symm)⟩
  · intro z hz; unfold PublishMask ForkCopyMask ProcFdBytes StackPart AllOfileBytes RangeMask ProcRange at *; omega
  · intro s z hz; unfold ProcRange at hz; unfold RangeMask; omega

end Channel
end JobChannel.HTTPS.Agent.Low
