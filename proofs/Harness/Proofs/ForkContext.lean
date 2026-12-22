import Harness.Proofs.ForkFp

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

theorem childAddr (s : Fin 16) (off : Nat) :
    childOffset s + num (0x20d210 + off) = fieldAt s off := by
  rw [← num_add, ← BitVec.add_assoc]
  have base := (by decide : ∀ j, childOffset j + num 0x20d210 = Roles.procAddr j) s
  rw [base]; rfl

def ContextMask (sp : Word) (s : Fin 16) (x : Word) := StackPart sp x ∨ ProcRange s 0 688 x

structure ContextCopy (m m' : Ram) (dst src : Fin 16) : Prop where
  fx : ∀ i < 512, memLoad m' (fieldAt dst i) 8 = memLoad m (fieldAt src i) 8
  tf : ∀ i < 22, memLoad m' (tfWord dst i) 64 = if i = 14 then 0 else memLoad m (tfWord src i) 64

theorem ContextCopy.after (cc : ContextCopy m (M r k) dst src) (fl : Flow r k l P)
    (sep : ∀ x, ProcRange dst 0 688 x → ¬P x) : ContextCopy m (M r l) dst src := by
  constructor
  · intro i hi; have := fieldNat (i := i) dst (by omega)
    exact (keepLoad fl _ _ (by omega) (by intro x hx; apply sep; unfold ProcRange; unfold RangeMask at hx; omega)).trans
      (cc.fx i hi)
  · intro i hi; have := tfWord_val dst hi; have := tfBase_val dst
    exact (keepLoad fl _ _ (by omega) (by intro x hx; apply sep; unfold ProcRange; unfold RangeMask at hx; omega)).trans
      (cc.tf i hi)

theorem forkFx (o : Ordinary r) (h : Reached r k root 0x2014a0)
    (g : ForkRegs r k sp x y dst src) (live : LiveTables (M r k)) (ne : dst ≠ src)
    (room : Space (M r k) sp 2) :
    ∃ l, Reached r l root 0x2014b0 ∧ ForkRegs r l sp x y dst src ∧
      Flow r k l (ByteWrites sp (Roles.procAddr dst) 512) ∧
      ∀ j < 512, memLoad (M r l) (fieldAt dst j) 8 = memLoad (M r k) (fieldAt src j) 8 := by
  have t : Changed r k root 0x2014a5 2 512 :=
    mov32Imm32Step o h 0xba (by unfold MovImmOpcode; decide) 512 b2014a0
  have u1 : Changed r (k+1) root 0x2014a8 7 (reg (stage r (k+1)) 15) :=
    mov64RRStep o t.dest 0x4c 0xff (by decide) rfl b2014a5
  have v : Changed r (k+2) root 0x2014ab 6 (reg (stage r (k+2)) 3) :=
    mov64RRStep o u1.dest 0x48 0xde (by decide) rfl b2014a8
  have st := t.still.trans (u1.still.trans v.still)
  have fl : Flow r k (k+3) (fun _ => False) := .plain st
  have arg : ByteArgs (M r k) true (Roles.procAddr dst) (Roles.procAddr src) 512 :=
    ⟨fxSpan live dst,fun _ => fxSpan live src,fun _ => by
      have : dst.val ≠ src.val := fun he => ne (Fin.ext he)
      rw [procAddr_val,procAddr_val]; omega,by intro h; contradiction,by decide,by decide⟩
  have g1 := g.change t (by decide)
  have g2 := g1.change u1 (by decide)
  have g3 := g2.change v (by decide)
  obtain ⟨l,d,regs,body,copy⟩ := callBytes o v.dest g3.sptr (flowSpace fl room) (arg.flow fl)
    ((v.other 7 (by decide)).trans (u1.val.trans g1.r15)) (v.val.trans g2.bx)
    ((v.other 2 (by decide)).trans ((u1.other 2 (by decide)).trans t.val)) 0x59b0 b2014ab rfl (by decide)
  exact ⟨l,d,g3.move regs,(Flow.plain st).trans body,fun j hj => (copy j hj).trans
    (arg.read (sp := 0) (fl.allow fun _ => False.elim) hj)⟩

theorem forkContext (o : Ordinary r) (h : Reached r k root 0x2014a0)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k))
    (ne : dst ≠ src) (room : Space (M r k) sp 2) :
    ∃ l, Reached r l root 0x2014e1 ∧ ForkRegs r l sp (childOffset dst) y dst src ∧
      Flow r k l (ContextMask sp dst) ∧ ContextCopy (M r k) (M r l) dst src := by
  obtain ⟨l,d,gl,fxfl,fx⟩ := forkFx o h g live ne room
  obtain ⟨d1,regs,body,copy⟩ := tf_copy (slot := dst) (srcSlot := src) o d gl.r12 gl.bx ne (live.flow fxfl)
  have g4 := gl.move regs
  have ha := fieldNat (i := 624) dst (by decide)
  have wr := clearQword o d1 (.sib 12 none 0 (.d32 0x20d480)) (by decide) rfl rfl b2014d5
    (a := fieldAt dst 624)
    (by change reg (stage r (l+112)) 12 + 0x20d480 = _; rw [g4.r12]; exact childAddr dst 624)
    (fieldWr (live.flow (fxfl.join body)) dst 624 8 (by decide)) (by omega)
  have := procAddr_val dst; have := tfBase_val dst
  have after : Flow r l (l+112+1) (TfMask sp dst) :=
    (body.allow fun _ => Or.inr).trans
      (wr.flow.allow (by intro z hz; right; unfold TfWrite; unfold RangeMask at hz; omega))
  refine ⟨_,wr.dest,g4.write wr,(fxfl.join after).allow ?_,?_,?_⟩
  · intro z hz; unfold ContextMask ByteWrites TfMask TfWrite ProcRange RangeMask StackPart at *; omega
  · intro i hi
    have := fieldNat (i := i) dst (by omega)
    exact (keepLoad after (fieldAt dst i) 8 (by omega) (by
      intro z hz; unfold TfMask StackPart TfWrite; unfold RangeMask at hz; omega)).trans (fx i hi)
  · intro i hi
    by_cases eq : i = 14
    · subst i; rw [ite_eq_left rfl,tfWord,addrTF]; exact wr.val
    rw [ite_eq_right eq]
    have : dst.val ≠ src.val := fun he => ne (Fin.ext he)
    have := tfWord_val dst hi; have := tfWord_val src hi; have := tfBase_val src
    exact (keepLoad wr.flow (tfWord dst i) 64 (by omega) (by intro z hz; unfold RangeMask at *; omega)).trans
      ((copy i hi).trans (keepLoad fxfl (tfWord src i) 64 (by omega) (by
        intro z hz; unfold ByteWrites StackPart RangeMask; unfold RangeMask at hz; omega)))

end Channel
end JobChannel.HTTPS.Agent.Low
