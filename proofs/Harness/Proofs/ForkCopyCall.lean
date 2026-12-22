import Harness.Proofs.ForkFp
import Harness.Proofs.ImageFrame
import Harness.Proofs.ImageInvoke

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

theorem copyBranch (o : Ordinary r) (h : Reached r k root 0x201497)
    (ax : reg (stage r k) 0 = a) :
    Reached r (k+2) root (if a = 0 then 0x2014a0 else 0x2015cb) ∧
    Still r k (k+2) ∧ (∀ j, reg (stage r (k+2)) j = reg (stage r k) j) := by
  obtain ⟨t,z,_⟩ := test64SelfStep o h 0x48 0xc0 (by decide) rfl rfl b201497
  have nz : cc (stage r (k+1)) 5 = decide (a ≠ 0) := by
    rw [Sched.neBit,Sched.Z,z]; change (!decide (reg (stage r k) 0 = 0)) = _
    rw [ax]; exact decide_not.symm
  have br := cond32 o t.dest 5 0x12b _ nz b20149a (by decide)
  have d := br.dest; simp only [decide_eq_true_eq,ne_eq,ite_not] at d
  exact ⟨d,t.still.trans br.still,fun j => (br.regs j).trans (t.regs j)⟩

theorem stackCopySize (fl : Flow r k l (StackPart sp)) (bound : sp.toNat ≤ 0x1600000)
    (dst src : Fin 16) :
    ImageTooLarge (M r l) dst src ↔ ImageTooLarge (M r k) dst src :=
  imageSizeStack fl bound dst src

theorem forkCopyCall (o : Ordinary r) (h : Reached r k root 0x20148c)
    (g : ForkRegs r k sp x y dst src) (room : Cell (M r k) (sp-8)) :
    ForkRegs r (k+2) sp x y dst src ∧
    Pushed r (k+2) root 0x205760 (sp-8) 0x201497 ∧
    Flow r k (k+3) (StackPart sp) ∧
    Contains (M r (k+3)) (sp-8) 0x201497 ∧
    R r (k+3) 7 = Roles.procAddr dst ∧ R r (k+3) 6 = Roles.procAddr src ∧
    (sp-8).toNat + 8 ≤ sp.toNat := by
  have t : Changed r k root 0x20148f 7 (reg (stage r k) 15) :=
    mov64RRStep o h 0x4c 0xff (by decide) rfl b20148c
  have v : Changed r (k+1) root 0x201492 6 (reg (stage r (k+1)) 3) :=
    mov64RRStep o t.dest 0x48 0xde (by decide) rfl b20148f
  have pre : Flow r k (k+2) (StackPart sp) := .plain (t.still.trans v.still)
  have g1 := g.change t (by decide)
  have g2 := g1.change v (by decide)
  have c : Pushed r (k+2) root 0x205760 (sp-8) 0x201497 :=
    call o v.dest (by rw [g2.sptr]) (pre.cell room) 0x42c9 b201492 (by decide)
  have bd := sub8Bound room
  have fl := pre.trans (Flow.push c bd)
  have top : Contains (M r (k+3)) (sp-8) 0x201497 := ⟨c.keep (pre.cell room),c.top⟩
  have di := (c.regs 7 (by decide)).trans ((v.other 7 (by decide)).trans (t.val.trans g.r15))
  have si := (c.regs 6 (by decide)).trans (v.val.trans g1.bx)
  exact ⟨g2,c,fl,top,di,si,bd⟩

theorem forkCopySuccess (o : Ordinary r) (bound : sp.toNat ≤ 0x1600000)
    (imgs : Images (M r k) dst src) (fl : Flow r k (k+3) (StackPart sp))
    (bd : (sp-8).toNat + 8 ≤ sp.toNat)
    (res : SyscallResult r (k+3) l root 0x201497 (sp-8) 0 (CopyWrites (sp-8) dst))
    (image : CopiedImage (M r (k+3)) (M r l) dst src) :
    Flow r k (l+2) (CopyWrites sp dst) ∧ Reached r (l+2) root 0x2014a0 ∧
    (∀ j, reg (stage r (l+2)) j = reg (stage r l) j) ∧
    CopiedImage (M r k) (M r (l+2)) dst src := by
  obtain ⟨d,st,regs⟩ := copyBranch o res.dest res.rax
  rw [ite_eq_left rfl] at d
  have mid : Flow r k l (CopyWrites sp dst) :=
    (fl.allow fun _ hx => Or.inl (Or.inl hx)).trans (res.flow.allow (by
      intro x hx; exact hx.imp_left fun hs => hs.imp_left fun hh => ⟨hh.1,by have := hh.2; omega⟩))
  have full := mid.trans (.plain st)
  refine ⟨full,d,regs,imageFrame full bound ?_ ?_ ?_⟩
  · intro i hi
    exact ((image.entries i hi).before imgs (sp := sp) (fl.allow fun _ => Or.inl) bound hi).after
      imgs (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain st) (fun _ _ => id) (fun _ _ => id) hi
  · intro i hi
    exact ((image.hugeEntries i hi).before imgs (sp := sp) (fl.allow fun _ => Or.inl) bound hi).after
      imgs (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain st) (fun _ _ => id) (fun _ _ _ _ => id) hi
  · have := fieldNat (i := 760) src (by decide); have := fieldNat (i := 760) dst (by decide)
    exact (stillMemLoadEq st (fieldAt dst 760) 64 (by omega)).trans (image.pages.trans
      (keepLoad fl (fieldAt src 760) 64 (by omega) (by intro x hx hs; have := hs.1; unfold RangeMask at hx; omega)))

end Channel
end JobChannel.HTTPS.Agent.Low
