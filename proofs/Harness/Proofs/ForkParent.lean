import Harness.Proofs.ForkChoose
import Harness.Proofs.ForkFields
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple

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

def childOffset (s : Fin 16) := num (s.val * 912)
structure ForkRegs (r : KernelRun) (k : Nat) (sp x y : Word) (dst src : Fin 16) : Prop where
  sptr : reg (stage r k) 4 = sp
  bx : reg (stage r k) 3 = Roles.procAddr src
  r12 : reg (stage r k) 12 = x
  r13 : reg (stage r k) 13 = y
  r14 : reg (stage r k) 14 = num dst.val
  r15 : reg (stage r k) 15 = Roles.procAddr dst

theorem ForkRegs.move (g : ForkRegs r k sp x y dst src)
    (eq : ∀ j, callee j → reg (stage r l) j = reg (stage r k) j) :
    ForkRegs r l sp x y dst src :=
  ⟨(eq 4 (by decide)).trans g.sptr,(eq 3 (by decide)).trans g.bx,(eq 12 (by decide)).trans g.r12,
   (eq 13 (by decide)).trans g.r13,(eq 14 (by decide)).trans g.r14,(eq 15 (by decide)).trans g.r15⟩

theorem ForkRegs.change {d : BitVec 5} (g : ForkRegs r k sp x y dst src)
    (t : Changed r k root p d a) (ne : ¬callee d) : ForkRegs r (k+1) sp x y dst src :=
  g.move fun j hj => t.other j (by rintro rfl; exact ne hj)

theorem ForkRegs.write {n : Nat} {v : BitVec n} (g : ForkRegs r k sp x y dst src)
    (t : Wrote r k root p a v) : ForkRegs r (k+1) sp x y dst src := g.move fun j _ => t.regs j

theorem ForkRegs.call (g : ForkRegs r k sp x y dst src)
    (t : Pushed r k root p (sp-8) q) (res : OfilePutResult r (k+1) l root q (sp-8) P) :
    ForkRegs r l sp x y dst src := by
  apply g.move; intro j hc
  by_cases e : j = 4
  · subst j; exact res.rsp.trans ((BitVec.sub_add_cancel sp 8).trans g.sptr.symm)
  exact (res.callee j hc e).trans (t.regs j e)

theorem parentDivide (o : Ordinary r) (h : Reached r k root 0x201472)
    (cx : reg (stage r k) 1 = Roles.procAddr src - 0x20d210) :
    Reached r (k+2) root 0x20147c ∧ Still r k (k+2) ∧ reg (stage r (k+2)) 0 = num src.val ∧
    (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+2)) j = reg (stage r k) j) := by
  have t : Changed r k root 0x201476 1 (reg (stage r k) 1 >>> 4) :=
    (Trap.shr64Imm8Step o h 0x48 0xe9 4 (by decide) rfl rfl b201472).1
  letI := binding r (k+1); letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain t.dest 0x20147c
    (imul_r32_r32_imm32_effect_step 0x201476 0xc1 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x201476 0xc1 rfl 0xb823ee09) t.dest.pc b201476 rfl rfl
  have u : Changed r (k+1) root 0x20147c 0
      ((BitVec.ofInt 32 ((lo (stage r (k+1)) 1).toInt * (0xb823ee09#32).toInt)).setWidth 64) :=
    Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl
  refine ⟨u.dest,t.still.trans u.still,?_,fun j n0 n1 => (u.other j n0).trans (t.other j n1)⟩
  rw [u.val,lo,t.val,cx]
  exact (by decide : ∀ s : Fin 16, (BitVec.ofInt 32
    ((((Roles.procAddr s - 0x20d210) >>> 4).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64 =
      num s.val) src

theorem ownerBranch (o : Ordinary r) (h : Reached r k root 0x20147c)
    (ax : reg (stage r k) 0 = num src.val) (live : LiveTables (M r k)) :
    Reached r (k+2) root (if ownerWord (M r k) = slotWord src then 0x201484 else 0x20148c) ∧
    Still r k (k+2) ∧ (∀ j, reg (stage r (k+2)) j = reg (stage r k) j) := by
  obtain ⟨u,f⟩ := cmpGlobal (a := 0x20d1f8) o h 0xbd76 b20147c
    rfl (live.backed (by decide) (by decide))
  have eq : cc (stage r (k+1)) 4 = decide (ownerWord (M r k) = slotWord src) := by
    unfold ownerWord slotWord
    rw [cc,f,condHolds_4,cmpSpec_ZF,lo,ax,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have z : cc (stage r (k+1)) 5 = decide (ownerWord (M r k) ≠ slotWord src) := by
    rw [Sched.neBit,Sched.Z,eq]; exact decide_not.symm
  have br := cond8 o u.dest 5 8 _ z b201482 (by decide)
  have d := br.dest; simp only [decide_eq_true_eq,ne_eq,ite_not] at d
  exact ⟨d,u.still.trans br.still,fun j => (br.regs j).trans (u.regs j)⟩

theorem parentIndex (o : Ordinary r) (h : Reached r k root 0x201455)
    (ptr : reg (stage r k) 4 = sp) (bx : reg (stage r k) 3 = Roles.procAddr src)
    (sel : reg (stage r k) 14 = num dst.val) (live : LiveTables (M r k)) :
    Reached r (k+10) root (if ownerWord (M r k) = slotWord src then 0x201484 else 0x20148c) ∧
    Still r k (k+10) ∧ ForkRegs r (k+10) sp (childOffset dst) (reg (stage r k) 13) dst src := by
  have t0 : Changed r k root 0x201458 0 ((lo (stage r k) 14).setWidth 64) :=
    mov32RRRexStep o h 0x44 0xf0 (by decide) rfl b201455
  have t1 : Changed r (k+1) root 0x20145f 12
      (BitVec.ofInt 64 ((reg (stage r (k+1)) 0).toInt * (912 : Word).toInt)) :=
    imul64Imm32Step o t0.dest 0x4c 0xe0 (by decide) rfl 912 b201458
  have off : reg (stage r (k+2)) 12 = childOffset dst := by
    rw [t1.val,t0.val,lo,sel]
    exact (by decide : ∀ a : Fin 16, BitVec.ofInt 64 ((((num a.val).setWidth 32).setWidth 64).toInt *
      (912 : Word).toInt) = childOffset a) dst
  have t2 : Changed r (k+2) root 0x201467 15 (reg (stage r (k+2)) 12 + 0x20d210) :=
    lea64Step o t1.dest 0x4d (by decide) 7 (.sib 12 none 0 (.d32 0x20d210)) (by decide) rfl rfl b20145f
  have g3 : ForkRegs r (k+3) sp (childOffset dst) (reg (stage r k) 13) dst src := by
    constructor
    · rw [t2.other 4 (by decide),t1.other 4 (by decide),t0.other 4 (by decide),ptr]
    · rw [t2.other 3 (by decide),t1.other 3 (by decide),t0.other 3 (by decide),bx]
    · rw [t2.other 12 (by decide),off]
    · rw [t2.other 13 (by decide),t1.other 13 (by decide),t0.other 13 (by decide)]
    · rw [t2.other 14 (by decide),t1.other 14 (by decide),t0.other 14 (by decide),sel]
    · rw [t2.val,off]
      exact (by decide : ∀ s, childOffset s + 0x20d210 = Roles.procAddr s) dst
  have t3 : Changed r (k+3) root 0x20146c 0 0x20d210 :=
    mov32Imm32Step o t2.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 b201467
  have t4 : Changed r (k+4) root 0x20146f 1 (reg (stage r (k+4)) 3) :=
    mov64RRStep o t3.dest 0x48 0xd9 (by decide) rfl b20146c
  have t5 := delta20146f o t4.dest
  obtain ⟨d,st1,ax,g⟩ := parentDivide (src := src) o t5.dest
    (by rw [t5.val,t4.val,t3.other 3 (by decide),g3.bx,t4.other 0 (by decide),t3.val])
  have st := (t0.still.trans (t1.still.trans t2.still)).trans
    ((t3.still.trans (t4.still.trans t5.still)).trans st1)
  obtain ⟨done,st2,gr⟩ := ownerBranch (src := src) o d ax
    (live.flow (P := fun _ => False) (.plain st))
  have owner : ownerWord (M r (k+8)) = ownerWord (M r k) := stillMemLoadEq st 0x20d1f8 32 (by decide)
  rw [owner] at done
  have g6 := ((g3.change t3 (by decide)).change t4 (by decide)).change t5 (by decide)
  refine ⟨done,st.trans st2,g6.move ?_⟩
  intro j hj
  exact (gr j).trans (g j (by rintro rfl; exact (by decide : ¬callee 0) hj)
    (by rintro rfl; exact (by decide : ¬callee 1) hj))

end Channel
end JobChannel.HTTPS.Agent.Low
