import Harness.Proofs.ForkRecordOps

set_option autoImplicit false
set_option maxHeartbeats 7200000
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

def VmMask (sp : Word) (dst : Fin 16) (x : Word) := StackPart sp x ∨ ProcRange dst 724 760 x ∨ ProcRange dst 768 776 x

structure ChildVm (m m' : Ram) (dst src : Fin 16) : Prop where
  cr3 : memLoad m' (fieldAt dst 728) 64 = cr3Word m dst
  fsBase : memLoad m' (fieldAt dst 736) 64 = memLoad m (fieldAt src 736) 64
  brkStart : memLoad m' (fieldAt dst 744) 64 = memLoad m (fieldAt src 744) 64
  brkCur : memLoad m' (fieldAt dst 752) 64 = memLoad m (fieldAt src 752) 64
  deadline : memLoad m' (fieldAt dst 768) 64 = 0
  cwd : memLoad m' (fieldAt dst 724) 32 = memLoad m (fieldAt src 724) 32

theorem ChildVm.after (h : ChildVm m (M r k) dst src) (fl : Flow r k l P)
    (sep : ∀ z, VmMask sp dst z → ¬ P z) : ChildVm m (M r l) dst src := by
  constructor
  · have := fieldNat (i := 728) dst (by decide); exact (keepLoad fl (fieldAt dst 728) 64 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.cr3
  · have := fieldNat (i := 736) dst (by decide); exact (keepLoad fl (fieldAt dst 736) 64 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.fsBase
  · have := fieldNat (i := 744) dst (by decide); exact (keepLoad fl (fieldAt dst 744) 64 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.brkStart
  · have := fieldNat (i := 752) dst (by decide); exact (keepLoad fl (fieldAt dst 752) 64 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.brkCur
  · have := fieldNat (i := 768) dst (by decide); exact (keepLoad fl (fieldAt dst 768) 64 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.deadline
  · have := fieldNat (i := 724) dst (by decide); exact (keepLoad fl (fieldAt dst 724) 32 (by omega) (by
      intro z hz; apply sep; unfold VmMask; simp only [ProcRange,RangeMask,StackPart] at *; omega)).trans h.cwd

theorem ChildVm.before (h : ChildVm (M r l) m' dst src) (fl : Flow r k l P)
    (sep : ∀ z, (0x20d000 ≤ z.toNat ∧ z.toNat < 0x20d1f0) ∨ ProcRange src 688 760 z → ¬ P z) :
    ChildVm (M r k) m' dst src := by
  have eq (a : Word) (n : Nat) (hi : a.toNat+n/8 ≤ 0x1600000)
      (hit : ∀ z, RangeMask a (n/8) z → (0x20d000 ≤ z.toNat ∧ z.toNat < 0x20d1f0) ∨ ProcRange src 688 760 z) :=
    keepLoad fl a n hi (fun z hz => sep z (hit z hz))
  have low : 0x20d000 ≤ (cr3Addr dst).toNat := (cr3Addr_bounds dst).1
  have high : (cr3Addr dst).toNat+8 ≤ 0x20d1f0 := (by decide : ∀ s, (cr3Addr s).toNat+8 ≤ 0x20d1f0) dst
  constructor
  · exact h.cr3.trans (eq (cr3Addr dst) 64 (by omega) (by intro z hz; left; unfold RangeMask at hz; omega))
  · have := fieldNat (i := 736) src (by decide)
    exact h.fsBase.trans (eq (fieldAt src 736) 64 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · have := fieldNat (i := 744) src (by decide)
    exact h.brkStart.trans (eq (fieldAt src 744) 64 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · have := fieldNat (i := 752) src (by decide)
    exact h.brkCur.trans (eq (fieldAt src 752) 64 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · exact h.deadline
  · have := fieldNat (i := 724) src (by decide)
    exact h.cwd.trans (eq (fieldAt src 724) 32 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))

theorem forkChildVm (o : Ordinary r) (h : Reached r k root 0x201548)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k)) (ne : dst ≠ src) (room : Space (M r k) sp 2) :
    Reached r (k+18) root 0x20159f ∧ ForkRegs r (k+18) sp (childOffset dst) y dst src ∧
    Flow r k (k+18) (VmMask sp dst) ∧ ChildVm (M r k) (M r (k+18)) dst src ∧
    reg (stage r (k+18)) 0 = (cwdWord (M r k) src).setWidth 64 := by
  have diff : dst.val ≠ src.val := fun e => ne (Fin.ext e)
  have hd724 := fieldNat (i := 724) dst (by decide)
  have hd728 := fieldNat (i := 728) dst (by decide)
  have hd736 := fieldNat (i := 736) dst (by decide)
  have hd744 := fieldNat (i := 744) dst (by decide)
  have hd752 := fieldNat (i := 752) dst (by decide)
  have hd768 := fieldNat (i := 768) dst (by decide)
  have hs724 := fieldNat (i := 724) src (by decide)
  have hs736 := fieldNat (i := 736) src (by decide)
  have hs744 := fieldNat (i := 744) src (by decide)
  have hs752 := fieldNat (i := 752) src (by decide)
  obtain ⟨d8,g8,f0,ax⟩ := readCr3 o h g room live
  have t8 := writeChild64 o d8 (.sib 12 none 0 (.d32 0x20d4e8)) (by decide) rfl rfl b201550
    (a := fieldAt dst 728) (by change reg (stage r (k+8)) 12 + 0x20d4e8 = _; rw [g8.r12]; exact childAddr dst 728)
    (fieldWr (live.flow f0) dst 728 8 (by decide)) (by omega)
  have g9 := g8.write t8
  have f8 := t8.flow
  have val8 : memLoad (M r (k+9)) (fieldAt dst 728) 64 = cr3Word (M r k) dst := by
    exact t8.val.trans ax
  have before9 := (f0.join f8)
  have t9 : Changed r (k+9) root 0x20155f 0 (memLoad (M r (k+9)) (fieldAt src 736) 64) :=
    load64Step o t8.dest 0x48 (by decide) 0 (.base 3 (.d32 736)) (by decide) rfl rfl b201558
      (a := fieldAt src 736) (by change reg (stage r (k+9)) 3 + (736#32).signExtend 64 = _; rw [g9.bx]; rfl)
      ((live.flow before9).backed (by omega) (by omega))
  have src9 := keepLoad before9 (fieldAt src 736) 64 (by omega) (by
    intro z hz hit; simp [RangeMask,StackPart] at hz hit; omega)
  have g10 := g9.change t9 (by decide)
  have f9 : Flow r (k+9) (k+10) (fun _ => False) := .plain t9.still
  have t10 := writeChild64 o t9.dest (.sib 12 none 0 (.d32 0x20d4f0)) (by decide) rfl rfl b20155f
    (a := fieldAt dst 736) (by change reg (stage r (k+10)) 12 + 0x20d4f0 = _; rw [g10.r12]; exact childAddr dst 736)
    (fieldWr (live.flow ((f0.join f8).join f9)) dst 736 8 (by decide)) (by omega)
  have g11 := g10.write t10
  have f10 := t10.flow
  have val10 : memLoad (M r (k+11)) (fieldAt dst 736) 64 = memLoad (M r k) (fieldAt src 736) 64 := by
    rw [t10.val,t9.val,src9]
  have before11 := (((f0.join f8).join f9).join f10)
  have t11 : Changed r (k+11) root 0x20156e 0 (memLoad (M r (k+11)) (fieldAt src 744) 64) :=
    load64Step o t10.dest 0x48 (by decide) 0 (.base 3 (.d32 744)) (by decide) rfl rfl b201567
      (a := fieldAt src 744) (by change reg (stage r (k+11)) 3 + (744#32).signExtend 64 = _; rw [g11.bx]; rfl)
      ((live.flow before11).backed (by omega) (by omega))
  have src11 := keepLoad before11 (fieldAt src 744) 64 (by omega) (by
    intro z hz hit; simp [RangeMask,StackPart] at hz hit; omega)
  have g12 := g11.change t11 (by decide)
  have f11 : Flow r (k+11) (k+12) (fun _ => False) := .plain t11.still
  have t12 := writeChild64 o t11.dest (.sib 12 none 0 (.d32 0x20d4f8)) (by decide) rfl rfl b20156e
    (a := fieldAt dst 744) (by change reg (stage r (k+12)) 12 + 0x20d4f8 = _; rw [g12.r12]; exact childAddr dst 744)
    (fieldWr (live.flow ((((f0.join f8).join f9).join f10).join f11)) dst 744 8 (by decide)) (by omega)
  have g13 := g12.write t12
  have f12 := t12.flow
  have val12 : memLoad (M r (k+13)) (fieldAt dst 744) 64 = memLoad (M r k) (fieldAt src 744) 64 := by
    rw [t12.val,t11.val,src11]
  have before13 := (((((f0.join f8).join f9).join f10).join f11).join f12)
  have t13 : Changed r (k+13) root 0x20157d 0 (memLoad (M r (k+13)) (fieldAt src 752) 64) :=
    load64Step o t12.dest 0x48 (by decide) 0 (.base 3 (.d32 752)) (by decide) rfl rfl b201576
      (a := fieldAt src 752) (by change reg (stage r (k+13)) 3 + (752#32).signExtend 64 = _; rw [g13.bx]; rfl)
      ((live.flow before13).backed (by omega) (by omega))
  have src13 := keepLoad before13 (fieldAt src 752) 64 (by omega) (by
    intro z hz hit; simp [RangeMask,StackPart] at hz hit; omega)
  have g14 := g13.change t13 (by decide)
  have f13 : Flow r (k+13) (k+14) (fun _ => False) := .plain t13.still
  have t14 := writeChild64 o t13.dest (.sib 12 none 0 (.d32 0x20d500)) (by decide) rfl rfl b20157d
    (a := fieldAt dst 752) (by change reg (stage r (k+14)) 12 + 0x20d500 = _; rw [g14.r12]; exact childAddr dst 752)
    (fieldWr (live.flow ((((((f0.join f8).join f9).join f10).join f11).join f12).join f13)) dst 752 8 (by decide)) (by omega)
  have g15 := g14.write t14
  have f14 := t14.flow
  have val14 : memLoad (M r (k+15)) (fieldAt dst 752) 64 = memLoad (M r k) (fieldAt src 752) 64 := by
    rw [t14.val,t13.val,src13]
  have t15 := clearQword o t14.dest (.sib 12 none 0 (.d32 0x20d510)) (by decide) rfl rfl b201585
    (a := fieldAt dst 768) (by change reg (stage r (k+15)) 12 + 0x20d510 = _; rw [g15.r12]; exact childAddr dst 768)
    (fieldWr (live.flow (((((((f0.join f8).join f9).join f10).join f11).join f12).join f13).join f14)) dst 768 8 (by decide)) (by omega)
  have g16 := g15.write t15
  have f15 := t15.flow
  have val15 : memLoad (M r (k+16)) (fieldAt dst 768) 64 = 0 := by
    exact t15.val
  have before16 := ((((((((f0.join f8).join f9).join f10).join f11).join f12).join f13).join f14).join f15)
  have t16 := readParent32 o t15.dest (live.flow before16) g16.bx 724 (by decide) b201591 (by decide) rfl
  have src16 := keepLoad before16 (fieldAt src 724) 32 (by omega) (by
    intro z hz hit; simp [RangeMask,StackPart] at hz hit; omega)
  have g17 := g16.change t16 (by decide)
  have f16 : Flow r (k+16) (k+17) (fun _ => False) := .plain t16.still
  have t17 := writeEax o t16.dest (.sib 12 none 0 (.d32 0x20d4e4)) (by decide) rfl rfl b201597
    (a := fieldAt dst 724) (by change reg (stage r (k+17)) 12 + 0x20d4e4 = _; rw [g17.r12]; exact childAddr dst 724)
    (fieldWr (live.flow (((((((((f0.join f8).join f9).join f10).join f11).join f12).join f13).join f14).join f15).join f16)) dst 724 4 (by decide)) (by omega)
  have g18 := g17.write t17
  have f17 := t17.flow
  have val17 : memLoad (M r (k+18)) (fieldAt dst 724) 32 = memLoad (M r k) (fieldAt src 724) 32 := by
    rw [t17.val,lo,t16.val,lo_of_setWidth64,src16]
  refine ⟨t17.dest,g18,((((((((((f0.join f8).join f9).join f10).join f11).join f12).join f13).join f14).join f15).join f16).join f17).allow ?_,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz; simp [VmMask,RangeMask,StackPart,ProcRange] at hz ⊢; omega
  · exact (keepLoad ((((((((f9.join f10).join f11).join f12).join f13).join f14).join f15).join f16).join f17) (fieldAt dst 728) 64 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val8
  · exact (keepLoad ((((((f11.join f12).join f13).join f14).join f15).join f16).join f17) (fieldAt dst 736) 64 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val10
  · exact (keepLoad ((((f13.join f14).join f15).join f16).join f17) (fieldAt dst 744) 64 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val12
  · exact (keepLoad ((f15.join f16).join f17) (fieldAt dst 752) 64 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val14
  · exact (keepLoad (f16.join f17) (fieldAt dst 768) 64 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val15
  · exact val17
  · rw [t17.regs,t16.val,src16]; rfl

end Channel
end JobChannel.HTTPS.Agent.Low
