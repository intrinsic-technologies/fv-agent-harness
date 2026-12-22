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

def IdMask (dst : Fin 16) (x : Word) := RangeMask 0x20d1f4 4 x ∨ ProcRange dst 692 724 x

structure ChildIds (m m' : Ram) (dst src : Fin 16) : Prop where
  next : memLoad m' 0x20d1f4 32 = nextPid m + 1
  pid : memLoad m' (fieldAt dst 692) 32 = nextPid m
  ppid : memLoad m' (fieldAt dst 696) 32 = memLoad m (fieldAt src 692) 32
  uid : memLoad m' (fieldAt dst 700) 32 = memLoad m (fieldAt src 700) 32
  net : memLoad m' (fieldAt dst 704) 32 = 0
  fs : memLoad m' (fieldAt dst 708) 32 = memLoad m (fieldAt src 708) 32
  fork : memLoad m' (fieldAt dst 712) 32 = memLoad m (fieldAt src 712) 32
  resumeExit : memLoad m' (fieldAt dst 716) 64 = 0

theorem ChildIds.after (h : ChildIds m (M r k) dst src) (fl : Flow r k l P)
    (sep : ∀ z, IdMask dst z → ¬ P z) : ChildIds m (M r l) dst src := by
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := by decide
  constructor
  · exact (keepLoad fl 0x20d1f4 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.next
  · have := fieldNat (i := 692) dst (by decide); exact (keepLoad fl (fieldAt dst 692) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.pid
  · have := fieldNat (i := 696) dst (by decide); exact (keepLoad fl (fieldAt dst 696) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.ppid
  · have := fieldNat (i := 700) dst (by decide); exact (keepLoad fl (fieldAt dst 700) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.uid
  · have := fieldNat (i := 704) dst (by decide); exact (keepLoad fl (fieldAt dst 704) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.net
  · have := fieldNat (i := 708) dst (by decide); exact (keepLoad fl (fieldAt dst 708) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.fs
  · have := fieldNat (i := 712) dst (by decide); exact (keepLoad fl (fieldAt dst 712) 32 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.fork
  · have := fieldNat (i := 716) dst (by decide); exact (keepLoad fl (fieldAt dst 716) 64 (by omega) (by
      intro z hz; apply sep; unfold IdMask; simp only [ProcRange,RangeMask] at *; omega)).trans h.resumeExit

theorem ChildIds.before (h : ChildIds (M r l) m' dst src) (fl : Flow r k l P)
    (sep : ∀ z, (0x20d000 ≤ z.toNat ∧ z.toNat < 0x20d210) ∨ ProcRange src 688 760 z → ¬ P z) :
    ChildIds (M r k) m' dst src := by
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := by decide
  have eq (a : Word) (n : Nat) (hi : a.toNat+n/8 ≤ 0x1600000)
      (hit : ∀ z, RangeMask a (n/8) z → (0x20d000 ≤ z.toNat ∧ z.toNat < 0x20d210) ∨ ProcRange src 688 760 z) :=
    keepLoad fl a n hi (fun z hz => sep z (hit z hz))
  have pid : nextPid (M r l) = nextPid (M r k) := eq 0x20d1f4 32 (by decide) (by
    intro z hz; left; unfold RangeMask at hz; omega)
  constructor
  · exact h.next.trans (congrArg (· + 1) pid)
  · exact h.pid.trans pid
  · have := fieldNat (i := 692) src (by decide)
    exact h.ppid.trans (eq (fieldAt src 692) 32 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · have := fieldNat (i := 700) src (by decide)
    exact h.uid.trans (eq (fieldAt src 700) 32 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · exact h.net
  · have := fieldNat (i := 708) src (by decide)
    exact h.fs.trans (eq (fieldAt src 708) 32 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · have := fieldNat (i := 712) src (by decide)
    exact h.fork.trans (eq (fieldAt src 712) 32 (by omega) (by intro z hz; right; unfold ProcRange; unfold RangeMask at hz; omega))
  · exact h.resumeExit

theorem forkChildIds (o : Ordinary r) (h : Reached r k root 0x2014e1)
    (g : ForkRegs r k sp (childOffset dst) y dst src) (live : LiveTables (M r k)) (ne : dst ≠ src) :
    Reached r (k+14) root 0x201548 ∧ ForkRegs r (k+14) sp (childOffset dst) y dst src ∧
    Flow r k (k+14) (IdMask dst) ∧ ChildIds (M r k) (M r (k+14)) dst src := by
  have diff : dst.val ≠ src.val := fun e => ne (Fin.ext e)
  have hd692 := fieldNat (i := 692) dst (by decide)
  have hd696 := fieldNat (i := 696) dst (by decide)
  have hd700 := fieldNat (i := 700) dst (by decide)
  have hd704 := fieldNat (i := 704) dst (by decide)
  have hd708 := fieldNat (i := 708) dst (by decide)
  have hd712 := fieldNat (i := 712) dst (by decide)
  have hd716 := fieldNat (i := 716) dst (by decide)
  have hs692 := fieldNat (i := 692) src (by decide)
  have hs700 := fieldNat (i := 700) src (by decide)
  have hs708 := fieldNat (i := 708) src (by decide)
  have hs712 := fieldNat (i := 712) src (by decide)
  have t0 : Changed r k root 0x2014e7 0 (num (ramReadU32 (M r k) 0x20d1f4).toNat) :=
    load32LowStep o h 0 (.rip 0xbd0d) (by decide) rfl rfl b2014e1 rfl (live.backed (by decide) (by decide))
  have ax : reg (stage r (k+1)) 0 = (nextPid (M r k)).setWidth 64 :=
    t0.val.trans (num_word_eq_memLoad32 _ _)
  have t1 : Changed r (k+1) root 0x2014ea 1 (((reg (stage r (k+1)) 0 + 1).setWidth 32).setWidth 64) :=
    lea32Step o t0.dest 1 (.base 0 (.d8 1)) (by decide) rfl rfl b2014e7
  have g2 := (g.change t0 (by decide)).change t1 (by decide)
  have hp : (0x20d1f4 : Word).toNat = 0x20d1f4 := by decide
  have f0 : Flow r k (k+2) (fun _ => False) := .plain (t0.still.trans t1.still)
  obtain ⟨d2,r2,_,fl2,mem2⟩ := store32LowStep (P := RangeMask 0x20d1f4 4) o t1.dest 1
    (.rip 0xbd04) (by decide) rfl rfl b2014ea (a := 0x20d1f4) rfl
    ((live.flow f0).writable (by decide) (by decide)) (by decide)
    (by intro j hj; unfold RangeMask; rw [small_add (by omega)]; omega)
  have t2 : Wrote r (k+2) root 0x2014f0 0x20d1f4 (lo (stage r (k+2)) 1) :=
    wrote (by decide) (by decide) (by decide) ⟨d2,r2,fl2,mem2⟩
  have g3 := g2.write t2
  have val2 : memLoad (M r (k+3)) 0x20d1f4 32 = nextPid (M r k)+1 := by
    rw [t2.val,lo,t1.val,ax,pidInc]
  have f2 := t2.flow
  have t3 := writeEax o t2.dest (.sib 12 none 0 (.d32 0x20d4c4)) (by decide) rfl rfl b2014f0
    (a := fieldAt dst 692) (by change reg (stage r (k+3)) 12 + 0x20d4c4 = _; rw [g3.r12]; exact childAddr dst 692)
    (fieldWr (live.flow (f0.join f2)) dst 692 4 (by decide)) (by omega)
  have g4 := g3.write t3
  have f3 := t3.flow
  have val3 : memLoad (M r (k+4)) (fieldAt dst 692) 32 = nextPid (M r k) := by
    rw [t3.val,lo,t2.regs,t1.other 0 (by decide),ax,lo_of_setWidth64]
  have before4 := ((f0.join f2).join f3)
  have t4 := readParent32 o t3.dest (live.flow before4) g4.bx 692 (by decide) b2014f8 (by decide) rfl
  have src4 := keepLoad before4 (fieldAt src 692) 32 (by omega) (by
    intro z hz hit; simp [RangeMask] at hz hit; omega)
  have g5 := g4.change t4 (by decide)
  have f4 : Flow r (k+4) (k+5) (fun _ => False) := .plain t4.still
  have t5 := writeEax o t4.dest (.sib 12 none 0 (.d32 0x20d4c8)) (by decide) rfl rfl b2014fe
    (a := fieldAt dst 696) (by change reg (stage r (k+5)) 12 + 0x20d4c8 = _; rw [g5.r12]; exact childAddr dst 696)
    (fieldWr (live.flow (((f0.join f2).join f3).join f4)) dst 696 4 (by decide)) (by omega)
  have g6 := g5.write t5
  have f5 := t5.flow
  have val5 : memLoad (M r (k+6)) (fieldAt dst 696) 32 = memLoad (M r k) (fieldAt src 692) 32 := by
    rw [t5.val,lo,t4.val,lo_of_setWidth64,src4]
  have before6 := ((((f0.join f2).join f3).join f4).join f5)
  have t6 := readParent32 o t5.dest (live.flow before6) g6.bx 700 (by decide) b201506 (by decide) rfl
  have src6 := keepLoad before6 (fieldAt src 700) 32 (by omega) (by
    intro z hz hit; simp [RangeMask] at hz hit; omega)
  have g7 := g6.change t6 (by decide)
  have f6 : Flow r (k+6) (k+7) (fun _ => False) := .plain t6.still
  have t7 := writeEax o t6.dest (.sib 12 none 0 (.d32 0x20d4cc)) (by decide) rfl rfl b20150c
    (a := fieldAt dst 700) (by change reg (stage r (k+7)) 12 + 0x20d4cc = _; rw [g7.r12]; exact childAddr dst 700)
    (fieldWr (live.flow (((((f0.join f2).join f3).join f4).join f5).join f6)) dst 700 4 (by decide)) (by omega)
  have g8 := g7.write t7
  have f7 := t7.flow
  have val7 : memLoad (M r (k+8)) (fieldAt dst 700) 32 = memLoad (M r k) (fieldAt src 700) 32 := by
    rw [t7.val,lo,t6.val,lo_of_setWidth64,src6]
  have t8 := clearDword o t7.dest (.sib 12 none 0 (.d32 0x20d4d0)) (by decide) rfl rfl b201514
    (a := fieldAt dst 704) (by change reg (stage r (k+8)) 12 + 0x20d4d0 = _; rw [g8.r12]; exact childAddr dst 704)
    (fieldWr (live.flow ((((((f0.join f2).join f3).join f4).join f5).join f6).join f7)) dst 704 4 (by decide)) (by omega)
  have g9 := g8.write t8
  have f8 := t8.flow
  have val8 : memLoad (M r (k+9)) (fieldAt dst 704) 32 = 0 := by
    exact t8.val
  have before9 := (((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8)
  have t9 := readParent32 o t8.dest (live.flow before9) g9.bx 708 (by decide) b201520 (by decide) rfl
  have src9 := keepLoad before9 (fieldAt src 708) 32 (by omega) (by
    intro z hz hit; simp [RangeMask] at hz hit; omega)
  have g10 := g9.change t9 (by decide)
  have f9 : Flow r (k+9) (k+10) (fun _ => False) := .plain t9.still
  have t10 := writeEax o t9.dest (.sib 12 none 0 (.d32 0x20d4d4)) (by decide) rfl rfl b201526
    (a := fieldAt dst 708) (by change reg (stage r (k+10)) 12 + 0x20d4d4 = _; rw [g10.r12]; exact childAddr dst 708)
    (fieldWr (live.flow ((((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8).join f9)) dst 708 4 (by decide)) (by omega)
  have g11 := g10.write t10
  have f10 := t10.flow
  have val10 : memLoad (M r (k+11)) (fieldAt dst 708) 32 = memLoad (M r k) (fieldAt src 708) 32 := by
    rw [t10.val,lo,t9.val,lo_of_setWidth64,src9]
  have before11 := (((((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8).join f9).join f10)
  have t11 := readParent32 o t10.dest (live.flow before11) g11.bx 712 (by decide) b20152e (by decide) rfl
  have src11 := keepLoad before11 (fieldAt src 712) 32 (by omega) (by
    intro z hz hit; simp [RangeMask] at hz hit; omega)
  have g12 := g11.change t11 (by decide)
  have f11 : Flow r (k+11) (k+12) (fun _ => False) := .plain t11.still
  have t12 := writeEax o t11.dest (.sib 12 none 0 (.d32 0x20d4d8)) (by decide) rfl rfl b201534
    (a := fieldAt dst 712) (by change reg (stage r (k+12)) 12 + 0x20d4d8 = _; rw [g12.r12]; exact childAddr dst 712)
    (fieldWr (live.flow ((((((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8).join f9).join f10).join f11)) dst 712 4 (by decide)) (by omega)
  have g13 := g12.write t12
  have f12 := t12.flow
  have val12 : memLoad (M r (k+13)) (fieldAt dst 712) 32 = memLoad (M r k) (fieldAt src 712) 32 := by
    rw [t12.val,lo,t11.val,lo_of_setWidth64,src11]
  have t13 := clearQword o t12.dest (.sib 12 none 0 (.d32 0x20d4dc)) (by decide) rfl rfl b20153c
    (a := fieldAt dst 716) (by change reg (stage r (k+13)) 12 + 0x20d4dc = _; rw [g13.r12]; exact childAddr dst 716)
    (fieldWr (live.flow (((((((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8).join f9).join f10).join f11).join f12)) dst 716 8 (by decide)) (by omega)
  have g14 := g13.write t13
  have f13 := t13.flow
  have val13 : memLoad (M r (k+14)) (fieldAt dst 716) 64 = 0 := by
    exact t13.val
  refine ⟨t13.dest,g14,((((((((((((f0.join f2).join f3).join f4).join f5).join f6).join f7).join f8).join f9).join f10).join f11).join f12).join f13).allow ?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z hz; simp [IdMask,RangeMask,ProcRange] at hz ⊢; omega
  · exact (keepLoad ((((((((((f3.join f4).join f5).join f6).join f7).join f8).join f9).join f10).join f11).join f12).join f13) 0x20d1f4 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val2
  · exact (keepLoad (((((((((f4.join f5).join f6).join f7).join f8).join f9).join f10).join f11).join f12).join f13) (fieldAt dst 692) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val3
  · exact (keepLoad (((((((f6.join f7).join f8).join f9).join f10).join f11).join f12).join f13) (fieldAt dst 696) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val5
  · exact (keepLoad (((((f8.join f9).join f10).join f11).join f12).join f13) (fieldAt dst 700) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val7
  · exact (keepLoad ((((f9.join f10).join f11).join f12).join f13) (fieldAt dst 704) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val8
  · exact (keepLoad ((f11.join f12).join f13) (fieldAt dst 708) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val10
  · exact (keepLoad f13 (fieldAt dst 712) 32 (by omega) (by
      intro z hz hit; simp [RangeMask] at hz hit; omega)).trans val12
  · exact val13

end Channel
end JobChannel.HTTPS.Agent.Low
