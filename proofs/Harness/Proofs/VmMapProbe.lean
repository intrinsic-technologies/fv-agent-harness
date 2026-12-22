import Harness.Proofs.VmMapOps
import Harness.Proofs.VmZero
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
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

structure MapData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (i : Nat) : Prop where
  lt : i < 16384
  base : IsRoot root
  paths : kernelPaths s (M r k)
  row : Transfer.Row s (M r k)
  rd : Backed (M r k) (pteAt s i) 8
  direct : Direct.Mapped r k root
  page : PhysPage (M r k) (physAt s i)

theorem MapData.low {A : Nat → Prop} (d : MapData r k root slot i) (tr : Trail r k l A)
    (bound : ∀ y, A y → 0x1200000 ≤ y ∧ y < 0x1600000) :
    MapData r l root slot i ∧ (absent (M r l) slot i ↔ absent (M r k) slot i) := by
  have low : ∀ y, A y → y < 0x1600000 := fun y hit => (bound _ hit).2
  have pte := pteNat slot d.lt
  obtain ⟨rd,miss⟩ := movePte tr d.lt d.rd (by
    intro y hy hit
    have := low y hit
    unfold area at hy
    omega)
  refine ⟨⟨d.lt,d.base,kernelPathsOfTrail d.paths tr low,?_,rd,mappedLow d.direct tr low,
    d.page.move (tr.high low)⟩,miss⟩
  exact d.row.preserve (fun x hx => tr.byte x (.inl (by omega)) (fun hit => by have := bound _ hit; omega))

structure MapRegs (r : KernelRun) (k : Nat) (s : Fin 16) (i : Nat) (sp saved : Word) : Prop where
  ax : R r k 0 = idx s
  bx : R r k 3 = Transfer.ptBase s
  si : R r k 6 = vaAt i + 0xffffffff00000000
  di : R r k 7 = proc s
  ptr : R r k 4 = sp
  r13 : R r k 13 = saved

theorem mapProbe (o : Ordinary r) (h : Here r k root 0x20540f)
    (di : R r k 7 = proc slot) (si : R r k 6 = vaAt i) (data : MapData r k root slot i) :
    Walk r k (k+19) root (if absent (M r k) slot i then 0x205468 else 0x205494) noWrite ∧
    MapRegs r (k+19) slot i (R r k 4) (R r k 13) := by
  obtain ⟨a,idx0,regs⟩ := slotNumber o h di bytes20540f bytes205414 bytes205417 bytes20541a bytes20541e
  have b : Put r (k+5) root 0x20542e 1 0xffffffff00000000 := put a.atEnd.bank
    (Dispatch.mov64Imm64Step o a.atEnd.dest 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide)
      0xffffffff00000000 bytes205424)
  have c := op20542e o b.atEnd
  have tr₁ := (a.trail.trans b.trail).trans c.trail
  have table := data.row.preserve (mem' := M r (k+7)) (fun x hx => tr₁.below x (by omega))
  have d : Put r (k+7) root 0x205439 1 (c6iMetalLayout.slotPml4 slot) := by
    rw [←table.slotPml4]
    exact put c.atEnd.bank (Dispatch.load64Step o c.atEnd.dest 0x48 (by decide) 1
      (.abs (some 0) 3 0x20d120) (by decide) rfl rfl bytes205431 (by
        change (R r (k+7) 0 <<< 3) + 0x20d120 = _
        rw [c.other 0 (by decide),b.other 0 (by decide),idx0]; rfl) table.pml4Read)
  have e : Put r (k+8) root 0x205440 2 (R r (k+8) 1 + 0x3000) := put d.atEnd.bank
    (Channel.lea64Step o d.atEnd.dest 0x48 (by decide) 2 (.base 1 (.d32 0x3000)) (by decide)
      rfl rfl bytes205439)
  have f : Put r (k+9) root 0x205443 8 (R r (k+9) 2) := put e.atEnd.bank
    (Channel.mov64RRStep o e.atEnd.dest 0x49 0xd0 (by decide) rfl bytes205440)
  have g : Put r (k+10) root 0x205447 8 (R r (k+10) 8 >>> 32) := put f.atEnd.bank
    (Trap.shr64Imm8Step o f.atEnd.dest 0x49 0xe8 32 (by decide) rfl rfl bytes205443).1
  have m : Put r (k+11) root 0x205451 3 0xffff800000003000 := put g.atEnd.bank
    (Dispatch.mov64Imm64Step o g.atEnd.dest 0x48 0xbb (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000003000 bytes205447)
  have n := op205451 o m.atEnd
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o n.atEnd.dest 0x4d 0xc0 (by decide) rfl rfl bytes205454
  have t : Keep r (k+13) root 0x205457 := keep n.atEnd.bank test
  have z : cc (stage r (k+14)) 4 = true := by
    change cc _ 4 = decide (R r (k+13) 8 = 0) at hz
    rw [hz,n.other 8 (by decide),m.other 8 (by decide),g.val,f.val,e.val,d.val,
      show (c6iMetalLayout.slotPml4 slot + 0x3000) >>> 32 = 0 from Transfer.ptLow slot]
    rfl
  have u := op205457 o t.atEnd
  have v : Put r (k+15) root 0x20545e 1 (R r (k+15) 6) := put u.atEnd.bank
    (Channel.mov64RRStep o u.atEnd.dest 0x48 0xf1 (by decide) rfl bytes20545b)
  have x : Put r (k+16) root 0x205462 1 (R r (k+16) 1 >>> 9) := put v.atEnd.bank
    (Trap.shr64Imm8Step o v.atEnd.dest 0x48 0xe9 9 (by decide) rfl rfl bytes20545e).1
  have r6 : R r (k+15) 6 = vaAt i + 0xffffffff00000000 := by
    rw [u.other 6 (by decide),t.regs,n.other 6 (by decide),m.other 6 (by decide),g.other 6 (by decide),
      f.other 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),c.val,b.val,b.other 6 (by decide),
      regs 6 (by decide) (by decide),si]
  have r3 : R r (k+17) 3 = Transfer.ptBase slot := by
    rw [x.other 3 (by decide),v.other 3 (by decide),u.val,z,ite_eq_left rfl,t.regs,n.other 2 (by decide),
      m.other 2 (by decide),g.other 2 (by decide),f.other 2 (by decide),e.val,d.val]; rfl
  have addr : R r (k+17) 3 + (R r (k+17) 1 <<< 0) + 0 = pteAt slot i := by
    rw [r3,x.val,v.val,r6,(vaOffset i data.lt).2.1]
    simp [pteAt]
  have tr₂ := ((((((((d.trail.trans e.trail).trans f.trail).trans g.trail).trans m.trail).trans n.trail).trans
    t.trail).trans u.trail).trans v.trail).trans x.trail
  have tr := tr₁.trans tr₂
  obtain ⟨rd,same⟩ := movePte tr data.lt data.rd (fun _ _ z => z)
  have oneByte : Backed (M r (k+17)) (pteAt slot i) 1 :=
    ⟨rd.lo,by have := rd.hi; omega,fun j hj => rd.live j (by omega)⟩
  obtain ⟨check,flag⟩ := Channel.testMem8Imm8Step o x.atEnd.dest
    (.sib 3 (some 1) 0 .none) (by decide) rfl rfl 1 bytes205462 addr oneByte
  have y : Keep r (k+17) root 0x205466 := keep x.atEnd.bank check
  have fl : cc (stage r (k+18)) 5 = !(decide (absent (M r k) slot i)) := by
    change Z r (k+18) = decide (absent (M r (k+17)) slot i) at flag
    rw [neBit,flag]
    exact congrArg Bool.not (by rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; exact same)
  have w : Keep r (k+18) root (if absent (M r k) slot i then 0x205468 else 0x205494) := by
    have br := keep y.atEnd.bank (cond8 o y.atEnd.dest 5 0x2c _ fl bytes205466 (by decide))
    by_cases miss : absent (M r k) slot i
    · rw [ite_eq_left miss]; rw [decide_eq_true miss] at br; exact br
    · rw [ite_eq_right miss]; rw [decide_eq_false miss] at br; exact br
  have keepReg (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j3 : j ≠ 3)
      (j6 : j ≠ 6) (j8 : j ≠ 8) : R r (k+19) j = R r (k+5) j := by
    rw [w.regs,y.regs,x.other j j1,v.other j j1,u.other j j3,t.regs,n.other j j3,m.other j j3,
      g.other j j8,f.other j j8,e.other j j2,d.other j j1,c.other j j6,b.other j j1]
  refine ⟨⟨w.atEnd,(tr.trans y.trail).trans w.trail⟩,?_,?_,?_,?_,?_,?_⟩
  · exact (keepReg 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans idx0
  · rw [w.regs,y.regs,r3]
  · rw [w.regs,y.regs,x.other 6 (by decide),v.other 6 (by decide),r6]
  · rw [keepReg 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 7 (by decide) (by decide),di]
  · rw [keepReg 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 4 (by decide) (by decide)]
  · rw [keepReg 13 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs 13 (by decide) (by decide)]

end VmClock
end JobChannel.HTTPS.Agent.Low
