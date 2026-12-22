import Harness.Proofs.ImageLoop
import Harness.Proofs.HugeOps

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

def imageHugeTable (s : Fin 16) := c6iMetalLayout.slotPml4 s + 0x23000
def imageHugeBase (s : Fin 16) := c6iMetalLayout.slotBase s + 0x4000000

theorem imageHugeCell (s : Fin 16) (lt : i < 16384) :
    imageHugeTable s + (num i <<< 3) = ptCell s (16384+i) := by
  rw [scaledEight lt]
  change c6iMetalLayout.slotPml4 s + num 0x23000 + num (8*i) =
    c6iMetalLayout.slotPml4 s + num 0x3000 + num (8*(16384+i))
  rw [BitVec.add_assoc,BitVec.add_assoc,num_add,num_add]
  exact congrArg (fun j => c6iMetalLayout.slotPml4 s + num j) (by omega)

theorem imageHugeAddr (s : Fin 16) (lt : i < 16384) :
    imageHugeTable s + (num i <<< 3) = Direct.virtualAt (ptCell s (16384+i)) := by
  have := hugeCellNat s lt
  have := ptNat s
  rw [imageHugeCell s lt,Direct.virtualAt,ite_eq_left (by omega)]

theorem imageHugeOffset (s : Fin 16) (lt : i < 16384) :
    (num i <<< 21) + imageHugeBase s = hugeFrame s i := by
  have offset : num i <<< 21 = num (0x200000*i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,num_small (by omega),Transfer.wordNat (by omega)]
    omega
  rw [offset,BitVec.add_comm]
  change c6iMetalLayout.slotBase s + num 0x4000000 + num (0x200000*i) = _
  rw [BitVec.add_assoc,num_add]
  rfl

theorem imageHugeSucc (s : Fin 16) (i : Nat) :
    hugeFrame s i + 0x200000 = hugeFrame s (i+1) := by
  change c6iMetalLayout.slotBase s + num (0x4000000+0x200000*i) + num 0x200000 = _
  rw [BitVec.add_assoc,num_add,show 0x4000000+0x200000*i+0x200000 = 0x4000000+0x200000*(i+1) by omega]
  rfl

structure ImageHugeRegs (r : KernelRun) (k : Nat) (sp bp : Word) (dst src : Fin 16) (i : Nat) : Prop where
  idx : reg (stage r k) 3 = num i
  ptr : reg (stage r k) 4 = sp
  frame : reg (stage r k) 5 = bp
  source : reg (stage r k) 0 = imageHugeTable src
  target : reg (stage r k) 1 = imageHugeTable dst
  limit : reg (stage r k) 14 = num (Hybrid.hugePages src)
  page : reg (stage r k) 13 = hugeFrame dst i

theorem ImageHugeRegs.move (g : ImageHugeRegs r k sp b dst src i)
    (eq : ∀ x, x ≠ 15 → reg (stage r l) x = reg (stage r k) x) :
    ImageHugeRegs r l sp b dst src i :=
  ⟨(eq 3 (by decide)).trans g.idx,(eq 4 (by decide)).trans g.ptr,(eq 5 (by decide)).trans g.frame,
   (eq 0 (by decide)).trans g.source,(eq 1 (by decide)).trans g.target,
   (eq 14 (by decide)).trans g.limit,(eq 13 (by decide)).trans g.page⟩

structure ImageHugeLocals (m : Ram) (sp b : Word) (dst src : Fin 16) : Prop where
  rsp : sp = b - 80
  lo : 96 ≤ b.toNat
  target : Contains m (b-48) (imageHugeTable dst)
  base : Contains m (b-56) (imageHugeBase dst)
  source : Contains m (b-64) (imageHugeTable src)
  limit : Contains m (b-72) (num (Hybrid.hugePages src))

theorem imageSpillNat (lo : 96 ≤ b.toNat) :
    (b-40).toNat = b.toNat-40 ∧ (b-48).toNat = b.toNat-48 ∧ (b-56).toNat = b.toNat-56 ∧
    (b-64).toNat = b.toNat-64 ∧ (b-72).toNat = b.toNat-72 ∧ (b-80).toNat = b.toNat-80 := by
  have pos (n : Nat) (le : n ≤ 96) : (b-num n).toNat = b.toNat-n := by
    rw [BitVec.toNat_sub,Transfer.wordNat (by omega)]
    have := b.isLt
    omega
  exact ⟨pos 40 (by decide),pos 48 (by decide),pos 56 (by decide),pos 64 (by decide),
    pos 72 (by decide),pos 80 (by decide)⟩

theorem ImageHugeLocals.move (g : ImageHugeLocals (M r k) sp b dst src)
    (bound : sp.toNat ≤ 0x1600000) (fl : Flow r k l (TableScratch sp dst)) :
    ImageHugeLocals (M r l) sp b dst src := by
  have save {a w : Word} (slot : Contains (M r k) a w) (ge : sp.toNat ≤ a.toNat) :
      Contains (M r l) a w := by
    apply flowContains fl slot
    intro j hj hit
    have := maskAway bound hit
    have := slot.hi
    have := small_add (a := a) (i := j) (by omega)
    omega
  have pos := imageSpillNat g.lo
  refine ⟨g.rsp,g.lo,save g.target ?_,save g.base ?_,save g.source ?_,save g.limit ?_⟩
  all_goals rw [g.rsp]; omega

theorem imageHugeNext (o : Ordinary r) (h : Reached r k root 0x20bcf0)
    (g : ImageHugeRegs r k sp b dst src i) (lt : i < 16384) :
    Reached r (k+4) root (if i+1 < 16384 then 0x20bd03 else 0x20bd7d) ∧
    Still r k (k+4) ∧ ImageHugeRegs r (k+4) sp b dst src (i+1) := by
  have t : Changed r k root 0x20bcf3 3 (reg (stage r k) 3 + 1) :=
    inc64Step o h 0x48 0xc3 (by decide) rfl rfl b20bcf0
  have u : Changed r (k+1) root 0x20bcfa 13 (reg (stage r (k+1)) 13 + 0x200000) :=
    VmClock.hugeAddImm o t.dest 0x49 0xc5 0x200000 (by decide) rfl rfl b20bcf3
  have next : reg (stage r (k+2)) 3 = num (i+1) := by
    rw [u.other 3 (by decide),t.val,g.idx,num_inc]
  obtain ⟨v,f⟩ := cmp64Imm32Step o u.dest 0x48 0xfb 16384 (by decide) rfl rfl b20bcfa
  have z : cc (stage r (k+3)) 4 = decide (¬i+1 < 16384) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+2)) 3 == 16384#64) = _
    rw [next,Bool.eq_iff_iff,beq_iff_eq,←BitVec.toNat_inj,num_small (by omega),decide_eq_true_eq]
    change i+1 = 16384 ↔ _; omega
  have br := cond8 o v.dest 4 0x7a _ z b20bd01 (by decide)
  have done := br.dest
  simp only [decide_eq_true_eq,ite_not] at done
  refine ⟨done,t.still.trans (u.still.trans (v.still.trans br.still)),
    by rw [br.regs,v.regs,next],?_,?_,?_,?_,?_,?_⟩
  all_goals rw [br.regs,v.regs]
  · rw [u.other 4 (by decide),t.other 4 (by decide),g.ptr]
  · rw [u.other 5 (by decide),t.other 5 (by decide),g.frame]
  · rw [u.other 0 (by decide),t.other 0 (by decide),g.source]
  · rw [u.other 1 (by decide),t.other 1 (by decide),g.target]
  · rw [u.other 14 (by decide),t.other 14 (by decide),g.limit]
  · rw [u.val,t.other 13 (by decide),g.page,imageHugeSucc]

end Channel
end JobChannel.HTTPS.Agent.Low
