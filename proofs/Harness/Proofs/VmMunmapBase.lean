import Harness.Proofs.VmMunmapCheck
import Harness.Proofs.VmMunmap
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

theorem munZero (o : Ordinary r) (h : Here r l root 0x20bb2f)
    (ptr : R r l 4 = down sp 40) (words : Words (M r l) (down sp 32) (munWords r k ret))
    (low : ret.toNat < 2^32) :
    Walk r l (l+7) root ret noWrite ∧ R r (l+7) 4 = sp + 8 ∧
    R r (l+7) 0 = 0 ∧ R r (l+7) 5 = R r k 5 := by
  have a : Put r l root 0x20bb31 0 0 := put h.bank
    (Channel.xor32SelfStep o h.dest 0xc0 rfl rfl bytes20bb2f)
  obtain ⟨b,pos,ax,bp,_⟩ := munFinish o a.atEnd ((a.other 4 (by decide)).trans ptr)
    (words.above (Above.plain a.trail.below)) low
  exact ⟨⟨b.atEnd,a.trail.trans b.trail⟩,pos,ax.trans a.val,bp⟩

theorem munCall (o : Ordinary r) (h : Here r l root p)
    (room : Room sp 64) (ptr : R r l 4 = down sp 40)
    (d : BitVec 32) (part : Slice p (encodeCallRel32 d))
    (low : (branchTarget p 5 (d.signExtend 64)).toNat < 2^32) :
    Push r l root (branchTarget p 5 (d.signExtend 64)) (down sp 48) (p+5) := by
  have pos : R r l 4 - 8 = down sp 48 := by rw [ptr]; exact downSub sp 40 8
  exact pushed h.bank (call o h.dest pos (room.push h.bank 48 (by decide)) d part low)

theorem munCallStack (room : Room sp 64) (tr : Trail r k l (area (down sp 48) 8)) :
    Trail r k l (localStack sp) ∧ Above (M r l) (M r k) (down sp 32) := by
  have bot := room.lo
  constructor
  · exact tr.widen (by unfold area localStack; rw [room.downNat 48 (by decide)]; omega)
  · intro x lo hi
    apply tr.byte x (.inl hi)
    rw [room.downNat 32 (by decide)] at lo
    unfold area
    rw [room.downNat 48 (by decide)]
    omega

theorem munPopPos (ptr : R r l 4 = down sp 48 + 8) : R r l 4 = down sp 40 := by
  rw [ptr,←show down sp 40 - 8 = down sp 48 from downSub sp 40 8]
  exact BitVec.sub_add_cancel _ _

theorem munJoin {A : Nat → Prop} (room : Room sp 64)
    (pre : Trail r k l (localStack sp))
    (run : Trail r l n (fun y => localStack (down sp 48) y ∨ A y)) :
    Trail r k n (fun y => localStack sp y ∨ A y) := by
  apply (pre.widen (fun _ z => Or.inl z)).trans
  apply run.widen
  rintro y (hit|hit)
  · left
    unfold localStack at *
    rw [room.downNat 48 (by decide)] at hit
    omega
  · exact .inr hit

theorem munBase (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : MunReady r k l root 0x20bab9 sp ret)
    (room : Room sp 64) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : unmapValid (R r k 6) (R r k 2))
    (data : UnmapData r k slot (unmapIndex (R r k 6)) (unmapPages (R r k 2))) :
    let i := unmapIndex (R r k 6)
    let n := unmapPages (R r k 2)
    ∃ m, Returned r k m (afterRoot (M r k) slot root) ret sp 0 (unmapMask slot i n sp) ∧
      UnmapResult r k m slot i n ∧ R r m 5 = R r k 5 := by
  dsimp only
  obtain ⟨va,len,_⟩ := roundRange ok
  have a : Put r l root 0x20bac0 2 (R r l 2 + 4095) := put h.atEnd.bank
    (hugeAddImm o h.atEnd.dest 0x48 0xc2 4095 (by decide) rfl rfl bytes20bab9)
  have b : Put r (l+1) root 0x20bac7 2 (R r (l+1) 2 &&& 0xfffffffffffff000) :=
    put a.atEnd.bank (Trap.and64Imm32Step o a.atEnd.dest 0x48 0xe2 0xfffff000 (by decide) rfl rfl bytes20bac0)
  have c : Push r (l+2) root 0x205520 (down sp 48) 0x20bacc :=
    munCall o b.atEnd room (by rw [b.other 4 (by decide),a.other 4 (by decide),h.ptr])
      0xffff9a54 bytes20bac7 (by decide)
  obtain ⟨stack,above⟩ := munCallStack room c.trail
  have mid := a.trail.trans b.trail
  have pre := (h.trail.after mid).trans stack
  have hi := room.hi
  have bot := room.lo
  have data' := stackRange pre (by omega) data
  obtain ⟨m,run,stk,_,_,res,_⟩ := user_unmap_range o hw base c.atEnd c.ptr
    (room.more 48 (by decide)) c.top (by decide)
    (by rw [c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),h.di,di])
    (by rw [c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),h.si]; exact va)
    (by rw [c.other 2 (by decide),b.val,a.val,h.dx,len]) data'
  rw [stackRoot pre slot] at run
  have saved := (h.words.above (Above.plain mid.below)).above above
  have keepWords := saved.above (show Above (M r m) (M r (l+3)) (down sp 32) from by
    intro x lo high
    apply unmapStackAbove run.trail data.bd (by rw [room.downNat 48 (by decide)]; omega) x _ high
    rw [room.downNat 32 (by decide)] at lo
    rw [room.downNat 48 (by decide)]
    omega)
  have d : Keep r m (afterRoot (M r k) slot root) 0x20bb2f :=
    keep run.atEnd.bank (jump8 o run.atEnd.dest 0x61 bytes20bacc (by decide))
  obtain ⟨e,ps,ax,bp⟩ := munZero o d.atEnd ((d.regs 4).trans (munPopPos stk))
    (keepWords.above (Above.plain d.trail.below)) low
  have post := d.trail.trans e.trail
  have tr := munJoin (A := touched slot (unmapIndex (R r k 6)) (unmapPages (R r k 2))) room pre run.trail
  exact ⟨_,⟨⟨e.atEnd,tr.after post⟩,ps,ax⟩,(res.before pre (by omega) data).after post data.bd,bp⟩

end VmClock
open VmClock

theorem sys_munmap_valid (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201340) (ptr : R r k 4 = sp) (room : Room sp 64)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : unmapValid (R r k 6) (R r k 2))
    (data : UnmapData r k slot (unmapIndex (R r k 6)) (unmapPages (R r k 2))) :
    let i := unmapIndex (R r k 6)
    let n := unmapPages (R r k 2)
    ∃ l, Returned r k l (afterRoot (M r k) slot root) ret sp 0 (unmapMask slot i n sp) ∧
      UnmapResult r k l slot i n ∧ R r l 5 = R r k 5 := by
  have late : ¬unmapEarly (R r k 6) (R r k 2) := fun bad => bad.elim (· ok.1) ok.2.1
  rcases munEntry o h ptr (room.weaken (by decide)) top low late with ⟨_,a⟩|⟨bad,_⟩
  · exact munBase o hw base a room low di ok data
  · exact False.elim (bad ok)

end JobChannel.HTTPS.Agent.Low
