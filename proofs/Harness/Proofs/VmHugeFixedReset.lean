import Harness.Proofs.VmHugeFixedCheck
import Harness.Proofs.VmHugeGrowth
import Harness.Proofs.HugeRemove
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

variable {m : Nat}

theorem hugeResetMask (pos : 0 < n) (s : Fin 16) (sp : Word) :
    ∀ y, hugeUnmapMask s i n sp y → hugeVmMask s sp i (i+n) y := by
  rintro y (stk|count|⟨j,lo,hi,cell⟩)
  · exact .inl stk
  · exact .inr ⟨i,Nat.le_refl _,by omega,.inr (.inr count)⟩
  · exact .inr ⟨j,lo,hi,.inr (.inl cell)⟩

theorem HugeGrowData.reset (data : HugeGrowData r k root slot i (i+n))
    (tr : Trail r k l (hugeUnmapMask slot i n sp)) (res : HugeUnmapResult r k l slot i n)
    (top : sp.toNat ≤ 0x1600000) (pos : 0 < n) : HugeGrowData r l root slot i (i+n) := by
  have bd := data.bound
  have vm := tr.widen (hugeResetMask pos slot sp)
  have count := fieldNat slot (j := 760) (by decide)
  refine ⟨bd,data.fixed.of_agree (hugeFixedSame vm bd top),?_⟩
  intro j lo hi
  have d := data.page j lo hi
  refine ⟨d.lt,d.base,res.paths,?_,res.rd j lo hi,hugeDirectSame vm bd top d.direct data.fixed,?_⟩
  · apply hugeRowLow d.row
    intro x hx
    apply tr.byte x (.inl (by omega))
    rintro (stk|hit)
    · unfold localStack at stk; omega
    have := hugeTouchedBounds slot bd hit
    unfold area at this
    omega
  · intro b hb
    have pg := d.page b hb
    refine ⟨pg.lo,pg.hi,pg.align,?_⟩
    intro u hu
    have a := pg.addr hu
    have base := pg.lo
    have eq : (M r l)[hugePhys slot j + num (4096*b) + num u]? =
        (M r k)[hugePhys slot j + num (4096*b) + num u]? := by
      apply tr.byte _ (.inr (.inr (by omega)))
      rintro (stk|hit)
      · unfold localStack at stk; omega
      have := hugeTouchedBounds slot bd hit
      unfold area at this
      omega
    rw [eq]
    exact pg.live u hu

structure HugeFixedData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (i n : Nat) : Prop where
  clear : HugeUnmapData r k s i n
  alloc : HugeGrowData r k (afterRoot (M r k) s root) s i (i+n)

theorem hugeFixedReset (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r l root 0x20b94b) (room : Room sp 104)
    (tr : Trail r k l (localStack sp)) (f : MmapFrame r k l slot sp ret)
    (si : R r l 14 = hugeVaAt i) (size : R r l 13 = num (0x200000*n))
    (pos : 0 < n) (data : HugeFixedData r k root slot i n) :
    ∃ m, Walk r k m (afterRoot (M r k) slot root) 0x20b95a (hugeUnmapMask slot i n sp) ∧
      MmapFrame r k m slot sp ret ∧ R r m 14 = hugeVaAt i ∧ R r m 13 = num (0x200000*n) ∧
      HugeUnmapResult r k m slot i n ∧ HugeGrowData r m (afterRoot (M r k) slot root) slot i (i+n) := by
  have a : Put r l root 0x20b94f 7 (proc slot) := f.arg o h bytes20b94b
  have b : Put r (l+1) root 0x20b952 6 (R r (l+1) 14) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xf6 (by decide) rfl bytes20b94f)
  have c : Put r (l+2) root 0x20b955 2 (R r (l+2) 13) :=
    put b.atEnd.bank (Channel.mov64RRStep o b.atEnd.dest 0x4c 0xea (by decide) rfl bytes20b952)
  have ps : R r (l+3) 4 - 8 = down sp 96 := by
    rw [c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),f.ptr]
    exact downSub sp 88 8
  have pass : Pushed r (l+3) root 0x207a70 (down sp 96) 0x20b95a :=
    call o c.atEnd.dest ps (room.push c.atEnd.bank 96 (by decide)) 0xffffc116 bytes20b955 (by decide)
  have d := pushed c.atEnd.bank pass
  have bot := room.lo
  have hi := room.hi
  have p := room.downNat 96 (by decide)
  have q := room.downNat 88 (by decide)
  have mid := (a.trail.trans b.trail).trans c.trail
  have pre := (tr.after mid).trans (d.trail.widen (by unfold area localStack; omega))
  have clear := hugeStackRange pre (by omega) data.clear
  obtain ⟨m,t,ptr,_,bp,res,upper,_⟩ := user_unmap_huge_range o hw base d.atEnd d.ptr (room.more 96 (by decide))
    d.top (by decide) (by rw [d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.val])
    (by rw [d.other 6 (by decide),c.other 6 (by decide),b.val,a.other 14 (by decide),si])
    (by rw [d.other 2 (by decide),c.val,b.other 13 (by decide),a.other 13 (by decide),size]) clear
  rw [stackRoot pre slot] at t
  have bd := data.clear.bd
  have full : Trail r k m (hugeUnmapMask slot i n sp) := by
    apply (pre.widen (fun _ e => Or.inl e)).trans
    apply t.trail.widen
    rintro y (stk|hit)
    · exact .inl (by unfold localStack at *; omega)
    · exact .inr hit
  have res' := res.before pre (by omega) data.clear
  refine ⟨m,⟨t.atEnd,full⟩,f.advance (room.weaken (by decide)) ?_ ?_ ?_,?_,?_,res',
    data.alloc.reset full res' (by omega) pos⟩
  · intro x lo lim
    rw [hugeVmAbove (t.trail.widen (hugeResetMask pos slot _)) bd (by omega) x (by omega) lim]
    apply (mid.before d.trail).byte x (.inl lim)
    unfold area
    omega
  · rw [ptr,←show down sp 88 - 8 = down sp 96 from downSub sp 88 8]
    exact BitVec.sub_add_cancel _ _
  · rw [bp,d.other 5 (by decide),c.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide)]
  · rw [upper 14 (by decide),d.other 14 (by decide),c.other 14 (by decide),b.other 14 (by decide),
      a.other 14 (by decide),si]
  · rw [upper 13 (by decide),d.other 13 (by decide),c.other 13 (by decide),b.other 13 (by decide),
      a.other 13 (by decide),size]

end VmClock
end JobChannel.HTTPS.Agent.Low
