import Harness.Proofs.VmAllocate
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

theorem acceptsIndex {v : Word} (ok : accepts v) :
    v = vaAt (unmapIndex v) ∧ unmapIndex v < 16384 := by
  have := (accepts_iff v).mp ok
  unfold unmapIndex
  refine ⟨?_,by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [vaNat _ (by omega)]
  omega

theorem mapAbove (tr : Trail r k l (mapMask slot i sp))
    (lt : i < 16384) (lo : 2^32 ≤ (physAt slot i).toNat)
    (room : 0x1200000 ≤ sp.toNat) : Above (M r l) (M r k) sp := by
  intro x ge hi
  apply tr.byte x (.inl hi)
  have pte := pteNat slot lt
  have pos := fieldNat slot (j := 760) (by decide)
  unfold mapMask localStack pairMask area
  omega

theorem mapReturn (o : Ordinary r) (h : Here r k root 0x205494)
    (ptr : R r k 4 = down sp 40) (entry : Nat)
    (words : Words (M r k) (down sp 40) (schedWords r entry ret)) (low : ret.toNat < 2^32)
    (r13 : R r k 13 = R r entry 13) :
    Returned r k (k+7) root ret sp 0 noWrite ∧
    ∀ j, callee j → j ≠ 4 → R r (k+7) j = R r entry j := by
  have x : Put r k root 0x205496 0 0 := put h.bank
    (Channel.xor32SelfStep o h.dest 0xc0 rfl rfl bytes205494)
  obtain ⟨s,_,ps,ans,saved⟩ := mapPop o x.atEnd ((x.other 4 (by decide)).trans ptr) entry
    (words.above (Above.plain x.trail.below)) low ((x.other 13 (by decide)).trans r13)
  exact ⟨⟨⟨s.atEnd,x.trail.trans s.trail⟩,ps,ans.trans x.val⟩,saved⟩

def mapEffect (r : KernelRun) (k l : Nat) (s : Fin 16) (i : Nat) (sp : Word) : Prop :=
  if absent (M r k) s i then Installed r l s i (mappedCount r k s)
  else Trail r k l (localStack sp)

theorem mapValid (o : Ordinary r) (h : Here r k root 0x205404)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 56)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (si : R r k 6 = vaAt i)
    (data : MapData r k root slot i) :
    ∃ l, Returned r k l root ret sp 0 (mapMask slot i sp) ∧ mapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j := by
  obtain ⟨a,ps,_,arg,procArg,kept,words⟩ := mapPush o h (room.weaken (by decide)) ptr top
  have hi := room.hi
  have bot := room.lo
  obtain ⟨da,missA⟩ := data.low a.trail (by unfold localStack; omega)
  obtain ⟨b,regs⟩ := mapProbe o a.atEnd (procArg.trans di) (arg.trans si) da
  rw [ps,kept] at regs
  have ws := words.above (Above.plain b.trail.below)
  have pre := a.trail.after b.trail
  obtain ⟨db,_⟩ := data.low pre (by unfold localStack; omega)
  unfold mapEffect
  by_cases miss : absent (M r k) slot i
  · rw [ite_eq_left (missA.mpr miss)] at b
    obtain ⟨l,c,ptr',r13,ins⟩ := mapAllocate o b.atEnd (room.more 40 (by decide)) db regs
    have above := mapAbove c.trail data.lt data.page.lo (by rw [room.downNat 40 (by decide)]; omega)
    obtain ⟨d,restore⟩ := mapReturn o c.atEnd ptr' k (ws.above above) low r13
    have tr : Trail r k l (mapMask slot i sp) := by
      apply (pre.widen (fun _ z => Or.inl z)).trans
      apply c.trail.widen
      rintro y (hit|hit)
      · left
        unfold localStack at hit ⊢
        rw [room.downNat 40 (by decide)] at hit
        omega
      · exact .inr hit
    have count : mappedCount r (k+25) slot = mappedCount r k slot := stackField pre slot (by decide)
    change Installed r l slot i (mappedCount r (k+25) slot) at ins
    rw [count] at ins
    exact ⟨_,⟨⟨d.atEnd,tr.after d.trail⟩,d.rsp,d.answer⟩,
      by rw [ite_eq_left miss]; exact ins.after d.trail data.lt,restore⟩
  · rw [ite_eq_right (fun hit => miss (missA.mp hit))] at b
    obtain ⟨d,restore⟩ := mapReturn o b.atEnd regs.ptr k ws low regs.r13
    have tr := pre.after d.trail
    exact ⟨_,⟨⟨d.atEnd,tr.widen (fun _ z => Or.inl z)⟩,d.rsp,d.answer⟩,
      by rw [ite_eq_right miss]; exact tr,restore⟩

end VmClock
open VmClock

theorem user_map_page_valid (o : Ordinary r) (h : Here r k root 0x2053e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 56)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (si : R r k 6 = vaAt i) (data : MapData r k root slot i) :
    ∃ l, Returned r k l root ret sp 0 (mapMask slot i sp) ∧ mapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j := by
  obtain ⟨a,_,regs⟩ := userMapGuard o h
  have ok : accepts (R r k 6) := by
    rw [si,accepts_iff,vaNat _ (Nat.le_of_lt data.lt)]
    have := data.lt
    omega
  rw [ite_eq_left ok] at a
  obtain ⟨d,same⟩ := data.low a.trail (fun _ e => False.elim e)
  have reg (j : BitVec 5) (good : callee j) : R r (k+6) j = R r k j := by
    have sep : ∀ j : BitVec 5, callee j → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := sep j good
    exact regs j n0 n1 n2
  obtain ⟨l,b,effect,saved⟩ := mapValid o a.atEnd ((regs 4 (by decide) (by decide) (by decide)).trans ptr)
    (top.move a.trail.below) room low ((regs 7 (by decide) (by decide) (by decide)).trans di)
    ((regs 6 (by decide) (by decide) (by decide)).trans si) d
  refine ⟨l,⟨⟨b.atEnd,a.trail.before b.trail⟩,b.rsp,b.answer⟩,?_,
    fun j good ne => (saved j good ne).trans (reg j good)⟩
  unfold mapEffect at *
  by_cases miss : absent (M r k) slot i
  · rw [ite_eq_left (same.mpr miss),countRead a.trail] at effect
    rw [ite_eq_left miss]; exact effect
  · rw [ite_eq_right (fun z => miss (same.mp z))] at effect
    rw [ite_eq_right miss]; exact a.trail.before effect

theorem user_map_page (o : Ordinary r) (h : Here r k root 0x2053e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 56)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : accepts (R r k 6) → MapData r k root slot (unmapIndex (R r k 6))) :
    let i := unmapIndex (R r k 6)
    ∃ l, if accepts (R r k 6) then
      Returned r k l root ret sp 0 (mapMask slot i sp) ∧ mapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j
    else Returned r k l root ret sp invalid noWrite := by
  dsimp only
  by_cases ok : accepts (R r k 6)
  · obtain ⟨l,res⟩ := user_map_page_valid o h ptr top room low di (acceptsIndex ok).1 (data ok)
    exact ⟨l,by rw [ite_eq_left ok]; exact res⟩
  · exact ⟨_,by rw [ite_eq_right ok]; exact user_map_page_invalid o h ptr top low ok⟩

end JobChannel.HTTPS.Agent.Low
