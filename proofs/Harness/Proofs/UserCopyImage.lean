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

theorem userCopyOutcome (o : Ordinary r) (h : Reached r k root 0x205760)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 19) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr dst) (si : reg (stage r k) 6 = Roles.procAddr src)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    ∃ l, (ImageTooLarge (M r k) dst src ∧ SyscallResult r k l root ret sp 0xfffffffffffffff4 (StackPart sp)) ∨
      (¬ImageTooLarge (M r k) dst src ∧ SyscallResult r k l root ret sp 0 (CopyWrites sp dst) ∧
       CopiedImage (M r k) (M r l) dst src) := by
  obtain ⟨d1,init,ptr1,_,r1,le,room,saved⟩ := copyImageEnter (depth := 14) o h ptr top space
  have bound : sp.toNat ≤ 0x1600000 := by have := top.hi; omega
  have bot : (copyImageSP sp).toNat ≤ 0x1600000 := Nat.le_trans le bound
  have rd := ready.move init (by intro x hx; unfold StackPart at hx; omega)
  obtain ⟨j,rsp,held,out⟩ := imageInvoke o d1 ptr1 bot room
    ((r1 7 (by decide) (by decide)).trans di) ((r1 6 (by decide) (by decide)).trans si)
    (live.flow init) rd
  have keep (a : BitVec 5) (ha : a = 12 ∨ a = 13) : reg (stage r j) a = reg (stage r k) a := by
    rw [held a ha]
    rcases ha with rfl|rfl
    all_goals exact r1 _ (by decide) (by decide)
  have size := imageSizeStack init bound dst src
  rcases out with ⟨bad,d,bx,fl⟩|⟨ok,d,tgt,source,fl,entries,huge⟩
  · have old := saved.above (eqTop fl (by
      intro x ge _ hit; exact Nat.not_lt.mpr ge hit.2))
    obtain ⟨done,p,v,regs,st⟩ := copyImageLeave o d rsp old low keep
    have mid := init.trans (fl.allow fun _ hit => ⟨hit.1,Nat.lt_of_lt_of_le hit.2 le⟩)
    exact ⟨_,.inl ⟨size.mp bad,done,p,v.trans bx,regs,mid.trans (.plain st)⟩⟩
  have start : Flow r k (k+6) (TableScratch sp dst) := init.allow fun _ => Or.inl
  have mid := start.trans (fl.allow fun _ hit =>
    hit.imp_left fun hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 le⟩)
  obtain ⟨d2,bx,r2,wr,pages⟩ := finishImage o d tgt source (live.flow mid)
  have ha := fieldNat (i := 760) dst (by decide)
  have old := saved.above (eqTop (fl.join wr) (by
    intro x ge hi hit
    rcases hit with hs|hs
    · have := scratchRange hs; unfold copyImageSP at *; omega
    · have := saved.first.lo; unfold RangeMask at hs; omega))
  obtain ⟨done,p,v,regs,last⟩ := copyImageLeave o d2 ((r2 4 (by decide) (by decide)).trans rsp) old low (by
    intro a aok
    rw [←keep a aok]
    rcases aok with rfl|rfl
    all_goals exact r2 _ (by decide) (by decide))
  have endFl := wr.trans (.plain last)
  have full : Flow r k (j+3+7) (CopyWrites sp dst) :=
    (mid.allow fun _ => Or.inl).trans (endFl.allow (by
      intro x hx; right; unfold ProcRange; unfold RangeMask at hx; omega))
  refine ⟨_,.inr ⟨mt size.mpr ok,⟨done,p,v.trans bx,regs,full⟩,imageFrame full bound ?_ ?_ ?_⟩⟩
  · intro i hi
    have before := (entries i hi).before ready.imgs start bound hi
    have := ptCellNat dst hi
    have := ptNat dst
    have := pageBounds dst
    have := pageNat (i := i) dst (by omega)
    apply before.after ready.imgs (mid.allow fun _ _ => True.intro) endFl _ _ hi
    all_goals intro x hx hit; unfold RangeMask at hx hit; omega
  · intro i hi
    have before := (huge i hi).before ready.imgs start bound hi
    apply before.after ready.imgs (mid.allow fun _ _ => True.intro) endFl _ _ hi
    · intro x hx hit
      have := hugeCellNat dst hi
      have := ptNat dst
      unfold RangeMask at hx hit; omega
    · intro a lt x hx hit
      have := hugeSubpageNat dst hi lt
      have := pageBounds dst
      unfold RangeMask at hx hit; omega
  · have hs := fieldNat (i := 760) src (by decide)
    exact (stillMemLoadEq last (fieldAt dst 760) 64 (by omega)).trans
      (pages.trans (keepLoad mid (fieldAt src 760) 64 (by omega) (by
        intro x hx hit; have := scratchRange hit; unfold RangeMask at hx; omega)))

theorem user_copy_image (o : Ordinary r) (h : Reached r k root 0x205760)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 19) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr dst) (si : reg (stage r k) 6 = Roles.procAddr src)
    (live : LiveTables (M r k)) (ok : ¬ ImageTooLarge (M r k) dst src)
    (ready : CopyReady r k root dst src) :
    ∃ l, SyscallResult r k l root ret sp 0 (CopyWrites sp dst) ∧ CopiedImage (M r k) (M r l) dst src := by
  obtain ⟨l,out⟩ := userCopyOutcome o h ptr top space low di si live ready
  exact ⟨l,(out.resolve_left fun bad => ok bad.1).2⟩

theorem user_copy_image_enomem (o : Ordinary r) (h : Reached r k root 0x205760)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 19) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr dst) (si : reg (stage r k) 6 = Roles.procAddr src)
    (live : LiveTables (M r k)) (bad : ImageTooLarge (M r k) dst src)
    (ready : CopyReady r k root dst src) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff4 (StackPart sp) := by
  obtain ⟨l,out⟩ := userCopyOutcome o h ptr top space low di si live ready
  exact ⟨l,(out.resolve_right fun ok => ok.1 bad).2⟩

end Channel
end JobChannel.HTTPS.Agent.Low
