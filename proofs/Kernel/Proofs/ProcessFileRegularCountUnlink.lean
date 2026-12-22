import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularCountRemove

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame load_apart)
open Direct.FsRecovery.Inode (Stack Effects saved_frame)
open SlotModel.FsRun.Paths.Remove (Change Edited Untouched putRam)
open SlotModel.FsRun.Open.Rollback (unlinked links)
open SlotModel.FsRun.Paths.Remove (detached)
open ProcessFilePool.Accounting (Same afterPut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem afterInodePut {m n : Ram} {s bp : Addr} {words i : Nat}
    (hi : i < 256) (stack : Stack s) (effect : Effects words i m s bp n)
    (out : n = SlotModel.FsRecovery.Inode.output m s bp i)
    (old : vacant m) : vacant n := by
  intro u high free
  have used := inodeAddr_bounds u.isLt
  have prev := stack.prev
  have pushed := saved_frame stack m bp
  have writes := pushed.trans_append effect.writes
  unfold Stack at stack
  by_cases same : i = u.val
  · subst i
    simp only [SlotModel.FsRecovery.Inode.output] at out
    split at out
    · rw [out]
      exact clearType _ u.isLt
    refine viaPrefix u ?_ old high free
    rw [out]
    intro p hit
    apply pushed.outside
    simp only [outside_cons,outside_nil]
    unfold prefixBytes Window at hit
    omega
  refine viaPrefix u ?_ old high free
  intro p hit
  have apart := inodeAddr_apart hi u.isLt same
  unfold prefixBytes Window at hit
  apply writes.outside
  simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
  omega

theorem unlinkVacant {m : Ram} {j : Nat} (hi : j < 256) (old : vacant m) :
    vacant (unlinked m j) := by
  intro u high free
  have link := links hi
  have := inodeAddr_bounds hi
  refine viaPrefix u ?_ old high free
  unfold unlinked
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hit low upper
  have bj := inodeAddr_toNat hi
  have pu := inodeAddr_toNat u.isLt
  unfold prefixBytes Window at hit
  by_cases before : j < u.val <;> omega

theorem detachVacant {m : Ram} {j : Nat} (hi : j < 256) (old : vacant m) :
    vacant (detached m j) := by
  intro u high free
  have link : (inodeAddr j + 24).toNat = (inodeAddr j).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have := inodeAddr_bounds hi
  refine viaPrefix u ?_ old high free
  unfold detached
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hit low upper
  have bj := inodeAddr_toNat hi
  have pu := inodeAddr_toNat u.isLt
  unfold prefixBytes Window at hit
  by_cases before : j < u.val <;> omega

private theorem pushVacant {m : Ram} {j : Nat} (hi : j < 256) (old : vacant m) :
    vacant (putRam m j) := by
  intro u high free
  have bu := inodeAddr_bounds u.isLt
  refine viaPrefix u ?_ (detachVacant hi old) high free
  unfold putRam
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hit low upper
  unfold prefixBytes Window at hit
  simp only [BitVec.reduceToNat] at low upper
  omega

theorem rmdirBoth [Kernel.Proofs.NetworkConfig] (resume : AfterAnswer both) : CallRow both (fun nr => nr = 13) := by
  refine rmdirAccount readBoth replyBoth ?_ resume
  intro m n j bp lo hi old effect out
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123fef8 := ⟨by decide,by decide⟩
  refine ⟨?_,afterInodePut hi room.stack effect out (pushVacant hi old.2)⟩
  have path : Change j 0x123fef8 m n :=
    ((Change.detach m lo hi room).trans (Change.call _ j room 0x2048e1)).trans
      (Change.put lo hi room effect)
  have link : Same m (detached m j) j := by
    have := inodeAddr_bounds hi
    have off : (inodeAddr j + 32).toNat = (inodeAddr j).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    have : (inodeAddr j + 24).toNat = (inodeAddr j).toNat + 24 :=
      fieldAddr_toNat hi (c := 24) (by decide)
    unfold Same inoRefs inoId detached
    constructor <;> exact load_apart _ (by omega) (by omega) (by omega)
  have before : Same m (putRam m j) j :=
    link.trans (Same.off hi (store_frame _ 0x123fef8 0x2048e1#64 (by decide)) (.inr (by decide)))
  obtain ⟨refs,ids⟩ := afterPut hi hi room.stack effect out
  have sameRef := refs.trans before.1
  refine releaseChange lo hi room path old.1 ?_
  intro ok
  refine ⟨sameRef,(ids ?_).trans before.2⟩
  rcases ok with post | prior
  · exact .inr (.inr (.inr post))
  exact .inr (.inr (.inl (fun z => prior (sameRef.symm.trans z))))

private theorem editVacant {m : Ram} {k : Nat} {rs : ProcessRun.Regs} {x : View}
    (lo : 4 ≤ k) (hi : k < 256) (edit : Edited rs m k x) (old : vacant m) :
    vacant x.ram := by
  intro u high empty
  by_cases eq : k = u.val
  · subst k
    rcases edit.2.2 with kept | ⟨z,_,_,_,cleared⟩
    · rw [kept] at empty ⊢
      exact unlinkVacant hi old u high empty
    rw [cleared]
    exact clearType z u.isLt
  refine viaPrefix u ((removeChange edit lo hi).frame.mono ?_) old high empty
  intro p hit
  have bu := inodeAddr_bounds u.isLt
  have apart := inodeAddr_apart hi u.isLt eq
  unfold prefixBytes Window at hit
  unfold Untouched Window
  simp only [BitVec.reduceToNat]
  omega

theorem removeBoth [Kernel.Proofs.NetworkConfig] : AtResult both RemoveAt := by
  intro w e sig b j i n ip t c ent issued out old
  have counts := removeAccount ent issued out old.1
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,call,_,mt,_,post,_,y,rel,result⟩ := out
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,matchH⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd matchH)
  have first := removeResolvedFrame (h := h) call mt post
  have prior := readBoth (mkdirRecords first) (replyBoth before old)
  have last : vacant y.ram := by
    rcases result with ⟨_,_,back⟩ | ⟨ok,edit⟩
    · rw [back.ram]
      exact prior.2
    exact editVacant ok.lo ok.hi edit prior.2
  refine ⟨counts,?_⟩
  intro u high free
  refine viaPrefix u (rel.mem.mono ?_) last high free
  intro p hit
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hit
  exact FsRun.Records.input ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
