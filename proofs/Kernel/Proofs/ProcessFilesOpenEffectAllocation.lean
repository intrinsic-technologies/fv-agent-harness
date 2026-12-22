import Kernel.Proofs.ProcessFilesOpenEffectHeader
import Kernel.Proofs.ProcessFilesOpenEffectBytes
import Kernel.Proofs.FsSyscallOpenPlanTail

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun
open SlotModel.FsRun.SysOpen
open SlotModel.FsRun.SysOpen.Effect (Creation Copied copiedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {m n : Ram} {i : Nat} {z y x u : View} {p : Fin 16} {rs : Direct.ProcessRun.Regs}

private theorem nameSource (hs : AtSplit rs p z y)
    (low : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y.ram m)
    (cl : OpenCleared m i x) (hi : i < 256)
    {a : List UInt8} (src : ProcessPath.Name z.ram 0x629400 a) :
    ProcessPath.Name (openHeadRam x.ram i) 0x629400 a := by
  have bounds := inodeAddr_bounds hi
  have head : Frame (Paths.mkdirUntouched i) x.ram (openHeadRam x.ram i) :=
    openWrites hi (.refl _)
  have fr : Frame (Window 0x629400 61) z.ram (openHeadRam x.ram i) := by
    refine ((splitStores hs).mono ?_).trans ((low.mono ?_).trans
      ((cl.frame.mono ?_).trans (head.mono ?_)))
    · intro q hq hit; unfold Window at hq hit; omega
    · intro q hq hit; unfold Window at hq hit; omega
    · intro q hq
      unfold Window at hq
      exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
        by unfold Window; omega,by unfold Window; omega⟩
    · intro q hq
      unfold Window at hq
      unfold Paths.mkdirUntouched Window
      omega
  have buf : Inside (Window 0x629400 61) 0x629400 61 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have := src.bound
  exact ⟨src.nonempty,src.bound,src.clean,
    fun j hj => (fr.load (n := 8) (buf.sub j 1 (by omega))).trans (src.bytes j hj),
    (fr.load (n := 8) (buf.sub a.length 1 (by omega))).trans src.nul⟩

structure Allocated (p : Fin 16) (z y u : View) (v : Inode) : Prop where
  other : Rest y.ram u.ram v.val
  free : inoId y.ram v.val = 0
  id : inoId u.ram v.val = Paths.nextInode y.ram
  size : inoSize u.ram v.val = 0
  mode : inoMode u.ram v.val = (openModeW y.regs[15]).setWidth 32
  owner : inoUid u.ram v.val = Paths.callerUid p y.ram
  link : inoNlink u.ram v.val = 1
  parent : ∀ d : Inode, d.val = (memLoad z.ram 0x123fee0 32).toNat →
    inoParent u.ram v.val = BitVec.ofNat 32 d.val ∧
    Can y.ram d (Paths.callerUid p y.ram).toNat 3
  name : ∀ {a}, ProcessPath.Name z.ram 0x629400 a → nameAt u.ram v a

theorem allocated (hs : AtSplit rs p z y) (made : Creation p i y u) :
    Allocated p z y u ⟨i,made.bound⟩ := by
  obtain ⟨d,m,x,n,hd,dir,auth,args,free,low,cl,names,copy,ram⟩ := made.allocation
  have hi := made.bound
  have first : Kept y.ram m := by
    apply Kept.table
    refine low.mono ?_
    intro q hq hit
    unfold Window at hq hit
    omega
  have counter : Paths.nextInode m = Paths.nextInode y.ram := by
    refine low.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
    intro q lo high hit
    simp only [BitVec.reduceToNat] at lo high
    unfold Window at hit
    omega
  have last : Kept n u.ram := by
    rw [ram]
    apply Kept.table
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo high
    simp only [BitVec.reduceToNat] at lo high
    unfold Window at hq
    omega
  obtain ⟨id,mode,uid,links⟩ := namedWords cl hi names
  have size := (cl.zeros hi (openWrites hi names)).1
  have pass := last i hi
  have amount : inoSize n i = inoSize u.ram i := pass 8 64 (by decide)
  have md : inoMode n i = inoMode u.ram i := pass 16 32 (by decide)
  have own : inoUid n i = inoUid u.ram i := pass 20 32 (by decide)
  have par : inoParent n i = inoParent u.ram i := pass 24 32 (by decide)
  refine ⟨first.rest.trans ((otherSlots cl hi names).trans last.rest),
    (first i hi).id.trans free,pass.id.symm.trans (id.trans counter),amount.symm.trans size,
    md.symm.trans (mode.trans args.mode),own.symm.trans (uid.trans args.owner),
    pass.links.symm.trans links,?_,?_⟩
  · intro v hv
    rw [hs.ram] at dir
    rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)] at dir
    rw [dir,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hv
    subst d
    exact ⟨par.symm.trans ((cl.parent hi names).trans args.parent),
      (canMoveParent p y.ram v).mp auth⟩
  · intro a src
    have source : ProcessPath.Name (openHeadRam x.ram i) 0x629400 a :=
      nameSource (x := x) (i := i) hs low cl hi src
    have copied : nameAt n ⟨i,hi⟩ a :=
      copiedAt (m := openHeadRam x.ram i) (n := n) (i := i) hi copy source
    exact Header.name (m := n) (n := u.ram) (u := ⟨i,hi⟩) (a := a)
      (Header.ofFields pass) copied

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
