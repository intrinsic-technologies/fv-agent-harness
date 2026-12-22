import Kernel.Proofs.ProcessFileRegularCountCreate
import Kernel.Proofs.ProcessFileRegularCountUnlink
import Kernel.Proofs.ProcessFilesOpenEffectRecovery

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (load_apart store_frame)
open SlotModel.FsRun.SysOpen (AtSplit OpenCleared openHeadRam openIdRam openWrites frameOfWrites)
open SlotModel.FsRun.SysOpen.Effect (Creation)
open SlotModel.FsRun.Paths (nameOutside nextInode mkdirUntouched)
open SlotModel.FsRun.Paths.Remove (Change)
open SlotModel.FsRun.Open
open Direct.FsRun.Paths (OtherRecords)
open ProcessFilePool.Accounting (Same afterPut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {m n : Ram} {p : Fin 16} {rs : Direct.ProcessRun.Regs}
  {i : Nat} {x y u v z : View}

private theorem storeBeforeRefs {r : Ram} {a : Addr} {w : Nat} {val : BitVec w}
    (apart : Separate a (w/8) (inodeAddr i + 32) 4) :
    inoRefs (memStore r a val) i = inoRefs r i :=
  read_past r a val (inodeAddr i + 32) 32 apart

private theorem openNoRefs (hi : i < 256) (clear : OpenCleared m i x)
    (names : Frame (nameOutside i) (openHeadRam x.ram i) n) :
    inoRefs n i = 0 := by
  have := inodeAddr_bounds hi
  have ea : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have area : Inside (nameOutside i) (inodeAddr i + 32) 4 := by
    refine ⟨by omega,by omega,?_⟩
    intro q lo high
    unfold nameOutside Window
    omega
  have mode : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20#64).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24#64).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link := Rollback.links hi
  have counter : (0x4292e0#64 : Addr).toNat = 0x4292e0 := rfl
  have named : inoRefs n i = inoRefs (openHeadRam x.ram i) i :=
    names.load (n := 32) area
  rw [named]
  dsimp only [openHeadRam,openIdRam]
  iterate 6 refine (storeBeforeRefs (by unfold Separate; omega)).trans ?_
  exact clear.zeroWord hi (by decide) (by omega) (by omega)

theorem allocatedBoth (hs : AtSplit rs p z y) (made : Creation p i y u)
    (next : nextInode y.ram ≠ 0) (prior : both y.ram) :
    both u.ram ∧ inoId u.ram i ≠ 0 := by
  have init := OpenResult.allocated hs made
  have hi := made.bound
  have assigned : inoId u.ram i ≠ 0 := fun zero => next (init.id.symm.trans zero)
  obtain ⟨_,r,x,s,_,_,_,_,_,pre,clear,names,_,ram⟩ := made.allocation
  have other : Frame (OtherRecords i) y.ram u.ram := by
    rw [ram]
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    · refine (pre.mono ?_).trans ((clear.frame.mono ?_).trans ((openWrites hi names).mono ?_))
      · intro q hq hit
        have := hq.1.2
        unfold Window at hit
        omega
      · intro q hq
        refine ⟨FsRun.Records.input hq.1,?_,hq.2.1⟩
        have := hq.1.2
        unfold Window
        omega
      · intro q hq
        unfold OtherRecords Window at hq
        unfold mkdirUntouched Window
        omega
    intro q hq lo high
    have := hq.1.2
    simp only [BitVec.reduceToNat] at lo high
    omega
  have refs : inoRefs u.ram i = 0 := by
    have := inodeAddr_bounds hi
    have off : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    rw [ram]
    unfold inoRefs
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact openNoRefs hi clear names
  refine ⟨⟨createdEmpty made.positive hi init.free other refs prior.1,?_⟩,assigned⟩
  intro a high free
  by_cases eq : i = a.val
  · rw [← eq] at free
    exact (assigned free).elim
  have keep := init.other a.val a.isLt eq
  have mode : inoMode y.ram a.val = inoMode u.ram a.val := keep 16 32 (by decide)
  rw [← mode]
  exact prior.2 a high (keep.id.trans free)

theorem exhaustedBoth (hi : i < 256) (af : Mode.After u i none v) (prior : both u.ram) :
    both v.ram := by
  refine readBoth (frameOfWrites (af.frame hi) ?_) prior
  intro q hq r hr
  unfold FsRun.Records at hq
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> dsimp only <;> omega

theorem undoBoth (lo : 4 ≤ i) (hi : i < 256) (failure : Mode.Failed rs u FsRun.poolWords i v)
    (prior : both u.ram) : both v.ram := by
  obtain ⟨a,b,af,roll,ret⟩ := failure
  rw [ret.ram]
  have start := exhaustedBoth hi af prior
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123fec8 := ⟨by decide,by decide⟩
  have path : Change i 0x123fec8 a.ram b.ram :=
    ((Change.clearLink a.ram lo hi room).trans (Change.call _ i room 0x203eea)).trans
      (Change.put lo hi room roll.effects)
  have clear : vacant (Rollback.entry a.ram i) := by
    intro j high empty
    have := inodeAddr_bounds j.isLt
    refine viaPrefix j ?_ (unlinkVacant hi start.2) high empty
    unfold Rollback.entry pushed
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hit low upper
    unfold prefixBytes Window at hit
    simp only [BitVec.reduceToNat] at low upper
    omega
  refine ⟨releaseChange lo hi room path start.1 ?_,
    afterInodePut hi room.stack roll.effects roll.ram clear⟩
  have link : Same a.ram (Rollback.unlinked a.ram i) i := by
    have := inodeAddr_bounds hi
    have off : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    have := Rollback.links hi
    unfold Same inoRefs inoId Rollback.unlinked
    constructor <;> exact load_apart _ (by omega) (by omega) (by omega)
  have before : Same a.ram (Rollback.entry a.ram i) i :=
    link.trans (Same.off hi (store_frame _ 0x123fec8 0x203eea#64 (by decide)) (.inr (by decide)))
  obtain ⟨refs,ids⟩ := afterPut hi hi room.stack roll.effects roll.ram
  have sameRef := refs.trans before.1
  intro ok
  refine ⟨sameRef,(ids ?_).trans before.2⟩
  rcases ok with live | held
  · exact .inr (.inr (.inr live))
  exact .inr (.inr (.inl (fun z => held (sameRef.symm.trans z))))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
