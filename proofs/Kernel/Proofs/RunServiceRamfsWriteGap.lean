import Kernel.Proofs.RunServiceRamfsWriteSize

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {s : Addr} {i : Nat} {m : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

def gapCost (m : Ram) (off : Addr) (i : Nat) : Nat :=
  let sz := (inoSize m i).toNat
  if off.toNat ≤ sz then 6 else
  if sz%4096 = 0 then 9 else
  if inoBlk m i (sz/4096) = 0 then 15 else
    32 + (1 + Direct.Fill.cost (min off.toNat (edge sz) - sz))

theorem gapIndex (a : Writer x s i) (gap : fileEnd x i < x.regs[6].toNat) :
    fileEnd x i/4096 < 2048 := by
  have := a.room
  omega

theorem gapCostEq (a : Writer x s i) (fr : Frame Metadata m x.ram) :
    gapCost m x.regs[6] i = inspectCost x i +
      (if NeedsFill x i then 1+Direct.Fill.cost (fillSize x i) else 0) := by
  have sz : (inoSize m i).toNat = fileEnd x i := congrArg BitVec.toNat (modelSize fr a.hi).symm
  unfold gapCost inspectCost
  dsimp only
  rw [sz]
  by_cases short : x.regs[6].toNat ≤ fileEnd x i
  · have no : ¬ NeedsFill x i := fun yes => Nat.not_lt_of_le short yes.1
    rw [ite_eq_left short,ite_eq_left short,ite_eq_right no]
  have gap := Nat.lt_of_not_ge short
  have blk : inoBlk m i (fileEnd x i/4096) = finalBlock x i :=
    (modelSlot fr a.hi (gapIndex a gap)).symm
  rw [ite_eq_right short,ite_eq_right short,blk]
  by_cases aligned : fileEnd x i%4096 = 0
  · have no : ¬ NeedsFill x i := fun yes => yes.2.1 aligned
    rw [ite_eq_left aligned,ite_eq_left aligned,ite_eq_right no]
  rw [ite_eq_right aligned,ite_eq_right aligned]
  by_cases hole : finalBlock x i = 0
  · have no : ¬ NeedsFill x i := fun yes => yes.2.2 hole
    rw [ite_eq_left hole,ite_eq_left hole,ite_eq_right no]
  have yes : NeedsFill x i := ⟨gap,aligned,hole⟩
  rw [ite_eq_right hole,ite_eq_right hole,ite_eq_left yes]
  <;> rfl

theorem gapTrack (hw : valid w) (safe : Away w K) (a : Writer x s i)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (h : Limited x s y) :
    Track w C K (gapCost m x.regs[6] i) y (GapExit w x s i) := by
  rw [gapCostEq a fr]
  have start := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.inspect
    (w := w) h a.stack a.hi a.room arg old.boot.pool
  unfold Inspected at start
  by_cases yes : NeedsFill x i
  · rw [ite_eq_left yes] at start ⊢
    refine (fromStack safe start).bind fun t args => ?_
    have span := fillSpan old.boot.fs old.boot.key a.hi a.ordinary yes.1
      (gapIndex a yes.1) yes.2.2
    have pool : Direct.HighCopy.PoolBacked t.ram := by
      rw [args.ram]
      exact old.pool.keep (initial_keep x i s)
    exact (writeFill hw safe args.pc args.sp a.stack args.dst args.len args.src span pool).weaken
      fun _ fill => GapExit.called args span fill
  rw [ite_eq_right yes] at start ⊢
  exact fromStack safe start

theorem startRounds (safe : Away w K) (st : Stack s)
    (old : ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (fetch : memLoad x.ram (s+136) 64 = 0x20283e) (h : GapExit w x s i y) :
    Track w C K 13 y (fun z => Loop x s i 0 z ∧ Current w x s i m z.ram) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.startLoop
    h st old fetch)).weaken ?_
  rintro z ⟨loop,pf,keep⟩
  have records := offPool.records st pf
  exact ⟨loop,old.frame records keep,Changed.pool pf keep,
    fr.trans (records.mono fun _ hp => TableBytes.records (.inl hp))⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
